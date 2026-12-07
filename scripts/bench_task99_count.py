"""对第 99 题的实际 Lean 进程限时，记录进度、退出码和峰值工作集。"""

import argparse
import ctypes
import json
import os
from pathlib import Path
from queue import Empty, SimpleQueue
import shutil
import subprocess
import tempfile
from threading import Thread
import time

import psutil


def limit_windows_job(job_mib=4096):
    """把监测器及随后创建的 Lean 子进程装入同一限额的 Windows 作业。"""
    if not 1 <= job_mib <= 6144:
        raise ValueError("作业的专用提交量限额最多为 6 GiB")
    if os.name != "nt":
        raise RuntimeError("此内存受限的测试入口需要 Windows Job Object")
    from ctypes import wintypes as wt

    class Basic(ctypes.Structure):
        _fields_ = [("process_time", ctypes.c_int64), ("job_time", ctypes.c_int64),
                    ("flags", wt.DWORD), ("min_ws", ctypes.c_size_t), ("max_ws", ctypes.c_size_t),
                    ("active", wt.DWORD), ("affinity", ctypes.c_size_t),
                    ("priority", wt.DWORD), ("scheduling", wt.DWORD)]

    class Extended(ctypes.Structure):
        _fields_ = [("basic", Basic), ("io", ctypes.c_uint64 * 6),
                    ("process_limit", ctypes.c_size_t), ("job_limit", ctypes.c_size_t),
                    ("peak_process", ctypes.c_size_t), ("peak_job", ctypes.c_size_t)]

    class Members(ctypes.Structure):
        _fields_ = [("assigned", wt.DWORD), ("count", wt.DWORD), ("pids", ctypes.c_size_t * 64)]

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
    kernel.CreateJobObjectW.restype = wt.HANDLE
    kernel.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
    kernel.QueryInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p,
                                                wt.DWORD, ctypes.POINTER(wt.DWORD)]
    kernel.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
    kernel.GetCurrentProcess.restype = wt.HANDLE
    job = kernel.CreateJobObjectW(None, None)
    limits = Extended()
    # 同时限制专用提交量，并在监测器意外退出、最后一个句柄关闭时终止子进程。
    limits.basic.flags = 0x100 | 0x200 | 0x2000
    limits.job_limit = job_mib * 2**20
    limits.process_limit = (job_mib - 128) * 2**20
    if not (job and kernel.SetInformationJobObject(job, 9, ctypes.byref(limits), ctypes.sizeof(limits))
            and kernel.AssignProcessToJobObject(job, kernel.GetCurrentProcess())):
        raise ctypes.WinError(ctypes.get_last_error())
    # 作业句柄保留到监测器退出，子进程从创建时起继承限制。
    def peak_commit_bytes():
        stats = Extended()
        if not kernel.QueryInformationJobObject(job, 9, ctypes.byref(stats), ctypes.sizeof(stats), None):
            raise ctypes.WinError(ctypes.get_last_error())
        return stats.peak_job

    members = Members()

    def member_pids():
        if not kernel.QueryInformationJobObject(job, 3, ctypes.byref(members), ctypes.sizeof(members), None):
            raise ctypes.WinError(ctypes.get_last_error())
        return members.pids[:members.count]

    return peak_commit_bytes, member_pids


def measure(command, mode, seconds, job_mib, peak_commit_bytes, member_pids):
    messages = SimpleQueue()
    started = time.monotonic()
    active_since = started if mode == "kernel" else None
    peak_bytes = 0
    peak_tree = 0
    cpu_seconds = 0.0
    covered = None
    reason = "exited"
    monitor = psutil.Process()

    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          stdin=subprocess.DEVNULL, text=True, encoding="utf-8",
                          errors="replace") as child:
        process = psutil.Process(child.pid)

        def read_lines():
            for line in child.stdout:
                messages.put((time.monotonic(), line.rstrip()))

        reader = Thread(target=read_lines, daemon=True)
        reader.start()

        def report():
            nonlocal active_since, covered
            while True:
                try:
                    timestamp, line = messages.get_nowait()
                except Empty:
                    return
                print(line, flush=True)
                if mode == "runtime" and line.startswith("START ") and active_since is None:
                    active_since = timestamp
                if line.startswith("PROGRESS covered="):
                    covered = int(line.split("=", 1)[1])

        try:
            while child.poll() is None:
                report()
                try:
                    memory = process.memory_info()
                    peak_bytes = max(peak_bytes, getattr(memory, "peak_wset", memory.rss))
                    tree_rss = memory.rss + monitor.memory_info().rss
                    for pid in member_pids():
                        if pid not in (child.pid, monitor.pid):
                            try:
                                tree_rss += psutil.Process(pid).memory_info().rss
                            except psutil.NoSuchProcess:
                                pass
                    peak_tree = max(peak_tree, tree_rss)
                    if tree_rss >= 6_000_000_000:
                        reason = "working_set_limit"
                        break
                    cpu = process.cpu_times()
                    cpu_seconds = cpu.user + cpu.system
                except psutil.NoSuchProcess:
                    break
                now = time.monotonic()
                if active_since is not None and now - active_since >= seconds:
                    reason = "time_limit"
                    break
                if active_since is None and now - started >= 90:
                    reason = "startup_timeout"
                    break
                time.sleep(0.10)
        finally:
            if child.poll() is None:
                child.kill()
            code = child.wait()
            finished = time.monotonic()
            reader.join()
            report()
    result = dict(mode=mode, reason=reason, exit_code=code, job_commit_limit_mib=job_mib,
                  peak_job_commit_mib=round(peak_commit_bytes()/2**20, 1),
                  sampled_tree_working_set_mib=round(peak_tree/2**20, 1),
                  wall_s=round(finished-started, 2),
                  active_s=None if active_since is None else round(finished-active_since, 2),
                  cpu_s=round(cpu_seconds, 2), peak_working_set_mib=round(peak_bytes/2**20, 1),
                  last_reported_covered=covered)
    print(json.dumps(result, ensure_ascii=False), flush=True)
    return code if reason == "exited" else 124


def kernel_certificate(limit, block_size, theorem_name):
    """为每个模数生成独立声明，让内核在两个模数之间释放归约状态。"""
    declarations = []
    for i in range(47):
        declarations.append(
            "set_option maxRecDepth 4096 in\n"
            f"private theorem checkedModulus{i} : "
            f"GoldbachResearch.Task99.Count.checkOneModulus {limit} {block_size} {i} = true := "
            "by decide +kernel\n")
    cases = "\n".join(f"  · exact checkedModulus{i}" for i in range(47))
    declarations.append(
        f"private theorem {theorem_name} : GoldbachResearch.Task99.Count.checkPrefix "
        f"{limit} {block_size} = true := by\n"
        "  apply GoldbachResearch.Task99.Count.checkPrefix_of_moduli\n"
        f"  intro i hi\n  interval_cases i\n{cases}\n")
    return "\n".join(declarations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--mode", choices=("runtime", "kernel", "checkpoints"), required=True)
    parser.add_argument("--runtime-exe", type=Path, help="直接测量已由 leanc 编译的计数检查器")
    parser.add_argument("--resume-from", type=Path, help="从 checkpoints 已核验的端点 .olean 接续")
    parser.add_argument("--seconds", type=int, default=300)
    parser.add_argument("--limit", type=int, default=10**13)
    parser.add_argument("--block-size", type=int, help="运行及布尔核验默认 65536，逐段证书默认 1")
    parser.add_argument("--lean-mib", type=int, default=3072)
    args = parser.parse_args()
    if args.block_size is None:
        args.block_size = 1 if args.mode == "checkpoints" else 65536
    if args.runtime_exe and args.mode != "runtime":
        parser.error("--runtime-exe 只适用于 runtime 模式")
    if args.resume_from and args.mode != "checkpoints":
        parser.error("--resume-from 只适用于 checkpoints 模式")
    if args.limit < 0 or min(args.block_size, args.seconds) < 1:
        parser.error("上限须非负，段长和时限须为正整数")
    if not 1 <= args.lean_mib <= 5120:
        parser.error("Lean 限额须在 1 到 5120 MiB 之间")
    job_mib = args.lean_mib + 1024 if args.mode == "runtime" else 6144
    peak_commit_bytes, member_pids = limit_windows_job(job_mib)
    project_tmp = Path(__file__).resolve().parents[1] / ".local" / "tmp"
    project_tmp.mkdir(parents=True, exist_ok=True)
    os.environ.update(dict.fromkeys(("TMP", "TEMP", "TMPDIR"), str(project_tmp)))
    if args.runtime_exe:
        command = [str(args.runtime_exe.resolve()), str(args.limit), str(args.block_size)]
        return measure(command, args.mode, args.seconds, job_mib, peak_commit_bytes, member_pids)
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"找不到 Lean 可执行文件 {args.lean}")
    command = [str(Path(lean).resolve()), "-j1", f"-M{args.lean_mib}", "-DwarningAsError=true"]
    if args.mode == "checkpoints":
        from task99_checkpoints import run_checkpoints
        return run_checkpoints(command, args.limit, args.block_size, args.seconds, project_tmp,
                               peak_commit_bytes, args.resume_from)
    with tempfile.TemporaryDirectory(prefix="task99-probe-", dir=project_tmp) as tmp:
        if args.mode == "runtime":
            runner = Path(__file__).resolve().parents[1] / "lean" / "Task99CountRun.lean"
            command += ["--run", str(runner), str(args.limit), str(args.block_size)]
        else:
            probe = Path(tmp) / "CountProbe.lean"
            probe.write_text("import Task99Count\n\n" +
                             kernel_certificate(args.limit, args.block_size, "verifiedCount"),
                             encoding="utf-8")
            command.append(str(probe))
        return measure(command, args.mode, args.seconds, job_mib, peak_commit_bytes, member_pids)


if __name__ == "__main__":
    raise SystemExit(main())
