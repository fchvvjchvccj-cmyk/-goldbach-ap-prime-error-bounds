"""逐段生成候选累计值，由 Lean 内核核验后衔接为所有模数的前缀定理。"""

import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import uuid


def witness_source(left, width, states, module="Task99CountCore"):
    rows = ",\n".join(states)
    return f"""import {module}
open GoldbachResearch.Task99.Count
def main : IO Unit := do
  let states : Array (Array Mass) := #[{rows}]
  for i in [:47] do
    let some row := modulusStep (modulus i) {left} {width} states[i]! |
      throw (IO.userError "窗口未通过")
    let entries := row.toList.map (fun m => toString m.lo ++ "," ++ toString m.hi)
    IO.println (String.intercalate " " entries)
"""


def read_states(output):
    rows = output.splitlines()
    if len(rows) != 47:
        raise ValueError("候选状态缺少模数")
    states = []
    for i, row in enumerate(rows):
        entries = row.split()
        if len(entries) != 2*i + 7 or not all(re.fullmatch(r"[0-9]+,[0-9]+", p) for p in entries):
            raise ValueError(f"模数 {2*i+7} 的候选行无效")
        states.append("#[" + ",".join("⟨" + p + "⟩" for p in entries) + "]")
    return states


def certificate_source(previous, module, left, right, states):
    lines = ["import " + (previous or "Task99Count"), "open GoldbachResearch.Task99",
             "open GoldbachResearch.Task99.Count", f"namespace {module}"]
    for i, state in enumerate(states):
        q = 2*i + 7
        lines.append(f"def row{i} : Array Mass := {state}")
        signature = f"theorem cert{i} : Checkpoint {q} {right} row{i} :="
        if right == left:
            lines.append(signature + f" checkpoint_start {q}")
        else:
            prior = f"{previous}.cert{i}" if previous else f"(checkpoint_start {q})"
            lines.extend(["set_option maxRecDepth 4096 in", signature,
                          f"  checkpoint_extend (width := {right-left}) (by decide) (by decide) "
                          f"{prior} (by decide +kernel)"])
    lines.extend([f"theorem covered (q a n : ℕ) (h5 : 5 < q) (hh : q ≤ 100) (ho : Odd q)",
                  f"    (ha : a < q) (hc : a.Coprime q) (hn : 1 ≤ n) (hr : n ≤ {right}) :",
                  "    boundAt q a n := by",
                  "  apply bound_from_checkpoints _ q a n h5 hh ho ha hc hn hr",
                  "  intro i hi", "  interval_cases i"])
    lines.extend(f"  · exact ⟨row{i}, cert{i}⟩" for i in range(47))
    lines.extend([f"end {module}", ""])
    return "\n".join(lines)


def run_checkpoints(command, limit, block_size, seconds, project_tmp, peak, resume=None):
    """每次只生成一个物理段；计时中断时保留已核验段及其证明依赖。"""
    left, previous, states = 1, None, ["#[]"] * 47
    witness_import = "Task99CountCore"
    name_prefix = "Verified"
    if resume:
        proof = resume.resolve()
        match = re.fullmatch(r"Verified(?:[a-f0-9]{12})?To([1-9][0-9]*)", proof.stem)
        if not (proof.is_relative_to(project_tmp.parent) and proof.is_file()
                and proof.suffix == ".olean" and match):
            print("续算需要项目 .local 内已核验的端点 .olean 文件", flush=True)
            return 2
        folder, previous, left = proof.parent, proof.stem, int(match[1])
        if left >= limit:
            print("续算上限须大于已核验的端点", flush=True)
            return 2
        witness_import = previous
        states = [f"{previous}.row{i}" for i in range(47)]
        name_prefix += uuid.uuid4().hex[:12]
    else:
        folder = Path(tempfile.mkdtemp(prefix="task99-cert-", dir=project_tmp.parent))
    print(f"证明目录 {folder}", flush=True)
    search_path = [str(folder)] + [str(Path(p).resolve()) for p in
                                   os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(search_path)}
    start = time.monotonic()

    def run(args):
        remaining = seconds - (time.monotonic() - start)
        if remaining <= 0:
            raise subprocess.TimeoutExpired(args, seconds)
        result = subprocess.run(command + args, cwd=folder, env=env, timeout=remaining,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace")
        if result.returncode:
            print(result.stdout, flush=True)
            raise subprocess.CalledProcessError(result.returncode, result.args)
        return result.stdout

    try:
        while previous is None or left < limit:
            right = min(max(1, limit), left + block_size)
            if right > left:
                witness = folder / (name_prefix + "Witness.lean")
                witness.write_text(witness_source(left, right-left, states, witness_import),
                                   encoding="utf-8")
                states = read_states(run(["--run", witness.name]))
                witness_import = "Task99CountCore"
            module = f"{name_prefix}To{right}"
            source = folder / (module + ".lean")
            source.write_text(certificate_source(previous, module, left, right, states),
                              encoding="utf-8")
            pending = module + ".pending.olean"
            run(["-o", pending, source.name])
            (folder / pending).replace(folder / (module + ".olean"))
            left, previous = right, module
            print(f"PROGRESS covered={min(limit, right)}", flush=True)
    except subprocess.TimeoutExpired:
        print("到达时限，已完成的端点以 PROGRESS 为准", flush=True)
        return 124
    except subprocess.CalledProcessError as exc:
        return exc.returncode
    finally:
        print(f"作业峰值提交量 {peak()/2**20:.1f} MiB，用时 {time.monotonic()-start:.2f} 秒",
              flush=True)
    print(f"PASS limit={limit}", flush=True)
    return 0
