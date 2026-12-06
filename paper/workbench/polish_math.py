from pathlib import Path
root=Path("D:/codex/2026-12-07/goldbach-paper-01a24c")
p=root/"02-analysis.typ"
s=p.read_text(encoding="utf-8")
s=s.replace("(bb(Z)/q bb(Z))^times","(frac(bb(Z),q bb(Z)))^times")
s=s.replace("W_delta(r)","W_(delta) (r)")
s=s.replace("y K_(delta) (1)/v","frac(y K_(delta) (1),v)")
s=s.replace("y^rho K_(delta) (rho)/rho","frac(y^rho K_(delta) (rho),rho)")
p.write_text(s,encoding="utf-8")

p=root/"03-cases.typ"
s=p.read_text(encoding="utf-8")
s=s.replace("Z_(q)' (t)","frac(d,d t) Z_(q) (t)")
s=s.replace("ceil(sum_(f divides q) b(f)lambda_(+) (f)/v)","ceil(frac(sum_(f divides q) b(f)lambda_(+) (f),v))")
s=s.replace("C_1(p),C_2(p),C_3(p)","C_(1) (p),C_(2) (p),C_(3) (p)").replace("C_j(p)","C_(j) (p)")
s=s.replace("$ U_(u,w,q) =\n  Z^++ceil(frac(55c Z^+,100 s_-))+ceil(frac(50150000+7 lambda_(+) (w),s_-))\n  +4000000+ceil(frac(4800000c,s_-)). $","$ U_(u,w,q) &=\n  Z^++ceil(frac(55c Z^+,100 s_-))+ceil(frac(50150000+7 lambda_(+) (w),s_-)) \\\n  &quad+4000000+ceil(frac(4800000c,s_-)). $")
s=s.replace("以 $pi>3.141592$ 作下界，所得有理数上界为","取 $t_+=32.332$、$pi_-=3.141592$。所得有理数上界为")
s=s.replace("frac(32.332^3,8 dot 3.141592)+\n     (frac(4.596,2 dot 3.141592)+frac(3,4))32.332^2+2.298 dot 32.332","frac(t_+^3,8 pi_-)+\n     (frac(4.596,2 pi_-)+frac(3,4)) t_+^2+2.298 t_+")
p.write_text(s,encoding="utf-8")

p=root/"04-end.typ"
s=p.read_text(encoding="utf-8")
s=s.replace("五条数学陈述均成立。#cref(1)#cref(3)#cref(4)#cref(5)#cref(6)#cref(7)","五条数学陈述均成立。")
s=s.replace("(Bennett 等人，附录 A.3) 的计算","Bennett 等人在附录 A.3 中的计算")
p.write_text(s,encoding="utf-8")

