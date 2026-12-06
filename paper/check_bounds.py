from collections import Counter
from decimal import Decimal, getcontext
from functools import lru_cache
from math import gcd, isqrt

SCALE = 10 ** 6
SUM_SCALE = 10 ** 12
WIDE = [10_000, 10_400, 11_000, 12_000, 14_000, 18_000, 26_000, 45_000, 110_000]
NEAR = {9: (943, 946, 968), 25: (909, 914, 950), 27: (921, 924, 945), 49: (904, 908, 936)}

def ceil_div(a, b):
    return -(-a // b)

def unit_log_box(a, b, scale):
    # 逐项向外取整，余项用正的等比级数封住。
    if a == 0:
        return 0, 0
    lo = 0
    hi = 0
    power_a, power_b = a, b
    for j in range(16):
        den = (2 * j + 1) * power_b
        lo += 2 * scale * power_a // den
        hi += ceil_div(2 * scale * power_a, den)
        power_a *= a * a
        power_b *= b * b
    hi += ceil_div(2 * scale * power_a * b * b, 33 * power_b * (b * b - a * a))
    return lo, hi

@lru_cache(None)
def log_box(n, scale):
    log2_lo, log2_hi = unit_log_box(1, 3, scale)
    e = n.bit_length() - 1
    binary = 1 << e
    lo, hi = unit_log_box(n - binary, n + binary, scale)
    return e * log2_lo + lo, e * log2_hi + hi

def microlog(n):
    lo, hi = log_box(n, 10**15)
    return lo//10**9, ceil_div(hi, 10**9)

def totient(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))

def factors(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % d for d in range(2, isqrt(p) + 1))]

def mobius(n):
    ps = factors(n)
    if any(n % (p * p) == 0 for p in ps):
        return 0
    return (-1) ** len(ps)

def divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def data(q):
    phi = totient(q)
    cond = 0
    pole = 0
    for d in divs(q):
        count = sum(mobius(d // k) * totient(k) for k in divs(d))
        assert count >= 0
        cond += count * microlog(d)[1]
    for p in factors(q):
        rest = q
        while rest % p == 0:
            rest //= p
        c = max(totient(rest)-2, 0)
        k = ceil_div(1227*SCALE, 10*(131*p-100))
        k += ceil_div(573*SCALE, 1000*(p**3-1))
        k += ceil_div(2684*SCALE, 1000*(p**8-1))
        pole += c * microlog(p)[1] * k
    return ceil_div(cond, phi), ceil_div(pole, phi * SCALE)

def margin(q, a, b, d):
    phi = totient(q)
    c = 4*phi
    s_lo, s_hi = isqrt(a), isqrt(b) + 1
    target = s_lo * SCALE**2 // (d * microlog(a)[1])
    avg, pole = data(q)
    ell = microlog(2*s_hi)[1]-microlog(c)[0]
    quadratic = ceil_div(159156*ell**2 + 318311*avg*ell, SCALE**2)
    z = quadratic + ceil_div(628000*avg, SCALE) + ceil_div(6688676, phi)
    z += pole - 486500*ell//SCALE - 728600
    assert ell > 9*SCALE and z >= 0 and len(factors(q)) <= 2
    upper = z + ceil_div(55*c*z, 100*s_lo) + ceil_div(50150000+7*microlog(b)[1], s_lo)
    upper += 4*SCALE + ceil_div(4800000*c, s_lo)
    return target-upper, target, upper

def data_checks():
    qs = list(range(7, 100, 2))
    comp = [q for q in qs if len(factors(q)) > 1 or factors(q) != [q]]
    assert len(qs) == 47 and sum(totient(q) for q in qs) == 2000
    assert len(comp) == 25
    print("小模数、既约类、奇合数", len(qs), sum(totient(q) for q in qs), len(comp))
    print("奇合数列表", comp)
    for d in (3360,3361):
        wide = [min((margin(q,a*10**9,b*10**9,d)[0],q) for q in comp) for a,b in zip(WIDE,WIDE[1:])]
        assert all(m>0 for m,q in wide)
        print("公共分段最小余量及对应模数",d,wide)
    for q, intervals in NEAR.items():
        edges=(*intervals,1000)
        m=[margin(q,a*10**10,b*10**10,3361) for a,b in zip(edges,edges[1:])]
        assert all(item[0]>0 for item in m)
        print("近端分段余量、预算下界和误差上界",q,m)
        print("公共分段最小余量", q, min(margin(q,a*10**9,b*10**9,3361)[0] for a,b in zip(WIDE,WIDE[1:])))
        end=intervals[0]*10**10
        u=10**12
        nodes=1
        while u<end:
            u=min(end,u+totient(q)*u//128000)
            nodes+=1
        print("插值网格节点数", q,nodes,nodes*totient(q))
    getcontext().prec=50
    h=Decimal(10)**12
    ell=h.ln()
    pi=Decimal("3.1415926535897932384626433832795028841971693993751")
    q49=Decimal(49).ln()
    tar=h/(3360*ell)-ell
    base=Decimal("1.745")*h.sqrt()
    gm=h.sqrt()*(ell**2/(8*pi)+q49*ell/(2*pi)+ell*3/4+q49/2)
    print("模49的端点比较",tar,base,gm,tar-base,gm-tar)
    print("无穷尾段归一化上界", Decimal(3361)/10488088 * (Decimal("32.332")**3/(8*Decimal("3.141592")) +
          (Decimal("4.596")/(2*Decimal("3.141592"))+Decimal(".75"))*Decimal("32.332")**2 + Decimal("2.298")*Decimal("32.332")))
    print("模105插值", (1+Decimal(1)/16380)/122000+Decimal(1)/(48*16380),
          Decimal(1)/(3360*Decimal("31.1")))
    print("模105节点误差数量", 55171*48)

def prime_powers(h):
    marks=bytearray(h+1)
    for p in range(2,isqrt(h)+1):
        if not marks[p]:
            marks[p*p:h+1:p]=bytes([1])*((h-p*p)//p+1)
    points=[]
    for p in range(2,h+1):
        if marks[p]:
            continue
        power=p
        while power<=h:
            points.append((power,p))
            power*=p
    return sorted(points)

def prefix_checks(h):
    jump_points=prime_powers(h)
    weights={p:log_box(p,SUM_SCALE) for _,p in jump_points}
    jump_updates=0
    point_checks=0
    for q in range(7,100,2):
        a_set=[a for a in range(q) if gcd(a,q)==1]
        phi=len(a_set)
        lower=[0]*q
        upper=[0]*q
        envelope=(349*phi*SUM_SCALE)**2
        def check(a,n):
            if n<1:
                return
            up=max(upper[a]*phi-n*SUM_SCALE, n*SUM_SCALE-lower[a]*phi, 0)
            assert (200*up)**2 <= envelope*n, (a,q,n)
        for a in a_set:
            check(a,1)
        point_checks+=phi
        for n,p in jump_points:
            a=n%q
            if gcd(a,q)!=1:
                continue
            check(a,n-1)
            weight_lo,weight_hi=weights[p]
            lower[a]+=weight_lo
            upper[a]+=weight_hi
            check(a,n)
            jump_updates+=1
            point_checks+=2
        for a in a_set:
            check(a,h)
        point_checks+=phi
    print("独立余项与跳点区间复算",h,len(jump_points),jump_updates,point_checks)

if __name__ == "__main__":
    data_checks()
    for h in (8192, 1_000_000):
        prefix_checks(h)


