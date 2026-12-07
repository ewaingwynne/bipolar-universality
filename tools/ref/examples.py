#!/usr/bin/env python3
"""Reference check of paper section 1.4 (examples) and of the standing assumptions (1.3)-(1.10).

Pure standard library (fractions, decimal, math).  Run:  python3 -I tools/ref/examples.py selftest
                                                          python3 -I tools/ref/examples.py report

Conventions (paper (1.6)):  I = {(1,-1)} u {(-x,y): x,y >= 0};
    nu(1,-1) = c,   nu(-x,y) = c * omega_{y+1,x+1},   c = 1/(1 + sum omega).
(L,R) ~ nu.  rho = Cov(L,R)/(sigma_L sigma_R),   rho = -cos(gamma^2 pi/4),  gamma in (0, sqrt 2).
"""
from __future__ import annotations
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
D = Decimal


# ---------------------------------------------------------------------------------------------
# generic machinery on a weight function omega(a,b) restricted to a finite box [1,N]^2
# (exact for finitely supported weights; for geometric weights N is chosen so the tail is
#  below 1e-100 and the truncation error is reported)
# ---------------------------------------------------------------------------------------------
def stats(omega, N, num=lambda v: v, zero=0, one=1):
    """Return dict with sums needed.  `omega(a,b)` returns number of type `num`."""
    S0 = zero
    S_a = zero
    S_b = zero
    # second moments of the face part:  sum_{x,y>=0} nu-weights
    Exx = zero  # sum x^2 omega_{y+1,x+1}  (x = b-1)
    Eyy = zero  # sum y^2 omega_{y+1,x+1}  (y = a-1)
    Exy = zero
    Ex = zero
    Ey = zero
    mom_eta = zero
    for a in range(1, N + 1):
        for b in range(1, N + 1):
            w = omega(a, b)
            if w == 0:
                continue
            S0 += w
            x, y = b - 1, a - 1
            S_a += y * w
            S_b += x * w
            Exx += x * x * w
            Eyy += y * y * w
            Exy += x * y * w
    c = one / (one + S0)
    # nu moments: step (1,-1) has L=1,R=-1 with prob c ; face steps (-x,y) with prob c*omega
    EL = c * 1 - c * S_b
    ER = -c + c * S_a
    EL2 = c * 1 + c * Exx
    ER2 = c * 1 + c * Eyy
    ELR = -c - c * Exy  # (1)(-1) c + sum (-x)(y) c omega
    return dict(S0=S0, c=c, sum_a1=S_a, sum_b1=S_b, EL=EL, ER=ER, EL2=EL2, ER2=ER2, ELR=ELR)


def rho_of(st):
    return st["ELR"] / (st["EL2"] * st["ER2"]) ** (Fraction(1, 2) if isinstance(st["c"], Fraction) else D("0.5")) \
        if not isinstance(st["c"], Fraction) else None


def rho_float(st):
    vl = float(st["EL2"] - st["EL"] ** 2)
    vr = float(st["ER2"] - st["ER"] ** 2)
    return float(st["ELR"] - st["EL"] * st["ER"]) / math.sqrt(vl * vr)


def gamma_of_rho(rho):
    """gamma in (0, sqrt 2) with rho = -cos(gamma^2 pi/4)."""
    assert -1 < rho < 0
    return math.sqrt(4.0 * math.acos(-rho) / math.pi)


def dL(g):
    return 2 - g * g / 2


def dS(g):
    return 2 + g * g / 2


def sk(rho):
    return (1 + 2 * rho) / (1 - 2 * rho)


def check_134(st, tol, exact):
    ok = (abs(st["sum_a1"] - 1) <= tol) and (abs(st["sum_b1"] - 1) <= tol)
    ok &= abs(st["EL"]) <= tol and abs(st["ER"]) <= tol
    return ok


def decimal_root(f, lo, hi):
    lo, hi = D(lo), D(hi)
    for _ in range(300):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


# ---------------------------------------------------------------------------------------------
# the seven families
# ---------------------------------------------------------------------------------------------
def fam_triangulation():
    om = lambda a, b: Fraction(1) if (a, b) in ((1, 2), (2, 1)) else Fraction(0)
    st = stats(om, 3, zero=Fraction(0), one=Fraction(1))
    c = st["c"]
    # stated: nu(1,-1) = nu(-1,0) = nu(0,1) = 1/3 ; rho = -1/2 ; gamma = sqrt(4/3)
    assert c == Fraction(1, 3)
    assert Fraction(1, 3) == c * om(1, 2) == c * om(2, 1)  # nu(-1,0): x=1,y=0 -> omega_{1,2}; nu(0,1): omega_{2,1}
    assert st["sum_a1"] == 1 and st["sum_b1"] == 1 and st["EL"] == 0 and st["ER"] == 0
    rho = st["ELR"] / math.sqrt(st["EL2"] * st["ER2"]) if False else None
    var = st["EL2"] * st["ER2"]
    assert var == Fraction(4, 9) and st["ELR"] == Fraction(-1, 3)  # rho = (-1/3)/(2/3) = -1/2
    return dict(name="triangulation", st=st, rho=-0.5, gamma_stated=math.sqrt(4 / 3), rho_exact=Fraction(-1, 2))


def fam_uniform_bipolar(N=200):
    # omega_{a,b} = 2^{-(a+b)}; truncated sums are exact to 2^-N; use Fractions and report the tail
    om = lambda a, b: Fraction(1, 2 ** (a + b))
    st = stats(om, N, zero=Fraction(0), one=Fraction(1))
    tol = Fraction(1, 2 ** (N // 2))
    assert abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert abs(st["c"] - Fraction(1, 2)) < tol  # nu(1,-1)=1/2
    # nu(-x,y) = c omega_{y+1,x+1} = 2^{-x-y-3}
    for x in range(4):
        for y in range(4):
            assert Fraction(1, 2) * om(y + 1, x + 1) == Fraction(1, 2 ** (x + y + 3))
    rho = float(st["ELR"]) / math.sqrt(float(st["EL2"]) * float(st["ER2"]))
    assert abs(rho + 0.5) < 1e-12, rho
    return dict(name="uniform bipolar (Baxter)", st=st, rho=rho, gamma_stated=math.sqrt(4 / 3))


def fam_kangulation(k):
    om = lambda a, b: Fraction(2, (k - 1) * (k - 2)) if a + b == k else Fraction(0)
    st = stats(om, k, zero=Fraction(0), one=Fraction(1))
    assert st["sum_a1"] == 1 and st["sum_b1"] == 1 and st["EL"] == 0 and st["ER"] == 0
    assert st["c"] == Fraction(k - 2, k)
    # nu(-x,y) = 2/(k(k-1)) 1{x+y=k-2}
    for x in range(k):
        for y in range(k):
            v = st["c"] * om(y + 1, x + 1)
            assert v == (Fraction(2, k * (k - 1)) if x + y == k - 2 else 0)
    # rho = ELR / sqrt(EL2 ER2); EL2 == ER2 by symmetry so rho = ELR/EL2
    assert st["EL2"] == st["ER2"]
    rho = st["ELR"] / st["EL2"]
    assert rho == Fraction(-1, 2), (k, rho)
    return dict(name=f"{k}-angulation", st=st, rho=-0.5, gamma_stated=math.sqrt(4 / 3), rho_exact=rho)


def fam_schnyder(N=300):
    om = lambda a, b: Fraction(1, 2 ** a) if b == 2 else Fraction(0)
    st = stats(om, N, zero=Fraction(0), one=Fraction(1))
    tol = Fraction(1, 2 ** (N // 2))
    assert abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert abs(st["c"] - Fraction(1, 2)) < tol
    for y in range(6):
        assert Fraction(1, 2) * om(y + 1, 2) == Fraction(1, 2 ** (y + 2))  # nu(-1,y)=2^{-y-2}
    # exact moments: Var L = 1 ; Var R = 2 ; E[LR] = -1
    assert abs(st["EL2"] - 1) < tol and abs(st["ER2"] - 2) < tol and abs(st["ELR"] + 1) < tol
    rho = float(st["ELR"]) / math.sqrt(float(st["EL2"] * st["ER2"]))
    assert abs(rho + 1 / math.sqrt(2)) < 1e-12
    g = gamma_of_rho(rho)
    assert abs(g - 1) < 1e-12, g
    return dict(name="Schnyder", st=st, rho=rho, gamma_stated=1.0)


def fam_strong_baxter(N=400):
    q = decimal_root(lambda t: t ** 3 - (1 - t) ** 2, 0, 1)
    om = lambda a, b: (q ** (a + b)) if (a == 1 or b == 1) else D(0)
    st = stats(om, N, zero=D(0), one=D(1))
    tol = D("1e-40")
    ok14 = abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert ok14, (st["sum_a1"], st["sum_b1"])
    c_stated = (1 - q) / (1 - q + q ** 2 + q ** 3)
    assert abs(st["c"] - c_stated) < tol
    rho = st["ELR"] / (st["EL2"] * st["ER2"]).sqrt()
    # stated: rho = -(1-q)/2 ~ -0.215, gamma = sqrt((4/pi) arccos((1-q)/2)) ~ 1.313
    assert abs(rho + (1 - q) / 2) < tol, (rho, -(1 - q) / 2)
    g = gamma_of_rho(float(rho))
    assert abs(g - math.sqrt(4 / math.pi * math.acos(float((1 - q) / 2)))) < 1e-12
    assert abs(g - 1.313) < 5e-4 and abs(float(rho) + 0.215) < 5e-4
    # stated nu: nu(0,0)=c q^2, nu(-x,0)=c q^{x+2}, nu(0,y)=c q^{y+2}
    assert abs(st["c"] * om(1, 1) - st["c"] * q ** 2) < tol
    alpha = 1 / dL(g)
    assert abs(alpha - 0.879) < 5e-4, alpha
    return dict(name="strong Baxter", st=st, rho=float(rho), gamma_stated=g, q=q, alpha=alpha)


def fam_poset_edges(N=400):
    q = decimal_root(lambda t: t ** 4 - (1 - t) ** 3, 0, 1)
    om = lambda a, b: (q ** (a + b)) if (a >= 2 and b >= 2) else D(0)
    st = stats(om, N, zero=D(0), one=D(1))
    tol = D("1e-40")
    assert abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert abs(st["c"] - 1 / (2 - q)) < tol  # c_e = 1/(2-q_e)
    rho = st["ELR"] / (st["EL2"] * st["ER2"]).sqrt()
    # stated: rho_e = -(2-q_e)/2 ~ -0.725
    assert abs(rho + (2 - q) / 2) < tol, (rho, -(2 - q) / 2)
    g = gamma_of_rho(float(rho))
    assert abs(g - 0.983) < 5e-4 and abs(float(rho) + 0.725) < 5e-4
    alpha = 1 / dL(g)
    assert abs(alpha - 0.659) < 5e-4, alpha
    return dict(name="plane poset (edges)", st=st, rho=float(rho), gamma_stated=g, q=q, alpha=alpha)


def fam_poset_vertices(N=500):
    q = (3 - D(5).sqrt()) / 2
    om = lambda a, b: (q ** (a + b - 2) / (1 - q)) if (a >= 2 and b >= 2) else D(0)
    st = stats(om, N, zero=D(0), one=D(1))
    tol = D("1e-40")
    assert abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert abs(st["c"] - (1 - q)) < tol  # nu(1,-1) = 1-q
    rho = st["ELR"] / (st["EL2"] * st["ER2"]).sqrt()
    assert abs(rho + (2 - q) / 2) < tol
    assert abs(rho + (1 + D(5).sqrt()) / 4) < tol  # = -cos(pi/5)
    assert abs(float(rho) + math.cos(math.pi / 5)) < 1e-14
    g = gamma_of_rho(float(rho))
    assert abs(g - 2 / math.sqrt(5)) < 1e-12
    assert abs(dL(g) - 8 / 5) < 1e-12 and abs(1 / dL(g) - 5 / 8) < 1e-12
    # nu_v(-x,y) = q^{x+y} for x,y>=1 :
    for x in range(1, 6):
        for y in range(1, 6):
            assert abs(st["c"] * om(y + 1, x + 1) - q ** (x + y)) < tol
    return dict(name="plane poset (vertices)", st=st, rho=float(rho), gamma_stated=g, q=q, alpha=1 / dL(g))


def fam_gamma0_case(N=200):
    """Section 1.5: omega^0_{a,b}=0 unless a=b.  Take omega_{h,h} = c0 * 2^{-h} with (1.4) normalised."""
    # (1.4): sum_h (h-1) w_h = 1.  With w_h = A r^h : sum (h-1) A r^h = A r^2/(1-r)^2 = 1  -> A = (1-r)^2/r^2.
    r = Fraction(1, 2)
    A = (1 - r) ** 2 / r ** 2
    om = lambda a, b: A * r ** a if a == b else Fraction(0)
    st = stats(om, N, zero=Fraction(0), one=Fraction(1))
    tol = Fraction(1, 2 ** (N // 2))
    assert abs(st["sum_a1"] - 1) < tol and abs(st["sum_b1"] - 1) < tol
    assert abs(st["ELR"] + st["EL2"]) < tol and abs(st["EL2"] - st["ER2"]) < tol  # L0 = -R0, rho = -1
    return dict(name="Omega^0 sample (rho=-1)", st=st, rho=-1.0, gamma_stated=0.0)


def verify_assumptions_1_3_to_1_9():
    """(1.9): rho in (-1,0) iff some omega_{a,b} != 0 with a != b (checked on explicit examples)."""
    # E[LR] = -c - c sum xy omega < 0 always; rho = -1 iff R = -L a.s. iff supp omega in {a = b}.
    for k in (3, 4, 5, 8):
        d = fam_kangulation(k)
        assert -1 < d["rho"] < 0
    d0 = fam_gamma0_case()
    assert d0["rho"] == -1.0
    return True


def selftest():
    fam_triangulation()
    fam_uniform_bipolar()
    for k in range(3, 16):
        fam_kangulation(k)
    fam_schnyder()
    fam_strong_baxter()
    fam_poset_edges()
    fam_poset_vertices()
    fam_gamma0_case()
    verify_assumptions_1_3_to_1_9()
    # gamma uniqueness: gamma -> -cos(gamma^2 pi/4) is a strictly increasing bijection (0,sqrt2) -> (-1,0)
    prev = -2
    for i in range(1, 1000):
        g = math.sqrt(2) * i / 1000
        r = -math.cos(g * g * math.pi / 4)
        assert -1 < r < 0 and r > prev
        prev = r
        if g > 0.2:  # acos(1-eps) is ill-conditioned for gamma -> 0
            assert abs(gamma_of_rho(r) - g) < 1e-8
    # sk formulas from (1.17), (1.21):  c+ : c- = 1/2 : -rho   (LDP)   and  -rho : 1/2 (SDP)
    for rho in (-0.1, -0.3, -0.5, -0.9):
        cp, cm = 0.5, -rho
        assert abs((cp - cm) / (cp + cm) - sk(rho)) < 1e-12  # sk_L
        cp, cm = -rho, 0.5
        assert abs((cp - cm) / (cp + cm) + sk(rho)) < 1e-12  # sk_S = -sk_L
    # exponents: alpha_L = dL/2 in (1/2,1), alpha_S = dS/2 in (1,3/2) for gamma in (0,sqrt 2)
    for i in range(1, 100):
        g = math.sqrt(2) * i / 100
        assert 0.5 < dL(g) / 2 < 1 and 1 < dS(g) / 2 < 1.5
    print("examples selftest OK")


def report():
    fams = [fam_triangulation(), fam_uniform_bipolar()] + [fam_kangulation(k) for k in (3, 4, 5, 6, 10)] + \
           [fam_schnyder(), fam_strong_baxter(), fam_poset_edges(), fam_poset_vertices(), fam_gamma0_case()]
    print("%-28s %12s %12s %12s %10s %10s %10s" % ("family", "nu(1,-1)", "sigma_L", "sigma_R", "rho", "gamma", "1/d_L"))
    for f in fams:
        st = f["st"]
        sl = math.sqrt(float(st["EL2"]))
        sr = math.sqrt(float(st["ER2"]))
        rho = f["rho"]
        if -1 < rho < 0:
            g = gamma_of_rho(rho)
            inv = 1 / dL(g)
        else:
            g, inv = float("nan"), float("nan")
        print("%-28s %12.6f %12.6f %12.6f %10.6f %10.6f %10.6f" % (f["name"], float(st["c"]), sl, sr, rho, g, inv))


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    {"selftest": selftest, "report": report}[cmd]()
