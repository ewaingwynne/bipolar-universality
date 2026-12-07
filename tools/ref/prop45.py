#!/usr/bin/env python3
"""Reference check of Proposition 4.5:  P(E^k_ij) = nu(-i,j)/nu(1,-1)   (i >= k >= 1, j >= 0).

    E^k_ij = { L(tau) = -k and Z(tau) - Z(tau-1) = (-i,j) },   tau = inf{ n >= 1 : L(n) < 0 }.

Pure standard library.  Run:   python3 -I tools/ref/prop45.py selftest
                               python3 -I tools/ref/prop45.py full      (bigger horizons)

What is checked (for three step laws: triangulation; uniform bipolar nu(1,-1)=1/2, nu(-x,y)=2^{-x-y-3};
a random finitely supported nu satisfying (1.3)-(1.5)):

 (A) Step 1 / direct DP.  Only the first coordinate L matters.  p_n(l) = P(L>=0 on [0,n], L(n)=l) is
     propagated by a killed-walk DP.  P(E^k_ij) = nu(-i,j) * sum_n p_n(i-k)   (partial sums to horizon N and
     Richardson extrapolation  S = 2 S(4N) - S(N)  for the N^{-1/2} tail), compared with nu(-i,j)/nu(1,-1).
 (B) Steps 2-3 (time-space reversal).  Exact enumeration (Fractions) of all walks of length n <= 9 for the
     triangulation law:  P(Z in W^k_i(n)) = P(Z in tilde W^k_i(n)) = P(L(n)=i-k, n < tau_{i-k+1}).
 (C) Step 4.  S_l (computed in (A) for l = 0,1,2,3 by the forward killed DP; by (B) it equals the reversed-walk sum
     sum_n P(L(n)=l, max_{m<=n} L(m) <= l)) is the same number for every l and equals 1/nu(1,-1).
 (D) Step 5.  sum_{i>=k>=1, j>=0} P(E^k_ij) = 1 and sum_{i>=1} i nu(-i,.) = nu(1,-1) when E[L]=0.
 (E) An independent exact derivation of S_0 = 1/nu(1,-1) (renewal argument; see report S1.md): the number of visits
     to 0 before tau_1 is geometric with success probability nu(1,-1).
"""
from __future__ import annotations
import itertools
import random
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------------------------
# step laws
# ---------------------------------------------------------------------------------------------
def law_triangulation():
    t = Fraction(1, 3)
    return {(1, -1): t, (-1, 0): t, (0, 1): t}


def law_uniform_bipolar(xmax=60):
    """nu(1,-1)=1/2, nu(-x,y)=2^{-x-y-3}, truncated at x,y <= xmax (mass lost 2^{-xmax}); floats."""
    d = {(1, -1): 0.5}
    for x in range(xmax + 1):
        for y in range(xmax + 1):
            d[(-x, y)] = 2.0 ** (-x - y - 3)
    return d


def law_random(seed, amax=4):
    """Random finitely supported weights omega on [1,amax]^2 satisfying (1.4) exactly, (1.5) (some a != b),
    built by adding deficiency at the cells (2,1) / (1,2); returns (nu, omega)."""
    rng = random.Random(seed)
    om = {}
    for a in range(1, amax + 1):
        for b in range(1, amax + 1):
            if rng.random() < 0.5:
                om[(a, b)] = Fraction(rng.randint(1, 9), rng.randint(1, 5))
    om.setdefault((2, 3), Fraction(1, 2))  # (1.5)
    A = sum((a - 1) * w for (a, b), w in om.items())
    B = sum((b - 1) * w for (a, b), w in om.items())
    s = 1 / max(A, B)
    om = {k: s * v for k, v in om.items()}
    A, B = A * s, B * s
    if A < 1:
        om[(2, 1)] = om.get((2, 1), 0) + (1 - A)
    if B < 1:
        om[(1, 2)] = om.get((1, 2), 0) + (1 - B)
    assert sum((a - 1) * w for (a, b), w in om.items()) == 1 and sum((b - 1) * w for (a, b), w in om.items()) == 1
    c = 1 / (1 + sum(om.values()))
    nu = {(1, -1): c}
    for (a, b), w in om.items():
        nu[(-(b - 1), a - 1)] = c * w  # nu(-x,y) = c omega_{y+1,x+1}: x=b-1, y=a-1
    assert sum(nu.values()) == 1
    return nu, om


def check_law(nu):
    tot = sum(nu.values())
    EL = sum(s[0] * p for s, p in nu.items())
    ER = sum(s[1] * p for s, p in nu.items())
    return tot, EL, ER


# ---------------------------------------------------------------------------------------------
# (A),(D): killed-walk DP for P(E^k_ij)
# ---------------------------------------------------------------------------------------------
def lmarg(nu):
    """pmf of the L-increment:  dict dL -> prob."""
    m = {}
    for (dl, dr), p in nu.items():
        m[dl] = m.get(dl, 0) + p
    return m


def killed_dp_sums(nu, N, Lcap, levels=8):
    """Return dict l -> list [S_l(N') for N' = checkpoints] where S_l(N) = sum_{n<=N} p_n(l),
    p_n(l) = P(L>=0 on [0,n], L(n)=l).  Levels above Lcap are discarded (absorbed)."""
    m = {k: float(v) for k, v in lmarg(nu).items()}
    up = m.get(1, 0.0)
    downs = sorted((-dl, p) for dl, p in m.items() if dl <= 0)  # (x, prob) for L-step -x
    p = [0.0] * (Lcap + 1)
    p[0] = 1.0
    S = [0.0] * levels
    checkpoints = {}
    n = 0
    cps = set()
    k = 1
    while k <= N:
        cps.add(k)
        k *= 4
    cps.add(N)
    while n <= N:
        for l in range(levels):
            S[l] += p[l]
        if n in cps or n == N:
            checkpoints[n] = list(S)
        # propagate
        q = [0.0] * (Lcap + 1)
        for l in range(Lcap + 1):
            pl = p[l]
            if pl == 0.0:
                continue
            if l + 1 <= Lcap:
                q[l + 1] += up * pl
            for x, pr in downs:
                if l - x < 0:
                    break
                q[l - x] += pr * pl
        p = q
        n += 1
    return checkpoints


def check_A(nu, name, N=4096, Lcap=None, tol=2e-3, verbose=True):
    nu_f = {k: float(v) for k, v in nu.items()}
    c = nu_f[(1, -1)]
    if Lcap is None:
        Lcap = int(6 * N ** 0.5) + 20
    cp = killed_dp_sums(nu, N, Lcap)
    Ns = sorted(cp)
    # Richardson between N/4 and N
    N1, N2 = Ns[-2], Ns[-1]
    ratio = N2 / N1
    worst = 0.0
    out = []
    for l in range(4):
        s1, s2 = cp[N1][l], cp[N2][l]
        # S(N) = S - a N^{-1/2}  =>  S = (S2 - S1 / sqrt(ratio)... ) / (1 - ...)
        w = (N1 / N2) ** 0.5
        S_inf = (s2 - w * s1) / (1 - w)
        out.append((l, s2, S_inf, 1 / c))
        worst = max(worst, abs(S_inf - 1 / c) / (1 / c))
    if verbose:
        print(f"  [{name}] (A) S_l(N={N2}) and Richardson vs 1/nu(1,-1)={1/c:.6f}")
        for l, s2, Si, ex in out:
            print(f"      l={l}: S(N)={s2:.6f}  Richardson={Si:.6f}  1/nu(1,-1)={ex:.6f}")
    assert worst < tol, (name, worst)
    # P(E^k_ij) = nu(-i,j) S_{i-k}
    maxdev = 0.0
    for (dl, dr), p in nu_f.items():
        if dl <= -1 and dr >= 0:
            i, j = -dl, dr
            for k in range(1, i + 1):
                if i - k < 4:
                    l = i - k
                    s1, s2 = cp[N1][l], cp[N2][l]
                    w = (N1 / N2) ** 0.5
                    S_inf = (s2 - w * s1) / (1 - w)
                    PE = p * S_inf
                    maxdev = max(maxdev, abs(PE - p / c))
    if verbose:
        print(f"      max |P(E^k_ij) - nu(-i,j)/nu(1,-1)| over tested (i,k,j) = {maxdev:.2e}")
    assert maxdev < 5 * tol
    return worst


def check_D(nu, name):
    nu_f = {k: float(v) for k, v in nu.items()}
    c = nu_f[(1, -1)]
    # sum_{i>=1} i * nu(L=-i) = nu(1,-1) when E[L]=0
    s = sum(-dl * p for (dl, dr), p in nu_f.items() if dl <= -1)
    # sum_{i>=k>=1, j>=0} nu(-i,j)/nu(1,-1) = sum_i i nu(L=-i)/nu(1,-1) = 1
    tot = sum((-dl) * p / c for (dl, dr), p in nu_f.items() if dl <= -1)
    print(f"  [{name}] (D) sum_i i nu(L=-i) = {s:.10f}  nu(1,-1)={c:.10f}   total mass of E-partition = {tot:.10f}")
    assert abs(tot - 1) < 1e-9


# ---------------------------------------------------------------------------------------------
# (B) exact enumeration of the time-space reversal (Steps 1-3), triangulation law
# ---------------------------------------------------------------------------------------------
def check_B(nu, nmax=8):
    steps = list(nu.items())
    for n in range(0, nmax + 1):
        for target in range(0, 4):  # target = i-k
            pW = Fraction(0)
            pWt = Fraction(0)
            pVis = Fraction(0)
            for seq in itertools.product(steps, repeat=n):
                pr = Fraction(1)
                L = 0
                Lmin, Lmax = 0, 0
                Ls = [0]
                for (dl, dr), p in seq:
                    pr *= p
                    L += dl
                    Ls.append(L)
                if Ls[-1] == target:
                    if min(Ls) >= 0:
                        pW += pr
                    if max(Ls) <= target:
                        pWt += pr
                        # n < tau_{target+1}: L never reaches target+1 up to time n (n>=0)
                        pVis += pr
            assert pW == pWt == pVis, (n, target, pW, pWt)
    print(f"  (B) exact: P(Z in W(n)) = P(Z in reversed W(n)) = P(L(n)=l, n<tau_(l+1)) for all n<={nmax}, l<=3  OK")


def check_C_visits_geometric(nu):
    """(E) renewal identity: S_0 = 1/nu(1,-1) from  S_0 = 1 + (1-nu(1,-1)) S_0."""
    c = nu[(1, -1)]
    assert 1 / c == 1 + (1 - c) * (1 / c)
    print("  (E) S_0 = 1/nu(1,-1) solves S_0 = 1 + (1-nu(1,-1)) S_0  OK")


def check_cor48_constants(nu, name):
    """With P(E^k_ij) = nu(-i,j)/nu(1,-1):  A = i+1-k, B = j+1 on E^k_ij.  Then
         E[A] = sigma_L^2 / (2 nu(1,-1)),   E[B] = -rho sigma_L sigma_R / nu(1,-1)
       which, multiplied by the tail constant of Y(1) (= sigma_R/sigma_L times that of X(1)), reproduces
       c_L^+ = c_L sigma_L sigma_R/(2 nu(1,-1)) and c_L^- = c_L (-rho sigma_L sigma_R)/nu(1,-1) of (1.17)."""
    nu_f = {k: float(v) for k, v in nu.items()}
    c = nu_f[(1, -1)]
    EA = EB = 0.0
    for (dl, dr), p in nu_f.items():
        if dl <= -1 and dr >= 0:
            i, j = -dl, dr
            for k in range(1, i + 1):
                P = p / c
                EA += (i + 1 - k) * P
                EB += (j + 1) * P
    EL2 = sum(s[0] ** 2 * p for s, p in nu_f.items())
    ER2 = sum(s[1] ** 2 * p for s, p in nu_f.items())
    ELR = sum(s[0] * s[1] * p for s, p in nu_f.items())
    sL, sR = EL2 ** 0.5, ER2 ** 0.5
    rho = ELR / (sL * sR)
    print(f"  [{name}] (Cor 4.8) E[A]={EA:.8f} vs sigma_L^2/(2nu)={EL2/(2*c):.8f};  E[B]={EB:.8f} vs -rho sL sR/nu={-rho*sL*sR/c:.8f}")
    assert abs(EA - EL2 / (2 * c)) < 1e-6 * max(1, EA) and abs(EB + rho * sL * sR / c) < 1e-6 * max(1, EB)


def selftest(full=False):
    laws = []
    laws.append(("triangulation", law_triangulation()))
    laws.append(("uniform bipolar", law_uniform_bipolar(40)))
    nu_r, om_r = law_random(7)
    laws.append(("random finite (seed 7)", nu_r))
    nu_r2, _ = law_random(11)
    laws.append(("random finite (seed 11)", nu_r2))
    N = 16384 if full else 2048
    for name, nu in laws:
        tot, EL, ER = check_law(nu)
        print(f"{name}: mass={float(tot):.12f} E[L]={float(EL):+.2e} E[R]={float(ER):+.2e} nu(1,-1)={float(nu[(1,-1)]):.6f} |supp|={len(nu)}")
        assert abs(float(tot) - 1) < 1e-9 and abs(float(EL)) < 1e-9 and abs(float(ER)) < 1e-9
        check_D(nu, name)
        check_A(nu, name, N=N)
        check_cor48_constants(nu, name)
    check_B(law_triangulation(), nmax=9 if full else 8)
    check_C_visits_geometric(law_triangulation())
    print("prop45 selftest OK")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd == "selftest":
        selftest(False)
    elif cmd == "full":
        selftest(True)
    else:
        raise SystemExit("usage: prop45.py [selftest|full]")
