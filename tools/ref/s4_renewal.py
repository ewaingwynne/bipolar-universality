#!/usr/bin/env python3
"""Numerical checks for Section 7 renewal-function claims (audit S4), standard library only.

Example law (not a triangulation): omega_{1,3} = omega_{3,1} = 1/4, omega_{2,2} = 1/2, c = 1/2, so
nu(1,-1)=1/2, nu(-2,0)=1/8, nu(0,2)=1/8, nu(-1,1)=1/4 (E L = E R = 0, rho = -0.6).  L-steps: +1 (1/2), 0 (1/8), -1 (1/4), -2 (1/8).

 R1  U from the harmonic recursion U(x) = E[U(x+xi); x+xi >= 0] (h-transform of [BGW26a, (3.3)]) equals the renewal sum
     U(x) = sum_k P(H_k <= x) of (7.5) (ladder heights H in {1,2}, p1 = 3/4, p2 = 1/4); U(0)=1; U(x) <= floor(x)+1; U(x)/x -> 1/E[H_1] = 0.8.
 R2  coupling inequality of Lemma 7.8: U(l) - U(l-i-1) <= U(i) for 0 <= i <= l  (so 1-U(l-i-1)/U(l) <= U(i)/U(l)).
 R3  (7.7) marginal: sum_{j=0}^{l} (U(j)-U(j-1)) = U(l)  (U(-1)=0).
 R4  total mass of Definition 7.2: E[U(L(tau_r)); E] = 1 (i.e. C_r = 1 in (7.7)), by dynamic programming with horizon N (the defect decays like N^{-1/2}).
 R5  (7.8): sup (l+1)/U(l) and sup U(l)/(l+1) are finite (numerically over l <= 2000).

Usage: python3 -I tools/ref/s4_renewal.py selftest
"""
from fractions import Fraction as F
import sys

STEPS_L = {1: F(1, 2), 0: F(1, 8), -1: F(1, 4), -2: F(1, 8)}
STEPS = {(1, -1): F(1, 2), (-2, 0): F(1, 8), (0, 2): F(1, 8), (-1, 1): F(1, 4)}


def U_harmonic(n):
    """U(0..n) from U(x) = sum_s p(s) U(x+s) 1_{x+s>=0}, solved upward (the +1 step has p = 1/2)."""
    U = [F(1)]
    for x in range(n):
        # U(x) = p1 U(x+1) + sum_{s<=0} p(s) U(x+s)[x+s>=0]
        rest = sum(p * U[x + s] for s, p in STEPS_L.items() if s <= 0 and x + s >= 0)
        U.append((U[x] - rest) / STEPS_L[1])
    return U


def U_renewal(n):
    """sum_k P(H_k <= x) with H iid on {1,2}, P(H=1)=3/4: U(x) = sum_k P(H_1+..+H_k <= x)."""
    p = {1: F(3, 4), 2: F(1, 4)}
    dist = {0: F(1)}
    U = [F(0)] * (n + 1)
    for k in range(0, n + 2):
        for x in range(n + 1):
            U[x] += sum(q for h, q in dist.items() if h <= x)
        new = {}
        for h, q in dist.items():
            for s, pp in p.items():
                new[h + s] = new.get(h + s, F(0)) + q * pp
        dist = {h: q for h, q in new.items() if h <= n}
    return U


def mass_DP(r, N, Lc=70, Rc=70):
    """E[U(L(tau_r)); E] truncated at horizon N and state caps (mass above caps is dropped, a lower bound)."""
    U = [float(u) for u in U_harmonic(Lc + 2)]
    # state[(L,R)] with 0<=L<=Lc, -r < R <= Rc
    cur = {(0, 0): 1.0}
    total = 0.0
    for _ in range(N):
        nxt = {}
        for (L, R), m in cur.items():
            for (dl, dr), p in STEPS.items():
                L2, R2 = L + dl, R + dr
                if L2 < 0:
                    continue
                if R2 == -r:
                    total += m * float(p) * U[L2]
                    continue
                if L2 > Lc or R2 > Rc:
                    continue
                nxt[(L2, R2)] = nxt.get((L2, R2), 0.0) + m * float(p)
        cur = nxt
    return total


def selftest():
    n = 60
    Uh, Ur = U_harmonic(n), U_renewal(n)
    assert Uh == Ur, "R1: harmonic recursion differs from renewal sum"
    assert Uh[0] == 1 and all(Uh[x] <= x + 1 for x in range(n + 1))
    print("R1 OK: U(1)=%s U(2)=%s U(60)/60=%.4f (limit 0.8)" % (Uh[1], Uh[2], float(Uh[60]) / 60))
    for l in range(0, n + 1):
        for i in range(0, l + 1):
            lo = Uh[l - i - 1] if l - i - 1 >= 0 else F(0)
            assert Uh[l] - lo <= Uh[i], (l, i)
    print("R2 OK: U(l)-U(l-i-1) <= U(i) for all 0<=i<=l<=%d" % n)
    for l in range(0, n + 1):
        assert sum(Uh[j] - (Uh[j - 1] if j >= 1 else 0) for j in range(l + 1)) == Uh[l]
    print("R3 OK: sum_j (U(j)-U(j-1)) = U(l)")
    Ub = U_harmonic(2000)
    s1 = max(F(l + 1) / Ub[l] for l in range(1, 2001))
    s2 = max(Ub[l] / (l + 1) for l in range(1, 2001))
    print("R5: sup (l+1)/U(l) = %.4f, sup U(l)/(l+1) = %.4f (<= 1 trivially)" % (float(s1), float(s2)))
    assert s2 <= 1
    for r in (1, 2):
        vals = [mass_DP(r, N) for N in (50, 100, 200)]
        print("R4: r=%d  E[U(L(tau)); E, tau<=N] for N=50,100,200: %s  (should increase to 1)" % (r, ", ".join("%.4f" % v for v in vals)))
        assert vals[0] < vals[1] < vals[2] < 1.0001
    print("s4_renewal selftest OK")


if __name__ == "__main__":
    selftest()
