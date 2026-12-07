#!/usr/bin/env python3
"""Reference checks for Section 6 (SDP analysis) of the bipolar-universality paper.

Pure standard library (math, cmath, fractions, random).  Run:
    python3 -I tools/ref/sdp_analysis.py selftest [group ...]
Groups: algebra, lemma61, tauberian, lemma612, branches, appendix, bg25, all (default).
    python3 -I tools/ref/sdp_analysis.py report     (verbose numbers used in review/source-audit/S3.md)

Conventions (PDF pp. 56-72; paper.txt drops the overlines):
  * nu: dict {(L, R): prob} on I = {(1,-1)} u {(-x, y): x, y >= 0}, (L,R) ~ nu  (paper (1.6)).
  * G(z) = sum_{k>=-1} g(k) e^{ikz}, H(z) = sum_{k>=-1} h(k) e^{ikz}  (z in closed upper half plane),
    eps(z) = 1 - G(z), delta(z) = 1 - H(z),  deltabar(t) := 1 - conj(H(t)) = 1 - H(-t) = conj(delta(t))  for real t.
  * (6.3):  E[(1-eps)^R (1-deltabar)^(-L)] = 1.   Lemma 6.1 / Prop 6.2 are statements about (eps, deltabar).
  * lambda_pm = (sigma_L/sigma_R)(rho +- i sqrt(1-rho^2)), theta_pm = +- arccos(rho).

Self-contained synthetic family used for the branch/winding checks ("Sibuya-type" laws, exact formulas):
    N has pgf  f_b(s) = s + b (1-s)^alpha,  alpha in (1,2), 0 < b <= 1/alpha  (pmf >= 0, mean 1),
    X := N - 1 >= -1 has E X = 0, tail P(X > k) ~ c k^-alpha, and
        eps(z) = 1 - E e^{izX} = - b e^{-iz} (1 - e^{iz})^alpha          (principal power, Re(1 - e^{iz}) > 0 on Im z >= 0, z != 0 mod 2pi).
"""
from __future__ import annotations
import cmath
import math
import random
import sys
from fractions import Fraction

PI = math.pi


# --------------------------------------------------------------------------------------------
# step laws
# --------------------------------------------------------------------------------------------
def nu_from_weights(omega):
    """omega: {(a, b): w}; nu(1,-1)=c, nu(-x,y)=c*omega_{y+1,x+1}, c=1/(1+sum omega)."""
    c = 1.0 / (1.0 + sum(omega.values()))
    nu = {(1, -1): c}
    for (a, b), w in omega.items():
        key = (-(b - 1), a - 1)
        nu[key] = nu.get(key, 0.0) + c * w
    return nu


def law_triangulation():
    return nu_from_weights({(1, 2): 1.0, (2, 1): 1.0})


def law_uniform(N=40):
    """uniform bipolar-oriented maps: omega_{a,b} = 2^{-a-b}  (examples.py fam_uniform_bipolar), truncated."""
    return nu_from_weights({(a, b): 2.0 ** (-a - b) for a in range(1, N) for b in range(1, N)})


def law_schnyder(ymax=70):
    """nu(1,-1)=1/2, nu(-1,y)=2^{-y-2}  (prop43_mc.py law_sch, paper (1.24))."""
    d = {(1, -1): 0.5}
    for y in range(ymax + 1):
        d[(-1, y)] = 2.0 ** (-y - 2)
    tot = sum(d.values())
    return {k: v / tot for k, v in d.items()}


def law_kangulation(k):
    """k-angulation (k >= 3): omega_{1,k-1}=omega_{k-1,1}=1/(k-2), so that (1.4) holds."""
    w = 1.0 / (k - 2)
    return nu_from_weights({(1, k - 1): w, (k - 1, 1): w})


def moments(nu):
    EL = sum(p * L for (L, R), p in nu.items())
    ER = sum(p * R for (L, R), p in nu.items())
    EL2 = sum(p * L * L for (L, R), p in nu.items())
    ER2 = sum(p * R * R for (L, R), p in nu.items())
    ELR = sum(p * L * R for (L, R), p in nu.items())
    sL = math.sqrt(EL2 - EL * EL)
    sR = math.sqrt(ER2 - ER * ER)
    rho = (ELR - EL * ER) / (sL * sR)
    return dict(EL=EL, ER=ER, sL=sL, sR=sR, rho=rho, ELR=ELR)


def lam_pm(m):
    sL, sR, rho = m["sL"], m["sR"], m["rho"]
    r = sL / sR
    s = math.sqrt(1 - rho * rho)
    return r * complex(rho, s), r * complex(rho, -s)


def gamma_of_rho(rho):
    return math.sqrt(4.0 * math.acos(-rho) / PI)


def close(a, b, tol, what=""):
    ok = abs(a - b) <= tol * max(1.0, abs(a), abs(b))
    if not ok:
        raise AssertionError(f"{what}: {a} vs {b}")
    return ok


# --------------------------------------------------------------------------------------------
# group: algebra  (Prop 6.2 roots, theta, alpha = 1 + gamma^2/4, m-n = 2, (1.21), E[A], E[B])
# --------------------------------------------------------------------------------------------
LAWS = {
    "triangulation": law_triangulation,
    "uniform": lambda: law_uniform(40),
    "schnyder": lambda: law_schnyder(70),
    "4-angulation": lambda: law_kangulation(4),
    "5-angulation": lambda: law_kangulation(5),
}


def brute_AB(nu):
    """E[A], E[B] of Corollary 4.8 from P(E^k_ij) = nu(-i,j)/nu(1,-1), by brute-force summation over (i,j,k)."""
    n11 = nu[(1, -1)]
    EA = 0.0
    EB = 0.0
    for (L, R), p in nu.items():
        if (L, R) == (1, -1):
            continue
        i, j = -L, R
        if i < 1:
            continue
        q = p / n11
        for k in range(1, i + 1):
            EA += q * (i + 1 - k)
            EB += q * (j + 1)
    return EA, EB


def check_algebra(verbose=False):
    out = []
    for name, mk in LAWS.items():
        nu = mk()
        close(sum(nu.values()), 1.0, 1e-12, name + " mass")
        m = moments(nu)
        assert abs(m["EL"]) < 1e-9 and abs(m["ER"]) < 1e-9, (name, m)
        assert -1 < m["rho"] < 0, (name, m)
        lp, lm = lam_pm(m)
        sL, sR, rho = m["sL"], m["sR"], m["rho"]
        for lam in (lp, lm):
            q = sR ** 2 / 2 * lam * lam - rho * sL * sR * lam + sL ** 2 / 2
            assert abs(q) < 1e-12, (name, q)
        th = cmath.phase(lp)
        close(th, math.acos(rho), 1e-12, name + " theta+")
        assert PI / 2 < th < PI
        gam = gamma_of_rho(rho)
        assert 0 < gam < math.sqrt(2) + 1e-12
        alpha = 2 - th / PI
        close(alpha, 1 + gam ** 2 / 4, 1e-12, name + " alpha=1+gamma^2/4")
        dS = 2 + gam ** 2 / 2
        dL = 2 - gam ** 2 / 2
        close(alpha, dS / 2, 1e-12, name + " alpha=dS/2")
        close(dL / 2 + dS / 2, 2.0, 1e-12, name + " dL/2+dS/2")
        assert 1 < alpha < 1.5
        # the only integer d = m-n with d - theta/pi in [1,2] is d=2
        adm = [d for d in range(-3, 8) if 1 <= d - th / PI <= 2]
        assert adm == [2], (name, adm)
        # (1.21) and sk_S ; (1.17) and sk_L
        n11 = nu[(1, -1)]
        cpS = (-rho * sL * sR / n11)      # c_S^+ / c_S
        cmS = sL * sR / (2 * n11)         # c_S^- / c_S
        skS = (cpS - cmS) / (cpS + cmS)
        close(skS, -(1 + 2 * rho) / (1 - 2 * rho), 1e-12, name + " sk_S")
        cpL = sL * sR / (2 * n11)
        cmL = -rho * sL * sR / n11
        skL = (cpL - cmL) / (cpL + cmL)
        close(skL, (1 + 2 * rho) / (1 - 2 * rho), 1e-12, name + " sk_L")
        # E[A], E[B]
        EA, EB = brute_AB(nu)
        close(EA, sL ** 2 / (2 * n11), 1e-9, name + " E[A]")
        close(EB, -rho * sL * sR / n11, 1e-9, name + " E[B]")
        out.append((name, rho, gam, alpha, th, n11))
        if verbose:
            print(f"{name:14s} rho={rho:+.6f} gamma={gam:.6f} alpha=dS/2={alpha:.6f} theta+={th:.6f} "
                  f"nu(1,-1)={n11:.4f} sigmaL/sigmaR={sL / sR:.4f} E[A]={EA:.6f} E[B]={EB:.6f}")
    # triangulation exact value: rho=-1/2, gamma^2 = 4/3, alpha = 4/3, d_S = 8/3 (BG25's 3/8)
    t = [o for o in out if o[0] == "triangulation"][0]
    close(t[1], -0.5, 1e-12, "tri rho")
    close(t[3], 4 / 3, 1e-12, "tri alpha")
    close(1 / (2 * t[3]), 3 / 8, 1e-12, "1/d_S")
    return out


# --------------------------------------------------------------------------------------------
# group: lemma61 / prop62  -- solve (6.3) for deltabar given eps and read off lambda
# --------------------------------------------------------------------------------------------
def Fv(nu, a, b):
    """E[a^R b^{-L}] with a = 1-eps = G, b = 1-deltabar = conj(H)."""
    s = 0j
    for (L, R), p in nu.items():
        s += p * a ** R * b ** (-L)
    return s


def solve_b(nu, a, b0, it=60):
    b = b0
    for _ in range(it):
        f = Fv(nu, a, b) - 1
        h = 1e-7 * (1 + abs(b))
        df = (Fv(nu, a, b + h) - Fv(nu, a, b - h)) / (2 * h)
        step = f / df
        b -= step
        if abs(step) < 1e-15:
            break
    return b


def check_lemma61_prop62(verbose=False):
    rows = []
    for name in ("triangulation", "schnyder", "uniform"):
        nu = LAWS[name]()
        m = moments(nu)
        lp, lm = lam_pm(m)
        sL, sR, rho = m["sL"], m["sR"], m["rho"]
        for lam, tag in ((lp, "+"), (lm, "-")):
            prev = None
            for s in (1e-2, 1e-3, 1e-4):
                for phi in (0.3, 1.1):
                    eps = s * cmath.exp(1j * phi)
                    a = 1 - eps
                    b0 = 1 - eps / lam
                    b = solve_b(nu, a, b0)
                    assert abs(Fv(nu, a, b) - 1) < 1e-12
                    db = 1 - b                       # deltabar
                    ratio = eps / db
                    err = abs(ratio - lam)
                    # quadratic form (6.4): remainder is cubic
                    Q = sR ** 2 / 2 * eps ** 2 - rho * sL * sR * eps * db + sL ** 2 / 2 * db ** 2
                    cub = Q / (abs(eps) + abs(db)) ** 3
                    rows.append((name, tag, s, phi, err / s, abs(cub)))
                    assert err / s < 50, (name, tag, s, err / s)
                    assert abs(cub) < 50
    if verbose:
        for r in rows:
            print("lemma61/prop62 %-13s lambda%s s=%.0e phi=%.1f |ratio-lambda|/|eps|=%.4f |Q|/a^3=%.4f" % r)
    return rows


# --------------------------------------------------------------------------------------------
# Sibuya-type family
# --------------------------------------------------------------------------------------------
def sib_pmf(alpha, b, K):
    """pmf of N: p0=b, p1=1-b*alpha, p_k = b(-1)^k binom(alpha,k) (k>=2); returns list of length K+1."""
    p = [0.0] * (K + 1)
    p[0] = b
    p[1] = 1 - b * alpha
    c = 1.0  # (-1)^k binom(alpha,k) via recursion: c_{k} = c_{k-1} * (k-1-alpha)/k, c_0 = 1
    for k in range(1, K + 1):
        c *= (k - 1 - alpha) / k
        if k >= 2:
            p[k] = b * c
    return p


def eps_sib(z, alpha, b):
    u = cmath.exp(1j * z)
    return -b * cmath.exp(-1j * z) * cmath.exp(alpha * cmath.log(1 - u))


# --------------------------------------------------------------------------------------------
# group: tauberian  (Lemma 6.11 constant, Remark 2.4)
# --------------------------------------------------------------------------------------------
def check_tauberian(verbose=False):
    gam = math.gamma
    res = []
    for alpha in (1.2, 4 / 3, 1.45):
        b = 1 / alpha  # then p1 = 0, c_s = 1/alpha = b
        K = 400000
        p = sib_pmf(alpha, b, K)
        # mass and mean of N (tail beyond K is ~ K^{-alpha}, add tail correction analytically below)
        # tail constant of N: P(N>k) ~ T k^{-alpha}, T from exact asymptotics of the pmf
        tail = 1.0
        cum = 0.0
        for k in range(K + 1):
            cum += p[k]
        # P(N > K) = 1 - cum
        tK = 1 - cum
        Tnum = tK * K ** alpha
        cs = b                                         # Psi(y) = 1 + b y^alpha + ...
        Texact_formula = cs * (alpha - 1) / gam(2 - alpha)   # Remark 2.4: c_S = c_s (alpha-1)/Gamma(2-alpha)
        # Laplace side: Psi(y)=E e^{-yX}= e^{y} E e^{-yN} = 1 + e^{y}(1-e^{-y})^alpha*b
        ys = [1e-2, 1e-3, 1e-4]
        lap = []
        for y in ys:
            val = 1 + math.exp(y) * (1 - math.exp(-y)) ** alpha * b
            lap.append((val - 1) / y ** alpha / cs)
        res.append((alpha, Tnum, Texact_formula, lap))
        rel = abs(Tnum - Texact_formula) / Texact_formula
        assert rel < 5e-3 + 3 * K ** (-(alpha - 1)) , (alpha, Tnum, Texact_formula, rel)
        assert abs(lap[-1] - 1) < 1e-2
        # direct check of Lemma 6.11 on the pmf: E e^{-yN'} with N'=N: 1 - mu1 y + C y^{1+nu} + o, nu=alpha-1, C=cs, mu1=1
        nu_ = alpha - 1
        for y in (1e-2, 1e-3):
            # exact generating function
            E = math.exp(-y) + b * (1 - math.exp(-y)) ** alpha
            C_est = (E - 1 + y) / y ** (1 + nu_)
            assert abs(C_est - cs) < 5 * y ** (1 - nu_) + 5 * y ** 0.5 * cs, (alpha, y, C_est)
        if verbose:
            print(f"tauberian alpha={alpha:.4f}: K^alpha P(N>K)={Tnum:.6f}  cs(alpha-1)/Gamma(2-alpha)={Texact_formula:.6f}  "
                  f"Psi-1/(cs y^alpha) at y=1e-2,1e-3,1e-4: {lap[0]:.4f} {lap[1]:.4f} {lap[2]:.4f}")
    return res


# --------------------------------------------------------------------------------------------
# group: lemma612 -- Monte Carlo for P(|S_m|>t) <= C m t^-alpha, and the necessity of alpha<2 / Z >= -1
# --------------------------------------------------------------------------------------------
def sample_N(cdf, rng):
    u = rng.random()
    lo, hi = 0, len(cdf) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if cdf[mid] >= u:
            hi = mid
        else:
            lo = mid + 1
    if cdf[lo] < u:           # beyond the truncated support: Pareto-like tail extension
        return len(cdf) - 1 + int((1 - cdf[-1]) / max(1 - u, 1e-300)) ** 0  # never reached for K large
    return lo


def check_lemma612(verbose=False, M=30000, seed=7):
    rng = random.Random(seed)
    alpha = 4 / 3
    b = 1 / alpha
    K = 200000
    p = sib_pmf(alpha, b, K)
    cdf = []
    acc = 0.0
    for v in p:
        acc += v
        cdf.append(acc)
    cdf[-1] = 1.0
    Zs = lambda: sample_N(cdf, rng) - 1
    ratios = []
    for m in (1, 4, 16, 64, 256):
        S = []
        for _ in range(M):
            S.append(sum(Zs() for _ in range(m)))
        for t in (1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0):
            if t < 1:
                continue
            est = sum(1 for s in S if abs(s) > t) / M
            ratios.append((m, t, est / (m * t ** (-alpha))))
    worst = max(r[2] for r in ratios)
    assert worst < 20.0, worst
    # necessity of alpha < 2: Rademacher Z (bounded; hypotheses hold for every alpha), P(|S_m|>sqrt m) ~ 0.317
    # while m t^-alpha = m^{1-alpha/2} -> 0 for alpha > 2.
    def tail_rad(m, t):
        # exact: S_m = m - 2 Bin(m,1/2); P(|S_m| > t)
        tot = sum(math.comb(m, k) for k in range(m + 1) if abs(m - 2 * k) > t)
        return float(Fraction(tot, 2 ** m))
    wit = []
    for alpha2 in (2.5, 3.0):
        for m in (100, 400, 1600):
            t = math.sqrt(m)
            wit.append((alpha2, m, tail_rad(m, t) / (m * t ** (-alpha2))))
    for a0 in (0, 3):
        assert wit[a0 + 2][2] > 1.5 * wit[a0][2], wit      # ratio grows unboundedly with m for alpha > 2
    # (6.39): E e^{-lambda Z} <= exp(C lambda^alpha), lambda in (0,1] (exact for this family)
    Cs = []
    for lam in (1.0, 0.5, 0.1, 0.01, 0.001):
        E = math.exp(lam) * (math.exp(-lam) + b * (1 - math.exp(-lam)) ** alpha)
        Cs.append(math.log(E) / lam ** alpha)
    assert max(Cs) < 5
    if verbose:
        print("lemma612 worst ratio P(|S_m|>t)/(m t^-alpha) over m in {1..256}, t in [1,512]: %.3f" % worst)
        for r in ratios:
            if r[0] in (1, 256) and r[1] in (1.0, 16.0, 512.0):
                print("   m=%d t=%g ratio=%.3f" % r)
        print("lemma612 alpha>2 witness (Rademacher, t=sqrt m): ", ["(a=%g,m=%d,ratio=%.3f)" % w for w in wit])
        print("lemma612 (6.39) sup_lambda log E e^{-lambda Z}/lambda^alpha:", ["%.3f" % c for c in Cs])
    return worst, wit, Cs


# --------------------------------------------------------------------------------------------
# group: branches -- explicit logarithms, m-n = 2, winding of zeta_p along a half circle
# --------------------------------------------------------------------------------------------
def unwrap_path(vals):
    """continuous argument of a sequence of non-zero complex numbers (first value: principal arg)."""
    out = [cmath.phase(vals[0])]
    for v in vals[1:]:
        d = cmath.phase(v) - (out[-1] % (2 * PI))
        # bring d into (-pi,pi]
        while d > PI:
            d -= 2 * PI
        while d <= -PI:
            d += 2 * PI
        out.append(out[-1] + d)
    return out


def check_branches(verbose=False):
    rows = []
    for alpha, bX, bY in ((4 / 3, 1 / (4 / 3), 0.3), (1.2, 0.5, 0.7), (1.45, 0.6, 0.4)):
        eps = lambda z: eps_sib(z, alpha, bX)
        dlt = lambda z: eps_sib(z, alpha, bY)
        theta_lim = PI * (2 - alpha)           # arg(eps/deltabar) -> theta = arccos(rho) for these laws
        r = 0.02
        # (a) explicit logarithm: Log(eps(z)/z^2) stays in |arg| <= pi(1-alpha/2)+small on the closed half disc
        worst = 0.0
        N = 400
        for i in range(1, N + 1):
            for j in range(0, N + 1):
                rad = r * i / N
                phi = PI * j / N
                z = rad * cmath.exp(1j * phi)
                w = eps(z) / z ** 2
                worst = max(worst, abs(cmath.phase(w)))
        assert worst < PI * (1 - alpha / 2) + 0.2, (alpha, worst)
        assert worst < PI / 2
        # (b) explicit Lε = 2 Log z + Log(eps/z^2): exp = eps, Im Lε on real axis: 0 (t>0), 2pi (t<0) plus Arg eps
        for t in (0.5 * r, 0.1 * r, 0.01 * r):
            for sgn in (+1, -1):
                tt = sgn * t
                z = complex(tt, 1e-13)
                Le = 2 * cmath.log(z) + cmath.log(eps(z) / z ** 2)
                assert abs(cmath.exp(Le) - eps(z)) < 1e-9 * abs(eps(z))
                Ld = 2 * cmath.log(z) + cmath.log(dlt(z) / z ** 2)
                imL = (Le + Ld).imag
                # principal arg of zeta_p(t) = eps(t) delta(t) and of eps/deltabar
                zeta = eps(complex(tt, 0)) * dlt(complex(tt, 0))
                argz = cmath.phase(zeta)
                k = round((imL - argz) / (2 * PI))
                assert abs(imL - argz - 2 * PI * k) < 1e-6
                if sgn > 0:
                    assert k == 0, (alpha, tt, k)       # n = 0
                else:
                    assert k == 2, (alpha, tt, k)       # m = 2
        # (c) independent check by unwrapping: total change of arg zeta_p along the half circle |z|=r (from t=r to t=-r)
        #     equals 2 pi (m-n) - 2 theta = 4 pi - 2 theta.
        n = 20000
        pts = []
        for j in range(n + 1):
            phi = PI * j / n
            z = r * cmath.exp(1j * phi)
            if j == n:
                z = complex(-r, 0)
            if j == 0:
                z = complex(r, 0)
            pts.append(eps(z) * dlt(z))
        un = unwrap_path(pts)
        delta_arg = un[-1] - un[0]
        # theta at radius r: arg(eps/deltabar)(r) in (pi/2, pi)
        db = lambda t: (1 - (1 - dlt(t))).conjugate() if False else dlt(t).conjugate()
        th_r = cmath.phase(eps(complex(r, 0)) / db(complex(r, 0)))
        pred = 4 * PI - 2 * th_r
        assert abs(delta_arg - pred) < 1e-6, (alpha, delta_arg, pred)
        # (d) V1(t) -> 0 on both sides with n=0, m=2:  V1 = Im Lzeta_p + ((m-n)pi - theta) sgn t - (m+n) pi
        v1 = []
        for t in (1e-1 * r, 1e-2 * r, 1e-3 * r, 1e-4 * r):
            for sgn in (+1, -1):
                tt = sgn * t
                zeta = eps(complex(tt, 0)) * dlt(complex(tt, 0))
                im = cmath.phase(zeta) + (0 if sgn > 0 else 4 * PI)
                V1 = im + (2 * PI - theta_lim) * sgn - 2 * PI
                v1.append((sgn * t, V1))
        # |V1(t)| -> 0 like |t|^{alpha-1}..|t|: check decay
        a1 = abs(v1[0][1])
        a2 = abs(v1[-2][1])
        assert a2 < a1 and a2 < 1e-2, (alpha, v1)
        # (e) exponent: eps(iy) ~ -c y^alpha, c = b_X ; alpha = (m-n) - theta/pi with m-n = 2
        y = 1e-4
        e = eps(complex(0, y))
        e2 = eps(complex(0, y / 10))
        assert abs(e.imag) < 1e-12 and e.real < 0
        close(math.log(e.real / e2.real) / math.log(10), alpha, 1e-3, "exponent (slope)")
        close(2 - theta_lim / PI, alpha, 1e-12, "alpha = 2 - theta/pi")
        # (f) A.6: arg eps in [0,pi/2], arg deltabar in [-pi/2,0] on (0,pi)
        for k in range(1, 400):
            t = PI * k / 400
            ae = cmath.phase(eps(complex(t, 0)))
            ad = cmath.phase(db(complex(t, 0)))
            assert -1e-12 <= ae <= PI / 2 + 1e-12 and -PI / 2 - 1e-12 <= ad <= 1e-12, (alpha, t, ae, ad)
        rows.append((alpha, worst, delta_arg, pred, 2 * PI * alpha))
        if verbose:
            print(f"branches alpha={alpha:.3f}: max|arg(eps/z^2)|={worst:.4f} (bound pi(1-alpha/2)={PI * (1 - alpha / 2):.4f}); "
                  f"arg-change of zeta_p along half circle = {delta_arg:.6f}, 4pi-2theta_r={pred:.6f}, 2 pi alpha={2 * PI * alpha:.6f}")
    return rows


# --------------------------------------------------------------------------------------------
# group: appendix -- Lemma A.8 ingredients on finite laws (K_n identities, Re K_n >= 0, factorisation (A.16), bounds)
# --------------------------------------------------------------------------------------------
def Kn(n, u):
    return n / 2 + sum((n - j) * u ** j for j in range(1, n))


def mean_zero_law(rng, neg_max, pos_max):
    q = {k: rng.random() for k in range(-neg_max, pos_max + 1)}
    # force mean zero by adjusting the mass of 1 and -1 (both positive after scaling)
    tot = sum(q.values())
    q = {k: v / tot for k, v in q.items()}
    mean = sum(k * v for k, v in q.items())
    # move mass between -1 and +pos_max-adjacent values: solve for scale s on positive part
    pos = sum(k * v for k, v in q.items() if k > 0)
    neg = -sum(k * v for k, v in q.items() if k < 0)
    s = neg / pos
    q = {k: (v * s if k > 0 else v) for k, v in q.items()}
    tot = sum(q.values())
    q = {k: v / tot for k, v in q.items()}
    assert abs(sum(k * v for k, v in q.items())) < 1e-12
    return q


def check_appendix(verbose=False):
    rng = random.Random(3)
    # K_n identities
    for n in range(1, 8):
        for _ in range(30):
            u = cmath.rect(rng.random() ** 0.3, rng.uniform(0, 2 * PI))
            lhs = -(1 - u) ** 2 / u * Kn(n, u)
            rhs = 1 - u ** n + n / 2 * (u - 1 / u)
            assert abs(lhs - rhs) < 1e-9 * (1 + abs(lhs)), (n, u)
            lhs2 = -(1 - u) ** 2 / u * Kn(n, 1 / u)
            rhs2 = 1 - u ** (-n) - n / 2 * (u - 1 / u)
            assert abs(lhs2 - rhs2) < 1e-8 * (1 + abs(lhs2)), (n, u)
            assert Kn(n, u).real >= -1e-12            # (A.13) on |u|<1
        close(Kn(n, 1), n * n / 2, 1e-12, "K_n(1)")
    # factorisation and bounds for random finite laws with neg_max in {1,3}, pos_max=6
    stats = []
    for neg_max in (1, 3):
        q = mean_zero_law(rng, neg_max, 6)
        mu = sum(k * v for k, v in q.items() if k > 0)
        A = lambda u: sum(v * Kn(k, u) for k, v in q.items() if k >= 1)
        B = lambda v: sum(q[-m] * Kn(m, v) for m in range(1, neg_max + 1))
        M = lambda u: A(u) + B(1 / u)
        psi = lambda u: sum(v * u ** k for k, v in q.items())
        minreM = 1e9
        for _ in range(200):
            u = cmath.rect(rng.uniform(0.8, 1.0), rng.uniform(-0.3, 0.3))
            lhs = 1 - psi(u)
            rhs = -(1 - u) ** 2 / u * M(u)
            assert abs(lhs - rhs) < 1e-10, (neg_max, u)
            if abs(u - 1) < 0.2:
                minreM = min(minreM, M(u).real)
        assert minreM > 0
        # (A.20),(A.21): c1|z|^2 <= |eps(z)| <= C2|z| on a small half disc; eps(z) = 4 sin^2(z/2) M(e^{iz})
        lo, hi = 1e9, 0.0
        for _ in range(500):
            rad = rng.uniform(1e-3, 0.1)
            z = cmath.rect(rad, rng.uniform(0, PI))
            e = 1 - psi(cmath.exp(1j * z))
            assert abs(e - 4 * cmath.sin(z / 2) ** 2 * M(cmath.exp(1j * z))) < 1e-10
            lo = min(lo, abs(e) / rad ** 2)
            hi = max(hi, abs(e) / rad)
            # explicit logarithm of eps(z)/z^2 stays in the right half plane (up to small angle)
            assert abs(cmath.phase(e / z ** 2)) < PI / 2 + 0.2
        stats.append((neg_max, minreM, lo, hi))
        if verbose:
            print(f"appendix neg_max={neg_max}: min Re M on |u-1|<0.2 = {minreM:.4f};  min |eps|/|z|^2={lo:.4f}  max |eps|/|z|={hi:.4f}")
    # sin(k t) <= k sin t on [0,pi], k >= 0 (Lemma A.6), and equality for k=-1
    for k in range(0, 50):
        for j in range(0, 200):
            t = PI * j / 199
            assert math.sin(k * t) <= k * math.sin(t) + 1e-12
    return stats


# --------------------------------------------------------------------------------------------
# group: bg25 -- consistency with the explicit triangulation solution of BG25 (6.57): eps ~ g^{2/3} e^{i pi/3} t^{4/3}
# --------------------------------------------------------------------------------------------
def check_bg25(verbose=False):
    nu = law_triangulation()
    m = moments(nu)
    lp, lm = lam_pm(m)
    assert abs(abs(lp) - 1) < 1e-12 and abs(cmath.phase(lp) - 2 * PI / 3) < 1e-12
    # BG25 (6.57): G_+(t) = 1 + (1/2)(-g^{2/3} - i sqrt3 g^{2/3}) t^{4/3}  => eps = g^{2/3} e^{i pi/3} t^{4/3}
    # (the branch with arg eps in [0, pi/2], Lemma A.6); here Y has the same law as X (Remark 1.8, gamma = 4/3-class),
    # so deltabar = conj(eps) and eps/deltabar = e^{2 i pi/3} = lambda_+.
    g23 = 0.7
    t = 1e-3
    eps = g23 * cmath.exp(1j * PI / 3) * t ** (4 / 3)
    ratio = eps / eps.conjugate()
    close(cmath.phase(ratio), 2 * PI / 3, 1e-12, "arg ratio")
    close(ratio, lp / abs(lp), 1e-12, "ratio = lambda_+ (|lambda|=1)")
    close(4 / 3, 2 - cmath.phase(lp) / PI, 1e-12, "alpha = 2 - theta/pi = 4/3")
    close(cmath.phase(eps), PI - PI * (4 / 3) / 2, 1e-12, "arg eps = pi - pi alpha/2")
    if verbose:
        print("bg25 consistency: arg eps = pi/3 = pi - pi*alpha/2 (alpha=4/3), eps/deltabar = lambda_+ = e^{2 pi i/3}")
    return True


GROUPS = {
    "algebra": check_algebra,
    "lemma61": check_lemma61_prop62,
    "tauberian": check_tauberian,
    "lemma612": check_lemma612,
    "branches": check_branches,
    "appendix": check_appendix,
    "bg25": check_bg25,
}


def selftest(groups=None, verbose=False):
    groups = groups or list(GROUPS)
    for g in groups:
        GROUPS[g](verbose=verbose)
        print("OK", g)
    print("selftest passed:", ", ".join(groups))


def main(argv):
    if len(argv) < 2 or argv[1] not in ("selftest", "report"):
        print(__doc__)
        return 1
    verbose = argv[1] == "report"
    gs = argv[2:] or None
    if gs == ["all"]:
        gs = None
    selftest(gs, verbose=verbose)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
