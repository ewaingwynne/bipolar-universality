#!/usr/bin/env python3
"""Reference checks for Section 5 (LDP analysis) and Appendix A of the bipolar-universality paper.

Pure standard library.  Run:  python3 -I tools/ref/ldp_analysis.py selftest [group ...]
Groups: algebra, lemma51, prop52, tauberian, prop57, lemma53, lemma53finite, lemma53stage, appendix, all (default).

Conventions (see review/source-audit/S2.md):
  * nu: dict {(L, R): prob} on I = {(1,-1)} u {(-x, y): x, y >= 0}.
  * G(t) = sum g(k) e^{-i t k} (g on Z_{<=-1});  eps(t) = 1 - G(t);  epsbar(t) = 1 - conj(G(t)) = eps(-t).
    Lemma 5.1 / Prop 5.2 are statements about epsbar and delta (NOT about eps): the overline is
    lost in paper.txt, only the PDF shows it.
"""
import cmath
import math
import random
import sys

PI = math.pi


# ---------------------------------------------------------------------------
# step law nu from weights Omega (paper (1.6)); moments; (1.4) check
# ---------------------------------------------------------------------------
def nu_from_weights(omega):
    """omega: {(a, b): w >= 0}.  Returns nu on I as {(L, R): p}."""
    c = 1.0 / (1.0 + sum(omega.values()))
    nu = {(1, -1): c}
    for (a, b), w in omega.items():
        # nu(-x, y) = c * omega_{y+1, x+1}  ->  y = a-1, x = b-1
        key = (-(b - 1), a - 1)
        nu[key] = nu.get(key, 0.0) + c * w
    return nu


def moments(nu):
    EL = sum(p * L for (L, R), p in nu.items())
    ER = sum(p * R for (L, R), p in nu.items())
    VL = sum(p * L * L for (L, R), p in nu.items()) - EL ** 2
    VR = sum(p * R * R for (L, R), p in nu.items()) - ER ** 2
    ELR = sum(p * L * R for (L, R), p in nu.items())
    sL, sR = math.sqrt(VL), math.sqrt(VR)
    rho = (ELR - EL * ER) / (sL * sR)
    return EL, ER, sL, sR, rho


def check_14(omega):
    s1 = sum((a - 1) * w for (a, b), w in omega.items())
    s2 = sum((b - 1) * w for (a, b), w in omega.items())
    return s1, s2


FAMILIES = {
    "triangulation": {(1, 2): 1.0, (2, 1): 1.0},
    "sym-quad": {(1, 2): 0.5, (2, 1): 0.5, (1, 3): 0.25, (3, 1): 0.25},
    # asymmetric weights, (1.4) holds: (a-1)-sum = 1 and (b-1)-sum = 1
    "mixed": {(2, 2): 0.3, (2, 1): 0.4, (1, 2): 0.4, (3, 2): 0.1, (2, 3): 0.1, (1, 4): 0.0},
    "asym": {(2, 1): 0.6, (3, 1): 0.2, (1, 2): 0.2, (1, 3): 0.4},
}


def lam_pm(sL, sR, rho):
    s = math.sqrt(1 - rho * rho)
    return (sL / sR) * complex(rho, s), (sL / sR) * complex(rho, -s)


# ---------------------------------------------------------------------------
# (a) lambda_pm; (b) alpha = d_L/2; (c) R = sigma_L/sigma_R ; (d) (1.17)
# ---------------------------------------------------------------------------
def check_algebra():
    out = []
    random.seed(1)
    worst_q = worst_arg = worst_abs = 0.0
    for _ in range(2000):
        rho = -random.uniform(1e-3, 1 - 1e-3)
        sL, sR = random.uniform(0.2, 5), random.uniform(0.2, 5)
        lp, lm = lam_pm(sL, sR, rho)
        for lam, sgn in ((lp, 1), (lm, -1)):
            q = sR ** 2 / 2 * lam ** 2 - rho * sL * sR * lam + sL ** 2 / 2
            worst_q = max(worst_q, abs(q))
            worst_arg = max(worst_arg, abs(cmath.phase(lam) - sgn * math.acos(rho)))
            worst_abs = max(worst_abs, abs(abs(lam) - sL / sR))
            assert math.pi / 2 < abs(cmath.phase(lam)) < math.pi
    assert worst_q < 1e-10 and worst_arg < 1e-12 and worst_abs < 1e-12
    out.append("(a) lambda_pm solve (sR^2/2)z^2 - rho sL sR z + sL^2/2 = 0, arg = +-arccos(rho) in (pi/2,pi), "
               "|lambda| = sL/sR: max residuals q=%.1e arg=%.1e abs=%.1e (2000 random draws)"
               % (worst_q, worst_arg, worst_abs))
    # (b) alpha identity for many gamma in (0, sqrt 2)
    worst = 0.0
    N = 20000
    for i in range(200, N):
        g = math.sqrt(2) * i / N
        rho = -math.cos(g * g * PI / 4)
        assert -1 < rho < 0
        alpha = math.acos(rho) / PI
        worst = max(worst, abs(alpha - (1 - g * g / 4)), abs(alpha - (2 - g * g / 2) / 2))
    out.append("(b) arccos(-cos(g^2 pi/4))/pi = 1 - g^2/4 = d_L/2 for %d gammas in (0.01,sqrt2): max err %.1e" % (N - 200, worst))
    # branch: theta_- gives negative exponent; shift n=1 gives g^2/4 != d_L/2
    g = 1.1
    rho = -math.cos(g * g * PI / 4)
    th_m = -math.acos(rho)
    out.append("    branch: theta_-/pi = %.6f < 0 (so |eps(iy)| -> inf, excluded); theta_-/pi + 1 = %.6f = g^2/4 "
               "(not d_L/2 = %.6f): the paper's 'only admissible' argument uses n=0 only"
               % (th_m / PI, th_m / PI + 1, 1 - g * g / 4))
    # gamma range: rho in (-1,0) iff gamma in (0, sqrt 2) (the sqrt is dropped in paper.txt)
    assert -math.cos(1.5 ** 2 * PI / 4) > 0  # gamma=1.5 > sqrt2 gives rho > 0
    out.append("    (1.10): rho = -cos(g^2 pi/4) in (-1,0) iff g in (0, sqrt 2); g = 1.5 gives rho = %.4f > 0"
               % (-math.cos(1.5 ** 2 * PI / 4)))
    # (c),(d): E[A], E[B], c_L^pm, skewness (1+2rho)/(1-2rho)
    for name, om in FAMILIES.items():
        nu = nu_from_weights(om)
        EL, ER, sL, sR, rho = moments(nu)
        s1, s2 = check_14(om)
        assert abs(EL) < 1e-12 and abs(ER) < 1e-12 and abs(s1 - 1) < 1e-12 and abs(s2 - 1) < 1e-12, (name, EL, ER, s1, s2)
        n11 = nu[(1, -1)]
        # P(E^k_ij) = nu(-i,j)/nu(1,-1) for i>=k>=1, j>=0 ; A = i+1-k, B = j+1
        tot = EA = EB = 0.0
        for (L, R), p in nu.items():
            if L < 0:
                i, j = -L, R
                for k in range(1, i + 1):
                    pe = p / n11
                    tot += pe
                    EA += pe * (i + 1 - k)
                    EB += pe * (j + 1)
        assert abs(tot - 1) < 1e-12
        assert abs(EA - sL ** 2 / (2 * n11)) < 1e-12, (name, EA, sL ** 2 / (2 * n11))
        assert abs(EB - (-rho * sL * sR / n11)) < 1e-12, (name, EB)
        cp, cm = sR / sL * EA, EB  # (1.15)/(1.16) coefficients over c_L
        assert abs(cp - sL * sR / (2 * n11)) < 1e-12 and abs(cm + rho * sL * sR / n11) < 1e-12
        sk = (cp - cm) / (cp + cm)
        assert abs(sk - (1 + 2 * rho) / (1 - 2 * rho)) < 1e-12
        out.append("(d) %-13s rho=%.5f sL=%.5f sR=%.5f nu11=%.5f  sum P(E)=1, E[A]=sL^2/(2nu11), "
                   "E[B]=-rho sL sR/nu11, c+/c_L=%.5f c-/c_L=%.5f, sk=(c+-c-)/(c++c-)=(1+2rho)/(1-2rho)=%.5f"
                   % (name, rho, sL, sR, n11, cp, cm, sk))
    # sign claims: eps(iy), delta(iy) real positive for any g on Z_{<=-1}
    random.seed(3)
    for _ in range(200):
        ks = random.sample(range(1, 15), random.randint(1, 4))
        ws = [random.random() for _ in ks]
        s = sum(ws)
        for y in (1e-3, 0.1, 1.0, 5.0):
            eps_iy = 1 - sum(w / s * math.exp(-y * k) for w, k in zip(ws, ks))
            assert eps_iy > 0
    # note: positivity holds for ANY g on Z_{<=-1}; non-singleton support is not needed (paper.txt L3020 text)
    out.append("    eps(iy)=1-sum g(k)e^{yk} > 0 for every g on Z_{<=-1} (no non-singleton support needed): 800 draws OK")
    return out


# ---------------------------------------------------------------------------
# generic F(u, v) = E[(1-u)^R (1-v)^{-L}] and the Taylor remainder of Lemma 5.1
# ---------------------------------------------------------------------------
def F(nu, u, v):
    return sum(p * (1 - u) ** R * (1 - v) ** (-L) for (L, R), p in nu.items())


def taylor_r(m, n, u, v):
    return ((1 - u) ** m * (1 - v) ** n
            - (1 - m * u - n * v + m * (m - 1) / 2 * u * u + m * n * u * v + n * (n - 1) / 2 * v * v))


def check_lemma51():
    out = []
    random.seed(5)
    # (i) uniform bound  |r_{m,n}| <= C min((m+n)^2 a^2, (m+n)^3 a^3), m,n >= 0, |1-u|<=1, |1-v|<=1
    best2 = best3 = 0.0
    for _ in range(200000):
        m, n = random.randint(0, 12), random.randint(0, 12)
        # sample u,v in the disk |1-w|<=1 (so that |1-s u| <= 1 for s in [0,1]) at random scales
        def samp():
            rad = 10 ** random.uniform(-4, 0)
            w = rad * cmath.exp(1j * random.uniform(-PI / 2, PI / 2))
            if abs(1 - w) > 1:
                w = w.conjugate() if abs(1 - w.conjugate()) <= 1 else rad * 0.5
            return w
        u, v = samp(), samp()
        if abs(1 - u) > 1 or abs(1 - v) > 1:
            continue
        a = abs(u) + abs(v)
        r = abs(taylor_r(m, n, u, v))
        bd2 = (m + n) ** 2 * a ** 2
        bd3 = (m + n) ** 3 * a ** 3
        if bd2 > 0:
            best2 = max(best2, r / bd2)
        if bd3 > 0:
            best3 = max(best3, r / bd3)
        # combined: r <= C min(...)
    out.append("(i) m,n in 0..12, u,v in disk |1-w|<=1: sup |r|/((m+n)^2 a^2) = %.4f ; sup |r|/((m+n)^3 a^3) = %.4f "
               "(paper's (5.7) gives constants <= 1 and <= 1/6 (plus slack)); 200k samples" % (best2, best3))
    assert best2 < 1.01 and best3 < 0.2
    # (ii) (m,n) = (-1,-1): r / a^3 bounded for a <= 1/2 ; r/a^{2+eta} -> 0
    worstc = 0.0
    for _ in range(100000):
        rad = 10 ** random.uniform(-5, math.log10(0.25))
        u = rad * cmath.exp(1j * random.uniform(-PI, PI))
        v = rad * cmath.exp(1j * random.uniform(-PI, PI))
        a = abs(u) + abs(v)
        worstc = max(worstc, abs(taylor_r(-1, -1, u, v)) / a ** 3)
    out.append("(ii) (m,n)=(-1,-1), |u|,|v| <= 0.25: sup |r|/a^3 = %.3f (finite; so r/a^{2+eta} <= C a^{1-eta})" % worstc)
    assert worstc < 10
    # (iii) the (R-L)^{2+eta} domination: |r|/a^{2+eta} <= C (R-L)^{2+eta} for eta in (0,1) on A (R>=0,-L>=0)
    eta = 0.5
    best = 0.0
    for _ in range(200000):
        m, n = random.randint(0, 40), random.randint(0, 40)
        rad = 10 ** random.uniform(-5, 0)
        u = rad * cmath.exp(1j * random.uniform(-PI / 2, PI / 2))
        v = rad * cmath.exp(1j * random.uniform(-PI / 2, PI / 2))
        if abs(1 - u) > 1 or abs(1 - v) > 1 or m + n == 0:
            continue
        a = abs(u) + abs(v)
        best = max(best, abs(taylor_r(m, n, u, v)) / (a ** (2 + eta) * (m + n) ** (2 + eta)))
    out.append("(iii) eta=0.5: sup |r|/(a^{2+eta}(R-L)^{2+eta}) = %.3f  (<= 1 expected from min{1,x} <= x^eta)" % best)
    assert best < 1.01
    return out


# ---------------------------------------------------------------------------
# Prop 5.2: exact solution branch of the functional equation, finite-support nu
# ---------------------------------------------------------------------------
def solve_eps(nu, delta, guess, iters=60):
    """Newton for f(u) = F(u, delta) - 1 using the first-order-free form
    E[(1-u)^R (1-v)^{-L} - 1 + R u - L v] (E L = E R = 0 so this equals F - 1 but avoids cancellation)."""
    u = guess
    for _ in range(iters):
        f = sum(p * ((1 - u) ** R * (1 - delta) ** (-L) - 1 + R * u - L * delta) for (L, R), p in nu.items())
        df = sum(p * (-R * (1 - u) ** (R - 1) * (1 - delta) ** (-L) + R) for (L, R), p in nu.items())
        du = f / df
        u -= du
        if abs(du) < 1e-15 * abs(u):
            break
    return u


def check_prop52():
    out = []
    for name, om in FAMILIES.items():
        nu = nu_from_weights(om)
        EL, ER, sL, sR, rho = moments(nu)
        lp, lm = lam_pm(sL, sR, rho)
        alpha = math.acos(rho) / PI
        rows = []
        prev = None
        for e in range(2, 5):
            x = 10.0 ** (-e)
            # delta(t) ~ B(-it)^alpha for t>0: arg = -alpha*pi/2 ; epsbar ~ lambda * delta (first guess)
            delta = x * cmath.exp(-1j * alpha * PI / 2)
            u = solve_eps(nu, delta, lp * delta)
            a = abs(u) + abs(delta)
            err = abs(u / delta - lp)
            rows.append((x, err, err / a, abs(u) / abs(delta) - sL / sR))
        # quadratic residual (5.14): q(zeta) = O(a) when nu has finite support (eta can be taken 1)
        ratio = [r[2] for r in rows]
        spread = max(ratio) / min(ratio)
        assert spread < 3.0, (name, ratio)
        out.append("%-13s |epsbar/delta - lambda_+| / a(t) = %s  (bounded: O(a^eta) with eta=1 here)"
                   % (name, ", ".join("%.3f" % r for r in ratio[:4])))
        # also |epsbar|/|delta| - sL/sR is O(a)
        assert all(abs(r[3]) <= 3 * r[0] + 1e-9 for r in rows), (name, rows)
        # conj symmetry t<0: epsbar(-t) = conj(epsbar(t)), delta(-t)=conj(delta(t)) (equation has real coefficients)
        u_m = solve_eps(nu, delta.conjugate(), lp.conjugate() * delta.conjugate())
        assert abs(u_m - solve_eps(nu, delta, lp * delta).conjugate()) < 1e-12 * abs(delta)
    out.append("    t<0 symmetry: solution at conj(delta) is conj of solution at delta (real coefficients): OK")
    # triangulation exact curve  1/(pq) + p + q = 3 ,  lambda = e^{2 pi i/3}, alpha = 2/3 = d_L/2 with gamma^2 = 4/3
    nu = nu_from_weights(FAMILIES["triangulation"])
    EL, ER, sL, sR, rho = moments(nu)
    assert abs(rho + 0.5) < 1e-12 and abs(sL - sR) < 1e-12 and abs(sL * sL - 2 / 3) < 1e-12
    lp, lm = lam_pm(sL, sR, rho)
    assert abs(lp - cmath.exp(2j * PI / 3)) < 1e-12
    gamma2 = 4 * (1 - math.acos(rho) / PI)
    out.append("triangulation: rho=-1/2, sL=sR=sqrt(2/3), lambda_+ = e^{2 pi i/3}, theta/pi = 2/3 -> gamma^2 = %.12f (4/3), "
               "d_L/2 = 2/3, c_L^+ / c_L = sL sR/(2 nu11) = %.6f, c_L^-/c_L = -rho sL sR/nu11 = %.6f"
               % (gamma2, sL * sR / (2 / 3 * 0 + 2 * nu[(1, -1)]), -rho * sL * sR / nu[(1, -1)]))
    # model check of T1, V1: epsbar = A (it)^alpha, delta = B (-it)^alpha, A/B = sL/sR, alpha = theta/pi
    for g in (0.3, 0.8, 1.2):
        rho = -math.cos(g * g * PI / 4)
        alpha = math.acos(rho) / PI
        for t in (1e-4, -1e-4, 3e-3):
            A, B = 0.7, 0.7  # sL/sR = 1 for the test
            eps_t = A * (-1j * t) ** alpha  # eps(t) = conj(epsbar(t))
            d_t = B * (-1j * t) ** alpha
            epsbar = eps_t.conjugate()
            th = math.acos(rho)
            ratio = epsbar / d_t
            V1 = cmath.phase(eps_t) + cmath.phase(d_t) + th * (1 if t > 0 else -1)
            assert abs(V1) < 1e-12, (g, t, V1)
            lam = cmath.exp(1j * th)
            assert abs(ratio - (lam if t > 0 else lam.conjugate())) < 1e-12
    out.append("model eps=A(-it)^a, delta=B(-it)^a, a=theta/pi: V1(t)=arg eps+arg delta+theta sgn t = 0 exactly and "
               "epsbar/delta = lambda (t>0), conj lambda (t<0): OK (3 gammas, t=+-1e-4, 3e-3)")
    # the formula arg eps + arg delta == -(arg epsbar - arg delta) (equality, not only mod 2pi) when Re>=0
    random.seed(11)
    for _ in range(2000):
        e = complex(random.uniform(0, 1), random.uniform(-1, 1))
        d = complex(random.uniform(0, 1), random.uniform(-1, 1))
        assert abs(cmath.phase(e) + cmath.phase(d) + (cmath.phase(e.conjugate()) - cmath.phase(d))) < 1e-12 or abs(e.imag) < 1e-300
    out.append("identity used in Lemma 5.4: arg eps + arg delta = -(arg epsbar - arg delta) (exact when Re eps >= 0, eps != 0): OK")
    return out


# ---------------------------------------------------------------------------
# Tauberian (Lemma 5.9) constant  C / Gamma(1 - nu)
# ---------------------------------------------------------------------------
def lower_inc_gamma(s_, y, terms=60):
    return y ** s_ * sum((-y) ** k / (math.factorial(k) * (s_ + k)) for k in range(terms))


def check_tauberian():
    out = []
    # Pareto tail P(Z > x) = min(1, x^{-nu}):  1 - E e^{-yZ} = (1 - e^{-y}) + y^nu Gamma(1-nu, y)
    for nu_ in (0.55, 0.667, 0.9):
        prev_err = None
        rows = []
        for y in (1e-4, 1e-12, 1e-30):
            Cy = (-math.expm1(-y)) / y ** nu_ + (math.gamma(1 - nu_) - lower_inc_gamma(1 - nu_, y))
            rows.append(Cy)
        # tail constant c = 1 -> predicted C = c Gamma(1-nu)
        C_pred = math.gamma(1 - nu_)
        errs = [abs(r - C_pred) / C_pred for r in rows]
        assert errs[0] > errs[1] > errs[2] and errs[2] < 0.03, (nu_, errs)
        out.append("nu=%.3f Pareto(c=1): (1-E e^{-yZ})/y^nu at y=1e-4,1e-12,1e-30 = %s -> Gamma(1-nu) = %.5f (rel errs %s; rate y^{1-nu})"
                   % (nu_, ", ".join("%.5f" % r for r in rows), C_pred, ", ".join("%.1e" % e for e in errs)))
    # integer-valued Z (the case used): P(Z>k) = (k+1)^{-nu}; brute-force sum vs the same prediction (slow rate, only trend)
    nu_ = 0.55
    rr = []
    for y in (1e-2, 1e-3):
        K = int(60 / y)
        ey = math.exp(-y)
        w = 1.0
        ssum = 0.0
        for k in range(K):
            ssum += (k + 1) ** (-nu_) * w
            w *= ey
        rr.append((1 - ey) * ssum / y ** nu_)
    out.append("integer Z, P(Z>k)=(k+1)^{-0.55}: (1-E e^{-yZ})/y^nu at y=1e-2,1e-3: %.4f, %.4f (-> Gamma(0.45) = %.4f)"
               % (rr[0], rr[1], math.gamma(0.45)))
    assert abs(rr[1] - math.gamma(0.45)) < abs(rr[0] - math.gamma(0.45))
    out.append("    Lemma 5.9 constant: P(Z>k) ~ C/Gamma(1-nu) k^{-nu}  <=>  E e^{-yZ} = 1 - C y^nu  (Karamata + monotone density); "
               "Remark 2.2: c_L = c_ell/Gamma(1-d_L/2): consistent")
    return out


# ---------------------------------------------------------------------------
# Prop 5.7: Poisson gradient bound |grad H(iy)| <= C y^{xi-1}
# ---------------------------------------------------------------------------
def simpson(f, a, b, n=20000):
    if n % 2:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += f(a + i * h) * (4 if i % 2 else 2)
    return s * h / 3


def check_prop57():
    out = []
    for xi in (0.25, 0.5, 0.75):
        # integral_0^inf s^xi/(1+s^2) ds = pi / (2 cos(pi xi/2)); substitute s = tan(phi)
        I = simpson(lambda w: math.exp((xi + 1) * w) / (1 + math.exp(2 * w)), -60.0, 60.0, 200000)  # s = e^w
        pred = PI / (2 * math.cos(PI * xi / 2))
        assert abs(I - pred) / pred < 5e-3, (xi, I, pred)
        # bounded continuous S~(t) = min(|t|, 1)^xi * sign pattern; gradient of Poisson integral at iy
        def S(t):
            return min(abs(t), 1.0) ** xi * (1 if t >= 0 else -1) * (1.0 if t >= 0 else 0.3)  # odd-ish: non-symmetric

        def dx(y):
            f = lambda p: (lambda t: 2 * y * t / (t * t + y * y) ** 2 * S(t) * y / math.cos(p) ** 2)(y * math.tan(p))
            return simpson(f, -PI / 2 + 1e-9, PI / 2 - 1e-9, 40000) / PI

        def dy(y):
            f = lambda p: (lambda t: (t * t - y * y) / (t * t + y * y) ** 2 * S(t) * y / math.cos(p) ** 2)(y * math.tan(p))
            return simpson(f, -PI / 2 + 1e-9, PI / 2 - 1e-9, 40000) / PI

        vals = []
        for y in (1e-1, 1e-2, 1e-3):
            gx, gy = dx(y), dy(y)
            vals.append(math.hypot(gx, gy) * y ** (1 - xi))
        out.append("xi=%.2f: int s^xi/(1+s^2) = %.5f vs pi/(2cos(pi xi/2)) = %.5f ; |grad H(iy)| y^{1-xi} at y=1e-1,1e-2,1e-3: %s"
                   % (xi, I, pred, ", ".join("%.4f" % v for v in vals)))
        assert max(vals) < 3 * (1 / PI) * 2 * pred * 1.0 + 1.0  # bounded by C0*...: constant independent of y
    # the key elementary inequalities: 2|yt| <= t^2+y^2, |t^2-y^2| <= t^2+y^2
    random.seed(2)
    for _ in range(10000):
        t, y = random.uniform(-9, 9), random.uniform(1e-6, 9)
        assert 2 * abs(y * t) <= t * t + y * y + 1e-12 and abs(t * t - y * y) <= t * t + y * y + 1e-12
    out.append("elementary inequalities 2|yt| <= t^2+y^2, |t^2-y^2| <= t^2+y^2: OK")
    # Laurent step: d_n = 0 from |b_n r^{2n} + d_n| <= 2 r^n sup|R| = o(r^{n-1}); for n=1 the o(1/|z|) hypothesis is sharp
    # (Re(1/z) = x/|z|^2 is O(1/|z|), not o, and is harmonic odd across the real axis): note only
    out.append("sharpness: R=Im(-1/z)=y/|z|^2 is odd, harmonic on C\\{0}, R=O(1/|z|) but not o(1/|z|) -> hypothesis (iii) cannot be weakened to O")
    return out


# ---------------------------------------------------------------------------
# Lemma 5.3: tail of tau'_- + UR_-  (triangulation, Monte Carlo)
# ---------------------------------------------------------------------------
def check_lemma53(nsamp=120000, cap=1500, seed=7):
    out = []
    random.seed(seed)
    # nu' (a,b) = nu(-b,-a); for triangulation steps of nu': (1,-1)->(1,-1), (-1,0)->(0,1), (0,1)->(-1,0)
    nu = nu_from_weights(FAMILIES["triangulation"])
    nup = {(-R, -L): p for (L, R), p in nu.items()}
    assert set(nup) == set(nu)  # triangulation is symmetric
    steps = list(nup.items())
    cum = []
    s = 0.0
    for (st, p) in steps:
        s += p
        cum.append((s, st))
    taus = []
    Ns = []
    for _ in range(nsamp):
        Lh = Rh = 0
        urm = 0  # max_{0<=k<=tau-1} Rhat(k)
        k = 0
        tau = None
        while k < cap:
            u = random.random()
            for c, st in cum:
                if u <= c:
                    dL, dR = st
                    break
            k += 1
            Lh += dL
            Rh += dR
            if Lh > 0:
                tau = k
                break
            urm = max(urm, Rh)
        taus.append(tau if tau is not None else cap + 1)
        Ns.append((tau if tau is not None else cap + 1) + (urm if tau is not None else 0))
    rows = []
    for n in (10, 30, 100, 300, 1000):
        pt = sum(1 for t in taus if t >= n) / nsamp
        pn = sum(1 for t in Ns if t >= n) / nsamp
        rows.append((n, pt * math.sqrt(n), pn * math.sqrt(n)))
    out.append("triangulation, %d samples: n^{1/2} P(tau'>=n) and n^{1/2} P(tau'+UR>=n): %s"
               % (nsamp, "; ".join("n=%d: %.3f, %.3f" % r for r in rows)))
    assert all(r[1] < 2.5 and r[2] < 6 for r in rows)
    out.append("    (P(tau>=n) ~ c n^{-1/2} as in Fel71 XII.7; UR_- adds an O(1) factor by Doob: consistent with Lemma 5.3, Step 2b)")
    return out


# ---------------------------------------------------------------------------
# Lemma 5.3, Step 1 on finite bipolar maps:  |LDP(x1,t) - LDP(x0,t)| <= #E_{0,1}
# (import of the bipolar-busemann reference models by path, not copied)
# ---------------------------------------------------------------------------
BUSEMANN_REF = "/home/ewain/bipolar-busemann/tools/ref"


def check_lemma53_step1(nmax=7):
    """For every bipolar plane map with <= nmax edges (all KMSW cone maps) and every edge lambda_0 = (x0 -> x1) of the
    right boundary path LR, compare  -X1 := LDP(x0,t) - LDP(x1,t)  with  N := #E_{0,1}, where E_{0,1} is the set of
    edges in the closed region delimited by lambda_0 and the leftmost directed paths from x0 and x1 up to their
    coalescence point (finite analogue of Step 1: sink t plays the role of infinity)."""
    import os
    if BUSEMANN_REF not in sys.path:
        sys.path.insert(0, BUSEMANN_REF)
    import kmsw  # noqa
    import geodesic as geo  # noqa
    tables, _ = kmsw.cone_tables(nmax)
    maps = geo.collect_maps(tables, nmax)
    tested = viol = tight = 0
    mut_paths = 0
    worst = 0.0
    hist = {}
    for (n, l, r, code, pm, types) in maps:
        info = geo.Info(pm)
        info.check_bipolar()
        h, Ds, Dt, geods = info.xdp("LDP")
        LR = list(info.LR)
        for idx, lam0 in enumerate(LR):
            x0, x1 = info.tail[lam0], info.head[lam0]

            def leftmost_from(v):
                path = []
                while v != info.sink:
                    e = info.out_right_to_left(v)[-1]
                    path.append(e)
                    v = info.head[e]
                return path
            b0 = leftmost_from(x0)
            b1 = leftmost_from(x1)

            def verts(start, path):
                vs = [start]
                for e in path:
                    vs.append(info.head[e])
                return vs
            v0 = verts(x0, b0)
            v1 = verts(x1, b1)
            on0 = {v: i for i, v in enumerate(v0)}
            # coalescence: first vertex of beta_1^V (from x1) that lies on beta_0^V
            j = next(i for i, v in enumerate(v1) if v in on0)
            c = v1[j]
            i0 = on0[c]
            Pi0 = LR[:idx] + b0
            Pi1 = LR[:idx] + [lam0] + b1
            L0, R0 = geo.classify(info, Pi0)
            L1, R1 = geo.classify(info, Pi1)
            rw = geo.region_edges(info, Pi0, R0)           # weakly right of Pi0
            lw = geo.region_edges(info, Pi1, L1)           # weakly left of Pi1
            B = rw & lw
            prefix = set(LR[:idx])
            suffix = set(b0[i0:])
            E = (B - prefix - suffix) | {lam0}
            X1 = Dt[x1] - Dt[x0]
            Epaths = set(b0[:i0]) | set(b1[:j]) | {lam0}
            if -X1 > len(Epaths):
                mut_paths += 1
            tested += 1
            assert X1 <= -1
            if -X1 > len(E):
                viol += 1
                if viol < 4:
                    print("VIOLATION", n, l, r, idx, X1, len(E))
            else:
                if -X1 == len(E):
                    tight += 1
                worst = max(worst, (-X1) / len(E))
            hist[len(E)] = hist.get(len(E), 0) + 1
    return tested, viol, tight, worst, hist, mut_paths


def check_lemma53_finite():
    out = []
    tested, viol, tight, worst, hist, mut = check_lemma53_step1(8)
    out.append("finite maps (<= 8 edges, all edges of the right boundary path): %d (map, lambda_0) pairs, violations of "
               "|X1| <= #E_{0,1}: %d ; equality in %d ; max |X1|/#E = %.3f" % (tested, viol, tight, worst))
    out.append("    discriminating power: counting only the edges ON the two paths violates the bound in %d pairs "
               "(interior edges of the region are needed)" % mut)
    assert viol == 0
    return out


# ---------------------------------------------------------------------------
# Lemma 5.3, Step 2a: N' <= tau'_- + UR_-  on large KMSW stage maps (window model of the bi-infinite map)
# ---------------------------------------------------------------------------
def _perm_cycles(p):
    seen = [False] * len(p)
    out = []
    for i in range(len(p)):
        if not seen[i]:
            c = []
            j = i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = p[j]
            out.append(c)
    return out


class _StageGeom:
    """Planar-map data of a KMSW stage (missing edges are treated as ordinary edges)."""

    def __init__(self, st):
        D = 2 * len(st.E)
        phi = st.phi[:D]
        inv = [0] * D
        for d, q in enumerate(phi):
            inv[q] = d
        self.phi, self.inv, self.D = phi, inv, D
        self.sigma = [inv[d] ^ 1 for d in range(D)]
        self.vcyc = _perm_cycles(self.sigma)
        self.vid = [0] * D
        for i, c in enumerate(self.vcyc):
            for d in c:
                self.vid[d] = i
        self.ne = D // 2
        self.tail = [self.vid[2 * e] for e in range(self.ne)]
        self.head = [self.vid[2 * e + 1] for e in range(self.ne)]
        fc = _perm_cycles(phi)
        self.node = [0] * D
        for i, c in enumerate(fc):
            for d in c:
                self.node[d] = i
        self.outer = self.node[2 * st.UL[0]]
        self.adj = {}

    def rightmost_out(self, v):
        c = self.vcyc[v]
        outd = {d for d in c if d % 2 == 0}
        if not outd:
            return None
        if len(outd) == len(c):
            raise ValueError("all-outgoing vertex")
        starts = [d for d in outd if self.inv[d ^ 1] not in outd and self.phi[d ^ 1] not in outd] if False else \
                 [d for d in outd if (self.phi[d ^ 1]) not in outd]
        if len(starts) != 1:
            raise ValueError("outgoing darts not contiguous")
        return starts[0] >> 1

    def rightmost_path(self, v, limit=10 ** 6):
        path = []
        while True:
            e = self.rightmost_out(v)
            if e is None:
                return path
            path.append(e)
            v = self.head[e]
            if len(path) > limit:
                raise ValueError("long path")


def stage_region_count(st, j):
    """N' = number of edges in the closed region between the rightmost directed path from x'_0 = tail(lambda_j) and
    lambda_j followed by the rightmost directed path from x'_1 = head(lambda_j) (up to their coalescence)."""
    g = _StageGeom(st)
    lam = st.lam[j]
    x0, x1 = g.tail[lam], g.head[lam]
    P0 = g.rightmost_path(x0)
    if P0 and P0[0] == lam:
        return 1                  # lambda_j is the rightmost outgoing edge of x0: degenerate region {lambda_j}
    P1 = g.rightmost_path(x1)
    v0 = [x0] + [g.head[e] for e in P0]
    v1 = [x1] + [g.head[e] for e in P1]
    pos0 = {v: i for i, v in enumerate(v0)}
    jj = next((i for i, v in enumerate(v1) if v in pos0), None)
    if jj is None:
        return None
    i0 = pos0[v1[jj]]
    Bnd = set(P0[:i0]) | set(P1[:jj]) | {lam}
    # faces: region = component of the face on the RIGHT of lambda_j (left of dart 2*lam+1) not crossing Bnd edges
    seed = g.node[2 * lam + 1]
    if seed == g.outer:
        return len(Bnd)
    face_edges = {}
    for d in range(g.D):
        face_edges.setdefault(g.node[d], []).append(d)
    seen = {seed}
    stack = [seed]
    region_edges = set(Bnd)
    while stack:
        f = stack.pop()
        for d in face_edges[f]:
            e = d >> 1
            region_edges.add(e)
            if e in Bnd:
                continue
            f2 = g.node[d ^ 1]
            if f2 == g.outer:
                return -1          # region leaked to the external face: wrong seed side
            if f2 not in seen:
                seen.add(f2)
                stack.append(f2)
    return len(region_edges)


def check_lemma53_stage(trials=400, T=40, K=(0, 6, 30), seed=3, family="triangulation"):
    import os
    if BUSEMANN_REF not in sys.path:
        sys.path.insert(0, BUSEMANN_REF)
    import kmsw  # noqa
    rng = random.Random(seed)
    nu = nu_from_weights(FAMILIES[family])
    steps_all = list(nu.items())
    tot = ok = skipped = 0
    stab_bad = 0
    maxratio = 0.0
    eq = 0
    for _ in range(trials):
        n = 2 * T + max(K)
        walk = []
        for _ in range(n):
            u = rng.random()
            acc = 0.0
            for st_, p in steps_all:
                acc += p
                if u <= acc:
                    walk.append(st_)
                    break
            else:
                walk.append(steps_all[-1][0])
        L = [0]
        R = [0]
        for dl, dr in walk:
            L.append(L[-1] + dl)
            R.append(R[-1] + dr)
        j = T + rng.randrange(0, T // 2)
        # backward ladder time: first k>=1 with L(j-k) < L(j)
        tau = next((k for k in range(1, j + 1) if L[j - k] < L[j]), None)
        if tau is None:
            skipped += 1
            continue
        UR = R[j] - min(R[j - i] for i in range(0, tau))      # = -min_{k in [0,tau-1]} (R(j-k)-R(j)) ... see report
        bound = tau + UR
        counts = []
        for k in K:
            stages = kmsw.run_walk_stages(walk[:j + k], track=True)
            c = stage_region_count(stages[j + k], j)
            counts.append(c)
        if any(c is None or c < 0 for c in counts):
            skipped += 1
            continue
        tot += 1
        if max(counts) <= bound:
            ok += 1
        else:
            print("VIOLATION", counts, bound, tau, UR)
        if len(set(counts)) > 1:
            stab_bad += 1
        if counts[-1] == bound:
            eq += 1
        maxratio = max(maxratio, counts[-1] / bound)
    return tot, ok, skipped, stab_bad, maxratio, eq


def check_lemma53_stage_report():
    out = []
    for fam in ("triangulation", "mixed", "asym"):
        tot, ok, skipped, stab_bad, maxratio, eq = check_lemma53_stage(trials=800, T=30, family=fam)
        out.append("%s: %d windows tested (%d skipped): N' <= tau'+UR in %d; N' depends on the future (K=0,6,30 extra steps) in %d; "
                   "max N'/(tau'+UR) = %.3f; equality in %d" % (fam, tot, skipped, ok, stab_bad, maxratio, eq))
        assert ok == tot
    return out


# ---------------------------------------------------------------------------
# Appendix A
# ---------------------------------------------------------------------------
def Q_of(q, z):
    return sum(w * cmath.exp(1j * z * k) for k, w in q.items())


def check_appendix():
    out = []
    random.seed(13)
    # K_n identities and Re K_n >= 0
    def Kn(n, u):
        return n / 2 + sum((n - j) * u ** j for j in range(1, n))
    worst = 0.0
    minre = 1e9
    for n in range(1, 25):
        for _ in range(200):
            u = cmath.exp(1j * random.uniform(-PI, PI))
            lhs = 2 * Kn(n, u).real
            rhs = abs(sum(u ** r for r in range(n))) ** 2
            worst = max(worst, abs(lhs - rhs))
            r = random.random() ** 0.5
            w = r * cmath.exp(1j * random.uniform(-PI, PI))
            minre = min(minre, Kn(n, w).real)
            # identities (A.16)
            lhs1 = -(1 - w) ** 2 / w * Kn(n, w)
            assert abs(lhs1 - (1 - w ** n + n / 2 * (w - 1 / w))) < 1e-8 * (1 + abs(w) ** -2) * n * n
            lhs2 = -(1 - w) ** 2 / w * Kn(n, 1 / w) if abs(w) > 0.05 else None
            if lhs2 is not None:
                assert abs(lhs2 - (1 - w ** (-n) - n / 2 * (w - 1 / w))) < 1e-6 * (1 + abs(w) ** (-2 * n)) * n * n
    out.append("A.8: 2Re K_n(u) = |sum_{r<n} u^r|^2 on |u|=1 (max err %.1e); min Re K_n over |u|<1 samples = %.3e >= 0; "
               "-(1-u)^2/u K_n(u) = 1-u^n + (n/2)(u-1/u) and K_n(1/u) version: OK" % (worst, minre))
    assert minre > -1e-9
    # A.8 end-to-end for finite-support q with E X = 0 and both signs
    qs = [{-1: 0.6, 1: 0.2, 2: 0.2}, {-2: 0.2, -1: 0.3, 1: 0.3, 2: 0.2}, {-3: 0.1, -1: 0.2, 0: 0.1, 1: 0.3, 2: 0.2, 3: 0.1}]
    for q in qs:
        s = sum(q.values())
        mean = sum(k * w for k, w in q.items())
        if abs(s - 1) > 1e-12 or abs(mean) > 1e-12:
            # fix last example numerically: rescale positive part to get mean zero
            neg = sum(-k * w for k, w in q.items() if k < 0)
            pos = sum(k * w for k, w in q.items() if k > 0)
            q = {k: (w * neg / pos if k > 0 else w) for k, w in q.items()}
            t = sum(q.values())
            q = {k: w / t for k, w in q.items()}
            neg = sum(-k * w for k, w in q.items() if k < 0)
            pos = sum(k * w for k, w in q.items() if k > 0)
            # renormalising changes the mean: fall back to the first two examples only
        if abs(sum(k * w for k, w in q.items())) > 1e-9:
            continue
        mu = sum(k * w for k, w in q.items() if k > 0)
        def A(u):
            return sum(w * Kn(n, u) for n, w in q.items() if n >= 1)
        def B(v):
            return sum(w * Kn(-m, v) for m, w in q.items() if m <= -1)
        maxdev = 0.0
        minReM = 1e9
        for _ in range(500):
            r = random.uniform(0.05, 1.0)
            ang = random.uniform(-PI, PI)
            z = r * cmath.exp(1j * ang) * 0.3
            if z.imag <= 0:
                z = -z
            if z.imag <= 0:
                continue
            u = cmath.exp(1j * z)
            M = A(u) + B(1 / u)
            eps = 1 - Q_of(q, z)
            maxdev = max(maxdev, abs(eps - 4 * cmath.sin(z / 2) ** 2 * M))
            minReM = min(minReM, M.real)
        out.append("A.8 q=%s: |eps(z) - 4 sin^2(z/2) M(e^{iz})| <= %.1e, min Re M over samples (|z|<=0.3) = %.4f > 0"
                   % (q, maxdev, minReM))
        assert maxdev < 1e-10 and minReM > 0
        # (A.10) and bounded Im L_eps via the explicit formula (A.19)
        c1 = 1e9
        C2 = 0.0
        imr = [1e9, -1e9]
        for _ in range(4000):
            r = 10 ** random.uniform(-4, math.log10(0.25))
            z = r * cmath.exp(1j * random.uniform(1e-3, PI - 1e-3))
            u = cmath.exp(1j * z)
            M = A(u) + B(1 / u)
            eps = 1 - Q_of(q, z)
            phi = 4 * cmath.sin(z / 2) ** 2 / z ** 2
            L = 2 * cmath.log(z) + cmath.log(phi) + cmath.log(M)
            assert abs(cmath.exp(L) - eps) < 1e-9 * max(1, abs(eps))
            c1 = min(c1, abs(eps) / abs(z) ** 2)
            C2 = max(C2, abs(eps) / abs(z))
            imr[0], imr[1] = min(imr[0], L.imag), max(imr[1], L.imag)
        out.append("      e^{L_eps}=eps on 4000 points; |eps|/|z|^2 >= %.4f, |eps|/|z| <= %.4f, Im L_eps in [%.3f, %.3f]"
                   % (c1, C2, imr[0], imr[1]))
    # A.6: |sin(kt)| <= k sin t on (0,pi)
    bad = 0
    for k in range(1, 200):
        for i in range(1, 400):
            t = PI * i / 400
            if abs(math.sin(k * t)) > k * math.sin(t) + 1e-12:
                bad += 1
    assert bad == 0
    out.append("A.6: |sin(kt)| <= k sin t for k<200, t in (0,pi): OK (so Im eps >= 0 when E X = 0, X >= -1)")
    # A.6 failure outside (0, pi)?  t in (pi, 2pi): sin t < 0 -> claim is about Im eps >= 0 only on (0,pi)
    q = qs[0]
    imn = min((-sum(w * math.sin(k * t) for k, w in q.items()) for t in [PI * i / 500 for i in range(1, 500)]))
    imneg = min((-sum(w * math.sin(k * t) for k, w in q.items()) for t in [PI + PI * i / 500 for i in range(1, 500)]))
    out.append("      Im eps(t) min on (0,pi) = %.4f (>=0); on (pi,2pi) = %.4f (negative: the restriction to (0,pi) is necessary)"
               % (imn, imneg))
    assert imn > -1e-12 and imneg < 0
    # A.7: |eps(z)| >= c|z|^2 for X >= 0, q(0) < 1
    for q7 in ({1: 1.0}, {1: 0.5, 2: 0.5}, {0: 0.3, 3: 0.7}, {2: 0.4, 5: 0.6}):
        c = 1e9
        for _ in range(4000):
            r = 10 ** random.uniform(-4, -0.1)
            z = r * cmath.exp(1j * random.uniform(0, PI))
            c = min(c, abs(1 - Q_of(q7, z)) / abs(z) ** 2)
        out.append("A.7 q=%s: min |eps(z)|/|z|^2 over 4000 pts in closed half-disk (|z|<0.8) = %.4f > 0" % (q7, c))
        assert c > 0.01
    out.append("      A.7 holds for the singleton {1:1.0} as well (eps = 1-e^{iz}): the hypothesis 'support not a singleton' is not used")
    # A.5: Re eps(z) > 0 for Im z > 0 if X>=0, q(0)<1
    for _ in range(3000):
        z = complex(random.uniform(-9, 9), random.uniform(1e-6, 5))
        assert (1 - Q_of({0: 0.2, 1: 0.5, 4: 0.3}, z)).real > 0
    out.append("A.5: Re eps(z) > 0 on 3000 random points of the open upper half-plane (X>=0,q(0)<1): OK")
    # A.3: zeros of eps on real line subset of (2 pi/d) Z
    for q3, d in (({0: 0.5, 2: 0.5}, 2), ({1: 0.3, 4: 0.7}, 3), ({-1: 0.5, 2: 0.5}, 3), ({5: 0.4, 7: 0.3, 11: 0.3}, 1)):
        zeros = []
        N = 20000
        T = 4 * PI
        prev = None
        for i in range(0, N + 1):
            t = T * i / N
            v = abs(1 - Q_of(q3, t))
            if prev is not None and v < 1e-2 and prev >= 1e-2:
                pass
            prev = v
        # direct: eps(t)=0 iff all e^{itk}=1 for k in supp; test candidate points 2 pi m / d and check nearby minima
        ok = True
        ks = list(q3)
        for m in range(0, 9):
            t = 2 * PI * m / d
            val = abs(1 - Q_of(q3, t))
            # at t = 2 pi m/d: Q(t) = e^{i t k0} * (...) ; eps = 0 iff t k0 in 2piZ for k0 in supp
            zeros.append(val < 1e-12)
        # minimal |eps| away from the lattice must be positive
        mn = min(abs(1 - Q_of(q3, T * i / 4000)) for i in range(1, 4000)
                 if min(abs(T * i / 4000 - 2 * PI * m / d) for m in range(0, 20)) > 0.05)
        out.append("A.3 supp=%s, span d=%d: zeros among 2 pi m/d (m<9): %s ; min |eps| away from lattice (dist>0.05) = %.4f > 0"
                   % (sorted(q3), d, zeros, mn))
        assert mn > 1e-4
    # A.2: |Q(t)-1| <= C' |t|^alpha for q(k) = k^-a - (k+1)^-a, k >= 1 (tail sum_{k>=n} q = n^-a exactly)
    for al in (0.5, 0.7):
        K = 300000
        qk = [(k ** -al) - ((k + 1) ** -al) for k in range(1, K)]
        rat = []
        for t in (1e-1, 3e-2, 1e-2, 3e-3):
            ssum = sum(w * (cmath.exp(1j * t * k) - 1) for k, w in zip(range(1, K), qk))
            rat.append(abs(ssum) / t ** al)
        out.append("A.2 alpha=%.1f, tail P(X>=n)=n^-alpha: |Q(t)-1|/|t|^alpha at t=1e-1,3e-2,1e-2,3e-3 = %s (bounded)"
                   % (al, ", ".join("%.4f" % r for r in rat)))
        assert max(rat) < 3
    # A.4 trivial; A.1 trivial (uniform convergence) -- not tested
    return out


GROUPS = {
    "algebra": check_algebra,
    "lemma51": check_lemma51,
    "prop52": check_prop52,
    "tauberian": check_tauberian,
    "prop57": check_prop57,
    "lemma53": check_lemma53,
    "lemma53finite": check_lemma53_finite,
    "lemma53stage": check_lemma53_stage_report,
    "appendix": check_appendix,
}


def selftest(groups):
    if not groups or "all" in groups:
        groups = list(GROUPS)
    for g in groups:
        print("== %s" % g)
        for line in GROUPS[g]():
            print("  " + line)
    print("SELFTEST OK")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        selftest(sys.argv[2:])
    else:
        print(__doc__)
