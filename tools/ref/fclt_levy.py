#!/usr/bin/env python3
"""Reference checks for the Theorem 1.6 (heavy-tailed FCLT) design: skewness and constants bookkeeping.

Pure standard library.  Run:  python3 -I tools/ref/fclt_levy.py selftest [group ...]
Groups: gamma_phase, kappa, charfun, skew, glue, all (default).

Conventions (review/plans/fclt-design.md):
  * A real random variable Z has regularly varying two-sided tails
        P(Z > x) ~ Cp x^-alpha,   P(Z < -x) ~ Cm x^-alpha      (alpha in (0,1) u (1,2); E Z = 0 if alpha > 1).
  * J(alpha) = int_0^oo (e^{iy} - 1 - i y 1_{alpha>1}) y^{-alpha-1} dy.   Claim: J = -Gamma(1-alpha)/alpha * e^{-i pi alpha/2}.
  * Levy-form exponent: for u >= 0   psi(u) = kappa u^alpha,  kappa = -alpha (Cp J + Cm conj J);  psi(-u) = conj psi(u).
    Claim: kappa = c (1 - i beta tan(pi alpha/2)),  c = Gamma(1-alpha) cos(pi alpha/2) (Cp + Cm),  beta = (Cp - Cm)/(Cp + Cm).
  * Footnote 8 (skewness): E N^+_u / (E N^+_u + E N^-_u) = (1+beta)/2, i.e. beta = (Cp - Cm)/(Cp + Cm).
  * char. function of the increment: E e^{iuZ} = 1 - psi(u) + o(|u|^alpha).
"""
import cmath
import math
import sys

PI = math.pi


# ---------------------------------------------------------------------------
# J(alpha) by Simpson on [0, 1] (Taylor-regularised near 0) and [1, Y] plus an asymptotic tail
# ---------------------------------------------------------------------------
def _integrand(y, alpha):
    comp = 1j * y if alpha > 1 else 0.0
    return (cmath.exp(1j * y) - 1 - comp) * y ** (-alpha - 1)


def J_numeric(alpha, Y=400.0, n_small=4000, n_big=400000):
    # [0, 1]: use substitution y = s^m to tame y^{-alpha-1} (integrand ~ y^{1-alpha} or y^{1-alpha}...)
    # on (0,1) the integrand is O(y^{-alpha}) (alpha<1) or O(y^{1-alpha}) (alpha>1): integrable.
    # exact small-y part: integrate the Taylor series termwise up to order 40.
    total = 0j
    # Taylor of e^{iy}-1-i y a:  sum_{m>=1 (or 2)} (iy)^m / m!
    start = 2 if alpha > 1 else 1
    fact = math.factorial(start)
    for m in range(start, 45):
        fact = math.factorial(m)
        total += (1j) ** m / fact / (m - alpha)  # int_0^1 y^{m-alpha-1} dy = 1/(m-alpha)
    # [1, Y] Simpson
    h = (Y - 1.0) / n_big
    s = _integrand(1.0, alpha) + _integrand(Y, alpha)
    for k in range(1, n_big):
        y = 1.0 + k * h
        s += (4 if k % 2 else 2) * _integrand(y, alpha)
    total += s * h / 3
    # tail [Y, oo): int e^{iy} y^{-b} dy (b = alpha+1) -- integrate by parts 6 times; the -1 and -iy parts exactly.
    b = alpha + 1
    tail = 0j
    # int_Y^oo e^{iy} y^{-b} dy = e^{iY} sum_{j>=0} (-1)^{j+1}... use repeated parts: = -e^{iY} sum_j (b)_j / (i^{j+1}) ... compute directly
    # d/dy e^{iy} = i e^{iy}: int e^{iy} g = [e^{iy} g / i] - int e^{iy} g'/i
    g = Y ** (-b)
    coef = 1.0
    cur = 0j
    gg = g
    sign = 1.0
    term_power = b
    for j in range(8):
        # contribution  - e^{iY} gg / i^{j+1} with gg = (-1)^j (b)_j Y^{-b-j}
        cur += -cmath.exp(1j * Y) * gg / (1j) ** (j + 1)
        gg = -gg * (b + j) / Y
    tail += cur
    tail += -(Y ** (-alpha)) / alpha  # int_Y^oo (-1) y^{-alpha-1} dy = -Y^{-alpha}/alpha
    if alpha > 1:
        tail += -1j * (Y ** (1 - alpha)) / (alpha - 1)  # int_Y^oo (-i y) y^{-alpha-1} dy = -i Y^{1-alpha}/(alpha-1)
    return total + tail


def J_closed(alpha):
    return -math.gamma(1 - alpha) / alpha * cmath.exp(-1j * PI * alpha / 2)


def kappa_levy(alpha, Cp, Cm, J):
    return -alpha * (Cp * J + Cm * J.conjugate())


def kappa_closed(alpha, Cp, Cm):
    c = math.gamma(1 - alpha) * math.cos(PI * alpha / 2) * (Cp + Cm)
    beta = (Cp - Cm) / (Cp + Cm)
    return c * (1 - 1j * beta * math.tan(PI * alpha / 2)), c, beta


# ---------------------------------------------------------------------------
# characteristic function of an explicit lattice law with exact power tails
# ---------------------------------------------------------------------------
def charfun_pareto(alpha, Cp, Cm, t, K=1_500_000):
    """Z in Z\\{0} u {0}: P(Z = k) = Cp (k^-a - (k+1)^-a), P(Z = -k) = Cm (...) (k >= 1).
    Returns (phi(t) for Z - mean if alpha>1 else Z, mean)."""
    s = 0j
    mean = 0.0
    prev = 1.0
    for k in range(1, K + 1):
        nxt = (k + 1) ** (-alpha)
        w = prev - nxt
        prev = nxt
        if alpha > 1:
            mean += (Cp - Cm) * k * w
        s += w * (Cp * (cmath.exp(1j * t * k) - 1) + Cm * (cmath.exp(-1j * t * k) - 1))
    # remaining mass beyond K contributes -(Cp+Cm) K^-alpha-ish (oscillatory part negligible)
    s += -(Cp + Cm) * (K + 1) ** (-alpha)
    if alpha > 1:
        # E Z over the remainder is O(K^{1-alpha}); add its integral estimate
        mean += (Cp - Cm) * (K + 1) ** (1 - alpha) * alpha / (alpha - 1) / 1.0
        phi = (1 + s) * cmath.exp(-1j * t * mean)
    else:
        phi = 1 + s
    return phi, mean


# ---------------------------------------------------------------------------
# tests
# ---------------------------------------------------------------------------
def test_gamma_phase():
    worst = 0.0
    for a in (0.55, 0.7, 0.9, 1.1, 1.25, 1.45):
        num = J_numeric(a)
        cl = J_closed(a)
        err = abs(num - cl)
        worst = max(worst, err)
        print(f"  alpha={a:5.2f}  J_num={num:.6f}  J_closed={cl:.6f}  err={err:.2e}")
        assert err < 2e-4, (a, num, cl)
    return worst


def test_kappa():
    for a in (0.55, 0.7, 0.9, 1.1, 1.25, 1.45):
        J = J_closed(a)
        for (Cp, Cm) in ((0.0, 1.0), (1.0, 0.0), (0.3, 0.7), (2.0, 0.5)):
            kl = kappa_levy(a, Cp, Cm, J)
            kc, c, beta = kappa_closed(a, Cp, Cm)
            assert abs(kl - kc) < 1e-12, (a, Cp, Cm, kl, kc)
            assert c > 0
            assert kl.real > 0, "Re kappa > 0 (proper exponent)"
    print("  kappa (Levy form) = c (1 - i beta tan(pi a/2)), c > 0: ok for 6 alphas x 4 tail pairs")
    # negative subordinator: Cp = 0  =>  beta = -1;  spectrally positive: Cm = 0 => beta = +1
    for a in (0.6, 0.8):
        kc, c, beta = kappa_closed(a, 0.0, 1.0)
        assert beta == -1.0 and kc.imag > 0  # 1 + i tan(pi a/2) with tan > 0
    for a in (1.2, 1.4):
        kc, c, beta = kappa_closed(a, 1.0, 0.0)
        assert beta == 1.0 and kc.imag > 0  # 1 - i tan(pi a/2), tan < 0
    print("  LDP right half: beta=-1, Im kappa>0 (exponent 1 + i tan); SDP right half: beta=+1, Im kappa>0 (1 - i tan, tan<0): ok")


def aitken(x0, x1, x2):
    d1, d2 = x1 - x0, x2 - x1
    den = d2 - d1
    if abs(den) < 1e-15:
        return x2
    return x2 - d2 * d2 / den


def test_charfun():
    """E e^{itZ} = 1 - kappa t^alpha + o(t^alpha) for lattice laws with exact power tails.  The lattice law has a
    relative error of order t^{min(1-alpha, alpha-1+..)} (slow), so we check monotone convergence and an Aitken
    extrapolation (t = 0.01, 0.005, 0.0025) against the Levy-form kappa."""
    cases = [(0.7, 0.0, 0.4), (0.7, 0.25, 0.25), (0.6, 0.1, 0.3), (1.3, 0.35, 0.0), (1.3, 0.15, 0.3), (1.45, 0.05, 0.2)]
    for (a, Cp, Cm) in cases:
        J = J_closed(a)
        kap = kappa_levy(a, Cp, Cm, J)
        ests = []
        for t in (0.01, 0.005, 0.0025):
            phi, mean = charfun_pareto(a, Cp, Cm, t)
            ests.append((1 - phi) / t ** a)
        ext = complex(aitken(ests[0].real, ests[1].real, ests[2].real),
                      aitken(ests[0].imag, ests[1].imag, ests[2].imag))
        rel = abs(ext - kap) / abs(kap)
        raw = abs(ests[2] - kap) / abs(kap)
        print(f"  alpha={a} Cp={Cp} Cm={Cm}: kappa={kap:.5f}; est(t=.0025)={ests[2]:.5f} (rel {raw:.3f}); "
              f"Aitken={ext:.5f} (rel {rel:.4f})")
        assert rel < 0.02, (a, Cp, Cm, ext, kap)
        assert raw < abs(ests[0] - kap) / abs(kap) + 1e-9  # converging


def sk_from_rho(rho):
    return (1 + 2 * rho) / (1 - 2 * rho)


def test_skew():
    for gam in (0.2, 0.7, 1.0, 1.3, 1.41):
        rho = -math.cos(gam ** 2 * PI / 4)
        dL, dS = 2 - gam ** 2 / 2, 2 + gam ** 2 / 2
        assert -1 < rho < 0
        assert 0.5 < dL / 2 < 1 and 1 < dS / 2 < 1.5
        skL, skS = sk_from_rho(rho), -sk_from_rho(rho)
        sigma, nu1 = 1.0, 0.3  # sigma_L sigma_R and nu(1,-1): arbitrary positives (cancel in the ratio)
        # (1.17): LDP left half tails of X(0)-X(-1): c+ = cL s/(2 nu), c- = -rho cL s/nu
        cL = 2.0
        cp, cm = cL * sigma / (2 * nu1), -rho * cL * sigma / nu1
        assert abs((cp - cm) / (cp + cm) - skL) < 1e-12
        # (1.21): SDP: c+ = -rho cS s/nu, c- = cS s/(2 nu)
        cS = 1.7
        cp2, cm2 = -rho * cS * sigma / nu1, cS * sigma / (2 * nu1)
        assert abs((cp2 - cm2) / (cp2 + cm2) - skS) < 1e-12
        # the reversed half Z(s) = X(-s) has jump counts swapped: beta(Z) = (cm - cp)/(cm + cp) = -sk
        assert abs((cm - cp) / (cm + cp) - (-skL)) < 1e-12
        assert abs((cm2 - cp2) / (cm2 + cp2) - (-skS)) < 1e-12
        assert -1 < -skL < 1 and -1 < -skS < 1
        # arccos inversion used by Weights.gamma:  gamma^2 = (4/pi) arccos(-rho)
        assert abs(math.sqrt(4 / PI * math.acos(-rho)) - gam) < 1e-12
    print("  sk_L, sk_S, reversed-half beta = -sk, and gamma = sqrt((4/pi) arccos(-rho)): ok for 5 values of gamma")
    # ranges of the half-law parameters
    lo, hi = sk_from_rho(-1.0), sk_from_rho(0.0)
    print(f"  sk_L ranges over ({lo:.4f}, {hi:.4f}) for rho in (-1,0): beta_left = -sk_L in ({-hi:.4f}, {-lo:.4f}) subset (-1,1)")


def test_glue():
    """The whole-line floor path vs the glue of the two half paths (left-limit reversal) differs for t < 0
    by the constant K^{-1/alpha} * (-xi_0) when the left half uses (-xi_{-1}, -xi_{-2}, ...)."""
    import random
    random.seed(7)
    alpha = 0.8
    K = 7
    xi = {j: random.randint(-5, 5) for j in range(-60, 61)}

    def X(m):  # X(0) = 0, X(m) - X(m-1) = xi_m
        if m >= 0:
            return sum(xi[j] for j in range(1, m + 1))
        return -sum(xi[j] for j in range(m + 1, 1))

    def f(t):
        return K ** (-1 / alpha) * X(math.floor(K * t))

    zeta_R = [xi[j + 1] for j in range(0, 55)]
    zeta_L = [-xi[-(j + 1)] for j in range(0, 55)]

    def half(zeta, s):  # right-continuous path  K^{-1/a} sum_{j < floor(K s)} zeta_j
        return K ** (-1 / alpha) * sum(zeta[: math.floor(K * s)])

    def half_left(zeta, s):  # left limit at s > 0:  sum_{j < ceil(K s) - 1}
        return K ** (-1 / alpha) * sum(zeta[: math.ceil(K * s) - 1])

    for t in [i / 13 for i in range(-80, 81)]:
        glue = half(zeta_R, t) if t >= 0 else half_left(zeta_L, -t)
        diff = f(t) - glue
        want = 0.0 if t >= 0 else K ** (-1 / alpha) * (-xi[0])
        assert abs(diff - want) < 1e-9, (t, diff, want)
    print("  floor path - glue(P+, P-) = 0 for t >= 0 and = -K^{-1/alpha} xi_0 for t < 0 (all 161 sample times): ok")


GROUPS = {"gamma_phase": test_gamma_phase, "kappa": test_kappa, "charfun": test_charfun, "skew": test_skew, "glue": test_glue}


def selftest(names):
    names = names or list(GROUPS)
    if "all" in names:
        names = list(GROUPS)
    for n in names:
        print(f"[{n}]")
        GROUPS[n]()
    print("fclt_levy selftest: all requested groups passed")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        selftest(sys.argv[2:])
    else:
        print(__doc__)
