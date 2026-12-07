#!/usr/bin/env python3
"""Monte Carlo check of the functional equation of Proposition 4.3 (its un-divided, probability-mass form).

    P(X(1)-Y(1) = k) = 1{k=0} nu(1,-1) + sum_{i,j>=0} nu(-i,j) P( X'(j+1) - Y'(i+1) = k ),         (*)
    with X', Y' independent, X' having i.i.d. increments of law g = law(X(1)-X(0)), Y' i.i.d. increments of law
    h = law(Y(1)-Y(0)).    (Summing (*) against e^{itk} gives G Hbar = sum nu(-i,j) G^{j+1} Hbar^{i+1} + nu(1,-1),
    i.e. (4.6) after division; for LDP take the same identity, it is the complex conjugate of (4.5).)

Method.  Simulate the KMSW map (Def 3.3) of a long walk (a *finite-window* approximation of M_{0,infty}),
treat the upper-right missing edges as real edges and drop the lower-left missing edges, take as 'infinity'
the east tip T (terminal vertex of the lower-right boundary), and compute
    X(1)-X(0) ~ XDP(x1,T) - XDP(x0,T),   Y(1)-Y(0) ~ XDP(y1,T) - XDP(x0,T),   X(1)-Y(1) ~ XDP(x1,T) - XDP(y1,T)
where x0, x1 = tail, head of the root edge, and y1 = head of the leftmost outgoing edge of x0 (leftmost = the dart
d with phi^{-1}(d) forward).  Window: run until tau = inf{n: L(n)<0}, then `extra` further steps; samples with
tau > taumax are discarded (bias O(taumax^{-1/2})).

The light KMSW below is a mutable re-implementation of /home/ewain/bipolar-busemann/tools/ref/kmsw.py (Stage.step);
`selftest` checks that it produces the identical dart permutation phi as that file on random walks (the reference
file is imported *by path*, it is not copied).

Usage:  python3 -I tools/ref/prop43_mc.py selftest
        python3 -I tools/ref/prop43_mc.py mc LAW XDP N [extra] [taumax] [jobs]      LAW in {tri, unif, sch}; XDP in {ldp, sdp}
"""
from __future__ import annotations
import cmath
import importlib.util
import math
import multiprocessing as mp
import random
import sys
from collections import Counter, deque

REF = "/home/ewain/bipolar-busemann/tools/ref/kmsw.py"


# ---------------------------------------------------------------------------------------------
# step laws
# ---------------------------------------------------------------------------------------------
def law_tri():
    return {(1, -1): 1 / 3, (-1, 0): 1 / 3, (0, 1): 1 / 3}


def law_sch(ymax=40):
    """Schnyder weights (1.24): nu(1,-1)=1/2, nu(-1,y)=2^{-y-2}; rho=-1/sqrt 2, gamma=1."""
    d = {(1, -1): 0.5}
    for y in range(ymax + 1):
        d[(-1, y)] = 2.0 ** (-y - 2)
    tot = sum(d.values())
    return {k: v / tot for k, v in d.items()}


def law_unif(xmax=12):
    d = {(1, -1): 0.5}
    for x in range(xmax + 1):
        for y in range(xmax + 1):
            d[(-x, y)] = 2.0 ** (-x - y - 3)
    tot = sum(d.values())
    return {k: v / tot for k, v in d.items()}


def sampler(law):
    items = sorted(law.items())
    cum = []
    s = 0.0
    for k, p in items:
        s += p
        cum.append((s, k))
    last = cum[-1][1]

    def draw(rng):
        u = rng.random() * s
        lo, hi = 0, len(cum) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if cum[mid][0] < u:
                lo = mid + 1
            else:
                hi = mid
        return cum[lo][1]
    return draw


# ---------------------------------------------------------------------------------------------
# light KMSW
# ---------------------------------------------------------------------------------------------
class Light:
    def __init__(self):
        self.Et = [0]
        self.Eh = [1]
        self.Emiss = [False]
        self.nv = 2
        self.UL = [0]
        self.UR = deque()
        self.LR = [0]
        self.LL = []
        self.faces = []
        self.L = 0
        self.tau = None
        self.xm1 = None
        self.t = 0

    def step(self, s):
        Et, Eh, Em = self.Et, self.Eh, self.Emiss
        self.t += 1
        if s == (1, -1):
            if self.UR:
                e = self.UR.popleft()
                Em[e] = False
                self.UL.append(e)
            else:
                e = len(Et)
                Et.append(Eh[self.UL[-1]])
                Eh.append(self.nv)
                Em.append(False)
                self.nv += 1
                self.UL.append(e)
                self.LR.append(e)
            self.L += 1
            return
        x, y = -s[0], s[1]
        UL = self.UL
        k = len(UL)
        sU = min(k - 1, x)
        m = x - sU
        consumed = UL[k - 1 - sU:]
        Told = Eh[UL[-1]]
        nedges = []
        if m == 0:
            sf = Et[consumed[0]]
        else:
            u_old = Et[consumed[0]]
            chain = [self.nv + i for i in range(m)] + [u_old]
            self.nv += m
            for i in range(1, m + 1):
                nedges.append(len(Et))
                Et.append(chain[i - 1]); Eh.append(chain[i]); Em.append(True)
            sf = chain[0]
        ls = [sf] + [self.nv + i for i in range(y)] + [Told]
        self.nv += y
        lam = len(Et)
        Et.append(ls[0]); Eh.append(ls[1]); Em.append(False)
        medges = []
        for i in range(1, y + 1):
            medges.append(len(Et))
            Et.append(ls[i]); Eh.append(ls[i + 1]); Em.append(True)
        del UL[k - 1 - sU:]
        UL.append(lam)
        self.UR.extendleft(reversed(medges))
        self.LL = nedges + self.LL
        cyc = [2 * e for e in nedges] + [2 * e for e in consumed] + [2 * e + 1 for e in reversed(medges)] + [2 * lam + 1]
        self.faces.append(cyc)
        self.L -= x
        if self.tau is None and self.L < 0:
            self.tau = self.t
            self.xm1 = Et[nedges[0]]  # x_{-1} = source of the face created at time tau

    def phi(self):
        D = 2 * len(self.Et)
        phi = [0] * D
        for cyc in self.faces:
            n = len(cyc)
            for i, d in enumerate(cyc):
                phi[d] = cyc[(i + 1) % n]
        outer = [2 * e for e in self.UL] + [2 * e for e in self.UR] + [2 * e + 1 for e in reversed(self.LR)] + \
                [2 * e + 1 for e in reversed(self.LL)]
        n = len(outer)
        for i, d in enumerate(outer):
            phi[d] = outer[(i + 1) % n]
        return phi


def xdp_to_tip(M, kind):
    """XDP(u, T) for all vertices u; edges = all except lower-left missing edges; T = head of last LR edge."""
    nv = M.nv
    LLset = set(M.LL)
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for e in range(len(M.Et)):
        if e in LLset:
            continue
        out[M.Et[e]].append(M.Eh[e])
        indeg[M.Eh[e]] += 1
    T = M.Eh[M.LR[-1]]
    order = []
    stack = [v for v in range(nv) if indeg[v] == 0]
    while stack:
        v = stack.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    assert len(order) == nv, "orientation not acyclic"
    NEG = None
    d = [NEG] * nv
    d[T] = 0
    better = max if kind == "ldp" else min
    for v in reversed(order):
        if v == T:
            continue
        best = None
        for w in out[v]:
            if d[w] is None:
                continue
            c = d[w] + 1
            best = c if best is None else better(best, c)
        d[v] = best
    return d, T


def leftmost_out_head(M, phi, v):
    """Head of the leftmost outgoing edge of vertex v: forward dart d with tail v and phi^{-1}(d) forward."""
    inv = [0] * len(phi)
    for a, b in enumerate(phi):
        inv[b] = a
    cands = [e for e in range(len(M.Et)) if M.Et[e] == v and inv[2 * e] % 2 == 0]
    assert len(cands) == 1, cands
    return M.Eh[cands[0]]


def sample(args):
    seed, law_name, kind, extra, taumax = args
    rng = random.Random(seed)
    law = {"tri": law_tri, "unif": law_unif, "sch": law_sch}[law_name]()
    draw = sampler(law)
    while True:
        M = Light()
        n_after = 0
        ok = True
        while True:
            M.step(draw(rng))
            if M.tau is None:
                if M.t > taumax:
                    ok = False
                    break
            else:
                n_after += 1
                if n_after >= extra:
                    break
        if not ok:
            return None
        phi = M.phi()
        y1 = leftmost_out_head(M, phi, 0)
        d, T = xdp_to_tip(M, kind)
        x0, x1 = 0, 1
        if d[x0] is None or d[x1] is None or d[y1] is None:
            return None
        f = None if d[M.xm1] is None else d[x0] - d[M.xm1]   # X(0) - X(-1)
        return (d[x1] - d[x0], d[y1] - d[x0], d[x1] - d[y1], M.t, f)


# ---------------------------------------------------------------------------------------------
TCAP = 300  # supports are truncated to |k| <= TCAP when convolving (error ~ TCAP^{-7/3}, see report)


def conv(p, q):
    r = Counter()
    for a, pa in p.items():
        for b, qb in q.items():
            s = a + b
            if -TCAP <= s <= TCAP:
                r[s] += pa * qb
    return r


def cut(p, tol=1e-12):
    return Counter({k: v for k, v in p.items() if v > tol and -TCAP <= k <= TCAP})


def pmf(xs):
    c = Counter(xs)
    n = len(xs)
    return Counter({k: v / n for k, v in c.items()})


def power(p, n):
    r = Counter({0: 1.0})
    for _ in range(n):
        r = cut(conv(r, p))
    return r


def rhs_pmf(law, g, h, shift_i=1, shift_j=1, with_delta=True):
    """sum_{i,j>=0} nu(-i,j) P(X(j+shift_j)-Y(i+shift_i)=k) + 1{k=0} nu(1,-1)."""
    hneg = Counter({-k: v for k, v in h.items()})
    R = Counter()
    if with_delta:
        R[0] += law[(1, -1)]
    cacheG, cacheH = {}, {}
    for (dl, dr), p in law.items():
        if (dl, dr) == (1, -1):
            continue
        i, j = -dl, dr
        a, b = j + shift_j, i + shift_i
        if a not in cacheG:
            cacheG[a] = power(g, a)
        if b not in cacheH:
            cacheH[b] = power(hneg, b)
        for k, v in cut(conv(cacheG[a], cacheH[b])).items():
            R[k] += p * v
    return R


def cor48_pmf(law, g, h, da=0, db=0):
    """Mixture of Cor 4.8:  sum_{i>=k>=1,j>=0} nu(-i,j)/nu(1,-1) * Law(-Y(i+1-k+da) + X(j+1+db)), X,Y independent.
    (da, db) != (0,0) gives deliberately wrong variants."""
    c = law[(1, -1)]
    hneg = Counter({-k: v for k, v in h.items()})
    cacheH, cacheG, R = {}, {}, Counter()
    for (dl, dr), p in law.items():
        if dl <= -1 and dr >= 0:
            i, j = -dl, dr
            for k in range(1, i + 1):
                a, b = i + 1 - k + da, j + 1 + db
                if a not in cacheH:
                    cacheH[a] = power(hneg, a)
                if b not in cacheG:
                    cacheG[b] = power(g, b)
                for kk, v in cut(conv(cacheH[a], cacheG[b])).items():
                    R[kk] += (p / c) * v
    return R


def tv(p, q, K):
    ks = range(-K, K + 1)
    return 0.5 * sum(abs(p.get(k, 0) - q.get(k, 0)) for k in ks)


def charfn(xs, t):
    return sum(cmath.exp(1j * t * x) for x in xs) / len(xs)


def run_mc(law_name, kind, N, extra, taumax, jobs):
    law = {"tri": law_tri, "unif": law_unif, "sch": law_sch}[law_name]()
    args = [(1000003 * s + 17, law_name, kind, extra, taumax) for s in range(N)]
    with mp.Pool(jobs) as pool:
        res = pool.map(sample, args, chunksize=max(1, N // (jobs * 20)))
    res = [r for r in res if r is not None]
    Ns = len(res)
    Xs = [r[0] for r in res]
    Ys = [r[1] for r in res]
    Ds = [r[2] for r in res]
    print(f"{law_name} {kind}: {Ns}/{N} samples kept (tau<={taumax}, extra={extra}); mean window {sum(r[3] for r in res)/Ns:.0f}")
    sgn = -1 if kind == "ldp" else 1
    viol = sum(1 for x in Xs if (x > -1 if kind == "ldp" else x < -1))
    print(f"  bound (iii) X(1)-X(0) {'<= -1' if kind=='ldp' else '>= -1'}: violations {viol}; "
          f"same for Y(1)-Y(0): {sum(1 for y in Ys if (y > -1 if kind=='ldp' else y < -1))}")
    Fs = [r[4] for r in res if r[4] is not None]
    if Fs:  # tails of X(0)-X(-1): (1.15)-(1.16) / (1.19)-(1.20); predicted ratio c+/c- = sigma_L sigma_R/2 : -rho sigma_L sigma_R (LDP) or reverse (SDP)
        EL2 = sum(s[0] ** 2 * p for s, p in law.items()); ER2 = sum(s[1] ** 2 * p for s, p in law.items())
        ELR = sum(s[0] * s[1] * p for s, p in law.items()); rho = ELR / math.sqrt(EL2 * ER2)
        pred = (0.5 / (-rho)) if kind == "ldp" else ((-rho) / 0.5)
        print(f"  X(0)-X(-1) tails (n={len(Fs)}): predicted c+/c- = {pred:.4f}  (rho={rho:.4f})")
        for k in (4, 8, 16, 32, 64):
            up = sum(1 for v in Fs if v > k) / len(Fs); dn = sum(1 for v in Fs if v < -k) / len(Fs)
            print(f"    k={k:3d}: P(F>k)={up:.5f}  P(F<-k)={dn:.5f}  ratio={up/dn if dn>0 else float('nan'):.3f}")
    g, h, d = pmf(Xs), pmf(Ys), pmf(Ds)
    g = Counter({k: v for k, v in g.items() if -TCAP <= k <= TCAP})
    h = Counter({k: v for k, v in h.items() if -TCAP <= k <= TCAP})
    K = 15
    mean = lambda v: sum(v) / len(v)
    print(f"  sample means  E[X(1)-X(0)] = {mean(Xs):+.3f}   E[Y(1)-Y(0)] = {mean(Ys):+.3f}   (SDP: should be 0 up to heavy-tail noise; LDP: -infinity)")
    sg = -1 if kind == "ldp" else 1
    def tail(vs, k):
        return sum(1 for v in vs if sg * v >= k) / len(vs)
    ks = (4, 16, 64)
    for nm, vs in (("X", Xs), ("Y", Ys)):
        tl = [tail(vs, k) for k in ks]
        sl = [math.log(max(tl[a + 1], 1e-12) / max(tl[a], 1e-12)) / math.log(ks[a + 1] / ks[a]) for a in range(2)]
        print(f"  tail P({'-' if sg==-1 else ''}{nm}>={ks}) = {[round(t,5) for t in tl]}  log-log slopes {[round(x,3) for x in sl]}")
    print("  empirical g (first values):", {k: round(g.get(k, 0), 4) for k in range(-6, 4)})
    print("  empirical h (first values):", {k: round(h.get(k, 0), 4) for k in range(-6, 4)})
    # independence of X(1)-X(0) and Y(1)-Y(0) (Prop 4.2 (v)) : TV between joint and product on small box
    joint = Counter(zip(Xs, Ys))
    tvj = 0.5 * sum(abs(joint.get((a, b), 0) / Ns - g.get(a, 0) * h.get(b, 0)) for a in range(-12, 8) for b in range(-12, 8))
    print(f"  TV(joint(X,Y), g x h) on [-12,7]^2 = {tvj:.4f}   (sampling noise ~ {math.sqrt(400 / Ns):.3f}*0.5)")
    if Fs:
        pf = Counter({k: v for k, v in pmf(Fs).items() if -TCAP <= k <= TCAP})
        C48 = cor48_pmf(law, g, h)
        print(f"  Cor 4.8: TV( law(X(0)-X(-1)), mixture ) on |k|<={K} = {tv(pf, C48, K):.4f};  wrong variants: "
              f"a->a-1: {tv(pf, cor48_pmf(law, g, h, -1, 0), K):.4f}, b->b+1: {tv(pf, cor48_pmf(law, g, h, 0, 1), K):.4f}")
    R = rhs_pmf(law, g, h)
    print(f"  TV( law(X(1)-Y(1)), RHS of (*) ) on |k|<={K} = {tv(d, R, K):.4f}")
    # alternatives that should fail
    alts = {
        "shift (i,j)->(i,j) (Y(i), X(j))": rhs_pmf(law, g, h, 0, 0),
        "no delta term": rhs_pmf(law, g, h, 1, 1, with_delta=False),
        "swap roles i<->j": None,
    }
    for name, A in alts.items():
        if A is not None:
            print(f"  TV with wrong variant [{name}] = {tv(d, A, K):.4f}")
    # char-function form at a few t
    for t in (0.3, 0.7, 1.5, 2.5):
        G = charfn(Xs, t)
        Hb = charfn([-y for y in Ys], t)
        lhs = G * Hb
        rhs = law[(1, -1)] + sum(p * G ** (dr + 1) * Hb ** (-dl + 1) for (dl, dr), p in law.items() if (dl, dr) != (1, -1))
        print(f"  t={t}: |G Hbar - (nu(1,-1) + sum nu G^(j+1) Hbar^(i+1))| = {abs(lhs - rhs):.4f}   |G Hbar|={abs(lhs):.3f}")
    return g, h, d, R


# ---------------------------------------------------------------------------------------------
def selftest():
    spec = importlib.util.spec_from_file_location("kmsw_ref", REF)
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    rng = random.Random(5)
    law = law_unif(3)
    draw = sampler(law)
    for trial in range(40):
        n = rng.randint(1, 60)
        steps = [draw(rng) for _ in range(n)]
        st = ref.run_walk(steps, track=True)
        M = Light()
        for s in steps:
            M.step(s)
        assert M.phi() == list(st.phi), (trial, steps)
        assert tuple(M.UL) == st.UL and tuple(M.UR) == st.UR and tuple(M.LR) == st.LR and tuple(M.LL) == st.LL
        assert M.Et == [e[0] for e in st.E] and M.Eh == [e[1] for e in st.E]
    # leftmost-outgoing uniqueness and sanity on triangulation samples; acyclicity
    d = law_tri()
    draw = sampler(d)
    for trial in range(50):
        M = Light()
        for _ in range(rng.randint(5, 200)):
            M.step(draw(rng))
        phi = M.phi()
        # every vertex with an outgoing edge has exactly one leftmost outgoing dart
        inv = [0] * len(phi)
        for a, b in enumerate(phi):
            inv[b] = a
        if M.tau is not None:  # x_0 = vertex 0 has a unique leftmost outgoing edge once the face at time tau exists
            outs = [e for e in range(len(M.Et)) if M.Et[e] == 0]
            lm = [e for e in outs if inv[2 * e] % 2 == 0]
            assert len(lm) == 1, (outs, lm)
        for kind in ("ldp", "sdp"):
            xdp_to_tip(M, kind)
    # smoke MC
    r = sample((1, "tri", "ldp", 200, 2000))
    print("smoke sample:", r)
    print("prop43_mc selftest OK")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selftest"
    if cmd == "selftest":
        selftest()
    elif cmd == "mc":
        law_name, kind, N = sys.argv[2], sys.argv[3], int(sys.argv[4])
        extra = int(sys.argv[5]) if len(sys.argv) > 5 else 1500
        taumax = int(sys.argv[6]) if len(sys.argv) > 6 else 5000
        jobs = int(sys.argv[7]) if len(sys.argv) > 7 else 24
        run_mc(law_name, kind, N, extra, taumax, jobs)
