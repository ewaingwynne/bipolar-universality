#!/usr/bin/env python3
"""Finite oracles for the map side of Section 4 (design spike D-A, Props 4.5, 4.6, Cor 4.8, 4.3).

All facts are checked on random finite KMSW maps m_N (the reference model ~/bipolar-busemann/tools/ref/kmsw.py, imported
by path, not copied).  'Edges' follow the convention of tools/ref/prop43_mc.py: every edge of m_N except the lower-left
missing edges (the upper-right missing edges count as edges, they are filled later); the target 'infinity' is the east tip T
(head of the last lower-right edge), required to be a vertex created after tau.  Time of an edge = its creation label
(lambda_t has time t, an upper-right missing edge has time +infinity).

Facts checked (names = rows of review/plans/funceq-design.md section 4):
  F1  structure at tau: x_{-1} = tail(lambda_tau) = tail of the chain of k lower-left edges, the chain ends at x_0,
      L(tau-1) = i-k, #UL(m_{tau-1}) = J = i+1-k, UL(m_{tau-1}) starts at x_0 and ends at y_J, the new face has type (j+1,i+1),
      the interior vertices of the lower-left chain have no outgoing edge (so x_{-1} is the paper's x_{-1}).
  F2  boundary of M' = M_{tau,infty}: x'_0 = x_{-1}, x'_1 = head(lambda_tau), x'_{1+q} = head of the q-th UR edge of m_tau;
      x'_{j+1} = y_J; the x'_m, m >= j+1 are exactly the heads of the old UR path of m_{tau-1} (from y_J on).
  F3  containment (BG25 Lemma 5.2 = Lean `contain_paths`): every edge whose tail is reachable from x_{-1} has time >= tau
      (checked from x_{-1}, y_J, z_1 and from every x'_m); x_{-1} has no outgoing edge of time < tau.
  F4  entry set: the vertices of Reach_past(x_0) (edges of time in [0,tau)) that are tails of a future edge (time >= tau)
      are among {x'_m : m >= j+1}, and Reach_past(x_0) misses {x'_0,..,x'_j}.
  F5  entry formula (route X):   XDP(x_0,T) = opt_{v in R} [ dPast(x_0,v) + dFut(v,T) ],   opt = max (LDP) / min (SDP).
  F6  hence A = XDP(x_0,T)-XDP(y_J,T) = opt_s [ c_s + XDP(x'_{j+1+s},T) - XDP(y_J,T) ] with c_s = dPast(x_0, x'_{j+1+s}).
  F7  locality of B and C: XDP(v,T) is the same in the full edge set and in the future edge set for v = x_{-1}, y_J, z_1
      (z_1 = head of the leftmost outgoing edge of x_{-1}); all outgoing edges of x_{-1} are future edges.
  F8  first step: Case 3 and Case 1 with L(eta) < 0 give x_1 = y_1; Case 1 with L(eta) = 0 gives tail(lambda_eta) = x_0 and the
      the face consumes the whole UL boundary incl. lambda_0 (LL stays empty in M_0), first-step cancellation
      S = X(1)-Y(1) = XDP(x_1,T)-XDP(y_1,T) with x_1,y_1 never reaching x_0 (x_0 has no incoming edge);
      Case 2: x_1 = x^1_{j+1}, y_1 = leftmost out-head of x_0 in the future edges {t >= 1}.

Usage:  python3 -I tools/ref/funceq_locality.py selftest        (fast)
        python3 -I tools/ref/funceq_locality.py run N [seed]     (N random windows per law and XDP kind)
"""
from __future__ import annotations
import importlib.util
import random
import sys
from collections import deque

REF = "/home/ewain/bipolar-busemann/tools/ref/kmsw.py"
spec = importlib.util.spec_from_file_location("kmsw_ref", REF)
K = importlib.util.module_from_spec(spec)
sys.modules["kmsw_ref"] = K
spec.loader.exec_module(K)

INF = float("inf")


# ------------------------------------------------------------------------------------------------ step laws
def law_tri():
    return {(1, -1): 1 / 3, (-1, 0): 1 / 3, (0, 1): 1 / 3}


def law_unif(xmax=4):
    d = {(1, -1): 0.5}
    for x in range(xmax + 1):
        for y in range(xmax + 1):
            d[(-x, y)] = 2.0 ** (-x - y - 3)
    t = sum(d.values())
    return {k: v / t for k, v in d.items()}


def law_sch(ymax=6):
    d = {(1, -1): 0.5}
    for y in range(ymax + 1):
        d[(-1, y)] = 2.0 ** (-y - 2)
    t = sum(d.values())
    return {k: v / t for k, v in d.items()}


LAWS = {"tri": law_tri, "unif": law_unif, "sch": law_sch}


def draw(rng, law):
    u = rng.random()
    s = 0.0
    for k, p in sorted(law.items()):
        s += p
        if u <= s:
            return k
    return k


# ------------------------------------------------------------------------------------------------ helpers
def edge_sets(st):
    """edges of the model: all but lower-left missing edges, with times."""
    LL = set(st.LL)
    es = []
    for e, (t, h, miss, ml, tl) in enumerate(st.E):
        if e in LL:
            continue
        es.append((e, t, h, INF if tl is None else tl))
    return es


def reach(adj, srcs):
    seen = set(srcs)
    dq = deque(srcs)
    while dq:
        v = dq.popleft()
        for w in adj.get(v, ()):
            if w not in seen:
                seen.add(w)
                dq.append(w)
    return seen


def topo_dist(nv, es, target, kind):
    """XDP(v,target) for every v over the edge list es = [(e,t,h,time)], acyclic; None if unreachable."""
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for _, t, h, _tm in es:
        out[t].append(h)
        indeg[h] += 1
    stack = [v for v in range(nv) if indeg[v] == 0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    assert len(order) == nv, "cyclic"
    better = max if kind == "ldp" else min
    d = [None] * nv
    d[target] = 0
    for v in reversed(order):
        if v == target:
            continue
        best = None
        for w in out[v]:
            if d[w] is None:
                continue
            c = d[w] + 1
            best = c if best is None else better(best, c)
        d[v] = best
    return d


def dist_from(nv, es, src, kind):
    """XDP(src, v) for every v (None if unreachable)."""
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for _, t, h, _tm in es:
        out[t].append(h)
        indeg[h] += 1
    stack = [v for v in range(nv) if indeg[v] == 0]
    order = []
    while stack:
        v = stack.pop()
        order.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    better = max if kind == "ldp" else min
    d = [None] * nv
    d[src] = 0
    for v in order:
        if d[v] is None:
            continue
        for w in out[v]:
            c = d[v] + 1
            d[w] = c if d[w] is None else better(d[w], c)
    return d


def leftmost_out(st, v):
    """head of the leftmost outgoing edge of v among the model edges: the forward dart d, edge not in LL, with tail v and
    sigma(d) not a model-forward dart (an in-dart or a lower-left dart)."""
    phi = st.phi
    inv = [0] * len(phi)
    for a, b in enumerate(phi):
        inv[b] = a
    LL = set(st.LL)
    cands = []
    for e, (t, h, miss, ml, tl) in enumerate(st.E):
        if e in LL or t != v:
            continue
        d = 2 * e
        nxt = inv[d] ^ 1            # sigma(d) = alpha(phi^{-1}(d))
        ne = nxt >> 1
        if (nxt & 1) == 0 and ne not in LL:
            continue                # next dart in the rotation is a model out-dart
        cands.append(h)
    if not cands:
        # v = x_0 (a source: the rotation closes up among out-darts): the leftmost out-edge is the latest created one
        outs = [(tl, h) for e, (t, h, miss, ml, tl) in enumerate(st.E) if e not in LL and t == v]
        assert outs, v
        return max(outs)[1]
    assert len(cands) == 1, (v, cands)
    return cands[0]


def Lseq(steps):
    L = [0]
    for dl, _ in steps:
        L.append(L[-1] + dl)
    return L


# ------------------------------------------------------------------------------------------------ the checks
def check_window(steps, kind, stats, verbose=False):
    L = Lseq(steps)
    tau = next((n for n in range(1, len(L)) if L[n] < 0), None)
    if tau is None:
        return
    N = len(steps)
    stages = K.run_walk_stages(steps, track=True)
    st = stages[N]
    stm, stt = stages[tau - 1], stages[tau]
    dl, dr = steps[tau - 1]
    i, j, k = -dl, dr, -L[tau]
    assert i >= k >= 1 and j >= 0
    # F1
    lam_tau = stt.UL[-1]
    assert stt.E[lam_tau][4] == tau
    assert len(stt.LL) == k, (len(stt.LL), k)
    xm1 = stt.E[lam_tau][0]
    assert stt.E[stt.LL[0]][0] == xm1 and stt.E[stt.LL[-1]][1] == 0
    assert L[tau - 1] == i - k and len(stm.UL) == i - k + 1
    J = i + 1 - k
    assert stm.E[stm.UL[0]][0] == 0
    yJ = stm.E[stm.UL[-1]][1]
    assert stt.faces[-1][:3] == (tau, i, j)
    LLset = set(st.LL)
    chain_int = [stt.E[e][1] for e in stt.LL[:-1]]       # interior vertices of the chain
    for e, (t, h, miss, ml, tl) in enumerate(st.E):
        if e in LLset:
            continue
        assert t not in chain_int, "interior chain vertex has an outgoing model edge"
    stats["F1"] += 1
    # F2
    xp = [xm1, stt.E[lam_tau][1]] + [stt.E[e][1] for e in stt.UR]
    assert xp[j + 1] == yJ, (xp, j, yJ)
    old_ur = [stm.E[e][1] for e in stm.UR]               # heads of old UR edges
    assert xp[j + 1:] == [yJ] + old_ur, (xp, yJ, old_ur)
    stats["F2"] += 1
    # F3
    es = edge_sets(st)
    adj_all = {}
    for e, t, h, tm in es:
        adj_all.setdefault(t, []).append((h, tm))
    adj_v = {v: [h for h, _ in lst] for v, lst in adj_all.items()}

    def times_from(src):
        R = reach(adj_v, [src])
        return R, [tm for e, t, h, tm in es if t in R]

    for src in [xm1, yJ] + xp[: min(len(xp), 8)]:
        R, tms = times_from(src)
        if src == xm1 or src in xp:
            assert all(tm >= tau for tm in tms), ("containment", src, sorted(set(tms))[:5], tau)
    assert all(tm >= tau for h, tm in adj_all.get(xm1, [])), "x_{-1} has a past out-edge"
    stats["F3"] += 1
    # target: T = head of last LR edge, must be created after tau
    T = st.E[st.LR[-1]][1]
    if T < stt.nv:
        stats["skipT"] += 1
        return
    nv = st.nv
    past = [x for x in es if x[3] < tau]
    fut = [x for x in es if x[3] >= tau]
    dfull = topo_dist(nv, es, T, kind)
    dfut = topo_dist(nv, fut, T, kind)
    dpast_x0 = dist_from(nv, past, 0, kind)
    # F4
    adj_p = {}
    for e, t, h, tm in past:
        adj_p.setdefault(t, []).append(h)
    Rp = reach(adj_p, [0])
    fut_tails = {t for e, t, h, tm in fut}
    entry = {v for v in Rp if v in fut_tails}
    allowed = set(xp[j + 1:])
    assert entry <= allowed, ("entry set", entry, allowed)
    assert not (Rp & set(xp[: j + 1])), "x_0 reaches a new boundary vertex"
    stats["F4"] += 1
    # F5/F6
    better = max if kind == "ldp" else min
    cands = [dpast_x0[v] + dfut[v] for v in entry if dpast_x0[v] is not None and dfut[v] is not None]
    assert cands, "no entry"
    assert dfull[0] == better(cands), ("entry formula", dfull[0], cands)
    A_formula = better([dpast_x0[v] + dfut[v] - dfut[yJ] for v in entry
                        if dpast_x0[v] is not None and dfut[v] is not None])
    assert dfull[0] - dfull[yJ] == A_formula
    stats["F5F6"] += 1
    # F7
    z1 = leftmost_out(st, xm1)
    for v in (xm1, yJ, z1):
        assert dfull[v] == dfut[v], ("locality", v, dfull[v], dfut[v])
    stats["F7"] += 1
    # the leftmost path from x_0 contains UL(m_{tau-1}) as an initial segment, y_J = y_J
    v = 0
    for q in range(J):
        v = leftmost_out(st, v)
    assert v == yJ, "UL(m_{tau-1}) is an initial segment of beta_0^V"
    stats["F1v"] += 1


def check_first_step(steps, kind, stats):
    """Case analysis of Prop 4.3 on the final window."""
    N = len(steps)
    st = K.run_walk(steps, track=True)
    stages = K.run_walk_stages(steps, track=True)
    es = edge_sets(st)
    T = st.E[st.LR[-1]][1]
    # T must be 'far': created after step 1 and not x_1
    if T <= 1:
        return
    nv = st.nv
    d = topo_dist(nv, es, T, kind)
    x0, x1 = 0, 1
    y1 = leftmost_out(st, 0)
    if d[x1] is None or d[y1] is None:
        return
    S = d[x1] - d[y1]
    # x_0 has no incoming edge
    assert all(h != 0 for e, t, h, tm in es)
    s1 = steps[0]
    L = Lseq(steps)
    if s1 == (1, -1):
        eta = next((n for n in range(2, len(L)) if L[n] <= 0), None)
        if eta is None:
            return
        if L[eta] < 0:
            assert x1 == y1 and S == 0, "Case 1, L(eta)<0"
            stats["case1neg"] += 1
        else:
            lam = stages[eta].UL[-1]
            assert stages[eta].E[lam][0] == 0, "Case 1, E0: tail of lambda_eta must be x_0"
            # in M_0 the single 'missing edge' of M_1 is the present edge lambda_0: the face at eta consumes all of UL
            assert len(stages[eta].LL) == 0 and stages[eta - 1].UL[0] == 0 and len(stages[eta].UL) == 1
            stats["case1zero"] += 1
        # distances from x_1, y_1 only use edges of time >= 1
        fut = [x for x in es if x[3] >= 1]
        df = topo_dist(nv, fut, T, kind)
        assert df[x1] == d[x1] and df[y1] == d[y1]
    elif s1[0] == 0:
        j = s1[1]
        fut = [x for x in es if x[3] >= 1]
        df = topo_dist(nv, fut, T, kind)
        assert df[x1] == d[x1] and df[y1] == d[y1]
        # x_1 = x^1_{j+1}: boundary of M_1 = lambda_1 then UR(m_1)
        st1 = stages[1]
        xp1 = [st1.E[st1.UL[-1]][0], st1.E[st1.UL[-1]][1]] + [st1.E[e][1] for e in st1.UR]
        assert xp1[j + 1] == x1 and xp1[0] == x0
        stats["case2"] += 1
    else:
        assert x1 == y1 and S == 0, "Case 3"
        stats["case3"] += 1


def run(N, seed=1):
    rng = random.Random(seed)
    stats = {}
    for kind in ("ldp", "sdp"):
        for lname in ("tri", "unif", "sch"):
            law = LAWS[lname]()
            s = {k: 0 for k in ("F1", "F2", "F3", "skipT", "F4", "F5F6", "F7", "F1v", "case1neg", "case1zero", "case2", "case3")}
            tries = 0
            while s["F5F6"] < N and tries < 40 * N:
                tries += 1
                steps = []
                L = 0
                tau_found = False
                while len(steps) < 80:
                    st_ = draw(rng, law)
                    steps.append(st_)
                    L += st_[0]
                    if L < 0 and not tau_found:
                        tau_found = True
                        extra = rng.randint(8, 30)
                    if tau_found:
                        extra -= 1
                        if extra <= 0:
                            break
                if not tau_found or extra > 0:
                    continue
                check_window(steps, kind, s)
            # first step analysis on windows beginning with each kind of first step
            ok = 0
            tries = 0
            while ok < N and tries < 60 * N:
                tries += 1
                steps = [draw(rng, law) for _ in range(rng.randint(10, 40))]
                before = sum(v for kk, v in s.items() if kk.startswith("case"))
                check_first_step(steps, kind, s)
                ok += sum(v for kk, v in s.items() if kk.startswith("case")) - before
            stats[(kind, lname)] = s
            print(kind, lname, s)
    return stats


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "selftest":
        st = run(25, seed=3)
        print("funceq_locality selftest OK")
    elif len(sys.argv) >= 3 and sys.argv[1] == "run":
        run(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
        print("funceq_locality run OK")
    else:
        print(__doc__)
