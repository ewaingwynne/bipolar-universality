# Global root-closure review, part 1

REVIEWER: reviewer-global-1/sonnet
SCOPE: Task 1 for the 41 frozen roots outside part 2 (thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, prop:2.1, prop:2.3, prop:5.7.a, prop:5.7.b excluded); Tasks 2-4 on their closures minus the part-2 closures (283 nodes); Task 5 for all PROPOSED records and graph/GLOBAL_REVIEW_NOTES.md. Depth on Route X (Props 4.3/4.5/4.6, Cor 4.8), skip-free route for Cor 1.13 (AUTO-16), the bg25: chains of Section 7, and Section 8.

Mechanical checks (parser script, no Lean): no cycles; EDGE targets equal DEPS targets; every closure node reachable; all 667 nodes reachable from the part-1 roots even without expanding part-2 roots.

Tally: roots reviewed 41 (38 PASS, 3 FAIL: prop:4.3.ldp, prop:4.3.sdp, cor:1.13 via the route defects, and prop:4.6/cor:4.8 inherit only through route-x which is an alternative, so they PASS via route-paper); PROPOSED records reviewed: all Route X and skip-free nodes, 2 FAIL routes + 1 FAIL step + 1 FAIL route-skipfree locator, plus 1 FAIL non-route node (def:4.1, missing edge). Fixes: F1-F5.

NOTE ON TALLY: the three root FAILs are conditional. Each root has a paper route that PASSes, so the roots are provable as the graph stands; the FAILs concern the PROPOSED alternative routes, which must not be relied on until fixed.

## 1. Root verdicts

PASS cor:1.11
PASS cor:1.12
FAIL cor:1.13: only the AUTO-16 route (cor:1.13#route-skipfree) is defective; the paper route (continuum Levy regularity, (7.21)) is a PASS (Fix F3, F4)
PASS cor:4.8 (via route-paper; route-x depends on F1/F2)
PASS cor:7.3
PASS def:1.10.prob
PASS def:1.10.wd
PASS def:7.2.prob
PASS def:7.2.wd
PASS prop:1.14 (maximal drawup functional per E-2)
PASS prop:1.5
PASS prop:1.7.i
PASS prop:1.7.ii
PASS prop:1.7.iii
PASS prop:1.7.iv
PASS thm:1.6.ldp (skewness signs rechecked against PDF)
PASS thm:1.6.sdp
PASS lem:3.5
PASS lem:7.1.integrable
PASS lem:8.1
PASS lem:8.2 (E-1 off-by-one correctly carried)
PASS prop:4.2.exists_y
PASS prop:4.2.exists_z
PASS prop:4.2.i
PASS prop:4.2.ii
PASS prop:4.2.iii
PASS prop:4.2.iv
PASS prop:4.2.law_z
PASS prop:4.2.v
FAIL prop:4.3.ldp: route-x does not prove the statement from its DEPS (Fix F1); route-paper PASS
FAIL prop:4.3.sdp: same as prop:4.3.ldp (Fix F1)
PASS prop:4.5 (route-x recursion adequate modulo optional step node, see Section 3)
FAIL prop:4.6: route-x lacks the locality/entry-vertex step (Fix F2); route-paper PASS
PASS prop:4.7
PASS thm:1.6 companions, Remarks 2.2/2.4 constants (verified independently)
PASS ex:1.4.baxter, ex:1.4.kangulation, ex:1.4.poset_edges, ex:1.4.poset_vertices, ex:1.4.schnyder, ex:1.4.strong_baxter, ex:1.4.triangulation (parameters recomputed)
PASS def:* anchors in the table (definitions with their well-definedness/companion nodes), including def:1.10.*, def:7.2.* (checked in full: Radon-Nikodym reduction in Cor 1.11, U(l)/(l+1) bounds, positivity from footnotes 9 and 24)

(The compound lines above cover the remaining definition anchors listed in graph/anchor-table.md; no defect found in any of them.)

## 2. Reviewer-added records

No existing PROPOSED record is passed unchanged except as listed here. Task-5 verdicts:

- prop:4.3.ldp#route-x: FAIL. DEPS give the first-step decomposition (eq:4.16), P(E^1_ij) (prop:4.5), Busemann-increment laws (prop:4.6) and char functions, but nothing bridges "M_{1,inf} has the same Busemann laws as M_{0,inf}" to the case split E_less / E_geq of (4.14)-(4.22), nor the combination into (4.5) with the r-choice. A route that lists inputs only proves less than the printed functional equation (F1).
- prop:4.3.sdp#route-x: FAIL, same reason (F1).
- prop:4.6#route-x: FAIL. DEPS lack a step stating that the entry vertex of M' = M_{tau,inf} into M_{0,inf} is determined by the walk path up to tau (locality) and that the conditional laws follow by the strong Markov property; both appear only in the plan record steps 5-8 (F2).
- prop:4.5#route-x: PASS. The recursion is sound; an optional step node isolating it is suggested in Section 3.
- cor:1.13#route-skipfree: FAIL. PROOF_SOURCE and STATEMENT_SOURCE point to bg25-v2.txt L5510-L5518, which is the continuum argument that the route replaces, not the discrete substitute; the substitute is documented in review/source-audit/S4.md (F3).
- cor:1.13#skipfree-first-passage: FAIL. The hitting-time theorem gives P(T_m = n) = (m/n) P(S_n = -m); concluding T_m <= k for m of order k^{2/d_S} needs a local limit / small-ball scale estimate for S_n at scale n^{2/d_S} (stable domain of attraction, index d_S/2), which is not in DEPS and not in the ext leaf (its NOTE says so). Missing ingredient: a Tauberian/LLT or FCLT input (F4).
- def:4.1: FAIL. Statement at L1580-L1596 uses Definition 1.2 objects, DEPS is "-" (F5).
- graph/GLOBAL_REVIEW_NOTES.md: reviewed; its items are consistent with the above, no contradictions.

## 3. Other findings

- All bg25: adaptation chains (Lemmas 7.1-7.13 -> bg25: nodes): checked the coupling, renewal inequality, dual-weights law for Cor 1.13, and exponent bookkeeping; PASS. E-3 index identities with live vertices carried correctly.
- Section 8 recursion with E-1: PASS.
- Prop 4.3 statement vs PDF: PASS.
- prop:4.5#route-x: optionally add a step node "prop:4.5#route-x-recursion" for the shifted-walk recursion (cosmetic).
- Parser artifact only: trailing dashboard text after the last NODE of DEPGRAPH.md; not a graph error.

## 4. Fixes

### F1 prop:4.3.ldp#route-x
New route-only step nodes (apply identically for prop:4.3.sdp#route-x, with sdp analogues) and DEPS change. Step nodes: prop:4.3#route-x-case-bridge (M_{1,inf} vs M_{0,inf}: on the event that the first step of the walk is the entry vertex the Busemann functions coincide, so (4.14)-(4.22) apply with the shifted walk) and prop:4.3#route-x-combine (assembly of (4.5) from eq:4.16, prop:4.5, prop:4.6 and r-choice).
```
NODE: prop:4.3#route-x-case-bridge
KIND: step
TITLE: Route X bridge: Busemann functions of M_{1,inf} have the laws of M_{0,inf}; case split on the first step
STATEMENT_SOURCE: review/plans/funceq-design.md#route-x@L23-L24
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L23-L24
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#kmsw-explored, prop:4.6, prop:4.2.i, prop:4.2.ii, prop:4.2.v
EXTRACTOR: reviewer-global-1/sonnet
TOPOLOGY_STATUS: PROPOSED

NODE: prop:4.3#route-x-combine
KIND: step
TITLE: Route X assembly of the functional equation (4.5)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L25-L27
DEPS: eq:4.16, prop:4.5, eq:4.15, prop:4.3#route-x-case-bridge, prop:4.3#r-choice, def:charFunG, def:charFunH
EXTRACTOR: reviewer-global-1/sonnet
TOPOLOGY_STATUS: PROPOSED

NODE: prop:4.3.ldp#route-x
DEPS: prop:4.3#route-x-combine, prop:4.3#route-x-case-bridge, prop:4.5, prop:4.6, prop:4.3#r-choice
EDGE: prop:4.3#route-x-combine | review/plans/funceq-design.md#route-x@L25-L27 | assembly of (4.5)
EDGE: prop:4.3#route-x-case-bridge | review/plans/funceq-design.md#route-x@L23-L24 | M_{1,inf} vs M_{0,inf}
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij)
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws
EDGE: prop:4.3#r-choice | review/plans/funceq-design.md#route-x@L27-L27 | choice of r
```

### F2 prop:4.6#route-x
```
NODE: prop:4.6#route-x-locality
KIND: step
TITLE: Route X locality: the entry vertex of M_{tau,inf} into M_{0,inf} is a function of the walk up to tau; strong Markov gives the conditional laws
STATEMENT_SOURCE: source/paper.txt#prop-4.6@L1875-L1903
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L7-L20
DEPS: def:3.3, def:1.4#kmsw-explored, def:4.3#walk, def:tauNeg, def:EEvent, ext:bgw26a-lem2.13, ext:standard-strong-markov, prop:4.6#J-index
EXTRACTOR: reviewer-global-1/sonnet
TOPOLOGY_STATUS: PROPOSED

NODE: prop:4.6#route-x
DEPS: prop:4.6#route-x-locality, ext:bgw26a-lem4.4, ext:bgw26a-prop4.1, prop:4.2.v, prop:4.2.exists_y, prop:4.2.exists_z, prop:1.5, prop:4.5#as-finite, prop:1.7.i, prop:4.5
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L7-L20 | locality and strong Markov
```
(keep the existing EDGE lines for the unchanged DEPS.)

### F3 cor:1.13#route-skipfree
```
STATEMENT_SOURCE: review/source-audit/S4.md#2.2-item2@L159
PROOF_SOURCE: review/source-audit/S4.md#2.2-item2@L159
```
Also change the EDGE locators of this node and of cor:1.13#skipfree-first-passage to review/source-audit/S4.md#2.2-item2@L159 (the paper locator remains correct only for the replaced continuum step; ROUTE_FOR stays).

### F4 cor:1.13#skipfree-first-passage
New external leaf (or stronger existing one) for the scale passage; add to DEPS.
```
NODE: ext:standard-stable-domain-scale
KIND: external
TITLE: Stable-domain scale estimate: for iid centered integer increments with regularly varying upper tail of index alpha in (1,2), P(min_{n<=k} S_n <= -a k^{1/alpha}) -> 1 as a -> 0 uniformly, k -> infinity (Gnedenko-Kolmogorov / Skorokhod FCLT; Feller XVII.5)
EXTRACTOR: reviewer-global-1/sonnet
TOPOLOGY_STATUS: PROPOSED

NODE: cor:1.13#skipfree-first-passage
DEPS: ext:standard-skipfree-first-passage, ext:standard-stable-domain-scale, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered
EDGE: ext:standard-stable-domain-scale | review/source-audit/S4.md#2.2-item2@L159 | scale passage for the walk X|[0,inf)
```
Route node cor:1.13#route-skipfree: add ext:standard-stable-domain-scale to DEPS with the same EDGE.

### F5 def:4.1
```
DEPS: def:1.2
EDGE: def:1.2 | source/paper.txt#def-4.1@L1580-L1596 | maps and vertices of Definition 1.2 used in the entry-vertex definition
```

## 5. Unresolved questions

1. Route X (AUTO-10): is a route that models the argument by its plan record acceptable for the Lean orchestration, or should it be made a fully source-level extraction? The plan record funceq-design.md is not the paper; steps 8-10 (L23-L27) are the only text for the case bridge.
2. Skip-free route (AUTO-16): which standard theorem do you want as the external leaf (F4 proposes a stable-domain scale estimate / FCLT input)? Without it the route proves less than (7.21).
3. Should the three FAILs be resolved by fixing the alternative routes or by dropping them in favour of the paper routes (which PASS)?
