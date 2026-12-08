# Global root-closure review, part 4 (final distinct check of the PROPOSED records)

REVIEWER: reviewer-global-4/sonnet
SCOPE: all 19 nodes with TOPOLOGY_STATUS: PROPOSED (prop:4.3.ldp#route-x, prop:4.3.sdp#route-x, prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine, prop:4.6#route-x, prop:4.6#route-x-locality, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A, cor:1.13#route-skipfree, cor:1.13#skipfree-first-passage, lem:5.9#route-dlqg1, lem:5.9#step-laplace-to-pgf-adapter, lem:6.11#route-dlqg1, lem:6.11#step-one-plus-nu-glue, lem:3.5#j-bijection, lem:3.5#j-law, def:4.1, prop:4.7, thm:1.9.va#eq1.14) and the coverage items inv:proposition:4.6 (PROPOSED), inv:figure:5, inv:proof:L1724.
SPANS RE-READ: source/paper.txt L1526-1550 (Lemma 3.5), L1553-1700 (Def 4.1, Props 4.2, 4.3), L1719-1722 and L1724-1868 (Prop 4.5 and proof), L1770-1782 (Figure 5), L1875-2062 (Props 4.6, 4.7 and proofs), L2060-2312 (proof of Prop 4.3, Cases 1-3, (4.14)-(4.22)), L3340-3381 (Lemma 5.9, proof of (1.14)), L4203-4214 (Lemma 6.11); bg25-v2.txt L5495-5535 ((7.21)); review/plans/funceq-design.md L5-L27 only; review/source-audit/S4.md section 2.2 item 2 (L159), S2 G14 (L458-L463), S3 G11 (L179); ERRATA AUTO-3, AUTO-5, AUTO-16; graph/anchor-table.md row prop:4.7; graph/reviews/global-3.review.md; GLOBAL_REVIEW_NOTES.md.
TALLY: 22 reviewed (19 nodes, 3 coverage items). PASS 15 (12 nodes, 3 items), FAIL 7 nodes: prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A, lem:5.9#route-dlqg1, lem:6.11#route-dlqg1, cor:1.13#skipfree-first-passage. All seven are small (one missing or unused edge, a malformed EXTRACTOR tag, a stale NOTE, one false measurability claim). Fixes F1-F7.

## 1. Verdicts

PASS prop:4.3.ldp#route-x (fields follow the route-paper convention; Prop 4.3 conclusion (4.5) is reproduced by bridge + combine + r-choice; the listed prop:4.5, prop:4.6, prop:4.3#r-choice edges are merely transitive via the two steps, kept by the AUTO-10 "top-level inputs" convention; locators L23-L27 match steps 8-10)
PASS prop:4.3.sdp#route-x (same as the LDP route; (4.6) with (P,Q) = (G, conj H))
FAIL prop:4.3#route-x-case-bridge: its conclusion contains the first-step decomposition of P(X(1)-Y(1)=m), i.e. the law of total probability over Z(1)-Z(0) (paper (4.16), L2093-L2098), but eq:4.16 is not a DEP of the bridge (it was attached to combine instead) (Fix F1). The case content itself matches the paper: Case 1 gives mass nu(east) at 0 plus sum nu(-i,j) P(X'(j+1)-Y'(i+1)=m) for i>=1 via (4.17)-(4.20), Case 2 the i=0 terms, Case 3 the S=0 terms (L2244-L2262); the conclusion with "i,j>=0" is exactly the last display of L2262; DEPS prop:4.5, def:EEvent, prop:4.6, prop:4.2.i/ii/v, setup-M1 are the inputs of (4.17)-(4.19)
FAIL prop:4.3#route-x-combine: DEPS eq:4.16 and prop:4.5 are not used by the assembly (the decomposition is delivered by the bridge, where nu(east)P(E^1_ij) = nu(face i j) is consumed); eq:4.16 belongs to the bridge (Fix F2). The rest is correct: eq:4.15 gives the left side G conj(H), prop:1.7.i/ii, prop:4.2.i/ii/v give P^{j+1}Q^{i+1}, r-choice gives the division by GH on (-r,r); the quantifier "exists r, for all t in (-r,r)" and the printed form are right
PASS prop:4.6#route-x (fields as route-paper; joint independence read off the entry formula plus prop:1.7.i and prop:4.2.v, laws from locality and law-of-A, tau < infinity from prop:4.5#as-finite; extra direct edges prop:1.5, exists_y, lem4.4, prop:4.5 are transitive or direct uses of record step 3 and are harmless)
PASS prop:4.6#route-x-locality (steps 2-4, L12-L15; the Claim R input ext:bgw26a-lem4.2 is a reachability statement from lambda_n^- for all n, a.s., so it applies at the random time tau; B = X'(j+1), C = -Y'(1) match (4.9)'s X'(j+1)-X'(0) and Y''(0)-Y''(1); strong Markov edge at L8)
FAIL prop:4.6#route-x-entry-formula: EXTRACTOR is the malformed tag "reviewer-/sonnet" (Fix F3). Statement fields, DEPS, locators L16-L17 and the SOURCE_GAP note are otherwise correct
FAIL prop:4.6#route-x-law-of-A: (a) SOURCE_CONCLUSION says "Y(J) is a measurable function of the hat-map", but J is the random exit index and depends on the dual hat-map (it is determined by the face added at tau); the correct fixed-index claim is that Y(i+1-k) is a function of the hat-map and then J = i+1-k on E; (b) the reason Y(i+1-k) is a function of the hat-map (directed paths from y_{i+1-k} stay in the submap of vertices reachable from x_0) is the content of ext:bgw26a-lem4.2 (the paper itself uses it for the same identification at L4826), which is not a DEP; (c) EXTRACTOR is the malformed tag "reviewer-/sonnet" (Fix F4)
PASS cor:1.13#route-skipfree (S4 L159 locators, ROUTE_FOR bg25:lem7.6#regularity, statement (7.21) with A^{-1/2} k^{2/d_S} matches bg25 L5510-L5513 after the exponent substitution; DEPS give the hypotheses of the step; its direct edges to prop:1.7.i-iii, thm:1.9.vb(_centered) duplicate the step's and are transitive, harmless)
FAIL cor:1.13#skipfree-first-passage: the leaf ext:standard-stable-domain-scale needs the index alpha = d_S/2 in (1,2), which the step lists as a source hypothesis, but no direct DEP supplies it (d_S/2 in (1,5/4) from def:dS and gamma in (0,sqrt 2), via thm:1.9.vb only transitively); add def:dS (Fix F5). Locators (S4 L159) now correct; see Section 3 question 2 on the unused Kemperman leaf
PASS lem:5.9#step-laplace-to-pgf-adapter (r = e^{-y}, 1-r ~ y; E[r^Z] = 1 - C(1-r)^nu + o(...) is exactly the pgf-defect form (1 - E[(1-s)^Z])/s^nu -> C of the leaf with s = 1-r; locator S2 L458-L463 checked; SOURCE_GAP honest)
FAIL lem:5.9#route-dlqg1: NOTE still says "r=1-e^{-y}" (contradicts TITLE, EDGE and the adapter; the substitution is r = e^{-y}); global-3 F11 fixed the title and the edge only (Fix F6). DEPS ext:dlqg1-tauberian + adapter prove the integer case of Lemma 5.9 as AUTO-3/AUTO-5 allow
PASS lem:6.11#step-one-plus-nu-glue (checked: E[1-e^{-yX}] = y int e^{-yx} P(X>x) dx and E X = mu1 give int (1-e^{-yx}) P(X>x) dx = C y^nu + o(y^nu), the Laplace expansion of T_2; the chain gives T_2 ~ C/Gamma(1-nu) x^{-nu}, monotone density gives P(X>R) ~ C nu/Gamma(1-nu) R^{-nu-1}; depends on the leaf; locator S3 L179)
FAIL lem:6.11#route-dlqg1: NOTE still says "modeled by its top-level input only (canonical leaf ext:dlqg1-tauberian ...)", stale after global-3 F10 (the route now depends only on the glue, which holds the leaf edge) (Fix F7). DEPS are right
PASS lem:3.5#j-bijection (L1526-L1535; def:3.3 now a DEP; hypotheses J containing (1,-1), n,l,r >= 1; both sets as printed)
PASS lem:3.5#j-law (L1536-L1550; hypotheses and conclusion (3.5) with C^J > 0 as printed; DEPS j-bijection, cor2.6, eq:1.6, weightRepJ, def:1.3, def:3.3)
PASS def:4.1 (L1580-L1596; (1), (2), (4.3), (4.4), K a sub-interval containing 0, a.s. quantifiers; DEPS def:1.2)
PASS prop:4.7 (L1907-L1911; fields and FROZEN_* equal the anchor-table row; def:1.2 edge present)
PASS thm:1.9.va#eq1.14 (L3376-L3381; Lemma 5.9 applied to Z = -(X(1)-X(0)) with nu = d_L/2 in (0,1) from def:dL, expansion (2.2) from prop:2.1, Z >= 1 integer from prop:1.7.iii, Psi from def:laplacePsi; every premise discharged; NOTE consistent with AUTO-15)

### Coverage items

PASS inv:proposition:4.6 (lists prop:4.6, both routes and the three Route X steps; all exist)
PASS inv:figure:5 (nodes prop:4.6#submaps, #J-index, eq:4.9, #I-measurable exist and cover the caption)
PASS inv:proof:L1724 (all seven listed nodes exist; the proof region L1724-L1868 is the five steps plus the SOURCE_GAP node and the paper route)

## 2. Fixes

### F1 prop:4.3#route-x-case-bridge
```
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#kmsw-explored, prop:4.6, prop:4.2.i, prop:4.2.ii, prop:4.2.v, prop:4.5, def:EEvent, eq:4.16
EDGE: eq:4.16 | review/plans/funceq-design.md#route-x@L25-L25 | law of total probability over the first step Z(1)-Z(0) giving the decomposition of P(X(1)-Y(1)=m)
```

### F2 prop:4.3#route-x-combine
delete the EDGE line(s) to `eq:4.16` and `prop:4.5`
```
DEPS: eq:4.15, prop:4.3#route-x-case-bridge, prop:4.3#r-choice, def:charFunG, def:charFunH, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii, prop:4.2.v
```

### F3 prop:4.6#route-x-entry-formula
```
EXTRACTOR: reviewer-global-3/sonnet
```

### F4 prop:4.6#route-x-law-of-A
```
SOURCE_CONCLUSION: for fixed i >= k >= 1, j >= 0: Y(i+1-k) is a measurable function of the hat-map of M_{0,inf} (directed paths from the vertices y_m stay in the submap of vertices reachable from x_0), and 1_E is an event of the dual hat-map (the face left of the root edge has type (j+1,i+1), k = number of its right-boundary edges before x_0); by the independence of the two hat-maps Y(i+1-k) is independent of E, and J = i+1-k on E, so the law of A = Y(0)-Y(J) given E is the law of Y'(0)-Y'(i+1-k)
DEPS: ext:bgw26a-prop4.1, ext:bgw26a-lem4.2, prop:4.6#route-x-locality, prop:4.6#J-index, def:EEvent, prop:4.2.exists_y, def:4.1#paths-yz, def:3.3
EDGE: ext:bgw26a-lem4.2 | review/plans/funceq-design.md#route-x@L20-L21 | the submap of M_{0,inf} reachable from x_0 contains every directed path from y_{i+1-k}, so Y(i+1-k) is a function of the hat-map
EXTRACTOR: reviewer-global-3/sonnet
```

### F5 cor:1.13#skipfree-first-passage
```
DEPS: ext:standard-skipfree-first-passage, ext:standard-stable-domain-scale, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered, def:dS
EDGE: def:dS | review/source-audit/S4.md#2.2-item2@L159-L159 | d_S = 2 + gamma^2/2 with gamma in (0,sqrt 2) gives the index d_S/2 in (1,2) of the stable-domain leaf
```

### F6 lem:5.9#route-dlqg1
```
NOTE: AUTO-3 / AUTO-5 route: modeled by its top-level input and the adapter. The adapter takes Psi(y) = E[e^{-yZ}] = 1 - C y^nu(1+o(1)) of an integer law to the pgf-defect form by r = e^{-y} (1 - r ~ y) (S2 G14). DLQG1 real_tauberian_below_one is NOT the provider (characteristic-function form, S2 G14).
```

### F7 lem:6.11#route-dlqg1
```
NOTE: AUTO-3 / AUTO-5 (ERRATA): the route depends on the glue step lem:6.11#step-one-plus-nu-glue, which holds the edge to the canonical leaf ext:dlqg1-tauberian (defined in slice C). Lemma 6.11 is the 1+nu expansion, not the below-one form of Lemma 5.9; the glue from the 1+nu Laplace expansion to the T_2 Laplace transform (Karamata and the monotone density theorem twice) is a SOURCE_GAP step, not a source step. DLQG1 real_tauberian_above_one is the characteristic-function version and is not the provider.
```

## 3. Unresolved questions

1. Route X record (review/plans/funceq-design.md L23-L24, step 8) labels the cases differently from step 9 and from the paper (paper: first step (1,-1) gives S = 0 with the leftover mass, first step (-i,j), i >= 1, gives S = 0 outright, first step (0,j) gives X'(j+1)-Y'(1); the record step 8 names "east" and "face" inconsistently). The graph follows the paper and step 9; the design record should be corrected before the Lean first-step analysis (global-3 question 3 stands).
2. cor:1.13#skipfree-first-passage lists the Kemperman leaf ext:standard-skipfree-first-passage and prop:1.7.iii, which are unused if ext:standard-stable-domain-scale is accepted as stated (global-3 Section 2 item 1). I left them because AUTO-16 names the skip-free argument; the author should decide whether the stable-domain leaf is the intended boundary or whether a smaller scale-only leaf should replace it so that the hitting-time identity is actually used.
3. prop:4.6#route-x-entry-formula and prop:4.6#route-x-law-of-A remain SOURCE_GAP steps resting on the design record (global-3 question 4); this review only checks that they are faithfully exposed.
