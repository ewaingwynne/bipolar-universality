# Global root-closure review, residual part (part 3)

REVIEWER: reviewer-global-3/sonnet
SCOPE: (A) every record with TOPOLOGY_STATUS or COVERAGE_STATUS PROPOSED (13 nodes: def:1.1, def:1.2, rem:2.4, prop:4.3.ldp#route-x, prop:4.3.sdp#route-x, prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine, prop:4.6#route-x-locality, lem:5.9#step-laplace-to-pgf-adapter, lem:6.11#step-one-plus-nu-glue, cor:1.13#route-skipfree, cor:1.13#skipfree-first-passage, ext:standard-stable-domain-scale; and 4 coverage items inv:definition:1.1, inv:definition:1.2, inv:remark:2.2, inv:remark:2.4); (B) every record changed after its review per graph/GLOBAL_REVIEW_NOTES.md (prop:4.3.sdp#route-x, the coverage items of Props 4.3/4.6, Lemmas 5.9/6.11 and the (7.21) item, inv:remark:2.2, plus the route-dlqg1 nodes edited by part 2, the edited cor:1.13 edges, def:4.1, thm:1.9.vb#step1-notation edge to rem:2.4); (C) the backward closure of lem:3.5 (15 nodes) and all nodes def:7.2#*, cor:1.11#*, def:1.10.wd#*, def:1.10.prob#* (with their frozen roots).
SPANS RE-READ: source/paper.txt L130-170 (Defs 1.1, 1.2), L520-600 (Def 1.10, Cor 1.11, footnote 9), L1115-1135 (Prop 2.3, Rem 2.4), L1085-1100 (Rem 2.2), L1370-1560 (Defs 3.1-3.3, Lemma 3.5), L1560-2060 (Defs 4.1, Props 4.2-4.7 statements and the start of the proof of 4.6), L3340-3390 (Lemma 5.9, proof of 1.14), L4190-4240 and L4425-4440 (Lemma 6.11, proof of 1.18, step1), L4625-4830 (Lemma 7.1, Def 7.2, Cor 7.3, proof of Cor 1.11); review/plans/funceq-design.md L1-27 only; review/source-audit/S4.md section 2.2 item 2 (L159), S2 G14, S3 G11; bg25-v2.txt L5495-5530 (Lemma 7.6, (7.21)); ERRATA.md R2, AUTO-10, AUTO-15, AUTO-16; frozen statements of lemma_3_5.lean, def_1_10_wellDefined.lean.
MECHANICAL CHECKS (parser script on DEPGRAPH.md, no Lean): 673 nodes; all records have all 26 template fields in template order; EDGE targets equal DEPS union ROUTES for every node; every EDGE has exactly three `|`-separated parts; no missing targets; no cycles (DEPS plus ROUTES).
TALLY: 52 records reviewed in A/B/C (counting each distinct id once) plus 4 coverage items in A and 5 in B. PASS 41 records, FAIL 11 records (prop:4.3.ldp#route-x, prop:4.3.sdp#route-x, prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine, prop:4.6#route-x, prop:4.6#route-x-locality, lem:5.9#step-laplace-to-pgf-adapter (minor), lem:6.11#step-one-plus-nu-glue, cor:1.13#route-skipfree (locators), cor:1.13#skipfree-first-passage (locators), lem:3.5#j-bijection/lem:3.5#j-law (minor, counted as one line)); coverage: 8 PASS, 1 FAIL (inv:proposition:4.6). Two further non-scope records need minor fixes (prop:4.7, stale NOTEs). Fixes F1-F16.

## 1. Verdicts

### A. PROPOSED records

PASS def:1.1 (L140-L148 re-read; hypotheses, conclusion, footnote 1 and the external-face convention match; no DEPS needed)
PASS def:1.2 (L150-L161 re-read; DEPS def:1.1 correct, edge locator L150-L151 correct)
PASS rem:2.4 (L1130-L1132 vs formula c_S = c_s (d_S/2-1)/Gamma(2-d_S/2) at L4218-L4220; DEPS thm:1.9.vb#eq1.18, prop:2.3, def:dS adequate; no cycle: eq1.18 does not depend on rem:2.4; consumer thm:1.9.vb#step1-notation L4432-L4434 present)
FAIL prop:4.3.ldp#route-x: the route is only as strong as its two step nodes, both defective, see the two lines below (Fix F1, F2); the route record itself needs no change once F1, F2 are applied
FAIL prop:4.3.sdp#route-x: not restructured like the LDP route; it lists raw inputs (eq:4.16, prop:4.5, prop:4.6, ...) and omits the bridge and assembly steps, which is exactly the "inputs only proves less than the printed (4.6)" defect found in part 1 (Fix F3)
FAIL prop:4.3#route-x-case-bridge: (a) its SOURCE_CONCLUSION copies the case labels of record step 8, which contradict record step 9 and the printed (4.5)/(4.6) (record step 8 gives S=0 for "step 1 a face", step 9 gives S=0 mass nu(east); only the step 9 reading reproduces nu(east) + sum nu(face x y) P^{y+1} Q^{x+1} = PQ and the algebra of (4.6)); (b) the decomposition uses nu(east) P(E^1_ij) = nu(face i j) and the event E^1_ij, but neither prop:4.5 nor def:EEvent is a DEP (Fix F2)
FAIL prop:4.3#route-x-combine: step 9 of the record writes the characteristic function of X'(j+1)-Y'(i+1) as P^{j+1} Q^{i+1} using iid increments of X on s>=0 (Prop 1.7(i),(ii)), iid increments of Y (Prop 4.2(i),(ii)) and independence of X|[0,inf) and Y (Prop 4.2(v)); none of these is a DEP of the node (the ldp route does not list them either, only the sdp route did) (Fix F1)
FAIL prop:4.6#route-x-locality: (a) the Claim R of record step 4 (everything reachable from x_{-1} uses only edges of time >= tau, Lean contain_paths, BG25 Lemma 5.2) has no source-level DEP: the reachability statement is ext:bgw26a-lem4.2 (hat M_{n,inf} = vertices reachable from lambda_n^-), not in DEPS; (b) PROOF_SOURCE L7-L20 does not cover what the NOTE claims (steps 2-7, L12-L22) and the node conflates three different record steps (Fix F4)
FAIL prop:4.6#route-x: record steps 5 (entry formula, "the new idea") and 7 (bridges L-A2 and L-A3: Y(J) a function of the hat-map, 1_E a ball event of the dual hat-map) are substantive obligations that appear in no node: independence of A, B, C (step 6) is read off the entry formula and the law of A given E needs the bridges; the route lists ext:bgw26a-prop4.1 directly but no step states how it is used (Fix F5, F6, F7)
FAIL lem:5.9#step-laplace-to-pgf-adapter (minor): TITLE and the route EDGE rationale say substitution r=1-e^{-y}; the substitution that turns E[e^{-yZ}] into E[r^Z] is r=e^{-y} (then 1-r=1-e^{-y} ~ y, as the SOURCE_CONCLUSION itself says). Statement fields, DEPS, locators (S2.md L460-L462 checked) are fine (Fix F11)
FAIL lem:6.11#step-one-plus-nu-glue: SOURCE_CONCLUSION states the full conclusion of Lemma 6.11 while DEPS is empty, so the node alone "proves" the lemma without the Tauberian input and the leaf is redundant; the phrase "mu1-related with C y^nu leading term" is not a statement. By S3 G11 the glue has two sides: from the 1+nu expansion to the Laplace expansion of T_2(x)=int_x^inf P(X>u)du (input of the chain), and the monotone-density passage from the chain's output to P(X>R); it must therefore depend on ext:dlqg1-tauberian (Fix F10)
FAIL cor:1.13#route-skipfree (locators only): part 1's F3 asked to move the EDGE locators of this node and of the step to review/source-audit/S4.md#2.2-item2@L159-L159; only STATEMENT_SOURCE/PROOF_SOURCE and one step edge were moved. The seven EDGE locators still point to bg25-v2.txt L5510-L5518, the continuum argument the route replaces (Fix F9). Mathematics: PASS, the DEPS (iid, skip-free, centered, tail (1.18)) plus the step supply the hypotheses of the leaf
FAIL cor:1.13#skipfree-first-passage (locators only): PROOF_SOURCE and six EDGE locators point to the continuum proof, not to S4 G7 (Fix F9). Mathematics: the statement matches (7.21); hypotheses of ext:standard-stable-domain-scale (iid, centered, regularly varying upper tail alpha=d_S/2 in (1,2), increments >= -1 from Prop 1.7(iii)) are all supplied by the DEPS; see Section 2 items 1 and 2 on redundancy of the Kemperman leaf
PASS ext:standard-stable-domain-scale (all template fields present; the statement is a true consequence of the stable FCLT plus unbounded variation of the limit; see Section 4 question 2 on the citation)

### A. PROPOSED coverage items

PASS inv:definition:1.1 (disposition NODE def:1.1)
PASS inv:definition:1.2 (disposition NODE def:1.2)
PASS inv:remark:2.2 (disposition NODE thm:1.9.va#eq1.14, whose conclusion c_L = c_ell/Gamma(1-d_L/2) is the relation of Remark 2.2, proof at L3379-L3381 "as claimed in Remark 2.2"; consistent with AUTO-15; see Section 4 question 1 on the literal reading of R2)
PASS inv:remark:2.4 (disposition NODE rem:2.4; edge to its consumer verified)

### B. Records changed after review

FAIL prop:4.3.sdp#route-x (see above, F3)
PASS inv:proposition:4.3 (coverage item; lists both routes and both new step nodes; unchanged by my fixes)
FAIL inv:proposition:4.6 (coverage item; must list the two new step nodes of F5, F6 (Fix F8))
PASS inv:lemma:5.9 (lists the adapter)
PASS inv:lemma:6.11 (lists the glue)
PASS inv:L4640:bg25-sdp-skipfree (the (7.21) item; lists route-skipfree, the step, the stable-domain leaf, the Levy-regularity chain and the Kemperman leaf)
PASS inv:remark:2.2 (see above)
FAIL lem:5.9#route-dlqg1 (minor: EDGE rationale "r=1-e^{-y}", Fix F11); DEPS ext:dlqg1-tauberian + adapter are right for the leaf's hypotheses (pgf-defect form, integer Z)
FAIL lem:6.11#route-dlqg1 (follows F10: after the glue depends on the leaf the route's direct edge to the leaf is merely transitive; the route NOTE "modeled by its top-level input only" is then stale)
PASS thm:1.9.vb#step1-notation (EDGE to rem:2.4 at L4432-L4434 is the use site "as in Remark 2.4")
PASS def:4.1 (DEPS def:1.2 and locator correct; the NOTE still says XDP distances are not nodes, stale: Fix F15, cosmetic)
PASS thm:1.9.va#eq1.14 (statement and edges; its NOTE refers to a node `rem:2.2` that does not exist: Fix F16, cosmetic)

### C. lem:3.5 closure and the named chains

PASS lem:3.5 (root: all four source-statement fields re-derived from L1526-L1550 and the frozen file lemma_3_5.lean: J containing (1,-1); two conjuncts sharing only (J,n,l,r); both conclusions, positivity assumption on the conditioning event; FROZEN_* equal the manifest row; edge locators L1526-L1550 correct)
FAIL lem:3.5#j-bijection (minor): the claim is about "the KMSW procedure" (L1527), the step uses it but def:3.3 is not a DEP (the root has it, the step does not) (Fix F12)
FAIL lem:3.5#j-law (minor): same, "the image M_n of Z under the KMSW procedure" (L1539) (Fix F12)
PASS def:FacesIn, def:weightRepJ, ext:bgw26a-thm2.5, ext:bgw26a-cor2.6, ext:kmsw19-thm2, eq:3.4, def:3.1, def:3.2, def:3.3 (L1370-L1505 re-read: case split, face type (y+1,x+1), x>s case, translation invariance), def:1.3, eq:1.6, asm:weights
PASS cor:1.11 (root; fields vs L567-L591, one C for three bullets, constants C depends on delta only)
PASS cor:1.11#proof (L4796-L4817; DEPS cor:7.3, RN-bound, delta-rescale, marginal-transfer, eq:7.8)
PASS cor:1.11#RN-bound (C_r/C~_r <= sup U/(l+1) <= M and (l+1)/U <= M give dP~/dP <= M^2; both well-definedness roots are DEPS)
PASS cor:1.11#marginal-transfer
PASS cor:1.11#delta-rescale (delta/M^2 in (0,1) since M >= 2, the hypothesis of Cor 7.3 for the smaller delta)
PASS def:1.10.wd (root; footnote 9 positivity is read as a premise of the paper but is proved in def:1.10.wd#positivity, fields match the Lean statement which has no hypothesis)
PASS def:1.10.wd#proof, def:1.10.wd#boundary-length (L(tau)=ell(m) from Lemma 2.7(1), the +1 checks), def:1.10.wd#total-mass (sum (l+1) c^s prod omega^f = C'_r E[L(tau)+1|E], from (7.3) and (7.4)), def:1.10.wd#positivity (C'_r = P(E) in (0,1), SOURCE_GAP honest)
PASS def:1.10.prob, def:1.10.prob#proof, def:1.10.prob#normalize
PASS def:7.2.wd, def:7.2.prob (roots; fields vs L4739-L4764)
PASS def:7.2#marginal-mass (telescoping sum_{j=0}^{l} (U(j)-U(j-1)) = U(l), U(-1)=0), def:7.2#finite, def:7.2#positive (footnote 24 locator L4805-L4809 verified), def:7.2#pair-space (a formal note; see Section 2 item 5)

## 2. Other findings

1. cor:1.13#skipfree-first-passage: the leaf ext:standard-stable-domain-scale already gives (7.21) for any iid centered integer walk with regularly varying upper tail of index alpha in (1,2) (min over n <= k below -a k^{1/alpha} with probability tending to 1 as a -> 0). Consequently ext:standard-skipfree-first-passage (Kemperman) and prop:1.7.iii are used by nothing in the argument as the leaf is stated; the DEPS are over-complete but harmless (the route does not prove less). I did not remove them because AUTO-16 explicitly names a skip-free first-passage argument; see question 2.
2. The leaf's hypotheses as printed in its TITLE omit control of the lower tail; its SOURCE_HYPOTHESES say "domain of attraction of a spectrally positive alpha-stable law", which is what Prop 1.7(iii) (increments >= -1) plus (1.18) supply. Fine, but the application note should say so; no fix.
3. Route X record, steps 8 and 9, disagree on which first step yields S = X(1)-Y(1) = 0: step 8 says "step 1 a face: x_1 = y_1, S = 0" and "step 1 east ... S = A+B+C", step 9 (and the printed equations (4.5)/(4.6)) say east gives mass nu(east) at m = 0. Step 9 is the consistent one (multiplying (4.6) by G conj(H) gives nu(east) + sum nu(-x,y) G^{y+1} conj(H)^{x+1} = G conj(H) with eq:4.15 on the right). F2 restates the bridge by step 9. This is a defect of the design record (a CORPUS file, not a source); question 3.
4. Prop 4.3 route nodes (ldp and sdp) both list prop:4.5, prop:4.6 and prop:4.3#r-choice that are already reached through the step nodes; this is merely transitive, not wrong, and I leave it.
5. def:7.2#pair-space and def:MRightMarked state that rooted bipolar maps have trivial automorphism group, which the paper does not say; S4 Q5 calls it a formal note. Plausible, and it is exposed as a node; I accept it. If the author wants strictness, prefix its NOTE with SOURCE_GAP: S4 Q5.
6. prop:4.7 (root) states a "leftmost XDP geodesic" but has no def:1.2 DEP (Fix F13). The same observation applies to about twenty inner steps (prop:4.6#geo-*, lem:5.3#..., bg25: steps); they sit below roots that carry def:1.2 and I did not add edges to them.
7. Vocabulary edges to def:1.1: only def:1.2 depends on def:1.1. Statements using "bipolar-oriented map" (def:1.3, lem:3.5, Section 7 laws) do not. No root consumes def:1.1 except through def:1.2; I treat this as acceptable vocabulary coverage.
8. Non-anchor check: every record in A, B, C other than the 48 roots has FROZEN_* equal to `-`; the roots I touched (lem:3.5, cor:1.11, def:1.10.wd/prob, def:7.2.wd/prob) match graph/anchor-table.md rows.
9. Reachability of the new nodes: after F5, F6 the nodes prop:4.6#route-x-entry-formula and prop:4.6#route-x-law-of-A are reachable from prop:4.6 through prop:4.6#route-x; adapter, glue, stable-domain leaf, route-x steps are reachable from their anchors as before.

## 3. Fixes

### F1 prop:4.3#route-x-combine
Complete DEPS and EDGE lines (the other fields are unchanged).
```
DEPS: eq:4.16, prop:4.5, eq:4.15, prop:4.3#route-x-case-bridge, prop:4.3#r-choice, def:charFunG, def:charFunH, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii, prop:4.2.v
EDGE: eq:4.16 | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: eq:4.15 | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: prop:4.3#route-x-case-bridge | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: prop:4.3#r-choice | review/plans/funceq-design.md#route-x@L27-L27 | choice of r by division by GH
EDGE: def:charFunG | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: def:charFunH | review/plans/funceq-design.md#route-x@L25-L27 | input of prop:4.3#route-x-combine (Route X record)
EDGE: prop:1.7.i | review/plans/funceq-design.md#route-x@L25-L26 | iid increments of X on s>=0, so X'(j+1) has characteristic function G^{j+1}
EDGE: prop:1.7.ii | review/plans/funceq-design.md#route-x@L25-L26 | identically distributed increments of X on s>=0
EDGE: prop:4.2.i | review/plans/funceq-design.md#route-x@L25-L26 | iid increments of Y, so Y'(i+1) has characteristic function H^{i+1}
EDGE: prop:4.2.ii | review/plans/funceq-design.md#route-x@L25-L26 | identically distributed increments of Y
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L25-L26 | independence of Y and X restricted to the nonnegative integers, so the characteristic function of X'(j+1)-Y'(i+1) factorizes
NOTE: Added by reviewer-global-1 (fix F1), completed by the orchestrator; reviewer-global-3 added the five edges for the product formula P^{j+1} Q^{i+1} of record step 9 (without them the node used ingredients that were not DEPS). Route X record steps 9-10 (L25-L27).
```

### F2 prop:4.3#route-x-case-bridge
```
SOURCE_CONCLUSION: the Busemann functions of M_{1,inf} have the laws of those of M_{0,inf}; and the first-step decomposition P(X(1)-Y(1)=m) = 1_{m=0} nu(east) + sum_{i,j>=0} nu(face i j) P(X'(j+1)-Y'(i+1)=m) holds (Route X record step 9), obtained by the case analysis of record step 8 with nu(east) P(E^1_ij) = nu(face i j) and the conditional laws of Prop 4.6
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#kmsw-explored, prop:4.6, prop:4.2.i, prop:4.2.ii, prop:4.2.v, prop:4.5, def:EEvent
EDGE: prop:4.3#setup-M1 | review/plans/funceq-design.md#route-x@L23-L24 | Busemann functions of M_{1,inf} with the laws of X, Y, Y_{-1}
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L23-L24 | KMSW procedure: lambda_0 is the only edge of time < 1 so distances from vertices other than x_0 agree in M_0 and M_1
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L23-L24 | M_{0,inf} as the KMSW map
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws of the three increments used for A+B+C
EDGE: prop:4.2.i | review/plans/funceq-design.md#route-x@L23-L24 | iid increments of Y
EDGE: prop:4.2.ii | review/plans/funceq-design.md#route-x@L23-L24 | identically distributed increments of Y
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L23-L24 | independence of Y and X restricted to the nonnegative integers
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij) = nu(face i j)/nu(east) weights the cases
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L23-L24 | the events E^1_ij of the shifted walk
NOTE: Added by reviewer-global-1 (fix F1), completed by the orchestrator: Route X record step 8 (L23-L24); case bridges proved directly (packet P7) instead of being read off Figure 6. reviewer-global-3: the case labels of record step 8 (which first step gives S = 0) contradict record step 9 and the printed (4.5)/(4.6); the conclusion above follows step 9, which is the only reading consistent with (4.6) times G conj(H); the author should confirm (see global-3 review, question 3).
```

### F3 prop:4.3.sdp#route-x
Replace the DEPS and EDGE lines by the same structure as prop:4.3.ldp#route-x (the SDP and LDP forms differ only in (P,Q) and are both covered by the step nodes, whose SOURCE_HYPOTHESES say XDP in {LDP, SDP}).
```
DEPS: prop:4.3#route-x-combine, prop:4.3#route-x-case-bridge, prop:4.5, prop:4.6, prop:4.3#r-choice
EDGE: prop:4.3#route-x-combine | review/plans/funceq-design.md#route-x@L25-L27 | assembly of (4.6) from the first-step decomposition and the product formula
EDGE: prop:4.3#route-x-case-bridge | review/plans/funceq-design.md#route-x@L23-L24 | M_{1,inf} vs M_{0,inf} and the first-step decomposition
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij)
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws of the Busemann increments
EDGE: prop:4.3#r-choice | review/plans/funceq-design.md#route-x@L27-L27 | choice of r
```

### F4 prop:4.6#route-x-locality
```
TITLE: Route X locality: x'_0 = x_{-1}, x'_{j+1} = y_J and the z-path are determined by the walk up to tau; every path from x_{-1} stays in M_{tau,inf}
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L12-L15
SOURCE_CONCLUSION: on E^k_ij with 1 <= k <= i the entry vertex data of M_{tau,inf} in M_{0,inf} (x'_0 = x_{-1}, x'_{j+1} = y_J with J = i+1-k, the z-path equal to the leftmost path of M') are functions of the walk up to tau; every directed path from x_{-1} uses only edges of time >= tau, hence B = X'(j+1) and C = -Y'(1); with the strong Markov property at tau the walk after tau is independent of the walk up to tau and has the law of Z
DEPS: def:3.3, def:1.4#kmsw-explored, def:4.3#walk, def:tauNeg, def:EEvent, ext:bgw26a-lem2.13, ext:bgw26a-lem4.2, ext:standard-strong-markov, prop:4.6#J-index
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:4.3#walk | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:tauNeg | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: ext:bgw26a-lem2.13 | review/plans/funceq-design.md#route-x@L12-L15 | M_{tau,inf} as the submap explored by KMSW after time tau
EDGE: ext:bgw26a-lem4.2 | review/plans/funceq-design.md#route-x@L14-L15 | Claim R: the vertices reachable from x_{-1} = lambda_tau^- lie in the submap of time >= tau (reachability, BG25 Lemma 5.2 analogue)
EDGE: ext:standard-strong-markov | review/plans/funceq-design.md#route-x@L8-L8 | the walk after tau is fresh and independent of F_tau
EDGE: prop:4.6#J-index | review/plans/funceq-design.md#route-x@L12-L12 | J = i+1-k so y_J = y_{i+1-k}
NOTE: Added by reviewer-global-1 (fix F2), completed by the orchestrator; reviewer-global-3 restricted it to record steps 2-4 (L12-L15) and added the reachability input ext:bgw26a-lem4.2 for Claim R (record step 4). Record step 5 is node prop:4.6#route-x-entry-formula, step 7 is node prop:4.6#route-x-law-of-A.
```

### F5 new prop:4.6#route-x-entry-formula
```
NODE: prop:4.6#route-x-entry-formula
KIND: step
TITLE: Route X entry formula: A = opt over s of [c_s + X'(j+1+s) - X'(j+1)] with c_s measurable with respect to the walk up to tau
STATEMENT_SOURCE: review/plans/funceq-design.md#route-x@L16-L17
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L16-L17
CONTRACT_ID: B.prop_4_6_route_x_entry_formula
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; XDP in {LDP, SDP}; on E^k_ij with 1 <= k <= i; A = XDP(x_0,w) - XDP(y_J,w) for w far away, B and C as in record step 3
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: directed paths from x_0 enter the future region M_{tau,inf} only through the vertices x'_m with m >= j+1, so A = opt_{0<=s<=ell} [c_s + X'(j+1+s) - X'(j+1)] with opt = max (LDP) resp. min (SDP) and c_s the past-subquiver distance from x_0 to the s-th vertex of the old upper-right path; c_s is measurable with respect to the walk up to tau, so A is a function of that data and of the increments of X' with index >= j+2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#route-x-locality, def:3.3, def:1.4#kmsw-explored, ext:bgw26a-lem4.4, prop:1.5, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L16-L17 | entry vertices and locality of paths
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L16-L17 | KMSW procedure: past subquiver and old upper-right path
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L16-L17 | M_{0,inf} as the KMSW map
EDGE: ext:bgw26a-lem4.4 | review/plans/funceq-design.md#route-x@L16-L17 | leftmost XDP geodesics from the entry vertices coalesce, so X' increments are the Busemann increments of M'
EDGE: prop:1.5 | review/plans/funceq-design.md#route-x@L16-L17 | X' is the Busemann function of M_{tau,inf} along its boundary vertices
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L16-L17 | Y along beta_0^V in the definition of A
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-3 (fix F5). Route X record step 5 ("the new idea"); the paper uses the submap route instead. Exposed as a step because the joint independence of A, B, C (record step 6) is read off this formula and no other node states it. SOURCE_GAP: the planar-topology part (paths from x_0 enter the future region only through {x'_m : m >= j+1}; Lean exists_ring_dart) has no source-level dependency; the design record is not a source (EXTRACTION_SPEC section 3).
```

### F6 new prop:4.6#route-x-law-of-A
```
NODE: prop:4.6#route-x-law-of-A
KIND: step
TITLE: Route X law of A: Y(J) is a function of the hat-map and 1_E an event of the dual hat-map, so A given E has the law of Y(0) - Y(i+1-k)
STATEMENT_SOURCE: review/plans/funceq-design.md#route-x@L20-L22
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L20-L22
CONTRACT_ID: B.prop_4_6_route_x_law_of_A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; XDP in {LDP, SDP}; nu(-i,j) > 0, E^k_ij with 1 <= k <= i
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Y(J) is a measurable function of the hat-map of M_{0,inf}, and 1_E is an event of the dual hat-map (the face left of the root edge has type (j+1,i+1), k = number of its right-boundary edges before x_0); by the independence of the two hat-maps Y(J) is independent of E, and J = i+1-k on E, so the law of A = Y(0) - Y(J) given E is the law of Y'(0) - Y'(i+1-k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-prop4.1, prop:4.6#route-x-locality, prop:4.6#J-index, def:EEvent, prop:4.2.exists_y, def:4.1#paths-yz, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop4.1 | review/plans/funceq-design.md#route-x@L20-L22 | the hat-map and the dual hat-map of M_{0,inf} are independent
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L20-L22 | strong Markov at tau and shift invariance of the walk after tau
EDGE: prop:4.6#J-index | review/plans/funceq-design.md#route-x@L20-L20 | J = i+1-k on E
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L21-L22 | the event E^k_ij read as a ball event of the dual hat-map
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L20-L21 | Y along beta_0^V
EDGE: def:4.1#paths-yz | review/plans/funceq-design.md#route-x@L20-L21 | the path beta_0^V and its labelling y_k
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L21-L22 | KMSW face of type (j+1,i+1) added at time tau
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-3 (fix F6). Route X record step 7, the bridges (L-A2) and (L-A3) that the record calls the riskiest part. SOURCE_GAP: neither bridge is in the paper or in [BGW26a]; the design record is not a source.
```

### F7 prop:4.6#route-x
Complete DEPS and EDGE lines; ext:bgw26a-prop4.1 moves into the law-of-A step and is deleted here.
```
DEPS: prop:4.6#route-x-locality, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A, ext:bgw26a-lem4.4, prop:4.2.v, prop:4.2.exists_y, prop:4.2.exists_z, prop:1.5, prop:4.5#as-finite, prop:1.7.i, prop:4.5
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L12-L15 | locality and strong Markov
EDGE: prop:4.6#route-x-entry-formula | review/plans/funceq-design.md#route-x@L16-L17 | A as a function of F_tau data and the increments of X' with index >= j+2
EDGE: prop:4.6#route-x-law-of-A | review/plans/funceq-design.md#route-x@L20-L22 | law of the first increment given E
EDGE: ext:bgw26a-lem4.4 | review/plans/funceq-design.md#route-x@L12-L12 | leftmost path of M' and leftmost XDP geodesics
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L18-L19 | Y' independent of X' restricted to N (record step 6)
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L13-L13 | Y in the increments A, B
EDGE: prop:4.2.exists_z | review/plans/funceq-design.md#route-x@L13-L13 | Y_{-1} in the increment C
EDGE: prop:1.5 | review/plans/funceq-design.md#route-x@L13-L13 | X in A + B = X(0)-X(-1)
EDGE: prop:4.5#as-finite | review/plans/funceq-design.md#route-x@L10-L11 | a.s. finiteness of tau
EDGE: prop:1.7.i | review/plans/funceq-design.md#route-x@L18-L19 | independent increments of X' (record step 6)
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L10-L10 | P(E) > 0 for the conditioning
```

### F8 inv:proposition:4.6
```
ITEM: inv:proposition:4.6
KIND: proposition
SOURCE: source/paper.txt#proposition_4_6@L1875-L1903
DISPOSITION: NODE prop:4.6, prop:4.6#route-paper, prop:4.6#route-x, prop:4.6#route-x-locality, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A
REASON: Prop 4.6: frozen anchor with the paper route and the AUTO-10 Route X (locality, entry formula and law-of-A steps)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: -
```

### F9 cor:1.13#route-skipfree and cor:1.13#skipfree-first-passage
Route node: replace all seven EDGE lines (targets and DEPS unchanged).
```
EDGE: prop:1.7.iii | review/source-audit/S4.md#2.2-item2@L159-L159 | X(k)-X(k-1) >= -1 for k >= 1 (SDP): downward skip-free
EDGE: prop:1.7.i | review/source-audit/S4.md#2.2-item2@L159-L159 | independence of the increments
EDGE: prop:1.7.ii | review/source-audit/S4.md#2.2-item2@L159-L159 | identical distribution of the increments on k >= 1
EDGE: thm:1.9.vb | review/source-audit/S4.md#2.2-item2@L159-L159 | tail (1.18) of the upward jump, index d_S/2
EDGE: thm:1.9.vb_centered | review/source-audit/S4.md#2.2-item2@L159-L159 | centered increments
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | 3/4 -> 2/d_S in the statement (7.21) that the route proves
EDGE: cor:1.13#skipfree-first-passage | review/source-audit/S4.md#2.2-item2@L159-L159 | first-passage bound for the skip-free centered walk X restricted to [0,inf) gives (7.21)
```
Step node: replace PROOF_SOURCE and six EDGE lines.
```
PROOF_SOURCE: review/source-audit/S4.md#2.2-item2@L159-L159
EDGE: ext:standard-skipfree-first-passage | review/source-audit/S4.md#2.2-item2@L159-L159 | hitting-time theorem P(T_m = n) = (m/n) P(S_n = -m)
EDGE: prop:1.7.iii | review/source-audit/S4.md#2.2-item2@L159-L159 | downward skip-free increments
EDGE: prop:1.7.i | review/source-audit/S4.md#2.2-item2@L159-L159 | independent increments
EDGE: prop:1.7.ii | review/source-audit/S4.md#2.2-item2@L159-L159 | identically distributed increments for k >= 1
EDGE: thm:1.9.vb | review/source-audit/S4.md#2.2-item2@L159-L159 | regularly varying upward tail of index d_S/2
EDGE: thm:1.9.vb_centered | review/source-audit/S4.md#2.2-item2@L159-L159 | centered increments
EDGE: ext:standard-stable-domain-scale | review/source-audit/S4.md#2.2-item2@L159-L159 | scale passage for the walk X on [0,inf)
```

### F10 lem:6.11#step-one-plus-nu-glue and lem:6.11#route-dlqg1
Glue node:
```
SOURCE_CONCLUSION: from E e^{-yX} = 1 - mu1 y + C y^{1+nu} + o(y^{1+nu}): E X = mu1 and int_0^inf (1-e^{-yx}) P(X>x) dx = C y^nu + o(y^nu), i.e. the Laplace expansion of T_2(x) = int_x^inf P(X>u) du (non-increasing) in the form consumed by the DLQG1 Laplace-Tauberian chain; and from the chain's tail asymptotic for T_2 the monotone-density passage to P(X>R) = (C nu/Gamma(1-nu)) R^{-nu-1} + o(R^{-nu-1}) as R -> infinity
DEPS: ext:dlqg1-tauberian
EDGE: ext:dlqg1-tauberian | review/source-audit/S3.md#G11@L179-L179 | the chain (Karamata and monotone density pieces) is applied to T_2 between the two halves of the glue
NOTE: SOURCE_GAP: S3 G11/Q1: not a source step (paper cites a Tauberian theorem); needed by AUTO-3/AUTO-5. reviewer-global-3: the node now depends on the leaf, since its conclusion (the full tail asymptotic) cannot hold without the Tauberian input.
```
Route node (delete the EDGE line to `ext:dlqg1-tauberian`; the leaf is now reached through the glue):
```
DEPS: lem:6.11#step-one-plus-nu-glue
EDGE: lem:6.11#step-one-plus-nu-glue | source/paper.txt#lem6.11@L4203-L4214 | glue from the 1+nu Laplace expansion to the tail asymptotic through the DLQG1 chain
```

### F11 lem:5.9#step-laplace-to-pgf-adapter and lem:5.9#route-dlqg1
Adapter:
```
TITLE: Adapter from the Laplace expansion of an integer law to the pgf-defect form (substitution r=e^{-y}, 1-r = 1-e^{-y} ~ y)
```
Route node (replace the second EDGE line):
```
EDGE: lem:5.9#step-laplace-to-pgf-adapter | source/paper.txt#use-site@L3361-L3361 | substitution r=e^{-y} (1-r ~ y) converts Psi(y)=1-C y^nu(1+o(1)) into the pgf-defect form
```

### F12 lem:3.5#j-bijection and lem:3.5#j-law
j-bijection (replace DEPS and add edge; the existing three EDGE lines stay):
```
DEPS: ext:bgw26a-thm2.5, ext:kmsw19-thm2, def:FacesIn, def:3.3
EDGE: def:3.3 | source/paper.txt#lem-3.5-bij@L1526-L1528 | the KMSW procedure that restricts to the bijection
```
j-law (replace DEPS and add edge; the existing five EDGE lines stay):
```
DEPS: lem:3.5#j-bijection, ext:bgw26a-cor2.6, eq:1.6, def:weightRepJ, def:1.3, def:3.3
EDGE: def:3.3 | source/paper.txt#lem-3.5-law@L1538-L1540 | the image M_n of Z under the KMSW procedure
```

### F13 prop:4.7
```
DEPS: ext:bgw26a-prop3.7, ext:bgw26a-lem4.5, ext:bgw26a-lem4.4, def:1.4, def:1.4#xk, def:1.2
EDGE: def:1.2 | source/paper.txt#prop-4.7@L1908-L1908 | XDP geodesics (shortest or longest directed paths) of Definition 1.2
```

### F14 (none)
Reserved; no fix.

### F15 def:4.1
```
NOTE: Includes the displays (4.3) and (4.4) (folded; coverage items eq:4.3 and eq:4.4 map here). XDP_M distances are those of Definition 1.2 (def:1.2, a DEP since global review part 1). Same notion as [BGW26a, Definition 1.5].
```

### F16 thm:1.9.va#eq1.14
```
NOTE: Remark 2.2 (no separate node; ERRATA AUTO-15) records exactly the relation c_L=c_ell/Gamma(1-d_L/2) proved here and is covered by this node (coverage item inv:remark:2.2). DEPS point to the root prop:2.1 (its statement).
```

## 4. Unresolved questions

1. ERRATA R2 says Remarks 2.2, 2.4, 3.4 "stay in as graph nodes"; AUTO-15 covers Remark 2.2 by the display node thm:1.9.va#eq1.14 because a separate node would feed no root (the paper never uses the remark, L3381 only says "as claimed in Remark 2.2"). Should Remark 2.2 be an actual node (for example a non-root claim node depending on prop:2.1 and thm:1.9.va#eq1.14, accepted as an exception to the "feeds a root" invariant), or is the AUTO-15 coverage final?
2. ext:standard-stable-domain-scale packages "stable FCLT plus 0 is regular for the half-line for a spectrally positive stable process of unbounded variation" as a single standard external citing Feller XVII.5, which does not literally contain this statement. This is the same content that S4 G7 says the Lean proof would need to supply (fluctuation theory of the limit process) or replace by a discrete argument. With this leaf, the Kemperman leaf and Prop 1.7(iii) are unused. Is the leaf acceptable as an external boundary for the Lean side, or should the skip-free route be modelled so that the hitting-time identity really is used and a local limit theorem (or a smaller leaf) supplies only the scale?
3. Route X record (review/plans/funceq-design.md), steps 8 and 9 disagree about which first step gives S = X(1)-Y(1) = 0 (east in step 9 and in the printed equations; the face step in step 8). F2 follows step 9. The design record should be corrected, and the author should confirm the east/face assignment before the first-step analysis is formalized.
4. The Route X entry formula (record step 5) and the bridges (L-A2), (L-A3) (record step 7) are the new mathematics of the re-route and have no source. They are modelled as SOURCE_GAP steps (F5, F6). Does the author accept that the AUTO-10 re-route rests on unreviewed design-record arguments (the record flags L-A3 as riskiest), or should Prop 4.6 be proved by the paper route (whose own submap steps are SOURCE_GAP nodes) for the anchor?
5. Whether ext:bgw26a-lem4.2 is the right sealed input for Claim R (BG25 Lemma 5.2 / Lean contain_paths) is my reading of its statement in the graph; the dependency is stated for the quadrant/hat-map reachability, and Claim R is used for x_{-1} at the random time tau. The orchestrator should check the sealed statement quantifies over all n simultaneously (the node says "almost surely, for every vertex of the submap").
