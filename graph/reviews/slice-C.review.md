# Slice C topology review

REVIEWER: reviewer-C/sonnet
SLICE: C (L2374-L3536, section 5; Appendix A L5223-L5733)
RECORDS REVIEWED: the 150 nodes with EXTRACTOR extractor-C/sonnet (DEPGRAPH.md) and the 185 coverage items with EXTRACTOR extractor-C/sonnet (DEPGRAPH_COVERAGE.md) plus the one coverage item with EXTRACTOR orchestrator (inv:remark:2.2, 186 items in all). The orchestrator's merge edits sit inside extractor-C records (eq:3.1 on prop:2.1#eps-delta-asymptotics; coverage attachments of ext nodes) and were reviewed as part of them.

Source spans re-read: paper.txt L2374-L3536 in full (Sections 5.1-5.4: (5.1)-(5.46), Lemmas 5.1, 5.3, 5.4, 5.8, 5.9, Props 5.2, 5.5, 5.6, 5.7, proofs of Prop 2.1, (1.14), (1.15)-(1.16)); L5223-L5733 in full (Appendix A, Lemmas A.1-A.8); L440-L500 (Thm 1.9 (va) statement); L1060-L1135 (Prop 2.1, Remarks 2.2, 2.4, Prop 2.3); L1335-L1367 (conventions (3.1)-(3.3)); L2290-L2330 (Cor 4.8 statement); source/busemann.txt Lemma 2.7 (for the boundary-length external). Also read: EXTRACTION_SPEC.md, ERRATA.md (R2, AUTO-2..5, AUTO-15, E-4), MERGE_NOTES.md, inventory.json and anchor-table.md rows for slice C, the statements of Frozen/Anchors/prop_5_7_extension.lean, prop_5_7_gradient.lean, Frozen/Defs/halfDiskOpen.lean, halfDiskPunctured.lean. Cross-slice nodes consumed (eq:1.6-1.10, def:dL, def:laplacePsi, prop:1.5, prop:1.7.*, prop:4.2.*, prop:4.3.ldp, prop:4.5, cor:4.8, def:EEvent, lem:3.5, def:3.1/3.3) were read for statement content only. I did not read the source audits S1-S4 in full; the SOURCE_GAP notes that cite them were judged against the raw source.

Mechanical checks run on the merged files (all clean for slice C): every DEPS/ROUTES target exists; EDGE targets equal DEPS plus ROUTES for every slice C node; no cycle in the whole graph (666 nodes); the four anchors of slice C (prop:5.7.a, prop:5.7.b, def:halfDiskOpen, def:halfDiskPunctured) carry FROZEN_FILE/DECL/ANCHOR_ID/ABI and CONTRACT_VERSION identical to anchor-table.md; the other 146 nodes have `-` in FROZEN_*; every slice C inventory item (120) has a coverage record, and every slice C node is named by at least one coverage item; every slice C node has a consumer (the graph has no unreachable slice C node; the Appendix A SDP lemmas A.6, A.8 and the Prop 5.7 anchors feed slice D, ext:dlqg1-tauberian feeds lem:6.11#route-dlqg1; prop:2.1#proof and thm:1.9.va#proof feed the roots through prop:2.1 and thm:1.9.va); the frozen statements of prop:5.7.a/b and both domain definitions agree with the record fields and with L3004-L3028.

Tally: nodes 150 reviewed, 137 PASS, 13 FAIL. Coverage items 186 reviewed, 186 PASS, 0 FAIL. New records proposed: none.

Judgement on the orchestrator's decisions (made independently):
- AUTO-3/AUTO-5 route for Lemma 5.9: accepted as modelling. lem:5.9 has empty DEPS and three route nodes (two source citations joined by "or", one DLQG1 route by its top-level input ext:dlqg1-tauberian). The integer-valued restriction of the DLQG1 route is discharged at both consumers (thm:1.9.va#eq1.14 via prop:1.7.iii, eq:5.41 via prop:4.2.iii). The pgf-defect adapter is a recorded SOURCE_GAP-like note on the route; per spec section 3 a re-route is modelled by its top-level inputs only, so no adapter node is required.
- eq:3.1 attached to prop:2.1#eps-delta-asymptotics: the dependence is harmless (it fixes the square-root convention used in (5.39)-(5.40); for positive reals it is vacuous) but the EDGE locator is wrong (F7). Keep the edge with a corrected locator.
- Remark 2.2 covered by thm:1.9.va#eq1.14 (AUTO-15): accepted. The relation c_L = c_ell/Gamma(1-d_L/2) is literally in that node's conclusion (L3378-L3381, "as claimed in Remark 2.2"), and eq:5.41 consumes it through its edge to thm:1.9.va#eq1.14. No separate node is needed and no content is lost.
- Orchestrator attachments of ext nodes to coverage items of their consumers (abr01 thm 2.4/cor 2.5, poisson, schwarz to inv:proof:L3026; taylor and dominated convergence to inv:proof:L2423; minimum principle to inv:proof:L5509; weierstrass to inv:lemma:A.1): accepted, each ext node is cited in the paragraph the item covers.
- Figure 7 EXCLUDED: accepted; the equality of the two yellow regions is stated in the text as (5.16).
- Footnotes 17, 19, 20, 22 excluded; footnote 18 (verifies Fel71 hypotheses) is carried by ext:fel71-xviii.5-thm1; footnote 21 is recorded in prop:5.7#laurent-removable NOTE: accepted.

Other observations (no verdict change):
- prop:5.7#laurent-removable bundles oddness, orthogonality, d_n=0 and the harmonic extension of the series. It is a single paragraph of the source with no missing bridge, so it passes; the extractor already flags the Lean size (S2 G7). Splitting is optional.
- The SOURCE_GAP notes of this slice (lem:5.3#planarity-w, #z-endpoint-case, #E01prime-description, #stage-map, prop:5.6#U2-growth, thm:1.9.va#step4-moments-AB, lem:A.6#sin-bound) each state an asserted bridge without supplying an argument. Pass.
- eq:5.4 is stated for t in (-r,r), as in the source ("Thanks to Proposition 4.3"); only the scope text is wrong (F1).

## 1. Node verdicts

PASS ext:bgw26a-lem2.7
PASS ext:bgw26a-lem2.8
PASS ext:bgw26a-lem2.14
PASS ext:bgw26a-lem2.15
PASS ext:fel71-xii.7-thm1a
PASS ext:fel71-xviii.5-thm1
PASS ext:fel71-example-c-p447
PASS ext:bgt87-cor8.1.7
PASS ext:abr01-thm9.17
PASS ext:abr01-thm2.4-cor2.5
PASS ext:sch14-prop1.21
PASS ext:standard-taylor-integral-remainder
PASS ext:standard-dominated-convergence
PASS ext:standard-doob-maximal-inequality
PASS ext:standard-poisson-halfplane
PASS ext:standard-schwarz-reflection-harmonic
PASS ext:standard-weierstrass-holomorphic-limits
PASS ext:standard-minimum-principle-harmonic
PASS ext:dlqg1-tauberian
PASS eq:5.1
PASS eq:5.2
PASS eq:5.3
FAIL eq:5.4: F1: CONSTANT_SCOPE/SOURCE_QUANTIFIERS tie r to (5.3) although (5.4) is derived from Prop 4.3 alone and has no DEPS on eq:5.3 (Fix F1)
PASS eq:5.6
PASS eq:5.7
PASS lem:5.1#expectation
PASS lem:5.1#bound-A
PASS lem:5.1#limit-A
PASS lem:5.1#atom-complement
PASS eq:5.8
PASS lem:5.1
PASS eq:5.9
PASS eq:5.13
FAIL eq:5.14: F2: applies Lemma 5.1, whose premise "the equation (5.4) holds near 0" is a source premise, but no edge to eq:5.4 discharges it at this application (Fix F2)
PASS prop:5.2#bounded
PASS prop:5.2#limit-roots
PASS prop:5.2#select-root
PASS prop:5.2#error-5.10
PASS prop:5.2#arg-5.11
PASS prop:5.2#modulus-5.12
PASS prop:5.2#negative-t
PASS prop:5.2
PASS lem:5.3#E01-region
PASS lem:5.3#geodesics-coalesce
PASS lem:5.3#planarity-w
PASS lem:5.3#z-endpoint-case
PASS lem:5.3#length-inequality
PASS lem:5.3#bound-X1
FAIL lem:5.3#mirror-construction: F3: carrier change undeclared: E_{0,1} is defined in the one-sided map M_{0,inf} (leftmost paths of M_{0,inf}) but phi(E_{0,1}) is taken inside phi(M_{-inf,inf}); the identification of the two edge sets is asserted, not argued (needs SOURCE_GAP) (Fix F3)
PASS eq:5.16
PASS lem:5.3#mirror-law
PASS lem:5.3#E01prime-description
PASS lem:5.3#walk-setup
PASS lem:5.3#stage-map
PASS lem:5.3#UR-count
PASS eq:5.17
PASS lem:5.3#reversed-walk
PASS lem:5.3#ladder-tail
PASS lem:5.3#doob
PASS lem:5.3#tail-sum
PASS lem:5.3#tail-E01
PASS lem:5.3#tail-X1
PASS lem:5.3#reduction
PASS lem:5.3
PASS eq:5.18#GH-extension
PASS def:5.3.1
PASS eq:5.18#regularity
PASS eq:5.18
PASS eq:5.19
PASS eq:5.20
PASS eq:5.20#boundary-values
FAIL lem:5.4#arg-sum: F13: congruence arg eps + arg delta == -arg(eps-bar/delta) uses eps-bar(t)=conj(eps(t)), recorded in eq:5.18#GH-extension; no edge (Fix F13)
PASS lem:5.4#U2-bound
PASS lem:5.4#a-le-sqrt-t
PASS lem:5.4
PASS eq:5.23
FAIL eq:5.24#imag-axis-positive: F5: edges to prop:1.7.iv and prop:4.2.iv are unnecessary (the record itself says positivity holds for every law on Z_{<=-1}; S2 P8); they impose false obligations (Fix F5)
PASS eq:5.24
PASS eq:5.25
PASS def:halfDiskOpen
PASS def:halfDiskPunctured
PASS prop:5.7#poisson-extension
PASS prop:5.7#reflection-remainder
PASS prop:5.7#laurent-removable
PASS prop:5.7#gradient-remainder
PASS prop:5.7#gradient-poisson-integral
PASS prop:5.7#gradient-poisson-power
PASS prop:5.7#gradient-combination
PASS prop:5.7.a
PASS prop:5.7.b
FAIL prop:5.5#V1-bounded: F6: source derives boundedness on D^+ "thanks to the previous item" (ii) = eq:5.23; that edge is missing (Fix F6)
PASS prop:5.5#apply-5.7
PASS prop:5.5
FAIL prop:5.6#U2-growth: F4: Lemma A.7 premises not discharged at this application (support of g, h not a singleton: prop:1.7.iv, prop:4.2.iv), and the bridge |eps|,|delta|<=2 uses |G|,|H|<=1 on the closed half-plane (eq:5.18#GH-extension) which is not an edge (Fix F4)
PASS prop:5.6#apply-5.7
PASS prop:5.6
PASS lem:5.8#cauchy-riemann-gradient
PASS lem:5.8#cauchy-limit
PASS lem:5.8#U2-limit
PASS lem:5.8
PASS prop:2.1#log-limits
FAIL prop:2.1#eps-delta-asymptotics: F7: orchestrator-attached edge to eq:3.1 cites the prerequisite site (L1343-L1354) instead of the consumer use site (Fix F7)
PASS prop:2.1#theta-value
PASS prop:2.1#exclude-theta-minus
PASS prop:2.1#proof
PASS lem:5.9
PASS lem:5.9#route-fel71
PASS lem:5.9#route-bgt87
PASS lem:5.9#route-dlqg1
PASS thm:1.9.va#eq1.14
PASS eq:5.41
FAIL thm:1.9.va#step1-notation: F8: edge prop:4.2.v is redundant here (Cor 4.8 already gives Y', X' mutually independent) and its locator is not a use site; the independence is used in eq:5.45 and step3-left (Fix F8)
PASS thm:1.9.va#step2-lower
FAIL thm:1.9.va#step2-upper: F11: uses d_L/2 in (0,1) (O(k^{-2 d_L/2})=o(k^{-d_L/2})) with no edge to def:dL (Fix F11)
PASS eq:5.42
PASS thm:1.9.va#step3-mixture
FAIL eq:5.45: F9: the lower bound uses independence of (Y_r) and (X_s) (L3460-L3464) but no edge supplies it; the NOTE only points to step1-notation, which does not state it (Fix F9)
FAIL thm:1.9.va#step3-left: F10: same missing independence input as eq:5.45 (Fix F10)
FAIL thm:1.9.va#step4-uniform-bound: F12: uses d_L/2 in (0,1) (E[Y_1 1{Y_1<=k}]=O(k^{1-d_L/2}); the NOTE says so) with no edge to def:dL (Fix F12)
PASS thm:1.9.va#step4-moments-AB
PASS thm:1.9.va#step4-dominated
PASS thm:1.9.va#proof
PASS eq:A.1
PASS lem:A.1#uniform-bound
PASS lem:A.1
PASS lem:A.2#bound
PASS lem:A.2#negative-t
PASS lem:A.2
PASS lem:A.3#triangle-equality
PASS lem:A.3#gcd
PASS lem:A.3
PASS lem:A.4
PASS lem:A.5
PASS lem:A.6#sin-bound
PASS lem:A.6#imag-part
PASS lem:A.6
PASS lem:A.7#lower-bound-estimate
PASS lem:A.7
PASS lem:A.8#moment-setup
PASS lem:A.8#Kn-positivity
PASS lem:A.8#AB-functions
PASS lem:A.8#factorization
PASS lem:A.8#M-region
PASS lem:A.8#epsilon-formula
PASS lem:A.8#phi-log
PASS lem:A.8#log-definition
PASS lem:A.8#lower-bound
PASS lem:A.8#upper-bound
PASS lem:A.8#re-im-bounds
PASS lem:A.8

## 2. Coverage verdicts

PASS inv:remark:2.2
PASS inv:heading:L2374
PASS inv:eq:5.1
PASS inv:eq:5.2
PASS inv:eq:5.3
PASS inv:eq:5.4
PASS inv:heading:L2416
PASS inv:lemma:5.1
PASS inv:eq:5.5
PASS inv:proof:L2423
PASS inv:eq:5.6
PASS inv:eq:5.7
PASS inv:eq:5.8
PASS inv:proposition:5.2
PASS inv:eq:5.9
PASS inv:eq:5.10
PASS inv:eq:5.11
PASS inv:eq:5.12
PASS inv:proof:L2544
PASS inv:eq:5.13
PASS inv:eq:5.14
PASS inv:eq:5.15
PASS inv:heading:L2650
PASS inv:lemma:5.3
PASS inv:figure:7
PASS inv:proof:L2677
PASS inv:cite:L2689:BGW26a
PASS inv:cite:L2693:BGW26a
PASS inv:eq:5.16
PASS inv:lemma:2.14
PASS inv:cite:L2772:BGW26a
PASS inv:cite:L2782:BGW26a
PASS inv:eq:5.17
PASS inv:cite:L2820:Fel71
PASS inv:cite:L2849:Fel71
PASS inv:heading:L2854
PASS inv:eq:5.18
PASS inv:eq:5.19
PASS inv:eq:5.20
PASS inv:lemma:5.4
PASS inv:eq:5.21
PASS inv:eq:5.22
PASS inv:proof:L2939
PASS inv:eq:5.23
PASS inv:eq:5.24
PASS inv:eq:5.25
PASS inv:proposition:5.5
PASS inv:proposition:5.6
PASS inv:proposition:5.7
PASS inv:eq:5.26
PASS inv:proof:L3026
PASS inv:eq:5.27
PASS inv:eq:5.28
PASS inv:eq:5.29
PASS inv:eq:5.30
PASS inv:eq:5.31
PASS inv:cite:L3089:ABR01
PASS inv:eq:5.32
PASS inv:eq:5.33
PASS inv:eq:5.34
PASS inv:eq:5.35
PASS inv:eq:5.36
PASS inv:proof:L3239
PASS inv:proof:L3260
PASS inv:lemma:5.8
PASS inv:proof:L3282
PASS inv:proof:L3309
PASS inv:eq:5.37
PASS inv:eq:5.38
PASS inv:eq:5.39
PASS inv:eq:5.40
PASS inv:heading:L3355
PASS inv:lemma:5.9
PASS inv:cite:L3361:Fel71
PASS inv:cite:L3361:BGT87
PASS inv:proof:L3376
PASS inv:eq:5.41
PASS inv:proof:L3392
PASS inv:eq:5.42
PASS inv:eq:5.43
PASS inv:eq:5.44
PASS inv:eq:5.45
PASS inv:eq:5.46
PASS inv:eq:A.1
PASS inv:lemma:A.1
PASS inv:proof:L5242
PASS inv:lemma:A.2
PASS inv:eq:A.2
PASS inv:eq:A.3
PASS inv:proof:L5303
PASS inv:eq:A.4
PASS inv:eq:A.5
PASS inv:eq:A.6
PASS inv:lemma:A.3
PASS inv:proof:L5356
PASS inv:lemma:A.4
PASS inv:proof:L5389
PASS inv:lemma:A.5
PASS inv:proof:L5416
PASS inv:lemma:A.6
PASS inv:proof:L5439
PASS inv:eq:A.7
PASS inv:lemma:A.7
PASS inv:eq:A.8
PASS inv:proof:L5460
PASS inv:lemma:A.8
PASS inv:eq:A.9
PASS inv:eq:A.10
PASS inv:proof:L5509
PASS inv:eq:A.11
PASS inv:eq:A.12
PASS inv:eq:A.13
PASS inv:eq:A.14
PASS inv:eq:A.15
PASS inv:eq:A.16
PASS inv:eq:A.17
PASS inv:eq:A.18
PASS inv:cite:L5671:Sch14
PASS inv:eq:A.19
PASS inv:eq:A.20
PASS inv:eq:A.21
PASS inv:L2440:expectation-identity
PASS inv:L2456:remainder-bound-A
PASS inv:L2482:remainder-limit-A
PASS inv:L2489:remainder-atom-complement
PASS inv:L2500:dominated-convergence
PASS inv:L2559:ratio-bounded
PASS inv:L2577:limit-points
PASS inv:L2588:root-selection
PASS inv:L2603:error-term
PASS inv:L2629:arg-and-modulus
PASS inv:L2641:negative-t
PASS inv:L2677:reduction-to-tail
PASS inv:L2685:step1-region
PASS inv:L2692:step1-geodesics-planarity
PASS inv:L2705:step1-length-inequality
PASS inv:L2716:step2-tail-E01
PASS inv:L2720:step2a-mirror-construction
PASS inv:L2737:step2a-mirror-law
PASS inv:L2740:step2a-region-description
PASS inv:L2747:step2a-walk-setup
PASS inv:L2759:step2a-stage-map
PASS inv:L2776:step2a-UR-count
PASS inv:L2792:step2b-reversed-walk
PASS inv:L2819:step2b-ladder-tail
PASS inv:L2823:step2b-sum-and-doob
PASS inv:L2845:step2b-conclusion
PASS inv:L2856:GH-extension
PASS inv:L2880:domains-D
PASS inv:L2898:T-regularity
PASS inv:L2907:boundary-values
PASS inv:L2952:limits-and-extension
PASS inv:L2959:imag-axis-positivity
PASS inv:L3033:step1-poisson
PASS inv:L3059:step2-reflection
PASS inv:L3085:step2-laurent
PASS inv:L3141:step2-gradient-R
PASS inv:L3175:step3-gradient-H-integral
PASS inv:L3200:step3-power-estimate
PASS inv:L3232:step4-combination
PASS inv:L3324:exponentiate
PASS inv:L3345:theta-value
PASS inv:L3351:exclude-theta-minus
PASS inv:L3355:section-intro
PASS inv:L3377:cL-relation
PASS inv:L3393:step1-notation
PASS inv:L3411:step2-sums
PASS inv:L3437:step3-conditional
PASS inv:L3476:step4-uniform
PASS inv:L3513:step4-moments-AB
PASS inv:L3517:step4-dominated
PASS inv:L5304:A2-negative-t
PASS inv:L5321:A2-summation-by-parts
PASS inv:L5368:A3-gcd
PASS inv:L5446:A6-sin-bound
PASS inv:L5466:A7-lower-bound
PASS inv:L5519:A8-moments
PASS inv:L5535:A8-Kn
PASS inv:L5585:A8-AB
PASS inv:L5614:A8-factorization
PASS inv:L5637:A8-M-region
PASS inv:L5654:A8-epsilon-formula
PASS inv:L5666:A8-phi-log
PASS inv:L5678:A8-lower-bound
PASS inv:L5686:A8-upper-bound
PASS inv:L5713:A8-re-im-bounds

## 3. Fixes

### F1 eq:5.4
```
CONSTANT_SCOPE: none (the equation is Prop 4.3 on the interval where G(t), H(t) are non-zero; no dependence on the r of (5.3))
SOURCE_QUANTIFIERS: t in a neighbourhood (-r,r) of 0 on which Prop 4.3 holds
```

### F2 eq:5.14
```
DEPS: lem:5.1, eq:5.4, eq:5.13, eq:5.3
EDGE: eq:5.4 | source/paper.txt#use-site@L2553-L2554 | discharges the premise of Lemma 5.1 that the equation (5.4) holds near 0, so that (5.5) gives xi_n -> 0
```
(the existing EDGE lines to lem:5.1, eq:5.13, eq:5.3 are unchanged)

### F3 lem:5.3#mirror-construction
```
NOTE: Construction (coupling) node. Typos: stray ':=:=' in paper.txt:L2725 (S2 T6). SOURCE_GAP: carrier change. E_{0,1} is defined from the leftmost paths of the one-sided map M_{0,inf} (L2685-L2689), but E'_{0,1} := phi(E_{0,1}) is taken inside phi(M_{-inf,inf}) (L2720-L2727); the source does not argue that M_{0,inf} sits inside M_{-inf,inf} with the same leftmost paths, so that the two edge sets coincide. Asserted without proof.
```

### F4 prop:5.6#U2-growth
```
DEPS: lem:A.7, eq:5.19, prop:1.7.iv, prop:4.2.iv, eq:5.18#GH-extension
EDGE: prop:1.7.iv | source/paper.txt#use-site@L3268-L3272 | support of g not a singleton: hypothesis of Lemma A.7 for eps (q(n)=g(-n))
EDGE: prop:4.2.iv | source/paper.txt#use-site@L3268-L3272 | support of h not a singleton: hypothesis of Lemma A.7 for delta (q(n)=h(-n))
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L3268-L3272 | abs(G(z)),abs(H(z))<=1 on the closed half-plane (SOURCE_GAP upper bound abs(eps),abs(delta)<=2)
```
(existing EDGE lines to lem:A.7 and eq:5.19 unchanged)

### F5 eq:5.24#imag-axis-positive
delete the EDGE line(s) to `prop:1.7.iv` and `prop:4.2.iv`
```
DEPS: eq:5.1, eq:5.18#GH-extension
NOTE: S2 P8: positivity holds for every law on Z_{<=-1} since every term e^{yk}<1; the paper cites the non-singleton supports (Props 1.7(iv), 4.2(iv)) but the argument does not use them, so no edge is recorded.
```

### F6 prop:5.5#V1-bounded
```
DEPS: eq:5.18, eq:5.20, eq:5.23
EDGE: eq:5.23 | source/paper.txt#use-site@L3250-L3252 | V1 bounded on D^+ thanks to item (ii): bounded continuous on (-r_0,r_0)
```

### F7 prop:2.1#eps-delta-asymptotics
```
EDGE: eq:3.1 | source/paper.txt#use-site@L3336-L3343 | square roots of the positive reals in (5.39),(5.40) (convention (3.1))
```
(replaces the existing EDGE line to eq:3.1; DEPS unchanged)

### F8 thm:1.9.va#step1-notation
delete the EDGE line(s) to `prop:4.2.v`
```
DEPS: cor:4.8, thm:1.9.va#eq1.14, eq:5.41, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:1.7.i, prop:1.7.ii, prop:1.7.iii
SOURCE_CONCLUSION: Y_r := -(Y'(r)-Y'(r-1)) in Z>=1, X_r := -(X'(r)-X'(r-1)) in Z>=1, the families (Y_r) and (X_s) independent (Y', X' mutually independent copies, Cor 4.8); P_Y(t)=P(Y_1>t), P_X(t)=P(X_1>t) with P_Y(k)=(sigma_R/sigma_L)c_L k^{-d_L/2}+o(k^{-d_L/2}), P_X(k)=c_L k^{-d_L/2}+o(k^{-d_L/2}); S_a=sum_{r<=a}Y_r, T_b=sum_{s<=b}X_s, S_0=T_0=0
```

### F9 eq:5.45
```
DEPS: thm:1.9.va#step3-mixture, eq:5.42, thm:1.9.va#step1-notation, cor:4.8
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3460-L3464 | (Y_r) and (X_s) independent by construction of Y', X' (Cor 4.8), used for P(S_a>(1+eps)k, T_b<=eps k)=P(S_a>(1+eps)k)P(T_b<=eps k)
EDGE: cor:4.8 | source/paper.txt#use-site@L3460-L3464 | Y' and X' are mutually independent copies of Y and X
```
(existing EDGE lines to thm:1.9.va#step3-mixture and eq:5.42 unchanged; the independence is read from the step1-notation conclusion in F8)

### F10 thm:1.9.va#step3-left
```
DEPS: thm:1.9.va#step3-mixture, eq:5.42, eq:5.45, thm:1.9.va#step1-notation
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3472-L3475 | independence of (Y_r) and (X_s) in the argument of (5.45) with the roles of S_a and T_b exchanged
```

### F11 thm:1.9.va#step2-upper
```
DEPS: thm:1.9.va#step1-notation, def:dL
EDGE: def:dL | source/paper.txt#use-site@L3428-L3433 | d_L/2 in (1/2,1): P_Y(t)=O(t^{-d_L/2}) gives a second term O(k^{-2 d_L/2})=o(k^{-d_L/2}), and (1-eps)^{-d_L/2} -> 1
```

### F12 thm:1.9.va#step4-uniform-bound
```
DEPS: thm:1.9.va#step1-notation, def:dL
EDGE: def:dL | source/paper.txt#use-site@L3502-L3505 | d_L/2 in (0,1) gives E[Y_1 1{Y_1<=k}]=O(k^{1-d_L/2}) and the bound C a k^{-d_L/2}
```

### F13 lem:5.4#arg-sum
```
DEPS: lem:A.4, prop:5.2, eq:5.20#boundary-values, eq:5.18#GH-extension
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L2941-L2943 | eps-bar(t)=conj(eps(t)), so arg eps + arg delta == -arg(eps-bar/delta) mod 2 pi
```
