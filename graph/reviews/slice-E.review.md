# Slice E topology review

REVIEWER: reviewer-E/sonnet
SLICE: E (paper.txt L4570-L5222: section 7 proofs of Cors 1.11-1.13 via adapted BG25 section 7, Lemma 7.1, Defs 1.10/7.2 well-definedness, Cor 7.3 with Lemmas 7.4-7.8; section 8: Lemmas 8.1, 8.2, Prop 1.14)
RECORDS REVIEWED: the 185 nodes with EXTRACTOR extractor-E/sonnet (DEPGRAPH.md, including the orchestrator-attached sub-step and external dispositions) and the 113 coverage items with EXTRACTOR extractor-E/sonnet (DEPGRAPH_COVERAGE.md). The orchestrator-owned item inv:remark:2.2 is slice X and was not reviewed.

Source spans re-read: paper.txt L4570-L5222 in full (sections 7 and 8); L255-L300 (nu, (1.6)); L395-L460 (Prop 1.5, Thm 1.6, Prop 1.7); L536-L700 (Def 1.10, Cors 1.11-1.13); L879-L945 (section 1.5, Prop 1.14). BG25 v2 bg25-v2.txt L5205-L6109 in full (section 7). busemann.txt L955-L995 (Lemma 2.13). ERRATA.md in full; source-audit S4.md (T/P/G items, lines 57, 111, 159-195, 259-286); graph/EXTRACTION_SPEC.md, anchor-table.md, INVENTORY.md/inventory.json (all 98 slice-E inventory ids present as items); statements of the frozen files lemma_7_1_integrable, lemma_8_1, lemma_8_2, cor_7_3, def_7_2_wellDefined, def_7_2_prob.

Mechanical checks (all clean for slice E): every DEPS/ROUTES target exists in DEPGRAPH.md; the EDGE set of every node equals DEPS union ROUTES; no cycles in the whole graph; every slice-E node is reachable from a root; the 12 anchor nodes carry exactly the manifest/anchor-table identity (id, file, decl, ABI, contract); every coverage item names existing nodes; every slice-E node is named by at least one item.

Tally: nodes 185 reviewed, 170 PASS, 15 FAIL. Coverage items 113 reviewed, 107 PASS, 6 FAIL. New records proposed: 1 (cor:1.13#skipfree-first-passage, F4).

Judgement on the orchestrator's decisions (made independently):
- The skip-free re-route is correctly modeled as route nodes beside the paper route under bg25:lem7.6#regularity (ROUTES on the owner, ROUTE_FOR on both routes, DEPS empty on the owner), by its inputs Prop 1.7(iii) and Thm 1.9(vb). But the relabel is wrong: S4 T5 is "paper.txt drops hats/tildes" (S4 line 111, 281); the discrete substitute is S4 section 2.2 item 2 and G7 (S4 line 159, 285). EXTRACTION_SPEC section 3 itself carries the bad "S4 T5" pointer. "Ruling R4" cannot be verified from ERRATA (R4 P2 lists StageVtx, Def 3.2 reading, DiagWeights, Prop 1.14 form; no skip-free re-route). Moreover the route leaf ext:standard-skipfree-first-passage packages claim (7.21) itself (F2-F4).
- Attachment of sub-step nodes (bg25:lem7.1#*, bg25:lem7.2#*, bg25:lem7.4#*, bg25:lem7.6#*, sec7#boundary-prefix etc.) to the citation items inv:cite:L4571/L4572 is acceptable as coverage, because BG25 sections 7.1-7.2 have no paper.txt statement item of their own; only the REASONs are stale (F19). Attachments of bg25:lem7.7 and the Step 1-2 nodes to the Step-3 item and of the skip-free leaves to inv:L4640:bg25-sdp-skipfree are sensible in content but their REASON/SOURCE need widening (F20, F21). Two attachments are plainly wrong (F17, F18). External leaves attached to citation items are sensible (stable-law leaf to L4571 via bg25:lem7.3, portmanteau/Levy/first-passage to the skip-free item).
- Dispositions of the section 8 nodes, Cor 7.3 transfer/union bound, and Cor 1.11 steps are correct and complete. No substantive claim or proof paragraph of L4570-L5222 is missing from the inventory/graph; the E-1, E-2, E-3 corrections are all modeled where they bite (lem:8.2#UL-length/#recursion, prop:1.14#functional, sec7#live-index and the Cor 1.13 bullet qualifiers).

Other observations (no verdict change):
- bg25:lem7.1#as-finite and eq:7.1 assert a.s. finiteness of ladder epochs of a centered finite-variance walk with no external leaf (Chung-Fuchs type); asserted in the source, below the step threshold.
- sec7#tau-uniform-tail NOTE names a "Fuk-Nagaev type truncation argument"; that is the extractor's suggestion, not the source's; harmless since the node is a SOURCE_GAP.
- Aggregate assembly nodes (bg25:lem7.x, lem:7.x, prop:1.14#proof) list all their step children including ones reachable through other children; this is a consistent convention across the slice and was not failed except where a locator or a genuinely transitive cross-node edge was wrong (F8, F9).
- bg25:lem7.4#X-bounds EDGE text "(A^eps n^{1/2})^{2/d_L} A <= A n^{1/d_L}" is arithmetically false as printed (A is replaced by A^{1-2eps/d_L} first); EDGE text only, not failed.

## 1. Node verdicts

PASS ext:bgw26a-lem2.18
PASS ext:bgw26a-lem4.3
PASS ext:bgw26a-lem3.9
PASS ext:bgw26a-lem4.2
PASS ext:bgw26a-rem2.12
PASS ext:bgw26a-sec3.1
PASS ext:chu01-thm8.4.7
PASS ext:bd94-conditioning
PASS ext:standard-optional-stopping
PASS ext:standard-donsker
PASS ext:standard-continuous-mapping-theorem
PASS ext:standard-stable-law-scaling-tail
PASS ext:standard-portmanteau
PASS ext:standard-levy-regularity-spectrally-positive
PASS ext:standard-union-bound
PASS eq:7.1
PASS eq:7.2
PASS sec7#tau-ladder
PASS sec7#tau-iid
PASS sec7#tau-tail
PASS sec7#tau-order-n2
PASS sec7#tau-uniform-tail
PASS sec7#tau-lower-tail
PASS sec7#tau-estimates
PASS sec7#exponent-bookkeeping
PASS sec7#live-index
PASS eq:7.5
PASS eq:7.6
PASS eq:7.8
PASS lem:7.1.integrable
PASS lem:7.1
PASS lem:7.1#as-finite
PASS lem:7.1#martingale-stopping
PASS lem:7.1#overshoot-integrable
FAIL lem:7.1#fatou: Fatou/liminf step needs n^tau^sigma to stabilize at the a.s. finite tau^sigma ("both sigma and tau are almost surely finite", L4679-L4682); direct edge to lem:7.1#as-finite is missing (Fix F14)
PASS lem:7.1#on-E-bound
FAIL lem:7.1#conditional: EDGE locator to ext:bgw26a-lem2.18 cites the statement L4665 where P(E) in (0,1) is asserted, not the consumer use site "Since P(E) > 0" at L4715 (Fix F13)
PASS def:1.10.wd#boundary-length
PASS def:1.10.wd#total-mass
FAIL def:1.10.wd#positivity: SOURCE_CONCLUSION supplies an argument the source does not give ("the path map with r edges has weight 1"; its weight is c^r, not 1) beyond what (7.3) provides; positivity is exactly C-prime_r = P(E) > 0 from (7.3) (Fix F16)
PASS def:1.10.wd#proof
PASS def:1.10.prob#normalize
PASS def:1.10.prob#proof
PASS def:uJump
PASS def:MRightMarked
PASS def:uTiltedMass
PASS def:uTiltedTotal
PASS def:uTiltedLaw
PASS def:7.2#marginal-mass
PASS def:7.2#finite
PASS def:7.2#positive
PASS def:7.2#pair-space
PASS def:7.2.wd
PASS def:7.2.prob
PASS cor:1.11#RN-bound
PASS cor:1.11#marginal-transfer
PASS cor:1.11#delta-rescale
PASS cor:1.11#proof
PASS cor:7.3#transfer-law
PASS cor:7.3#union-bound
PASS cor:7.3
PASS sec7#hat-submap
PASS sec7#hat-walk
PASS sec7#coupling-hat
PASS eq:7.11
PASS lem:7.4#bipolar-no-missing
PASS lem:7.4
PASS bg25:lem7.9
PASS bg25:lem7.9#marginal-RN
PASS bg25:lem7.9#marginal-law
PASS bg25:lem7.9#persistent-min
PASS bg25:lem7.9#cond-law-z
PASS bg25:lem7.9#sizes
PASS sec7#hat-source-sink
PASS bg25:eq7.37
PASS bg25:lem7.10#tau-upper
PASS bg25:lem7.10#inclusion
PASS bg25:lem7.10#apply-cor1.12
PASS bg25:lem7.10
PASS lem:7.5
FAIL bg25:lem7.11#reduction: contains the unproved claim "the longest directed path in a bipolar-oriented map is between the source and the sink" (not proved in either paper, per its own NOTE) but the NOTE has no SOURCE_GAP: marker (Fix F15)
PASS bg25:lem7.11#G-prob
PASS bg25:lem7.11#RN-law
PASS bg25:lem7.11#CS-estimate
PASS bg25:lem7.11#Lhat-lower
PASS bg25:lem7.11#conclude
PASS bg25:lem7.11
PASS lem:7.6
PASS bg25:lem7.12#tau-lower
PASS bg25:lem7.12#inclusion
PASS bg25:lem7.12#right-boundary
PASS bg25:lem7.12#apply-lem7.6
PASS bg25:lem7.12
PASS lem:7.7
PASS bg25:lem7.13#step1-reachable
PASS bg25:lem7.13#step1-cor1.13-bullet1
FAIL bg25:lem7.13#step1-planar-crossing: the planarity argument uses (7.54) M^(r) subset M_{0,n} directly ("by planarity and (7.54)", BG25 L6075-L6078) but the node lacks a direct edge to bg25:lem7.10#inclusion (only reachable through step1-cor1.13-bullet1) (Fix F10)
PASS bg25:lem7.13#step2-decoration
PASS bg25:lem7.13#step2-reversal-law
PASS bg25:lem7.13#step2-y-prime
PASS bg25:lem7.13#step2-subadditivity
PASS bg25:lem7.13#step2-coupling
PASS bg25:lem7.13#step2-ordering
FAIL bg25:lem7.13#step2-planarity-meet: hypotheses say "a planar bipolar map with no missing edges" but there is no edge to lem:7.4#bipolar-no-missing, the only node establishing that M^(r) is bipolar without missing edges (Fix F11)
PASS bg25:lem7.13#final-concat
PASS bg25:lem7.13
PASS lem:7.8
PASS sec7#boundary-length-bound
FAIL sec7#sigma-concentration: quantifier "eps in (0, d_L/2)" is mis-scoped: the claim holds for every eps > 0 (Doob/Kolmogorov) and is consumed with eps in (0, d_S/2) by bg25:lem7.8#step1-bounds; the restriction belongs to the consumers (Fix F12)
PASS sec7#boundary-prefix
PASS sec7#Mn-stationarity
PASS sec7#busemann-common-w
PASS sec7#path-stays
PASS bg25:lem7.1#geodesics
PASS bg25:lem7.1#exit-vertex
PASS bg25:lem7.1#w-choice
PASS bg25:lem7.1#boundary-segment
PASS bg25:lem7.1#arith
PASS bg25:lem7.1
PASS bg25:lem7.2#small-n
PASS bg25:lem7.2#iid-tail
PASS bg25:lem7.2#product
PASS bg25:lem7.2#tau-hit
PASS bg25:lem7.2#combine
PASS bg25:lem7.2
PASS bg25:lem7.3#stable-domination
PASS bg25:lem7.3
PASS bg25:lem7.4#X-bounds
PASS bg25:lem7.4#diff-bound
PASS bg25:lem7.4#step3-join
PASS bg25:lem7.4#step3-conclude
PASS bg25:lem7.4
PASS bg25:thm1.12
FAIL cor:1.12#proof: DEPS sec7#exponent-bookkeeping and sec7#live-index are merely transitive (via bg25:thm1.12 -> bg25:lem7.2/7.4); all three EDGE locators to sec7# nodes cite the prerequisite statements (L4576-L4606), not the consumer use site (L4611-L4615) (Fix F8)
FAIL ext:standard-skipfree-first-passage: conclusion packages the claim (7.21) itself (P[min_{r<=k} S(r) <= -a k^{1/alpha}] >= 1-delta) as a "standard result"; Kemperman gives only P(T_m = n) = (m/n) P(S_n = -m); passing from this to the stable-scale first-passage bound needs a local limit theorem or FCLT for the walk and is not a named standard theorem; it must be a SOURCE_GAP step (Fix F3)
PASS ext:standard-slutsky
PASS bg25:lem7.5#w-choice
PASS bg25:lem7.5#concat
PASS bg25:lem7.5
PASS cor:1.13#levy-regular
PASS cor:1.13#route-paper
FAIL cor:1.13#route-skipfree: NOTE cites S4 T5, but S4 T5 is the "transcript drops hats/tildes" note (the discrete substitute is S4 section 2.2 item 2 / G7) and "ruling R4" is not recorded in ERRATA as adopting this route; DEPS hide the substantive first-passage derivation inside a leaf (see ext:standard-skipfree-first-passage) (Fix F2)
PASS bg25:lem7.6#regularity
PASS bg25:lem7.6#tau-ceil
PASS bg25:lem7.6#on-LR
PASS bg25:lem7.6#combine
PASS bg25:lem7.6#inf-bound
PASS bg25:lem7.6#M0n-ge
PASS bg25:lem7.6
PASS bg25:lem7.7
PASS bg25:lem7.8#step1-bounds
PASS bg25:lem7.8#step2-diff
PASS bg25:lem7.8#step3-geodesic
PASS bg25:lem7.8#step3-w
PASS bg25:lem7.8#step3-conclude
PASS bg25:lem7.8#bullet1
PASS cor:1.13#reversed-encoding
FAIL cor:1.13#dual-law: c is printed as c = 1 + sum omega^{-1}: the transcript puts the exponent -1 on its own line (it is the exponent of the bracket); (1.6), (1.25) and the slice-A node eq:1.6 have c = (1 + sum omega_{a,b})^{-1}, the only value making nu a probability law; the NOTE misattributes this to E-4; EDGE locator to eq:1.6 omits the c line L4631-L4632 (Fix F1)
PASS cor:1.13#dual-weights
PASS cor:1.13#boundary-swap
PASS cor:1.13#reversal
PASS bg25:lem7.8
PASS bg25:thm1.13
PASS cor:1.13#joint-constant
FAIL cor:1.13#proof: same as cor:1.12#proof: sec7#exponent-bookkeeping and sec7#live-index are transitive (via bg25:thm1.13 -> bg25:lem7.6/7.8) and the three sec7# locators cite the prerequisites, not the use site L4617-L4637 (Fix F9)
FAIL def:8.1#M-ab: statement defines M^0_{-inf,inf} (infinite KMSW image of Z^0) but lacks DEPS on rem:3.4 (Remark 3.4 constructs the infinite maps) (Fix F7)
PASS sec8#hh-faces
PASS lem:8.1#finite-induction
PASS lem:8.1#stationarity
FAIL lem:8.1#limit: depends on def:1.1#infinite-map (the Omega map, gamma>0 weights) and on ext:bgw26a-lem2.13, which the paper does not cite here (it cites only Remark 3.4, L5055-L5056) and whose hypotheses are the Omega walk; rem:3.4 and def:8.1#M-ab (the actual Omega^0 objects) are missing (Fix F5)
PASS lem:8.1
PASS lem:8.2#reduce-LDP
PASS lem:8.2#base-case
PASS lem:8.2#recursion-reduction
PASS lem:8.2#UL-length
FAIL lem:8.2#completion: same defect: def:1.1#infinite-map and ext:bgw26a-lem2.13 are used for the Omega^0 map though the paper cites neither at L5116-L5124; the asserted submap property should depend on rem:3.4 and def:8.1#M-ab and stay a SOURCE_GAP (S4 P12/G17) (Fix F6)
PASS lem:8.2#no-longer-path
PASS lem:8.2#recursion
PASS lem:8.2
PASS def:drawupMax
PASS prop:1.14#donsker
PASS prop:1.14#functional
PASS prop:1.14#cmt
PASS prop:1.14#conclude
PASS prop:1.14#proof

## 2. Coverage verdicts

PASS inv:heading:L4570
FAIL inv:cite:L4571:BG25: REASON mentions only bg25:thm1.12, bg25:thm1.13 and the 7.9-7.13 chain but the disposition carries ~18 further sub-step and external nodes of bg25:lem7.2/7.3/7.4/7.6 (mechanically attached); REASON must say these are the BG25 7.1/7.2 lemma chains with no own paper.txt item (Fix F19)
PASS inv:cite:L4572:BG25
PASS inv:cite:L4574:BG25
PASS inv:cite:L4576:BG25
PASS inv:eq:7.1
PASS inv:eq:7.2
PASS inv:cite:L4597:BG25
PASS inv:cite:L4598:BGW26a
PASS inv:cite:L4601:BG25
PASS inv:cite:L4602:BG25
PASS inv:cite:L4605:Fel71
PASS inv:proof:L4611
PASS inv:cite:L4611:BG25
PASS inv:cite:L4613:BG25
PASS inv:proof:L4617
PASS inv:cite:L4617:BG25
PASS inv:cite:L4618:BG25
PASS inv:lemma:7.1
PASS inv:eq:7.3
PASS inv:eq:7.4
PASS inv:cite:L4672:BGW26a
PASS inv:proof:L4676
PASS inv:cite:L4676:BGW26a
PASS inv:cite:L4677:BG25
PASS inv:cite:L4694:Chu01
PASS inv:eq:7.5
PASS inv:cite:L4728:BG25
PASS inv:cite:L4730:BGW26a
PASS inv:eq:7.6
PASS inv:definition:7.2
PASS inv:eq:7.7
PASS inv:cite:L4775:BG25
PASS inv:cite:L4778:BG25
PASS inv:corollary:7.3
PASS inv:proof:L4799
PASS inv:eq:7.8
PASS inv:cite:L4820:BG25
PASS inv:cite:L4828:BGW26a
PASS inv:cite:L4834:BD94
PASS inv:cite:L4835:BGW26a
PASS inv:cite:L4837:BGW26a
PASS inv:eq:7.9
PASS inv:eq:7.10
PASS inv:cite:L4855:BG25
PASS inv:lemma:7.4
PASS inv:cite:L4858:BG25
PASS inv:eq:7.11
FAIL inv:eq:7.12: (7.12) at L4877 is the edge-count bound A^{-1} r^2 <= #E(M^(r)) <= A r^2, not "the law of (M^,z^) = (7.7)"; disposition omits bg25:lem7.9#sizes (Fix F17)
PASS inv:proof:L4881
PASS inv:cite:L4881:BG25
PASS inv:cite:L4883:BG25
PASS inv:cite:L4891:BGW26a
PASS inv:cite:L4893:BG25
PASS inv:cite:L4893:BGW26a
FAIL inv:cite:L4906:BG25: L4906 is "As in [BG25, Section 7.3], we use x0 and xr to denote the source and sink of M^(r)": disposition must be sec7#hat-source-sink, not bg25:lem7.9#sizes ("bounds on the number of edges") (Fix F18)
PASS inv:lemma:7.5
PASS inv:cite:L4910:BG25
PASS inv:eq:7.13
PASS inv:proof:L4916
PASS inv:cite:L4916:BG25
PASS inv:lemma:7.6
PASS inv:cite:L4918:BG25
PASS inv:eq:7.14
PASS inv:proof:L4924
PASS inv:cite:L4924:BG25
PASS inv:cite:L4926:BG25
PASS inv:cite:L4932:BGW26a
PASS inv:cite:L4933:BG25
PASS inv:lemma:7.7
PASS inv:cite:L4937:BG25
PASS inv:eq:7.15
PASS inv:proof:L4944
PASS inv:cite:L4944:BG25
PASS inv:lemma:7.8
PASS inv:cite:L4946:BG25
PASS inv:eq:7.16
PASS inv:proof:L4952
PASS inv:cite:L4952:BG25
PASS inv:cite:L4954:BG25
PASS inv:cite:L4963:BG25
PASS inv:cite:L5014:BG25
PASS inv:proof:L5016
PASS inv:heading:L5020
PASS inv:lemma:8.1
PASS inv:proof:L5039
PASS inv:lemma:8.2
PASS inv:eq:8.1
PASS inv:proof:L5070
PASS inv:eq:8.2
PASS inv:cite:L5107:BGW26a
PASS inv:figure:9
PASS inv:proof:L5165
PASS inv:cite:L5196:CHN20
PASS inv:remark:8.3
PASS inv:cite:L5199:KMSW19
PASS inv:cite:L5199:BG25
PASS inv:cite:L5207:KMSW19
PASS inv:L4576:exponent-replacement
PASS inv:L4580:ladder-process
PASS inv:L4597:tau-characterization
PASS inv:L4602:tau-estimates
PASS inv:L4619:cor1.13-reversal
FAIL inv:L4640:def110-well-defined: SOURCE span L4638-L4645 does not contain the proof paragraph L4667-L4675 ("In particular, the left-tilted ... together with (7.4)") from which def:1.10.wd#boundary-length/total-mass/positivity are sourced (Fix F22)
PASS inv:L4770:def72-well-defined
PASS inv:L4814:cor111-RN
PASS inv:L4985:lem78-coupling
PASS inv:L5085:lem82-recursion
PASS inv:L5172:prop114-functional
PASS inv:L5192:prop114-conclusion
PASS inv:L5043:lem81-Mab
FAIL inv:L4640:bg25-sdp-skipfree: stale REASON: still says "AUTO-10 skip-free route (S4 T5, G7)"; no AUTO-10 covers this re-route and S4 T5 is the hats/tildes note; new step node (F4) must be added (Fix F20)
FAIL inv:L5628:bg25-sdp-exit: REASON/span cover only Step 3 (L5622-L5648) but the disposition also carries bg25:lem7.8#step1-bounds, #step2-diff (Steps 1-2, L5563-L5621), bg25:lem7.7 and the LDP node bg25:lem7.4#step3-join (Fix F21)

## 3. Fixes

### F1 cor:1.13#dual-law

```
TITLE: Dual step law: the reversed walk has iid steps of law nu~(-x,y) = nu(-y,x) = c omega_{x+1,y+1} for x,y >= 0 and c at x = y = -1, c = (1 + sum_{a,b>=1} omega_{a,b})^{-1} < infinity
SOURCE_CONCLUSION: the reversed walk has iid steps with law nu~(-x,y) = nu(-y,x) = c omega_{x+1,y+1} (x,y >= 0) or c (x = y = -1), with c = (1 + sum_{a,b>=1} omega_{a,b})^{-1} as in (1.6)
EDGE: eq:1.6 | source/paper.txt#cor-1.13-proof@L4627-L4632 | definition of nu and of c = (1 + sum omega)^{-1} (the same c as in (1.6))
NOTE: The transcript prints the exponent -1 of c = (1 + sum omega_{a,b})^{-1} on a separate line (L4630-L4631) so it reads "c = 1 + sum omega^{-1}"; the PDF and (1.6), (1.25) have the bracket to the power -1. E-4 is about conjugate bars and is not involved here. The dual law is nu~(x,y) of (1.6) with the weights omega~_{a,b} = omega_{b,a}.
```

### F2 cor:1.13#route-skipfree

```
DEPS: cor:1.13#skipfree-first-passage, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered, sec7#exponent-bookkeeping
EDGE: cor:1.13#skipfree-first-passage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | first-passage bound for the skip-free centered walk X restricted to [0,inf) gives (7.21)
EDGE: prop:1.7.iii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | X(k)-X(k-1) >= -1 for k >= 1 (SDP): downward skip-free
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | independence of the increments
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | identical distribution of the increments on k >= 1
EDGE: thm:1.9.vb | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | tail (1.18) of the upward jump, index d_S/2
EDGE: thm:1.9.vb_centered | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | centered increments
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | 3/4 -> 2/d_S
NOTE: Re-route beside the paper route (EXTRACTION_SPEC section 3), keeping the statement (7.21); adopted discrete substitute for the continuum Levy regularity, see S4 section 2.2 item 2 and G7 (the earlier label "S4 T5" and "ruling R4" are wrong: S4 T5 is the hats/tildes note and ERRATA records no adopting ruling). Modelled by its inputs Prop 1.7(i)-(iii) and Thm 1.9(vb) and the SOURCE_GAP step cor:1.13#skipfree-first-passage. Inputs i, ii and centering are the standing facts about X restricted to [0,inf).
```

### F3 ext:standard-skipfree-first-passage

```
TITLE: Kemperman hitting-time theorem for downward skip-free random walks
SOURCE_HYPOTHESES: S a random walk with iid Z-valued steps >= -1; T_m the first passage time to -m, m >= 1
SOURCE_CONCLUSION: P(T_m = n) = (m/n) P(S_n = -m) for all m, n >= 1; T_m is a sum of m iid copies of T_1 (strong Markov)
NOTE: Classical (Kemperman hitting-time theorem; Feller Vol. II XII). Used only in cor:1.13#skipfree-first-passage. The tightness/scaling consequence for the walk X is not part of this leaf.
```

### F4 new cor:1.13#skipfree-first-passage

```
NODE: cor:1.13#skipfree-first-passage
KIND: step
TITLE: First passage of the downward skip-free centered walk X|[0,inf) to -a k^{2/d_S} happens before time k with probability >= 1 - delta/2, for k >= k_*
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
CONTRACT_ID: paper.cor_1_13_skipfree_first_passage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; X the Busemann function; increments X(k)-X(k-1), k >= 1, iid (Prop 1.7(i),(ii)), >= -1 (Prop 1.7(iii)), centered, with upward tail P(X(1)-X(0) > t) ~ c t^{-d_S/2} (Thm 1.9(vb)), d_S/2 in (1,2)
SOURCE_QUANTIFIERS: delta in (0,1); exists A = A(delta) > 1 and k_* = k_*(delta) with all k >= k_*
SOURCE_CONCLUSION: P[exists r in [0,k] cap Z: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2 for all k >= k_*
CONSTANT_SCOPE: A, k_* depend on delta and Omega only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-skipfree-first-passage, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-skipfree-first-passage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | hitting-time theorem P(T_m = n) = (m/n) P(S_n = -m)
EDGE: prop:1.7.iii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | downward skip-free increments
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | independent increments
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | identically distributed increments for k >= 1
EDGE: thm:1.9.vb | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | regularly varying upward tail of index d_S/2
EDGE: thm:1.9.vb_centered | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | centered increments
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet (proposed new node)
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G7 (discrete substitute). Neither paper gives this derivation; passing from the hitting-time identity to the d_S/2-stable scale (order m^{d_S/2} for T_m) needs a local limit theorem or FCLT for the walk, and the oscillation of a centered walk.
```

### F5 lem:8.1#limit

```
DEPS: lem:8.1#stationarity, rem:3.4, def:8.1#M-ab
EDGE: lem:8.1#stationarity | source/paper.txt#lem-8.1-proof@L5052-L5056 | finite pieces
EDGE: rem:3.4 | source/paper.txt#lem-8.1-proof@L5055-L5056 | "(recall Remark 3.4)": M^0_{-inf,inf} is the monotone union of the M^0_{a,b}
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.1-proof@L5052-L5056 | the maps M^0_{a,b} and M^0_{-inf,inf} for the Omega^0 walk
NOTE: SOURCE_GAP: S4 G17: the sub-map (not just homomorphism) property and distinctness of vertices; the paper cites only Remark 3.4. [BGW26a, Lemma 2.13] and def:1.1#infinite-map concern the Omega walk (gamma > 0) and are not cited here; do not use them for the Omega^0 map.
```

### F6 lem:8.2#completion

```
DEPS: def:3.3#cell-M0n-diag, rem:3.4, def:8.1#M-ab
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#lem-8.2-proof@L5116-L5124 | missing edges and their drawn orientation
EDGE: rem:3.4 | source/paper.txt#lem-8.2-proof@L5116-L5124 | M^0_{-inf,inf} as the monotone union of finite maps
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.2-proof@L5116-L5124 | the Omega^0 maps M^0_{0,n+1} and M^0_{-inf,inf}
NOTE: SOURCE_GAP: S4 P12/G17: the paper asserts "the completed map is a submap of M^0_{-inf,inf}"; missing edges are unoriented in Def 3.1 so an orientation is needed; the completed map is a homomorphic image (the sink is an ordinary vertex of the infinite map); bipolarity is not stated. The paper cites neither [BGW26a, Lemma 2.13] nor def:1.1#infinite-map here.
```

### F7 def:8.1#M-ab

```
DEPS: asm:weights0, def:3.3#cell-M0n-diag, def:3.3, eq:1.25#walk-structure, rem:3.4
EDGE: asm:weights0 | source/paper.txt#sec8@L5020-L5033 | Omega^0 and the law (1.25) of the increments
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#sec8@L5020-L5033 | M^0_{0,n} by the KMSW procedure
EDGE: def:3.3 | source/paper.txt#sec8@L5020-L5033 | KMSW procedure applied to a walk segment [a,b]
EDGE: eq:1.25#walk-structure | source/paper.txt#sec8@L5020-L5025 | L^0 = -R^0
EDGE: rem:3.4 | source/paper.txt#sec8@L5025-L5027 | the infinite map M^0_{-inf,inf} produced by the KMSW procedure applied to Z^0 (Remark 3.4)
```

### F8 cor:1.12#proof

delete the EDGE line(s) to `sec7#exponent-bookkeeping` and `sec7#live-index`

```
DEPS: bg25:thm1.12, sec7#sigma-concentration, sec7#tau-estimates
EDGE: bg25:thm1.12 | source/paper.txt#cor-1.12-proof@L4611-L4612 | "The proof is the same as the proof of [BG25, Theorem 1.12] in [BG25, Section 7.1]"
EDGE: sec7#sigma-concentration | source/paper.txt#cor-1.12-proof@L4612-L4615 | the one modification: error bounded by C A^{-2 eps} by finite variance
EDGE: sec7#tau-estimates | source/paper.txt#cor-1.12-proof@L4611-L4612 | the BG25 proof uses the estimates of tau_k, which (L4602-L4606) still hold
```

### F9 cor:1.13#proof

delete the EDGE line(s) to `sec7#exponent-bookkeeping` and `sec7#live-index`

```
DEPS: bg25:thm1.13, cor:1.13#reversal, cor:1.13#joint-constant, sec7#tau-estimates
EDGE: bg25:thm1.13 | source/paper.txt#cor-1.13-proof@L4617-L4618 | "The proof is the same as the proof of [BG25, Theorem 1.13]"
EDGE: cor:1.13#reversal | source/paper.txt#cor-1.13-proof@L4618-L4637 | the modified last paragraph
EDGE: cor:1.13#joint-constant | source/paper.txt#cor-1.13-proof@L4617-L4618 | one C for the three bullets
EDGE: sec7#tau-estimates | source/paper.txt#cor-1.13-proof@L4617-L4618 | the BG25 proof uses the estimates of tau_k, which (L4602-L4606) still hold
```

### F10 bg25:lem7.13#step1-planar-crossing

```
DEPS: bg25:lem7.13#step1-cor1.13-bullet1, bg25:lem7.13#step1-reachable, lem:7.4, sec7#hat-source-sink, bg25:lem7.10#inclusion
EDGE: bg25:lem7.10#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6075-L6078 | (7.54): M^(r) subset M_{0,n} is used in "by planarity and (7.54), the path P must intersect J_r"
```

### F11 bg25:lem7.13#step2-planarity-meet

```
DEPS: bg25:lem7.13#step2-ordering, lem:7.4#bipolar-no-missing
EDGE: lem:7.4#bipolar-no-missing | source/paper.txt#lem-7.8-proof@L5010-L5014 | M^(r) is a planar bipolar-oriented map without missing edges, so interlacing endpoints on its boundary force a common vertex
```

### F12 sec7#sigma-concentration

```
SOURCE_HYPOTHESES: Z has iid steps with finite variance (no bounded increments); eps > 0 arbitrary
SOURCE_QUANTIFIERS: n >= 1; A > 1; eps > 0 (consumers restrict eps to (0, d_L/2) in bg25:lem7.4 and to (0, d_S/2) in bg25:lem7.8)
```

### F13 lem:7.1#conditional

```
EDGE: ext:bgw26a-lem2.18 | source/paper.txt#lem-7.1-proof@L4715-L4715 | "Since P(E) > 0" (the fact P(E) = C-prime_r in (0,1) is part of (7.3), stated at L4665)
```

### F14 lem:7.1#fatou

```
DEPS: lem:7.1#martingale-stopping, lem:7.1#overshoot-integrable, lem:7.1#as-finite, ext:standard-fatou
EDGE: lem:7.1#martingale-stopping | source/paper.txt#lem-7.1-proof@L4702-L4706 | E L(n and tau and sigma)=0 so the liminf equals -E L(sigma)
EDGE: lem:7.1#overshoot-integrable | source/paper.txt#lem-7.1-proof@L4704-L4706 | -E L(sigma) is finite
EDGE: lem:7.1#as-finite | source/paper.txt#lem-7.1-proof@L4700-L4704 | tau and sigma are a.s. finite, so L(n and tau and sigma) is eventually L(tau and sigma)
EDGE: ext:standard-fatou | source/paper.txt#lem-7.1-proof@L4702-L4704 | Fatou lemma applied to the non-negative variables
```

### F15 bg25:lem7.11#reduction

```
NOTE: SOURCE_GAP: S4 G13 / P11. The reduction contains: submap inclusion for the shifted walk segment (KMSW prefix property); "the longest directed path in a bipolar-oriented map is between the source and the sink", which is asserted and proved in neither paper; and the small-r trick (LDP >= 1 since x_0 != x_r).
```

### F16 def:1.10.wd#positivity

```
SOURCE_CONCLUSION: C~_r >= C-prime_r > 0, where C-prime_r = P(E) in (0,1) by (7.3) and C~_r = C-prime_r E[L(tau)+1 | E] with L(tau) + 1 >= 1 on E
NOTE: SOURCE_GAP: S4 P2. The paper treats positivity as an implicit assumption (footnotes 9, 24: "we are implicitly assuming that prod omega^f > 0 for at least one m in M_r"); here it is read off (7.3), C-prime_r = P(E) > 0, and L(tau) >= 0 on E. The frozen def_1_10_wellDefined carries the conclusion 0 < C~_r < infinity without hypothesis.
```

### F17 inv:eq:7.12

```
DISPOSITION: NODE lem:7.4, bg25:lem7.9#sizes
REASON: (7.12): A^{-1} r^2 <= #E(M^(r)) <= A r^2 with probability tending to one as A -> infinity, uniformly in r; part of the conclusion of Lemma 7.4, proved in bg25:lem7.9#sizes
```

### F18 inv:cite:L4906:BG25

```
DISPOSITION: NODE sec7#hat-source-sink, bg25:eq7.37
REASON: [BG25, Section 7.3]: the identification of x_0 and x_r as the source and sink of M^(r) and (7.37)
```

### F19 inv:cite:L4571:BG25

```
REASON: [BG25, Theorems 1.11-1.13] are the sources the three corollaries adapt: bg25:thm1.12, bg25:thm1.13 and (for Cor 1.11) the Lemmas 7.9-7.13 chain under cor:1.11#proof; BG25 sections 7.1 and 7.2 (Lemmas 7.2-7.4 and 7.6 with their sub-steps sec7#boundary-prefix, sec7#busemann-common-w, sec7#path-stays, bg25:lem7.2#*, bg25:lem7.3#*, bg25:lem7.4#*, bg25:lem7.6#* and the leaf ext:standard-stable-law-scaling-tail) have no paper.txt statement item of their own and are attached here as the lemma chains of Theorems 1.12 and 1.13
```

### F20 inv:L4640:bg25-sdp-skipfree

```
DISPOSITION: NODE bg25:lem7.6#regularity, cor:1.13#route-paper, cor:1.13#route-skipfree, cor:1.13#skipfree-first-passage, cor:1.13#levy-regular, ext:standard-portmanteau, ext:standard-levy-regularity-spectrally-positive, ext:standard-skipfree-first-passage
REASON: BG25 Lemma 7.6 regularity input (7.21): the paper route (Thm 1.6 scaling limit and Levy regularity) and the skip-free first-passage re-route (S4 section 2.2 item 2, G7; EXTRACTION_SPEC section 3)
```

### F21 inv:L5628:bg25-sdp-exit

```
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5648
REASON: BG25 Lemma 7.8 for SDP: Step 1 (bounds on X and X_n, L5569-L5588), Step 2 (index identities and (7.30), L5589-L5621), Step 3 (exit vertex, suffix, choice of w, L5622-L5648; S4 G9), with its inputs bg25:lem7.7 (maximum bound, Lemma 7.7), sec7#Mn-stationarity and bg25:lem7.4#step3-join (the LDP Step 3 analog)
```

### F22 inv:L4640:def110-well-defined

```
SOURCE: source/paper.txt#def110@L4638-L4675
REASON: paragraph justifying that Definition 1.10 is well defined (L4638-L4645) and the derivation from Lemma 7.1 (L4667-L4675): L(tau) = ell(m) on {M-prime(r) = m}, comparison of (7.3) and (1.22), C~_r finite and positive
```
