# Slice B topology review

REVIEWER: reviewer-B/sonnet
SLICE: B (L1553-L2373, section 4)
RECORDS REVIEWED: the 81 nodes with EXTRACTOR extractor-B/sonnet (DEPGRAPH.md) and the 95 coverage items with EXTRACTOR extractor-B/sonnet (DEPGRAPH_COVERAGE.md). No record carries EXTRACTOR orchestrator; the orchestrator's merge edits (prop:4.6#route-x, cor:4.8#route-x) sit inside extractor-B records and were reviewed as part of them.

Source spans re-read: paper.txt L1553-L2373 in full (Section 4 through Remark 4.9: (4.1)-(4.23), Def 4.1, Props 4.2, 4.3, 4.5, 4.6, 4.7, Cor 4.8, the proofs); PDF formulas via ERRATA E-4 and S1 T1/P6 (conjugate bars in (4.5), (4.6), (4.15)). Also read: EXTRACTION_SPEC.md, INVENTORY.md and inventory.json (slice B), anchor-table.md, ERRATA.md (R2, AUTO-10, E-4), MERGE_NOTES.md, source audits S1 section 1.4 and T1-T4, P6-P8, G1-G6, Q3, Q4, S2 (Cor 4.8 remarks), and review/plans/funceq-design.md lines 5-20 only. The slice A nodes consumed by slice B (eq:1.6, eq:1.7#centered, eq:1.7#sigma-pos, eq:3.4, def:1.4#kmsw-explored, def:1.4#xk, def:1.1#paths, def:3.2, def:3.3, rem:3.4, prop:1.5, prop:1.7.i/ii/iii) and the external leaves were read for statement content (cross-slice resolution).

Mechanical checks run on the merged files (all clean for slice B): every DEPS/ROUTES target exists; EDGE targets equal DEPS plus ROUTES for every slice B node; no cycle in the graph; FROZEN_FILE/DECL/ANCHOR_ID/ABI and CONTRACT_ID/VERSION of all 18 slice B anchors equal anchor-table.md; non-anchor slice B nodes have `-` in every FROZEN_* field; every inventory item of slice B (50) has a coverage record; the four pre-marked exclusions (Remark 4.4 and its two citations, Remark 4.9) are consistent with ERRATA R2.

Tally: nodes 81 reviewed, 70 PASS, 11 FAIL. Coverage items 95 reviewed, 92 PASS, 3 FAIL. New records proposed: none. The 11 node FAILs have four causes: (a) the AUTO-10 route-x nodes of Props 4.3, 4.5, 4.6 and Cor 4.8 (F1-F5: edges copied from the paper route, transitive or unsupported edges, a Route X input that the record explicitly rules out, a missing Route X step); (b) a missing independence input and an undischarged premise in eq:4.19 (F6); (c) off-by-a-few wrong-site locators at the end of the proof of Cor 4.8 (F7-F11); the coverage FAILs are the same Cor 4.8 range and Figure 6 (F12-F14).

Judgement on the orchestrator's decisions (made independently):
- Route X nodes beside the paper route as `<target>#route-paper` and `<target>#route-x`: accepted as modelling (spec section 3, AUTO-10); the paper routes are complete chains (checked: constant -> skip-free -> visits -> reversal -> last-jump; divide -> GH-identity -> cf-identity -> combine -> eq:4.20-4.22 -> eq:4.19, case1-Eless -> eq:4.18, prop:4.6, prop:4.5; joint/law-x0/laws-yz -> eq:4.12, eq:4.13, I-measurable -> geo-*).
- Merge item 1 (prop:4.6#route-x gets prop:1.7.i and prop:4.5): accepted. prop:1.7.i (independence of the increments of X') is exactly what record step 6 needs; prop:4.5 gives P(E) > 0. But the route still contains an input the record rules out (prop:4.7) and lacks prop:4.6#J-index (F2).
- Merge item 2 (cor:4.8#route-x via prop:4.6, prop:4.5, eq:4.23): accepted in substance; the extra walk/stopping edges are all inside the closure of prop:4.6 and are not uses of Cor 4.8 itself (F5).
- Locators of route-x edges: the record (lines 5-20) is cited as PROOF_SOURCE, but nearly every EDGE still cites a use site in the paper route (for example L1949-L1951, L1961-L1965, L2034-L2040, L2155-L2165, L2186-L2192). Those are the consumer's use sites of the other route. The two edges that cite the record (prop:1.7.i, prop:4.5 of prop:4.6#route-x) are correct in kind. The fixes below recite the record lines.
- Remarks 4.4 and 4.9 EXCLUDED: accepted (R2). The footnote 16 and scoping sentences EXCLUDED: accepted. Figure 4 EXCLUDED: accepted. Figure 5 mapped to the submap nodes: accepted. Figure 6 EXCLUDED: not accepted (F12).
- Defs 4.1 display items eq:4.3, eq:4.4 folded into def:4.1, and eq:4.5/eq:4.6 into the anchors: accepted.

Other observations (no verdict change):
- eq:4.15 and the LDP/SDP anchors follow the PDF with conjugate bars (E-4, S1 T1, P6); checked: LDP E exp(it(X(1)-Y(1))) = conj(G) H and SDP = G conj(H); dividing the un-divided identity gives (4.5)/(4.6) with the step (1,-1) contributing the negative powers.
- The SOURCE_GAP notes G1-G7, P8, T3 of S1 are carried by prop:4.5#as-finite, #skip-free, prop:4.6#J-index, #submaps, eq:4.10, geo-x0, geo-xm1, geo-z1, I-measurable, laws-yz, E-measurable, eq:4.18, eq:4.21, eq:4.22 and case1-Eless. None supplies an argument that the source omits.
- prop:4.6#laws-yz depends on prop:4.2.exists_z, not prop:4.2.law_z; this is right (Y_{-1} along z is Y of M_{tau,inf}).
- prop:4.3.*#route-x: record lines 5-20 treat only Props 4.5, 4.6 and Cor 4.8 (items 1-7). Nothing in them says how the functional equation is obtained. If Route X derives it through the Cor 4.8 mixture, the dependency belongs on cor:4.8; if it keeps the first-step analysis, the case bridges eq:4.21, eq:4.22, case1-Eless are walk-side facts of the paper route and are not replaced by a submap argument. This reviewer may not read past line 20, so F3/F4 only record the failure; the orchestrator must supply the Route X derivation of the tail and have it re-reviewed.


## 1. Node verdicts

PASS ext:bgw26a-prop1.8
PASS ext:bgw26a-prop3.7
PASS ext:bgw26a-lem4.5
PASS ext:standard-strong-markov
PASS def:charFunG
PASS def:charFunH
PASS eq:4.1
PASS eq:4.2
PASS def:4.1
PASS def:4.1#X-busemann-along
PASS def:4.1#paths-yz
PASS prop:4.2.exists_y
PASS prop:4.2.exists_z
PASS prop:4.2.i
PASS prop:4.2.ii
PASS prop:4.2.iii
PASS prop:4.2.iv
PASS prop:4.2.v
PASS prop:4.2.law_z
PASS def:4.3#walk
PASS def:tauNeg
PASS def:EEvent
PASS prop:4.5#as-finite
PASS prop:4.5#last-jump
PASS prop:4.5#reversal
PASS prop:4.5#visits
PASS prop:4.5#skip-free
PASS prop:4.5#constant
PASS prop:4.5
PASS prop:4.5#route-paper
FAIL prop:4.5#route-x: F1: eq:1.7#centered edge is transitive (via prop:4.5#as-finite) and its locator L1860-L1863 is the paper Step 5 summation that Route X avoids (record L10-L11); Steps 1-3 of the proof are kept by Route X ("replacement for Steps 4-5") but prop:4.5#visits is missing; EDGE locators cite paper-route use sites
PASS eq:4.9
PASS prop:4.6#J-index
PASS prop:4.6#submaps
PASS eq:4.10
PASS prop:4.6#strong-markov
PASS prop:4.6#prop47-application
PASS eq:4.11
PASS prop:4.6#geo-x0
PASS prop:4.6#geo-xm1
PASS prop:4.6#geo-z1
PASS prop:4.6#I-measurable
PASS eq:4.12
PASS prop:4.6#laws-yz
PASS eq:4.13
PASS prop:4.6#joint
PASS prop:4.6#E-measurable
PASS prop:4.6#law-x0
PASS prop:4.6
PASS prop:4.6#route-paper
FAIL prop:4.6#route-x: F2: prop:4.7 is not used by Route X (record L18-L19: "No lemma45 sides"); the exit index J = i+1-k and x'_{j+1} = y_J (record L12) is prop:4.6#J-index, missing; EDGE locators cite paper-route use sites inside L1912-L2057
PASS prop:4.7
PASS eq:4.14
PASS prop:4.3#setup-M1
PASS eq:4.15
PASS eq:4.16
PASS prop:4.3#case1-setup
PASS eq:4.17
PASS eq:4.18
FAIL eq:4.19: F6: the identity with the joint law of (X^1(j+1), Y^1(i+1)) needs independence of X^1 and Y^1 (prop:4.2.v), missing; the premise nu(-i,j)>0 of Prop 4.6 is not discharged (null events)
PASS prop:4.3#case1-Eless
PASS eq:4.20
PASS eq:4.21
PASS eq:4.22
PASS prop:4.3#combine
PASS prop:4.3#cf-identity
PASS prop:4.3#GH-identity
PASS prop:4.3#r-choice
PASS prop:4.3#divide
PASS prop:4.3.ldp
PASS prop:4.3.ldp#route-paper
FAIL prop:4.3.ldp#route-x: F3: inputs (eq:4.16, eq:4.15, setup-M1, prop:4.5/4.6 "for the shifted walk") are copied from the paper first-step route (L2093-L2192) while the record lines L5-L20 never mention G, H or a first-step analysis; route is inconsistent with its own NOTE and cannot be validated
PASS prop:4.3.sdp
PASS prop:4.3.sdp#route-paper
FAIL prop:4.3.sdp#route-x: F4: same as prop:4.3.ldp#route-x
FAIL eq:4.23: F7: the "because x_0 = y_0" use site is L2341, not L2339-L2340 (L2340 is a page number)
FAIL cor:4.8#conditional-law: F9: source range L2341-L2343 omits the conclusion of the proof (L2348)
FAIL cor:4.8#AB-structure: F10: PROOF_SOURCE L2343-L2345 is the displayed law, not the reduction sentence "The conclusion immediately follows" (L2346-L2348)
FAIL cor:4.8: F8: PROOF_SOURCE stops at L2345 but the proof ends at L2348; route EDGE locators likewise
FAIL cor:4.8#route-paper: F11: EDGE locator L2341-L2345 omits L2346-L2348
FAIL cor:4.8#route-x: F5: def:4.3#walk, def:tauNeg, ext:standard-strong-markov are transitive through prop:4.6 and not used by the telescoping; locators cite the paper route (L2333-L2345) instead of the record

## 2. Coverage verdicts

PASS inv:heading:L1553
PASS inv:eq:4.1
PASS inv:eq:4.2
PASS inv:heading:L1579
PASS inv:definition:4.1
PASS inv:eq:4.3
PASS inv:eq:4.4
PASS inv:proposition:4.2
PASS inv:cite:L1615:BGW26a
PASS inv:figure:4
PASS inv:heading:L1660
PASS inv:proposition:4.3
PASS inv:eq:4.5
PASS inv:eq:4.6
PASS inv:remark:4.4
PASS inv:cite:L1698:BG25
PASS inv:cite:L1700:BG25
PASS inv:heading:L1708
PASS inv:eq:4.7
PASS inv:eq:4.8
PASS inv:proposition:4.5
PASS inv:proof:L1724
PASS inv:figure:5
PASS inv:proposition:4.6
PASS inv:eq:4.9
PASS inv:cite:L1905:BGW26a
PASS inv:proposition:4.7
PASS inv:cite:L1907:BGW26a
PASS inv:proof:L1912
PASS inv:eq:4.10
PASS inv:eq:4.11
PASS inv:eq:4.12
PASS inv:eq:4.13
PASS inv:cite:L2034:BGW26a
PASS inv:cite:L2040:BGW26a
PASS inv:heading:L2059
PASS inv:eq:4.14
PASS inv:proof:L2082
PASS inv:eq:4.15
PASS inv:eq:4.16
FAIL inv:figure:6: F12: Figure 6 is EXCLUDED as carrying nothing that is not in the text, but the SOURCE_GAP notes of eq:4.21, eq:4.22 and prop:4.3#case1-Eless say the identifications are "read off Figure 6"; treat like Figure 5 (mapped to the nodes)
PASS inv:eq:4.17
PASS inv:eq:4.18
PASS inv:eq:4.20
PASS inv:eq:4.21
PASS inv:eq:4.22
PASS inv:corollary:4.8
FAIL inv:proof:L2333: F13: range stops at L2345; the proof ends at L2348
PASS inv:eq:4.23
PASS inv:remark:4.9
PASS inv:L1555:footnote16
PASS inv:L1554:xdp-fixed
PASS inv:L1562:main-goal
PASS inv:L1577:more-busemann
PASS inv:L1597:recall-paths
PASS inv:L1600:X-along-xk
PASS inv:L1605:paths-yz
PASS inv:L1655:Y1-part
PASS inv:L1661:H-restated
PASS inv:L1709:walk-Z
PASS inv:L1725:p45-step1
PASS inv:L1741:p45-step2
PASS inv:L1818:p45-step3
PASS inv:L1834:p45-step4
PASS inv:L1845:p45-step5
PASS inv:L1870:z-labelling-recall
PASS inv:L1886:p46-laws
PASS inv:L1912:p46-J-index
PASS inv:L1918:p46-submaps
PASS inv:L1949:p46-strong-markov
PASS inv:L1961:p46-prop47
PASS inv:L1979:p46-geodesic-bullets
PASS inv:L1996:p46-I-measurable
PASS inv:L2011:p46-laws
PASS inv:L2031:p46-joint
PASS inv:L2034:p46-E-measurable
PASS inv:L2061:p43-setup
PASS inv:L2082:p43-start
PASS inv:L2140:p43-case1-setup
PASS inv:L2155:p43-prop45
PASS inv:L2166:p43-case1-decomp
PASS inv:L2186:p43-prop46
PASS inv:L2205:eq4.19
PASS inv:L2211:p43-Eless
PASS inv:L2220:p43-case1-assemble
PASS inv:L2239:p43-case2
PASS inv:L2250:p43-case3
PASS inv:L2261:p43-combine
PASS inv:L2289:p43-unexpected
PASS inv:L2291:p43-cf
PASS inv:L2300:p43-GH
PASS inv:L2311:p43-r-divide
PASS inv:L2314:cor48-intro
PASS inv:L2315:cor48-AB
FAIL inv:L2341:cor48-law: F14: range stops at L2345; the conclusion sentence is L2348

## 3. Fixes

### F1 prop:4.5#route-x

```
DEPS: def:EEvent, def:tauNeg, def:4.3#walk, eq:1.6, prop:4.5#visits, prop:4.5#as-finite, ext:standard-strong-markov
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L7-L10 | events E^k_ij = {L(tau)=-k, step_tau = face i j}
EDGE: def:tauNeg | review/plans/funceq-design.md#route-x@L7-L10 | tau = inf{n>=1 : L(n)<0}
EDGE: def:4.3#walk | review/plans/funceq-design.md#route-x@L7-L10 | walk with i.i.d. increments of law nu (fresh walk after tau)
EDGE: eq:1.6 | review/plans/funceq-design.md#route-x@L10-L11 | law nu; nu(face i j), nu(east) = nu(1,-1); skip-free first coordinate
EDGE: prop:4.5#visits | review/plans/funceq-design.md#route-x@L10-L11 | Route X replaces only Steps 4-5; Steps 1-3 give P(E^k_ij) = nu(-i,j) S_{i-k}
EDGE: prop:4.5#as-finite | review/plans/funceq-design.md#route-x@L10-L11 | a.s. finiteness of tau (and hitting times) for the strong Markov step and the recursion for S_0
EDGE: ext:standard-strong-markov | review/plans/funceq-design.md#route-x@L10-L11 | strong Markov property at tau
NOTE: ERRATA AUTO-10: Route X for Prop 4.5 keeps Steps 1-3 of the paper proof and replaces Steps 4-5 by the recursion S_0 = 1 + (1 - nu(east)) S_0 (S1 G1 simpler replacement), so no summation of P(E) and no direct use of E[L] = 0 (it enters only through prop:4.5#as-finite).
```

### F2 prop:4.6#route-x

delete the EDGE line(s) to `prop:4.7`

```
DEPS: def:3.3, def:1.4#kmsw-explored, def:4.3#walk, def:tauNeg, def:EEvent, prop:4.6#J-index, ext:bgw26a-lem2.13, ext:bgw26a-lem4.4, ext:bgw26a-prop4.1, prop:4.2.v, prop:4.2.exists_y, prop:4.2.exists_z, prop:1.5, ext:standard-strong-markov, prop:4.5#as-finite, prop:1.7.i, prop:4.5
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L12-L12 | KMSW procedure: x'_0 = x_{-1}, x'_{j+1} = y_J on E
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L8-L8 | M' = M_{tau,inf} built from the shifted walk
EDGE: def:4.3#walk | review/plans/funceq-design.md#route-x@L7-L8 | walk with i.i.d. increments of law nu; fresh walk shiftN tau
EDGE: def:tauNeg | review/plans/funceq-design.md#route-x@L7-L7 | tau
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L7-L7 | conditioning event E
EDGE: prop:4.6#J-index | review/plans/funceq-design.md#route-x@L12-L12 | J = i+1-k and x'_{j+1} = y_J on E (record step 2)
EDGE: ext:bgw26a-lem2.13 | review/plans/funceq-design.md#route-x@L8-L8 | M_{tau,inf} inside M_{0,inf}
EDGE: ext:bgw26a-lem4.4 | review/plans/funceq-design.md#route-x@L12-L12 | leftmost path of M' and leftmost XDP geodesics
EDGE: ext:bgw26a-prop4.1 | review/plans/funceq-design.md#route-x@L20-L20 | Y(J) independent of E (record step 7)
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L18-L19 | Y' independent of X' restricted to N (record step 6)
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L13-L13 | Y in the increments A, B
EDGE: prop:4.2.exists_z | review/plans/funceq-design.md#route-x@L13-L13 | Y_{-1} in the increment C
EDGE: prop:1.5 | review/plans/funceq-design.md#route-x@L13-L13 | X in A + B = X(0)-X(-1)
EDGE: ext:standard-strong-markov | review/plans/funceq-design.md#route-x@L10-L10 | strong Markov at tau
EDGE: prop:4.5#as-finite | review/plans/funceq-design.md#route-x@L10-L11 | a.s. finiteness of tau
EDGE: prop:1.7.i | review/plans/funceq-design.md#route-x@L18-L19 | independent increments of X' (record step 6)
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L10-L10 | P(E) > 0 for the conditioning
```

### F3 prop:4.3.ldp#route-x

```
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A). REVIEW FAIL (reviewer-B): the DEPS and EDGE locators are copied from the paper first-step route (eq:4.15, eq:4.16, setup-M1, the application of Props 4.5/4.6 to the shifted walk, L2093-L2192) while the cited record lines L5-L20 contain no first-step analysis and no characteristic function. The orchestrator must state from the re-route record how Route X obtains the functional equation (through cor:4.8 or through a first-step analysis whose case bridges eq:4.21, eq:4.22, prop:4.3#case1-Eless are kept), then replace DEPS and EDGE accordingly and resubmit.
```

### F4 prop:4.3.sdp#route-x

```
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A). REVIEW FAIL (reviewer-B): see prop:4.3.ldp#route-x; the same DEPS and EDGE locators are copied from the paper first-step route. The orchestrator must state how Route X obtains the functional equation (through cor:4.8 or through a first-step analysis keeping the case bridges), replace DEPS and EDGE accordingly and resubmit.
```

### F5 cor:4.8#route-x

delete the EDGE line(s) to `def:4.3#walk`, `def:tauNeg`, `ext:standard-strong-markov`

```
DEPS: prop:4.6, prop:4.5, prop:4.5#as-finite, eq:4.23, def:EEvent
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L13-L13 | laws and joint independence of A, B, C given E (Prop 4.6); A + B = X(0)-X(-1)
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L10-L10 | P(E^k_ij) > 0 and the values P(E^k_ij) for the mixture
EDGE: prop:4.5#as-finite | source/paper.txt#cor-4.8@L2316-L2321 | tau < infinity a.s.: the E^k_ij exhaust the probability space
EDGE: eq:4.23 | review/plans/funceq-design.md#route-x@L13-L13 | telescoping X(0)-X(-1) = A + B at x_0 = y_0
EDGE: def:EEvent | source/paper.txt#cor-4.8@L2316-L2321 | events E^k_ij of the statement
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A): section 4 map side follows Route X; Cor 4.8 is kept as stated. Route X derives Cor 4.8 by telescoping A + B (eq:4.23) from the laws in Prop 4.6, with P(E) > 0 and tau < inf a.s. from Prop 4.5. The walk, tau and strong Markov inputs are inside the closure of prop:4.6 and are not repeated.
```

### F6 eq:4.19

```
DEPS: eq:4.18, prop:4.6, eq:4.14, prop:4.2.i, prop:4.2.ii, prop:4.2.v, eq:4.17, prop:4.3#setup-M1
EDGE: eq:4.18 | source/paper.txt#eq-4.19@L2186-L2188 | the decomposition into three summands
EDGE: prop:4.6 | source/paper.txt#eq-4.19@L2186-L2192 | Prop 4.6 for M_{1,inf}: the summands are conditionally independent with the stated laws
EDGE: eq:4.14 | source/paper.txt#eq-4.19@L2186-L2192 | Prop 4.6 transfers to M_{1,inf} because it has the law of M_{0,inf}
EDGE: prop:4.2.i | source/paper.txt#eq-4.19@L2195-L2200 | Y^1 has independent increments
EDGE: prop:4.2.ii | source/paper.txt#eq-4.19@L2195-L2200 | increments of Y^1 identically distributed, so the sum of the independent pieces has the law of Y^1(i+1)
EDGE: prop:4.2.v | source/paper.txt#eq-4.19@L2195-L2200 | X^1 and Y^1 independent, so the pair (X^1(j+1), Y^1(i+1)) has the product law and P(X^1(j+1)-Y^1(i+1)=k) is the convolution
EDGE: eq:4.17 | source/paper.txt#eq-4.19@L2202-L2209 | "Consequently (recall (4.17))": probability of the event
EDGE: prop:4.3#setup-M1 | source/paper.txt#eq-4.19@L2186-L2200 | the processes X^1, Y^1, Y^1_{-1}
NOTE: Premise discharge: Prop 4.6 is applied only for (i,j) with nu(-i,j) > 0 (then P(E-tilde^0_ij | first step) > 0 by eq:4.17). For nu(-i,j) = 0 both sides of the joint-probability formula are 0 by eq:4.17. The laws used: Y(0)-Y(i) from Prop 4.6 first law with index i+1-k at k=1 (index i), X(j+1)-X(0), Y(0)-Y(1). (4.19) has no label in the mechanical inventory (added as inv:L2205:eq4.19).
```

### F7 eq:4.23

```
EDGE: def:4.1#paths-yz | source/paper.txt#eq-4.23@L2341-L2341 | y_0 = x_0 ("because x_0 = y_0"; so that X(0) = Y(0) = 0 and the telescoping is exact)
```

### F8 cor:4.8

```
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2333-L2348
EDGE: cor:4.8#route-paper | source/paper.txt#cor-4.8-proof@L2333-L2348 | the paper proof (telescoping and Prop 4.6)
EDGE: cor:4.8#route-x | source/paper.txt#cor-4.8-proof@L2333-L2348 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
```

### F9 cor:4.8#conditional-law

```
STATEMENT_SOURCE: source/paper.txt#cor-4.8-proof@L2341-L2348
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2341-L2348
EDGE: eq:4.23 | source/paper.txt#cor-4.8-proof@L2333-L2341 | splitting X(0)-X(-1) on E^k_ij
EDGE: prop:4.6 | source/paper.txt#cor-4.8-proof@L2341-L2347 | "Using Proposition 4.6": the summands are conditionally independent with laws Y(0)-Y(i+1-k) and X(j+1)-X(0)
```

### F10 cor:4.8#AB-structure

```
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2346-L2348
```

### F11 cor:4.8#route-paper

```
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2333-L2348
EDGE: cor:4.8#conditional-law | source/paper.txt#cor-4.8-proof@L2341-L2348 | "The conclusion immediately follows, recalling Y(0)=X(0)=0"
```

### F12 inv:figure:6

```
ITEM: inv:figure:6
KIND: display
SOURCE: source/paper.txt#figure_6@L2133-L2137
DISPOSITION: NODE eq:4.18, eq:4.21, eq:4.22, prop:4.3#case1-Eless
REASON: Figure 6 shows the maps M_{0,inf} and M_{1,inf} for the three first steps; the identifications x_1 = x^1_0, y_1 = z^1_1, x_1 = x^1_{j+1}, x_1 = y_1 are stated in the text but justified only by the figure, and the SOURCE_GAP notes of these four nodes record that
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F13 inv:proof:L2333

```
ITEM: inv:proof:L2333
KIND: proof-region
SOURCE: source/paper.txt#proof_L2333@L2333-L2348
DISPOSITION: NODE cor:4.8#conditional-law, eq:4.23, cor:4.8#route-paper, cor:4.8#AB-structure
REASON: proof of Cor 4.8: telescoping, Prop 4.6 and the closing reduction sentence
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F14 inv:L2341:cor48-law

```
ITEM: inv:L2341:cor48-law
KIND: proof-region
SOURCE: source/paper.txt#L2341_cor48-law@L2341-L2348
DISPOSITION: NODE cor:4.8#conditional-law, cor:4.8#AB-structure
REASON: application of Prop 4.6 and the conclusion using Y(0) = X(0) = 0 (L2348)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```
