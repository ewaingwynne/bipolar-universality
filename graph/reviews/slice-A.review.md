# Slice A topology review

REVIEWER: reviewer-A/sonnet
SLICE: A (L104-L1552 and Appendix B L5734-L5764)
RECORDS REVIEWED: the 152 nodes with EXTRACTOR extractor-A/sonnet (DEPGRAPH.md) and the 271 coverage items with EXTRACTOR extractor-A/sonnet (DEPGRAPH_COVERAGE.md).

Source spans re-read: paper.txt L138-L166 (Defs 1.1, 1.2); L200-L526 (Sections 1.1, 1.2, Def 1.3 through the Thm 1.6 proof); L527-L660 (Section 1.3); L661-L945 (Sections 1.4, 1.5, Prop 1.14); L946-L1033 (Section 1.6, exclusion only); L1034-L1336 (Section 2); L1337-L1553 (Section 3, Lemma 3.5); L5734-L5764 (Appendix B). PDF pages 5, 6, 10, 18, 19 read for formulas ((1.1)-(1.10), (1.22), Cor 1.11, (2.1)-(2.7), Remarks 2.2 and 2.4). Also read: EXTRACTION_SPEC.md, INVENTORY.md and inventory.json (slice A), anchor-table.md, ERRATA.md R1/R2/R4, MERGE_NOTES.md, the statements of the frozen files thm_1_9_va, thm_1_9_vb_centered, prop_1_5, prop_2_1, lemma_3_5, and the DEPS/EDGE lines of the slice C/D/E consumers of slice A nodes (to resolve cross-slice references).

Mechanical checks run on the merged files (all clean for slice A): every DEPS target exists; EDGE targets equal DEPS targets for every slice A node; no cycle in the whole graph; every slice A node is reachable from a root; FROZEN_FILE/DECL/ANCHOR_ID/ABI and CONTRACT_ID/VERSION of all 63 slice A anchors equal anchor-table.md; non-anchor slice A nodes have `-` in every FROZEN_* field; every NODE named in a slice A coverage item exists; every inventory item of slice A has a coverage record.

Tally: nodes 152 reviewed, 142 PASS, 10 FAIL. Coverage items 271 reviewed, 267 PASS, 4 FAIL. New records proposed: 4 nodes (def:1.1, def:1.2, rem:2.2, rem:2.4). The 10 node FAILs have three root causes: (a) Definitions 1.1/1.2 omitted (F7, F9, F10, F11, and F2/F3 in part; new nodes in F8), (b) wrong-site EDGE locators (F2, F3, F5, F6), (c) a circular statement or a redundant edge (F1, F4).

Judgement on the orchestrator's decisions (made independently):
- Remarks 2.2 and 2.4 EXCLUDED: not accepted. ERRATA R2 is an author ruling that says verbatim "Remarks 2.2, 2.4 and 3.4 stay in as graph nodes", and EXTRACTION_SPEC section 7 repeats it. MERGE_NOTES item 3 (exclude if no root consumes them) overrides an author ruling. For proof closure the exclusion is harmless (the relations c_L = c_ell/Gamma(1-d_L/2) and c_S = c_s (d_S/2-1)/Gamma(2-d_S/2) are re-derived in thm:1.9.va#eq1.14 and thm:1.9.vb#eq1.18), so the fix (F12, F13) keeps them as nodes that depend on those proof steps. They then feed no root by design; if the orchestrator wants a graph with no non-root-feeding node it needs the author's consent to drop them.
- eq:3.1 attached to prop:2.1#eps-delta-asymptotics and prop:2.3#eps-delta-asymptotics (slices C/D): the eq:3.1 node itself is faithful and passes. The attachment is weak: at the cited use sites the square root is taken of positive reals (sigma_L/sigma_R), where (3.1) coincides with the ordinary root, so the edge adds no real dependency; the real content of the node is the notation H^+ and closed H^+. Harmless; the global reviewer may drop or retarget it. No slice A change required.
- Sub-step and external nodes attached to coverage items of their consumers: accepted for the externals (ext:bgw26a-lem2.13, -prop2.11, -thm1.6, -thm1.7, the Table 1 leaves via app:B#table1 with the E-3 correction) and for the eq:2.1#support-ldp / eq:2.4#support-sdp steps. Not accepted for the direct edge prop:1.14 -> eq:1.25#walk-structure (F4); that edge belongs to prop:1.14#donsker only.
- Defs 1.1/1.2 pre-marked EXCLUDED as "section 1 opening overview (ruling R2)": not accepted (F8). ERRATA R2 does not mention the overview. The sealed XDPKind.dist models LDP/SDP in Lean, but the graph must still expose the vocabulary that the statements of the roots use.

Other observations (no verdict change):
- IDs def:1.1#infinite-map and def:1.1#paths name content of section 1.1, not Definition 1.1; once F8 adds def:1.1 they look like its sub-steps. Keeping them is safe (many cross-slice references); a rename needs the orchestrator's global rewrite.
- eq:1.25#walk-structure puts the argument "(some omega^0_{h,h} > 0 with h >= 2 by (1.4))" into SOURCE_CONCLUSION, and sigma_{L0} > 0 is not stated at L902-L904 (its SOURCE_GAP note says so). Passed because the note exposes the gap.
- The def:1.3 NOTE supplies an elementary argument for well-definedness ("finite non-empty set, positive total weight"); the source gives only the pointer to Lemma 3.5. Passed: it is only a NOTE and no field or edge depends on it.
- Example nodes (all seven families): the closed forms of omega, nu, rho, gamma and q were recomputed from the raw statements and agree with the records (the (1.4) identity, c, nu, rho, gamma; rho_sb = -(1-q)/2, rho_e = -(2-q_e)/2, rho_v = -cos(pi/5)).
- The Thm 1.6 proof nodes (alpha-ranges, skewness, FCLT per half and case, independence, gluing) were checked against L516-L522: premises are discharged by Prop 1.7(i)-(iii), Thm 1.9 (incl. the centering sentence for SDP) and the Whi02 external; the skewness identities (1+2rho)/(1-2rho) and its negative follow from (1.17) and (1.21).


## 1. Node verdicts

PASS asm:weights
PASS asm:weights0
PASS def:1.3
PASS def:1.1#infinite-map
PASS def:1.1#paths
PASS def:1.4
FAIL def:1.4#kmsw-explored: EDGE locators for def:1.4 (L326-L337) and rem:3.4 (L1508-L1515) cite the definition sites; the use site is the sentence at L368-L370 (Fix F5)
PASS def:1.4#xk
FAIL eq:1.6: SOURCE_CONCLUSION asserts "centered ... finite (2+eta)-moments", which are proved only by the descendants eq:1.7#centered, eq:1.8, eq:1.7#sigma-pos (all DEPS -> eq:1.6): circular, and eq:1.6 has no DEPS on them (Fix F1)
PASS eq:1.7#centered
PASS eq:1.8
PASS eq:1.7#sigma-pos
PASS eq:1.7
PASS eq:1.9#rho-range
PASS eq:1.9
PASS eq:1.10#gamma-exists
PASS def:rhoOfGamma
PASS def:gammaOf
PASS def:dL
PASS def:dS
PASS def:skL
PASS def:skS
PASS def:stableExponent
PASS def:LevyPartitionLaw
PASS def:IsStrictStableLaw
PASS def:IsNegStableSubordinatorLaw
PASS def:IsSpectrallyPositiveStableLaw
PASS def:busemannScalingPath
PASS eq:3.1
PASS eq:3.2
PASS eq:3.3
PASS eq:3.4
PASS def:3.1
PASS def:3.2
PASS def:3.3
PASS rem:3.4
PASS def:3.3#cell-M0n
PASS def:3.3#cell-M0n-diag
PASS ext:kmsw19-sec1.2
PASS ext:kmsw19-thm2
PASS ext:bgw26a-thm2.5
PASS ext:bgw26a-cor2.6
PASS ext:bgw26a-prop2.11
PASS ext:bgw26a-lem2.13
PASS def:FacesIn
PASS def:weightRepJ
PASS lem:3.5#j-bijection
PASS lem:3.5#j-law
PASS lem:3.5
PASS ext:bgw26a-thm1.6
PASS ext:bgw26a-thm1.7
PASS ext:bgw26a-lem2.7.1
PASS ext:bgw26a-def3.1
PASS ext:bgw26a-lem3.10
PASS ext:bgw26a-lem3.11
PASS ext:bgw26a-prop4.1
PASS ext:bgw26a-lem4.4
PASS ext:bgw26a-lem4.13
PASS ext:whi02-thm4.5.1-4.5.3
PASS ext:standard-skorokhod-continuous-mapping
FAIL prop:1.5: missing DEPS def:1.2 (XDP, LDP and SDP are used in the statement and in (1.12)); see F8 (Fix F7)
PASS prop:1.7.i
PASS prop:1.7.ii
PASS prop:1.7.iii
PASS prop:1.7.iv
PASS thm:1.9.va
PASS thm:1.9.vb
PASS thm:1.9.vb_centered
PASS thm:1.6#alpha-ranges
PASS thm:1.6#skew.ldp
PASS thm:1.6#skew.sdp
PASS thm:1.6#fclt-right.ldp
PASS thm:1.6#fclt-left.ldp
PASS thm:1.6#fclt-right.sdp
PASS thm:1.6#fclt-left.sdp
PASS thm:1.6#halves-independent
PASS thm:1.6#glue.ldp
PASS thm:1.6#glue.sdp
PASS thm:1.6.ldp
PASS thm:1.6.sdp
PASS def:MRight
PASS def:leftTiltedMass
PASS def:leftTiltedTotal
PASS def:leftTiltedLaw
PASS def:1.10.wd
PASS def:1.10.prob
PASS def:IsRightBdyVtx
FAIL cor:1.11: missing DEPS def:1.2 (LDP/SDP in all three bullets); see F8 (Fix F9)
PASS def:StageVtx
FAIL def:instQuiverStageVtx: EDGE locator for def:3.1 cites Def 3.1 itself (L1377-L1382), not the consumer use site (footnote 10 at L657-L658) (Fix F6)
PASS def:IsLowerBdyVtx
PASS def:IsUpperBdyVtx
PASS def:HasOutEdge
PASS def:HasInEdge
PASS def:IsLRHeadVtx
FAIL cor:1.12: EDGE locators for def:3.3#cell-M0n cite the definition site (L616-L620), not the Cor 1.12 use site (L632-L637); also missing DEPS def:1.2 (LDP vocabulary, see F8) (Fix F2)
FAIL cor:1.13: EDGEs to def:StageVtx, def:instQuiverStageVtx, def:3.3#cell-M0n, def:gammaOf cite Cor 1.12 lines (L616-L637), not the Cor 1.13 use site (L644-L655); also missing DEPS def:1.2 (F8) (Fix F3)
PASS ex:1.4.triangulation#weights
PASS ex:1.4.triangulation#nu
PASS ex:1.4.triangulation#rho
PASS ex:1.4.triangulation#gamma
PASS ex:1.4.triangulation
PASS ex:1.4.baxter#weights
PASS ex:1.4.baxter#nu
PASS ex:1.4.baxter#rho
PASS ex:1.4.baxter#gamma
PASS ex:1.4.baxter
PASS ex:1.4.kangulation#weights
PASS ex:1.4.kangulation#nu
PASS ex:1.4.kangulation#rho
PASS ex:1.4.kangulation#gamma
PASS ex:1.4.kangulation
PASS ex:1.4.schnyder#weights
PASS ex:1.4.schnyder#nu
PASS ex:1.4.schnyder#rho
PASS ex:1.4.schnyder#gamma
PASS ex:1.4.schnyder
PASS ex:1.4.strong_baxter#q
PASS ex:1.4.strong_baxter#weights
PASS ex:1.4.strong_baxter#nu
PASS ex:1.4.strong_baxter#rho
PASS ex:1.4.strong_baxter#gamma
PASS ex:1.4.strong_baxter
PASS ex:1.4.poset_edges#q
PASS ex:1.4.poset_edges#weights
PASS ex:1.4.poset_edges#nu
PASS ex:1.4.poset_edges#rho
PASS ex:1.4.poset_edges#gamma
PASS ex:1.4.poset_edges
PASS ex:1.4.poset_vertices#weights
PASS ex:1.4.poset_vertices#nu
PASS ex:1.4.poset_vertices#rho
PASS ex:1.4.poset_vertices#gamma
PASS ex:1.4.poset_vertices
PASS def:DiagWeights
PASS def:DiagWeights.c
PASS def:DiagWeights.nuMass
PASS def:DiagWeights.nu
PASS def:DiagWeights.lawZ
PASS def:DiagWeights.sigmaL
PASS eq:1.25#walk-structure
FAIL def:diamL: missing DEPS def:1.2 (the LDP = -infinity convention is Definition 1.2); see F8 (Fix F10)
FAIL def:diamS: missing DEPS def:1.2 (the SDP = infinity convention is Definition 1.2); see F8 (Fix F11)
PASS def:maxDrawup
FAIL prop:1.14: DEPS eq:1.25#walk-structure is not used by the statement (centering and sigma>0 are inputs of the Donsker step); prop:1.14#proof already reaches it via prop:1.14#donsker, so the direct edge is merely transitive (Fix F4)
PASS eq:2.1#support-ldp
PASS eq:2.4#support-sdp
PASS def:laplacePsi
PASS def:laplacePhi
PASS prop:2.1
PASS prop:2.3
PASS app:B#table1

## 2. Coverage verdicts

PASS inv:heading:L107
PASS inv:cite:L110:Mie13
PASS inv:cite:L118:LP08
PASS inv:cite:L120:BJM14
PASS inv:cite:L128:DG20
PASS inv:cite:L128:GP22
PASS inv:cite:L132:MS20
PASS inv:cite:L137:BG25
FAIL inv:definition:1.1: a definition (acyclic/bipolar orientation), not exposition; ERRATA R2 does not exclude the opening overview; map to new node def:1.1 (Fix F8)
FAIL inv:definition:1.2: Definition of LDP/SDP/XDP, consumed by the statements of Prop 1.5, Cors 1.11-1.13, Prop 1.14 and Thm 1.6; ERRATA R2 does not exclude it; map to new node def:1.2 (Fix F8)
PASS inv:cite:L163:BG25
PASS inv:cite:L164:KMSW19
PASS inv:cite:L175:BG25
PASS inv:cite:L183:BG25
PASS inv:cite:L185:BG25
PASS inv:cite:L185:BGW26a
PASS inv:cite:L189:BG25
PASS inv:heading:L200
PASS inv:definition:1.3
PASS inv:eq:1.1
PASS inv:eq:1.2
PASS inv:eq:1.3
PASS inv:eq:1.4
PASS inv:eq:1.5
PASS inv:eq:1.6
PASS inv:eq:1.7
PASS inv:eq:1.8
PASS inv:eq:1.9
PASS inv:cite:L277:KMSW19
PASS inv:cite:L277:BGW26a
PASS inv:eq:1.10
PASS inv:cite:L290:KMSW19
PASS inv:cite:L292:DMS21
PASS inv:cite:L294:GHS20
PASS inv:cite:L300:BS01
PASS inv:cite:L302:BGW26a
PASS inv:cite:L303:BG25
PASS inv:cite:L304:KMSW19
PASS inv:cite:L311:KMSW19
PASS inv:cite:L312:KMSW19
PASS inv:definition:1.4
PASS inv:cite:L330:GHS20
PASS inv:figure:1
PASS inv:cite:L369:BGW26a
PASS inv:cite:L378:BG25
PASS inv:eq:1.11
PASS inv:proposition:1.5
PASS inv:cite:L389:BGW26a
PASS inv:eq:1.12
PASS inv:heading:L405
PASS inv:theorem:1.6
PASS inv:eq:1.13
PASS inv:cite:L429:BG25
PASS inv:cite:L430:BG25
PASS inv:cite:L433:BGW26a
PASS inv:cite:L433:BG25
PASS inv:proposition:1.7
PASS inv:cite:L434:BGW26a
PASS inv:cite:L438:BGW26a
PASS inv:remark:1.8
PASS inv:cite:L460:BG25
PASS inv:theorem:1.9
PASS inv:eq:1.14
PASS inv:eq:1.15
PASS inv:eq:1.16
PASS inv:eq:1.17
PASS inv:eq:1.18
PASS inv:eq:1.19
PASS inv:eq:1.20
PASS inv:eq:1.21
PASS inv:proof:L516
PASS inv:cite:L517:Whi02
PASS inv:heading:L527
PASS inv:cite:L529:BG25
PASS inv:cite:L533:BG25
PASS inv:definition:1.10
PASS inv:eq:1.22
PASS inv:cite:L564:BG25
PASS inv:cite:L566:BG25
PASS inv:corollary:1.11
PASS inv:cite:L594:BG25
PASS inv:cite:L624:BGW26a
PASS inv:corollary:1.12
PASS inv:eq:1.23
PASS inv:corollary:1.13
PASS inv:heading:L664
PASS inv:cite:L675:BG25
PASS inv:cite:L691:BBMF11
PASS inv:cite:L692:Bax64
PASS inv:cite:L697:BGSP26
PASS inv:cite:L717:Sch89
PASS inv:cite:L718:FPS09
PASS inv:cite:L719:LSW24
PASS inv:eq:1.24
PASS inv:cite:L728:GHS20
PASS inv:cite:L738:BL24
PASS inv:cite:L740:BGSP26
PASS inv:cite:L748:BGRR18
PASS inv:cite:L760:BGSP26
PASS inv:cite:L776:FNS24
PASS inv:cite:L814:BGSP26
PASS inv:cite:L871:FNS24
PASS inv:cite:L873:BGSP26
PASS inv:heading:L879
PASS inv:eq:1.25
PASS inv:cite:L906:CHN20
PASS inv:proposition:1.14
PASS inv:eq:1.26
PASS inv:heading:L945
PASS inv:cite:L946:BG25
PASS inv:cite:L953:MS17
PASS inv:figure:2
PASS inv:cite:L980:MS17
PASS inv:conjecture:1.15
PASS inv:cite:L989:BG25
PASS inv:eq:1.27
PASS inv:cite:L1009:BG25
PASS inv:conjecture:1.16
PASS inv:cite:L1020:BGW26b
PASS inv:conjecture:1.17
PASS inv:heading:L1034
PASS inv:cite:L1036:BG25
PASS inv:cite:L1040:BG25
PASS inv:cite:L1041:BG25
PASS inv:cite:L1045:BG25
PASS inv:heading:L1069
PASS inv:eq:2.1
PASS inv:proposition:2.1
PASS inv:eq:2.2
PASS inv:eq:2.3
FAIL inv:remark:2.2: exclusion contradicts ERRATA R2 ("Remarks 2.2, 2.4 and 3.4 stay in as graph nodes") and EXTRACTION_SPEC section 7; only the author may drop it; map to new node rem:2.2 (Fix F12)
PASS inv:heading:L1100
PASS inv:eq:2.4
PASS inv:eq:2.5
PASS inv:proposition:2.3
PASS inv:eq:2.6
PASS inv:eq:2.7
FAIL inv:remark:2.4: same as inv:remark:2.2; map to new node rem:2.4 (Fix F13)
PASS inv:heading:L1137
PASS inv:cite:L1139:BG25
PASS inv:cite:L1141:BG25
PASS inv:cite:L1152:BG25
PASS inv:cite:L1157:BG25
PASS inv:cite:L1189:BG25
PASS inv:cite:L1195:BG25
PASS inv:eq:2.9
PASS inv:eq:2.10
PASS inv:eq:2.11
PASS inv:eq:2.12
PASS inv:heading:L1338
PASS inv:heading:L1342
PASS inv:eq:3.1
PASS inv:eq:3.2
PASS inv:eq:3.3
PASS inv:heading:L1369
PASS inv:cite:L1370:BG25
PASS inv:definition:3.1
PASS inv:definition:3.2
PASS inv:cite:L1410:KMSW19
PASS inv:eq:3.4
PASS inv:definition:3.3
PASS inv:cite:L1440:KMSW19
PASS inv:cite:L1441:DMS21
PASS inv:cite:L1443:KMSW19
PASS inv:figure:3
PASS inv:remark:3.4
PASS inv:lemma:3.5
PASS inv:cite:L1526:KMSW19
PASS inv:cite:L1526:BGW26a
PASS inv:eq:3.5
PASS inv:cite:L5735:BG25
PASS inv:cite:L5736:BGW26a
PASS inv:cite:L5738:BG25
PASS inv:cite:L5740:BG25
PASS inv:cite:L5741:BG25
PASS inv:cite:L5742:BG25
PASS inv:cite:L5743:BG25
PASS inv:cite:L5744:BG25
PASS inv:cite:L5745:BG25
PASS inv:cite:L5746:BG25
PASS inv:cite:L5747:BG25
PASS inv:cite:L5748:BG25
PASS inv:cite:L5749:BG25
PASS inv:cite:L5749:BGW26a
PASS inv:cite:L5750:BG25
PASS inv:cite:L5750:BGW26a
PASS inv:cite:L5751:BG25
PASS inv:cite:L5751:BGW26a
PASS inv:cite:L5752:BG25
PASS inv:cite:L5753:BG25
PASS inv:cite:L5753:BGW26a
PASS inv:cite:L5754:BG25
PASS inv:cite:L5754:BGW26a
PASS inv:cite:L5755:BG25
PASS inv:cite:L5755:BGW26a
PASS inv:cite:L5756:BG25
PASS inv:cite:L5756:BGW26a
PASS inv:cite:L5757:BG25
PASS inv:cite:L5757:BGW26a
PASS inv:cite:L5758:BG25
PASS inv:cite:L5758:BGW26a
PASS inv:cite:L5762:BG25
PASS inv:L233:standing-assumptions
PASS inv:L250:nu-centered-probability
PASS inv:L264:eq1.2-wellposed
PASS inv:L273:rho-range
PASS inv:L283:trivial-case
PASS inv:L289:kmsw-encoding
PASS inv:L292:lqg-universality-heuristic
PASS inv:L298:infinite-map
PASS inv:L303:leftmost-paths
PASS inv:L368:m0inf-kmsw-explored
PASS inv:L371:xk-enumeration
PASS inv:L380:busemann-heuristic
PASS inv:L427:universality-class-remark
PASS inv:L431:five-properties
PASS inv:L437:footnote6-sequence
PASS inv:L441:footnote7-parametrisation
PASS inv:L446:footnote8-skewness
PASS inv:L471:fifth-property-intro
PASS inv:L514:thm16-follows
PASS inv:L527:sec13-intro
PASS inv:L536:notation-sfl
PASS inv:L563:def110-wellposed
PASS inv:L601:footnote9-positivity
PASS inv:L608:edgecount-consequence
PASS inv:L616:cell-M0n
PASS inv:L627:cell-heuristic
PASS inv:L639:lower-upper-boundary
PASS inv:L665:ex-triangulation
PASS inv:L676:ex-baxter
PASS inv:L680:baxter-uniform-claim
PASS inv:L691:baxter-permutations
PASS inv:L703:ex-kangulation
PASS inv:L715:ex-schnyder
PASS inv:L728:schnyder-recovery
PASS inv:L744:ex-strong-baxter
PASS inv:L759:strong-baxter-lis
PASS inv:L775:plane-posets-def
PASS inv:L791:ex-poset-edges
PASS inv:L813:poset-edges-lis
PASS inv:L824:ex-poset-vertices
PASS inv:L837:poset-vertices-uniform
PASS inv:L861:poset-vertices-critical
PASS inv:L866:poset-vertices-lis
PASS inv:L879:omega0-assumption
PASS inv:L896:rho-gamma-zero
PASS inv:L902:z0-walk
PASS inv:L904:causal-maps
PASS inv:L908:order-sqrt-n-pointer
PASS inv:L914:diam-definitions
PASS inv:L1049:overview-new-approach
PASS inv:L1064:reduction-to-laplace
PASS inv:L1070:support-ldp
PASS inv:L1071:charfun-ldp
PASS inv:L1097:laplace-key-input
PASS inv:L1101:support-sdp
PASS inv:L1103:charfun-sdp
PASS inv:L1112:footnote13
PASS inv:L1134:laplace-key-input-sdp
PASS inv:L1138:problem-A
PASS inv:L1184:eq-2.8
PASS inv:L1191:problem-B
PASS inv:L1203:solution-B-steps
PASS inv:L1343:notation-H
PASS inv:L1371:planar-map-conventions
PASS inv:L1384:four-boundary-sets
PASS inv:L1403:left-right-boundary-names
PASS inv:L1406:active-edge
PASS inv:L1504:translation-invariance
PASS inv:L5734:table1

## 3. Fixes

### F1 eq:1.6

The statement fields of eq:1.6 should be the definition only; centering, finite variance and the (2+eta)-moments are the separate nodes eq:1.7#centered, eq:1.7#sigma-pos, eq:1.8.

```
SOURCE_CONCLUSION: nu(-x,y) = c * omega_{y+1,x+1} for x,y >= 0, nu(1,-1) = c, with c = (1 + sum_{a,b} omega_{a,b})^{-1} < infinity (so nu is a probability distribution on I); centering and the (2+eta)-moment bounds are the claims eq:1.7#centered, eq:1.7#sigma-pos, eq:1.8, not part of this node
```

### F2 cor:1.12

Cor 1.12 uses M_{0,n} at L632-L637 and d_L at L632-L633; it also uses the LDP vocabulary (new def:1.2, F8).

```
DEPS: cor:1.12#proof, def:dL, def:StageVtx, def:instQuiverStageVtx, def:3.3#cell-M0n, def:gammaOf, def:1.2
EDGE: cor:1.12#proof | source/paper.txt#cor-1.12@L632-L637 | proof assembly (BG25 Section 7 adaptations; owned by slice E)
EDGE: def:dL | source/paper.txt#cor-1.12@L632-L635 | d_L
EDGE: def:StageVtx | source/paper.txt#cor-1.12@L632-L637 | vertices of M_{0,n}
EDGE: def:instQuiverStageVtx | source/paper.txt#cor-1.12@L632-L637 | edges and directed paths of M_{0,n}
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.12@L633-L635 | the map M_{0,n} in (1.23)
EDGE: def:gammaOf | source/paper.txt#cor-1.12@L632-L633 | d_L as a function of gamma
EDGE: def:1.2 | source/paper.txt#cor-1.12@L635-L637 | LDP_{M_{0,n}}(x,y) and the convention -infinity when there is no directed path
```

### F3 cor:1.13

Cor 1.13 uses its objects at L644-L655.

```
DEPS: cor:1.13#proof, def:dS, def:IsLowerBdyVtx, def:IsUpperBdyVtx, def:HasOutEdge, def:HasInEdge, def:IsLRHeadVtx, def:StageVtx, def:instQuiverStageVtx, def:3.3#cell-M0n, def:gammaOf, def:1.2
EDGE: cor:1.13#proof | source/paper.txt#cor-1.13@L644-L655 | proof assembly (BG25 Section 7 adaptations; owned by slice E)
EDGE: def:dS | source/paper.txt#cor-1.13@L644-L645 | d_S
EDGE: def:IsLowerBdyVtx | source/paper.txt#cor-1.13@L648-L655 | lower boundary
EDGE: def:IsUpperBdyVtx | source/paper.txt#cor-1.13@L649-L652 | upper boundary
EDGE: def:HasOutEdge | source/paper.txt#cor-1.13@L648-L649 | outgoing non-missing edge
EDGE: def:HasInEdge | source/paper.txt#cor-1.13@L651-L652 | incoming non-missing edge
EDGE: def:IsLRHeadVtx | source/paper.txt#cor-1.13@L654-L655 | to the right of the root edge
EDGE: def:StageVtx | source/paper.txt#cor-1.13@L648-L655 | vertices of M_{0,n}
EDGE: def:instQuiverStageVtx | source/paper.txt#cor-1.13@L649-L652 | directed paths (SDP_{M_{0,n}}) in M_{0,n}
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.13@L648-L655 | the map M_{0,n}
EDGE: def:gammaOf | source/paper.txt#cor-1.13@L644-L645 | d_S as a function of gamma
EDGE: def:1.2 | source/paper.txt#cor-1.13@L649-L655 | SDP_{M_{0,n}}(x,y)
```

### F4 prop:1.14

delete the EDGE line(s) to `eq:1.25#walk-structure`. The input is consumed by prop:1.14#donsker and def:8.1#M-ab, both below prop:1.14#proof.

```
DEPS: prop:1.14#proof, def:3.3#cell-M0n-diag, def:DiagWeights.lawZ, def:DiagWeights.sigmaL, def:diamL, def:diamS, def:maxDrawup
EDGE: prop:1.14#proof | source/paper.txt#prop-1.14@L911-L942 | proof assembly (Section 8, Lemmas 8.1, 8.2; owned by slice E)
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#prop-1.14@L911-L914 | the cell M^0_{0,n}
EDGE: def:DiagWeights.lawZ | source/paper.txt#prop-1.14@L911-L913 | law of Z^0
EDGE: def:DiagWeights.sigmaL | source/paper.txt#prop-1.14@L939-L942 | sigma_{L^0}
EDGE: def:diamL | source/paper.txt#prop-1.14@L914-L920 | diam_L
EDGE: def:diamS | source/paper.txt#prop-1.14@L921-L928 | diam_S
EDGE: def:maxDrawup | source/paper.txt#prop-1.14@L939-L940 | limiting functional
```

### F5 def:1.4#kmsw-explored

```
EDGE: ext:bgw26a-lem2.13 | source/paper.txt#m0inf-kmsw@L368-L370 | the identification is [BGW26a, Lemma 2.13]
EDGE: def:1.4 | source/paper.txt#m0inf-kmsw@L368-L369 | M_{0,inf} (left side of the identification) is the map of Definition 1.4
EDGE: rem:3.4 | source/paper.txt#m0inf-kmsw@L368-L369 | the map explored by the KMSW procedure after time 0 is m_{0,inf} of Remark 3.4
```

### F6 def:instQuiverStageVtx

```
EDGE: def:StageVtx | source/paper.txt#cell-M0n@L614-L631 | vertex set
EDGE: def:3.1 | source/paper.txt#cell-M0n@L657-L658 | footnote 10: M_{0,n} is a map with missing edges following Definition 3.1; missing edges are not edges of the quiver
```

### F7 prop:1.5

```
DEPS: ext:bgw26a-thm1.6, def:1.4, def:1.4#xk, def:1.4#kmsw-explored, def:1.2
EDGE: ext:bgw26a-thm1.6 | source/paper.txt#prop-1.5@L389-L389 | re-export of [BGW26a, Theorem 1.6]
EDGE: def:1.4 | source/paper.txt#prop-1.5@L389-L391 | the map M_{0,inf}
EDGE: def:1.4#xk | source/paper.txt#prop-1.5@L389-L391 | the boundary vertices x_k
EDGE: def:1.4#kmsw-explored | source/paper.txt#prop-1.5@L389-L391 | KMSW description of M_{0,inf} underlying the frozen model
EDGE: def:1.2 | source/paper.txt#prop-1.5@L389-L403 | XDP in {LDP,SDP} and XDP_{M_{0,inf}}(x_k,w_j) in (1.12)
```

### F8 new def:1.1

```
NODE: def:1.1
KIND: definition
TITLE: Directed planar map; acyclic and bipolar orientation
STATEMENT_SOURCE: source/paper.txt#def-1.1@L140-L148
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a planar map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a directed planar map is a planar map with an orientation of its edges; the orientation is acyclic if there is no directed cycle; it is bipolar if it is acyclic with at most one source (vertex with only outgoing edges) and at most one sink (vertex with only incoming edges); the external face is the unbounded complementary component of the union of the edges; for a finite bipolar-oriented map with exactly one source and one sink both lie on the boundary of the external face
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F8): Definitions 1.1 and 1.2 were pre-excluded as the section 1 overview, but they are definitions used by statements. Footnote 1 (finite maps always have a source and a sink; the infinite source/sink may be at infinity) is folded in. Figure 1 is excluded.
```

### F8 new def:1.2

```
NODE: def:1.2
KIND: definition
TITLE: LDP, SDP and XDP in {LDP, SDP}: longest and shortest directed path lengths
STATEMENT_SOURCE: source/paper.txt#def-1.2@L150-L161
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a directed planar map; x, y vertices of m
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: LDP_m(x,y) (resp. SDP_m(x,y)) is the length of a longest (resp. shortest) directed path in m from x to y if one exists; if there is no directed path from x to y then LDP_m(x,y) = -infinity and SDP_m(x,y) = +infinity; XDP in {LDP, SDP} stands for either
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1 | source/paper.txt#def-1.2@L150-L151 | directed planar map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F8). The sealed XDPKind.dist models it in Lean (cor:1.11 NOTE); the graph still needs the vocabulary node so that roots using LDP/SDP depend on it (F2, F3, F7, F9, F10, F11). Slices B-E nodes that use XDP (e.g. def:4.1, Section 4 onward) should be attached by the orchestrator in the global pass; not required for slice A.
```

Replacement coverage items for F8.

```
ITEM: inv:definition:1.1
KIND: definition
SOURCE: source/paper.txt#definition_1.1@L140-L140
DISPOSITION: NODE def:1.1
REASON: Definition 1.1 is the node def:1.1 (directed planar map, acyclic and bipolar orientation)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -

ITEM: inv:definition:1.2
KIND: definition
SOURCE: source/paper.txt#definition_1.2@L150-L150
DISPOSITION: NODE def:1.2
REASON: Definition 1.2 is the node def:1.2 (LDP, SDP, XDP)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```

### F9 cor:1.11

```
DEPS: cor:1.11#proof, def:1.10.prob, def:leftTiltedLaw, def:MRight, def:IsRightBdyVtx, def:dL, def:dS, def:gammaOf, def:1.2
EDGE: cor:1.11#proof | source/paper.txt#cor-1.11@L567-L591 | proof assembly (Cor 7.3 and the [BG25 Section 7] adaptations; owned by slice E)
EDGE: def:1.10.prob | source/paper.txt#cor-1.11@L567-L569 | the law of Definition 1.10 is a probability measure
EDGE: def:leftTiltedLaw | source/paper.txt#cor-1.11@L567-L569 | left-tilted map M~(r)
EDGE: def:MRight | source/paper.txt#cor-1.11@L567-L569 | state space M_r
EDGE: def:IsRightBdyVtx | source/paper.txt#cor-1.11@L586-L587 | right boundary vertex y in the third bullet
EDGE: def:dL | source/paper.txt#cor-1.11@L577-L579 | d_L
EDGE: def:dS | source/paper.txt#cor-1.11@L581-L590 | d_S
EDGE: def:gammaOf | source/paper.txt#cor-1.11@L567-L568 | d_L, d_S as functions of gamma
EDGE: def:1.2 | source/paper.txt#cor-1.11@L577-L590 | LDP and SDP between Source(r) and Sink(r) or y
```

### F10 def:diamL

```
DEPS: def:StageVtx, def:instQuiverStageVtx, def:1.2
EDGE: def:StageVtx | source/paper.txt#prop-1.14@L914-L920 | vertices
EDGE: def:instQuiverStageVtx | source/paper.txt#prop-1.14@L914-L920 | directed paths
EDGE: def:1.2 | source/paper.txt#prop-1.14@L914-L922 | LDP_M(x,y) and the convention -infinity when there is no directed path
```

### F11 def:diamS

```
DEPS: def:StageVtx, def:instQuiverStageVtx, def:1.2
EDGE: def:StageVtx | source/paper.txt#prop-1.14@L917-L928 | vertices
EDGE: def:instQuiverStageVtx | source/paper.txt#prop-1.14@L917-L928 | directed paths
EDGE: def:1.2 | source/paper.txt#prop-1.14@L917-L928 | SDP_M(x,y) and the convention infinity when there is no directed path
```

### F12 rem:2.2

Keep Remark 2.2 as a node (ERRATA R2). It depends on the proof step that derives the relation and on Prop 2.1 (constant c_ell); it feeds no root by design.

```
NODE: rem:2.2
KIND: claim
TITLE: Remark 2.2: c_L = c_ell / Gamma(1 - d_L/2) (relation between the constants of Prop 2.1 and Thm 1.9(va))
STATEMENT_SOURCE: source/paper.txt#rem-2.2@L1091-L1093
PROOF_SOURCE: source/paper.txt#va-1.14@L3376-L3381
CONTRACT_ID: A.rem_2_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; c_ell the constant of Prop 2.1; c_L = c_L(Omega) the constant of Thm 1.9(va)
SOURCE_QUANTIFIERS: c_ell and c_L are the constants furnished by Prop 2.1 and Thm 1.9(va) in Section 5.4
SOURCE_CONCLUSION: c_L = c_ell / Gamma(1 - d_L/2)
CONSTANT_SCOPE: depends only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#eq1.14, prop:2.1, def:dL
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#eq1.14 | source/paper.txt#rem-2.2@L1091-L1093 | 'as we will see in Section 5.4': the relation is derived in the proof of (1.14)
EDGE: prop:2.1 | source/paper.txt#rem-2.2@L1091-L1092 | the constant c_ell of Prop 2.1
EDGE: def:dL | source/paper.txt#rem-2.2@L1092-L1093 | d_L in the Gamma factor
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F12): author ruling R2 keeps Remarks 2.2, 2.4 and 3.4 as nodes. It has no dependents, so it is outside every root closure by design; flag for the global reviewer.
```

Replacement coverage item:

```
ITEM: inv:remark:2.2
KIND: remark
SOURCE: source/paper.txt#remark_2.2@L1091-L1091
DISPOSITION: NODE rem:2.2
REASON: Remark 2.2 stays a graph node by ERRATA R2; it records c_L = c_ell/Gamma(1-d_L/2), derived in thm:1.9.va#eq1.14
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```

### F13 rem:2.4

```
NODE: rem:2.4
KIND: claim
TITLE: Remark 2.4: c_S = c_s (d_S/2 - 1) / Gamma(2 - d_S/2) (relation between the constants of Prop 2.3 and Thm 1.9(vb))
STATEMENT_SOURCE: source/paper.txt#rem-2.4@L1130-L1132
PROOF_SOURCE: source/paper.txt#thm1.9-vb-1.18@L4216-L4221
CONTRACT_ID: A.rem_2_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; c_s the constant of Prop 2.3; c_S = c_S(Omega) the constant of Thm 1.9(vb)
SOURCE_QUANTIFIERS: c_s and c_S are the constants furnished by Prop 2.3 and Thm 1.9(vb) in Section 6.3
SOURCE_CONCLUSION: c_S = c_s (d_S/2 - 1) / Gamma(2 - d_S/2)
CONSTANT_SCOPE: depends only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb#eq1.18, prop:2.3, def:dS
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#rem-2.4@L1130-L1132 | 'as we will see in Section 6.3': the relation is derived in the proof of (1.18)
EDGE: prop:2.3 | source/paper.txt#rem-2.4@L1130-L1131 | the constant c_s of Prop 2.3
EDGE: def:dS | source/paper.txt#rem-2.4@L1131-L1132 | d_S in the Gamma factor and in the coefficient
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F13); same reasoning as rem:2.2. Formula read from PDF p. 19: c_S = c_s (d_S/2 - 1) / Gamma(2 - d_S/2).
```

Replacement coverage item:

```
ITEM: inv:remark:2.4
KIND: remark
SOURCE: source/paper.txt#remark_2.4@L1130-L1130
DISPOSITION: NODE rem:2.4
REASON: Remark 2.4 stays a graph node by ERRATA R2; it records c_S = c_s (d_S/2-1)/Gamma(2-d_S/2), derived in thm:1.9.vb#eq1.18
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```
