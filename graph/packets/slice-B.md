# Slice B packet (extractor-B/sonnet)

Slice B: paper.txt L1553-L2373 (Section 4: Functional equations for increments of the Busemann functions).

## Nodes

NODE: ext:bgw26a-prop1.8
KIND: external
TITLE: [BGW26a, Proposition 1.8]: the Busemann function Y along the leftmost directed path beta_0^V (and Y_{-1} along beta_{-1}^V) exists and has properties (i)-(v)
STATEMENT_SOURCE: external:BGW26a#prop1.8
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: B.ext_bgw26a_prop1_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k>=0} the vertices of the leftmost directed path beta_0^V from the starting vertex of lambda_0 (and {z_k} along beta_{-1}^V)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the Busemann function Y : Z>=0 -> Z of M_{0,inf} along {y_k} a.s. exists (Def 4.1 / [BGW26a, Def 1.5]) and (i) increments independent, (ii) identically distributed, (iii) LDP: increments <= -1, SDP: >= -1, (iv) support of Y(1) not a singleton, (v) Y independent of X restricted to [0,inf); likewise Y_{-1} along {z_k} exists and has the same law as Y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (bipolarbusemann prop_1_8_*). busemann.txt L445-L487. Re-exported as the eight anchors prop:4.2.* (AUTO-13). First cited in slice B (spec: ext:bgw26a-<item>).

NODE: ext:bgw26a-prop3.7
KIND: external
TITLE: [BGW26a, Proposition 3.7]: independence of the two sides of the leftmost XDP geodesic in the quadrant map
STATEMENT_SOURCE: external:BGW26a#prop3.7
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: B.ext_bgw26a_prop3_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: quadrant map (M-hat, lambda-hat_0) of [BGW26a, Definition 3.1]; P-hat the leftmost XDP geodesic from lambda-hat_0^- to infinity
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the submaps M-hat^L and M-hat^R of M-hat lying weakly to the left and right of P-hat (including P-hat) are independent (the same holds with rightmost)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (bipolarbusemann prop_3_7). busemann.txt L1610-L1618. Used only through the combination with Lemma 4.5 in Prop 4.7.

NODE: ext:bgw26a-lem4.5
KIND: external
TITLE: [BGW26a, Lemma 4.5] ([BG25, Lemma 5.5]): independence of the two sides of the q-most XDP geodesic from x_k in M_{0,inf}
STATEMENT_SOURCE: external:BGW26a#lem4.5
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: B.ext_bgw26a_lem4_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; P_{x_k}^q the q-most XDP geodesic of [BGW26a, Lemma 4.4]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the submaps of M_{0,inf} to the left and to the right of P_{x_k}^q (including P) are independent (plus the stationarity statements for k>=0 / k<=0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (bipolarbusemann internal lemma45). busemann.txt L2409-L2425.

NODE: ext:standard-strong-markov
KIND: external
TITLE: Strong Markov property of a random walk (at a stopping time)
STATEMENT_SOURCE: external:standard#strong-markov-property
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: B.ext_standard_strong_markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a random walk with i.i.d. increments; T a stopping time of its natural filtration, a.s. finite
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: on {T<inf} the post-T increment sequence (Z(T+n)-Z(T))_{n>=0} has the law of Z and is independent of F_T
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unnamed standard result explicitly invoked ("by the strong Markov property at time tau_{i-k}", L1836; at tau, L1949; "once again", L2011).

NODE: def:charFunG
KIND: definition
TITLE: Characteristic function G of the increment X(1)-X(0) (sign convention by XDP)
STATEMENT_SOURCE: source/paper.txt#def-charFunG@L1066-L1075
PROOF_SOURCE: -
CONTRACT_ID: paper.charFunG
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function of M_{0,inf} (Prop 1.5); XDP in {LDP,SDP}
SOURCE_QUANTIFIERS: XDP; t real
SOURCE_CONCLUSION: G(t) = E[exp(-itX(1))] (LDP), E[exp(itX(1))] (SDP), where X(1) = X(1)-X(0) (also G(s) = sum_{k<=-1} g(k) e^{-isk} resp. sum_{k>=-1} g(k) e^{isk} with g(k) = P(X(1)-X(0)=k), eqs (2.1),(2.4),(4.1),(4.2)); Psi(y) = G(iy)
CONSTANT_SCOPE: none (a definition; no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Defs/charFunG.lean
FROZEN_DECL: BipolarUniversality.charFunG
FROZEN_ANCHOR_ID: def.charFunG.v1
FROZEN_ABI_SHA256: bbe7c2533c7e72b0f12f426ac9f1e3c6b7b08e95e00e4a4116671ca03c867e8a
DEPS: prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/paper.txt#def-charFunG@L1066-L1068 | G is the characteristic function of an increment of the Busemann function X of Prop 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (slice B owns it; spec section 8). Source locator in the anchor table is (2.1)/(2.4) (L1066-L1075); the same definition is restated as (4.1)/(4.2) (L1565-L1575), modelled by eq:4.1 and eq:4.2. The frozen definition is an integral over the law of the walk with complex argument; for real t it equals the paper sum because of the support property (eq:2.1#support-ldp / eq:2.4#support-sdp).

NODE: def:charFunH
KIND: definition
TITLE: Characteristic function H of the increment Y(1)-Y(0) (sign convention by XDP)
STATEMENT_SOURCE: source/paper.txt#def-charFunH@L1066-L1075
PROOF_SOURCE: -
CONTRACT_ID: paper.charFunH
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y the Busemann function of M_{0,inf} along {y_k}_{k>=0} (Prop 4.2); XDP in {LDP,SDP}
SOURCE_QUANTIFIERS: XDP; t real
SOURCE_CONCLUSION: H(t) = E[exp(-itY(1))] (LDP), E[exp(itY(1))] (SDP), where Y(1) = Y(1)-Y(0) (also H(t) = sum_{k<=-1} h(k) e^{-itk} = sum_{k>=1} h(-k) e^{itk} resp. sum_{k>=-1} h(k) e^{itk}, with h(k) = P(Y(1)-Y(0)=k), L1661-L1675); Phi(y) = H(iy)
CONSTANT_SCOPE: none (a definition; no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Defs/charFunH.lean
FROZEN_DECL: BipolarUniversality.charFunH
FROZEN_ANCHOR_ID: def.charFunH.v1
FROZEN_ABI_SHA256: 1fa6a2eb79f459820576253d1b94f71a1f2f6ab603f4a8da7021304aa1e5ae2a
DEPS: prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.2.exists_y | source/paper.txt#def-charFunH@L1661-L1663 | Y exists by Prop 4.2 (existence part)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (slice B owns it). Definition restated after Prop 4.2 (L1661-L1675) and as (4.1)/(4.2).

NODE: eq:4.1
KIND: display
TITLE: LDP: G and H as sums over k<=-1 (eq 4.1)
STATEMENT_SOURCE: source/paper.txt#eq-4.1@L1562-L1568
PROOF_SOURCE: -
CONTRACT_ID: B.eq_4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; g(k) = P(X(1)-X(0)=k), h(k) = P(Y(1)-Y(0)=k)
SOURCE_QUANTIFIERS: s,t real; k in Z
SOURCE_CONCLUSION: G(s) = sum_{k<=-1} g(k) e^{-isk} and H(t) = sum_{k<=-1} h(k) e^{-itk}, i.e. the increments of X and Y are supported on Z<=-1 and G, H are their characteristic functions with the LDP sign convention
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:charFunG, def:charFunH, prop:1.7.iii, prop:4.2.iii
ROUTES: -
ROUTE_FOR: -
EDGE: def:charFunG | source/paper.txt#eq-4.1@L1565-L1568 | G of (4.1) is the frozen G (LDP branch)
EDGE: def:charFunH | source/paper.txt#eq-4.1@L1565-L1568 | H of (4.1) is the frozen H (LDP branch)
EDGE: prop:1.7.iii | source/paper.txt#eq-4.1@L1565-L1568 | support of X(1)-X(0) on Z<=-1 in the LDP case turns the expectation into a sum over k<=-1
EDGE: prop:4.2.iii | source/paper.txt#eq-4.1@L1565-L1568 | support of Y(1)-Y(0) on Z<=-1 in the LDP case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Appears in the preamble of Section 4 as a recall of Section 2.3 (L1562-L1563). The dependence on the support statements is the identification of the paper sum with the frozen integral, recorded as in the docstring of the frozen definitions.

NODE: eq:4.2
KIND: display
TITLE: SDP: G and H as sums over k>=-1 (eq 4.2)
STATEMENT_SOURCE: source/paper.txt#eq-4.2@L1570-L1575
PROOF_SOURCE: -
CONTRACT_ID: B.eq_4_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; g(k) = P(X(1)-X(0)=k), h(k) = P(Y(1)-Y(0)=k)
SOURCE_QUANTIFIERS: s,t real; k in Z
SOURCE_CONCLUSION: G(s) = sum_{k>=-1} g(k) e^{isk} and H(t) = sum_{k>=-1} h(k) e^{itk}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:charFunG, def:charFunH, prop:1.7.iii, prop:4.2.iii
ROUTES: -
ROUTE_FOR: -
EDGE: def:charFunG | source/paper.txt#eq-4.2@L1572-L1575 | G of (4.2) is the frozen G (SDP branch)
EDGE: def:charFunH | source/paper.txt#eq-4.2@L1572-L1575 | H of (4.2) is the frozen H (SDP branch)
EDGE: prop:1.7.iii | source/paper.txt#eq-4.2@L1572-L1575 | support of X(1)-X(0) on Z>=-1 in the SDP case
EDGE: prop:4.2.iii | source/paper.txt#eq-4.2@L1572-L1575 | support of Y(1)-Y(0) on Z>=-1 in the SDP case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: See eq:4.1.

NODE: def:4.1
KIND: definition
TITLE: Busemann function of an infinite acyclically oriented map along a vertex collection {u_k}_{k in K}
STATEMENT_SOURCE: source/paper.txt#def-4.1@L1580-L1596
PROOF_SOURCE: -
CONTRACT_ID: B.def_4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; M an infinite random planar map with an acyclic orientation; {u_k}_{k in K} vertices of M, K a sub-interval of Z containing 0
SOURCE_QUANTIFIERS: XDP outermost; "almost surely" over M; (1) exists {w_j} then (2) exists a unique U: K -> Z
SOURCE_CONCLUSION: (1) a.s. there is a sequence of distinct vertices {w_j}_{j>=1} with 0 < XDP_M(u_k,w_j) < infinity for all large j, for each k in K; (2) there is a unique U : K -> Z (4.3) with U(0)=0 such that for all k, kp in K and every sequence {w_j} as in (1): U(kp)-U(k) = XDP_M(u_kp,w_j) - XDP_M(u_k,w_j) for all sufficiently large j (4.4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.2 | source/paper.txt#def-4.1@L1580-L1596 | maps and vertices of Definition 1.2 used in the entry-vertex definition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Includes the displays (4.3) and (4.4) (folded; coverage items eq:4.3 and eq:4.4 map here). XDP_M distances are those of Definition 1.2 (def:1.2, a DEP since global review part 1). Same notion as [BGW26a, Definition 1.5].

NODE: def:4.1#X-busemann-along
KIND: application
TITLE: X is the Busemann function along {x_k} and X restricted to Z>=0 along the vertices of lambda_0 and beta_0^R
STATEMENT_SOURCE: source/paper.txt#X-along-xk@L1600-L1604
PROOF_SOURCE: source/paper.txt#X-along-xk@L1600-L1604
CONTRACT_ID: B.def_4_1_X_along
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Prop 1.5; {x_k}_{k in Z} the boundary vertices of M_{0,inf} with an outgoing edge, west to east, lambda_0 from x_0 to x_1
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: X is the Busemann function of M_{0,inf} along {x_k}_{k in Z} (Def 4.1, rooted at the starting vertex of lambda_0); in particular X restricted to Z>=0 is the Busemann function along the vertices of lambda_0 union beta_0^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, def:4.1, def:1.4#xk, def:1.1#paths
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/paper.txt#X-along-xk@L1600-L1602 | "From Proposition 1.5 we know" X is the Busemann function in the sense of Def 4.1
EDGE: def:4.1 | source/paper.txt#X-along-xk@L1601-L1602 | target notion of Def 4.1 with K = Z, u_k = x_k
EDGE: def:1.4#xk | source/paper.txt#X-along-xk@L1599-L1601 | the vertices x_k
EDGE: def:1.1#paths | source/paper.txt#X-along-xk@L1597-L1604 | beta_0^R, whose vertices are x_k, k>=1 (restriction to Z>=0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 P10 (packaging): Prop 1.5 quantifies "for every sequence w_j with x_k, x_kp both joined to every w_j", Def 4.1 and [BGW26a] ask for one sequence good for all k at once with 0 < XDP < infinity; equivalent by discarding finite initial segments and coalescence. The restriction to Z>=0 as a Busemann function along the vertices of lambda_0 union beta_0^R is asserted ("In particular") without proof.

NODE: def:4.1#paths-yz
KIND: definition
TITLE: Leftmost directed paths beta_0^V from x_0 and beta_{-1}^V from x_{-1}, with vertex labels y_k and z_k
STATEMENT_SOURCE: source/paper.txt#paths-yz@L1605-L1612
PROOF_SOURCE: -
CONTRACT_ID: B.def_4_1_paths_yz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,inf}, x_k as in Def 1.4
SOURCE_QUANTIFIERS: k in Z>=0
SOURCE_CONCLUSION: beta_0^V is the leftmost directed path from the starting vertex x_0 of lambda_0 to infinity, labelled {y_k}_{k>=0} in directed order (south to north) with y_0 = x_0; beta_{-1}^V is the leftmost directed path from x_{-1} to infinity, labelled {z_k}_{k>=0} with z_0 = x_{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.1#paths, def:1.4, def:1.4#xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1#paths | source/paper.txt#paths-yz@L1605-L1611 | leftmost directed path from a vertex to infinity
EDGE: def:1.4 | source/paper.txt#paths-yz@L1605-L1608 | the map M_{0,inf} in which the paths live
EDGE: def:1.4#xk | source/paper.txt#paths-yz@L1605-L1611 | starting points x_0 and x_{-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 4 illustrates (excluded). beta_0^V is the same path as beta_n for n=0 in [BGW26a] (busemann.txt L2140-L2143).

NODE: prop:4.2.exists_y
KIND: theorem
TITLE: Proposition 4.2, existence of Y
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1615-L1654
PROOF_SOURCE: source/paper.txt#prop-4.2@L1615-L1654
CONTRACT_ID: paper.prop_4_2_exists_y
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4)
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the Busemann function Y : Z>=0 -> Z of M_{0,inf} along {y_k}_{k>=0} almost surely exists in the sense of Def 4.1 (K = Z>=0)
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_exists_y.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_exists_y
FROZEN_ANCHOR_ID: thm.prop_4_2_exists_y.v1
FROZEN_ABI_SHA256: be68cd8c4d1ae5a95a54af8e56ce8445b1421a48c70deb2bccae217d94ccf57e
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.exists_z
KIND: theorem
TITLE: Proposition 4.2, existence of Y_{-1}
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1655-L1658
PROOF_SOURCE: source/paper.txt#prop-4.2@L1655-L1658
CONTRACT_ID: paper.prop_4_2_exists_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {z_k}_{k in Z>=0} the vertices of beta_{-1}^V from x_{-1} as in Section 4.1
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the Busemann function Y_{-1} : Z>=0 -> Z of M_{0,inf} along {z_k}_{k>=0} almost surely exists in the sense of Def 4.1
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_exists_z.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_exists_z
FROZEN_ANCHOR_ID: thm.prop_4_2_exists_z.v1
FROZEN_ABI_SHA256: 95b16fa554a4e9521cf8f45b32988ed1ceb79fe5a485c1646fb8ae8e45bbeef2
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.i
KIND: theorem
TITLE: Proposition 4.2 (i)
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1618-L1619
PROOF_SOURCE: source/paper.txt#prop-4.2@L1618-L1619
CONTRACT_ID: paper.prop_4_2_i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4)
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the increments {Y(k)-Y(k-1)}_{k>=1} are independent
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_i.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_i
FROZEN_ANCHOR_ID: thm.prop_4_2_i.v1
FROZEN_ABI_SHA256: a13c11ee5813377e9d444cb98a8359de1d18bc5aa9a88a1b5fd31e3f7f37b9c4
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.ii
KIND: theorem
TITLE: Proposition 4.2 (ii)
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1644-L1645
PROOF_SOURCE: source/paper.txt#prop-4.2@L1644-L1645
CONTRACT_ID: paper.prop_4_2_ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4)
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the increments {Y(k)-Y(k-1)}_{k>=1} all have the same distribution
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_ii.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_ii
FROZEN_ANCHOR_ID: thm.prop_4_2_ii.v1
FROZEN_ABI_SHA256: 47bfffc721fedbf55fc25e3a49c5727e7465bb39a0191c5626761b5baf6830d8
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.iii
KIND: theorem
TITLE: Proposition 4.2 (iii)
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1648-L1649
PROOF_SOURCE: source/paper.txt#prop-4.2@L1648-L1649
CONTRACT_ID: paper.prop_4_2_iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4)
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: LDP: Y(k)-Y(k-1) <= -1 for all k>=1; SDP: Y(k)-Y(k-1) >= -1 for all k>=1
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_iii.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_iii
FROZEN_ANCHOR_ID: thm.prop_4_2_iii.v1
FROZEN_ABI_SHA256: ba87d45798f8beccf021e7f993347a3e2472b49b343d785ef43c557dd80320d0
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.iv
KIND: theorem
TITLE: Proposition 4.2 (iv)
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1651-L1651
PROOF_SOURCE: source/paper.txt#prop-4.2@L1651-L1651
CONTRACT_ID: paper.prop_4_2_iv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4)
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the support of Y(1) = Y(1)-Y(0) is not a singleton
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_iv.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_iv
FROZEN_ANCHOR_ID: thm.prop_4_2_iv.v1
FROZEN_ABI_SHA256: 0062880979d7a71210f0808d9baa3637ba6563211c4a9c16551e4db70b89eac7
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.v
KIND: theorem
TITLE: Proposition 4.2 (v)
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1653-L1654
PROOF_SOURCE: source/paper.txt#prop-4.2@L1653-L1654
CONTRACT_ID: paper.prop_4_2_v
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}_{k in Z>=0} the vertices of beta_0^V as in Section 4.1 (M_{0,inf},lambda_0 of Def 1.4); X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: the Busemann function Y is independent of the Busemann function X restricted to [0,inf) of Proposition 1.5
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_v.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_v
FROZEN_ANCHOR_ID: thm.prop_4_2_v.v1
FROZEN_ABI_SHA256: 163bce3d92df4dcd0547caf56eb00e320488bbc9a9f22511b0455337c986d5ee
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y, prop:1.5, def:4.1#X-busemann-along
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
EDGE: prop:1.5 | source/paper.txt#prop-4.2@L1653-L1654 | X of Prop 1.5, whose restriction to [0,inf) is compared with Y
EDGE: def:4.1#X-busemann-along | source/paper.txt#prop-4.2@L1653-L1654 | X restricted to Z>=0 as a Busemann function in the sense of Def 4.1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: prop:4.2.law_z
KIND: theorem
TITLE: Proposition 4.2, Y_{-1} equal in law to Y
STATEMENT_SOURCE: source/paper.txt#prop-4.2@L1655-L1658
PROOF_SOURCE: source/paper.txt#prop-4.2@L1655-L1658
CONTRACT_ID: paper.prop_4_2_law_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {y_k}, {z_k} as in Section 4.1; Y and Y_{-1} the Busemann functions along them
SOURCE_QUANTIFIERS: XDP outermost; almost surely
SOURCE_CONCLUSION: Y_{-1} has the same distribution as Y (equality in law of random elements of Z>=0 -> Z)
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_2_law_z.lean
FROZEN_DECL: BipolarUniversality.prop_4_2_law_z
FROZEN_ANCHOR_ID: thm.prop_4_2_law_z.v1
FROZEN_ABI_SHA256: 54ca531748bc67b9f84384ec5da21edadeb7bd392b6d1de2c4d176f714714029
DEPS: ext:bgw26a-prop1.8, def:4.1, def:4.1#paths-yz, prop:4.2.exists_y, prop:4.2.exists_z
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop1.8 | source/paper.txt#prop-4.2@L1615-L1615 | re-export of [BGW26a, Proposition 1.8]
EDGE: def:4.1 | source/paper.txt#prop-4.2@L1615-L1617 | "exists in the sense of Definition 4.1"
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.2@L1615-L1616 | the vertices y_k (resp. z_k) along which the Busemann function is taken
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.2@L1617-L1619 | the Busemann function Y whose increments are described exists by Prop 4.2
EDGE: prop:4.2.exists_z | source/paper.txt#prop-4.2@L1655-L1658 | Y_{-1} exists by Prop 4.2 (second part)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13): re-export of [BGW26a, Proposition 1.8]. One anchor per item of Prop 4.2; the frozen statements are phrased for measurable versions of the Busemann functions (frozen packaging; the printed statement says "almost surely exists").

NODE: def:4.3#walk
KIND: definition
TITLE: KMSW encoding walk Z=(L,R) of (M_{0,inf},lambda_0), a random walk with i.i.d. increments of law nu
STATEMENT_SOURCE: source/paper.txt#walk-Z@L1709-L1712
PROOF_SOURCE: -
CONTRACT_ID: B.def_4_3_walk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{0,inf},lambda_0) as in Def 1.4; Z normalized by Z(0)=(0,0); nu as in (1.6)
SOURCE_QUANTIFIERS: Z : Z>=0 -> Z^2
SOURCE_CONCLUSION: Z = (L,R) is the KMSW encoding walk of (M_{0,inf},lambda_0), Z(0)=(0,0); Z is a random walk with i.i.d. increments of law nu
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.4#kmsw-explored, def:3.3, eq:1.6, eq:3.4, ext:bgw26a-prop2.11
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.4#kmsw-explored | source/paper.txt#walk-Z@L1709-L1710 | M_{0,inf} is the KMSW map of Z restricted to [0,inf)
EDGE: def:3.3 | source/paper.txt#walk-Z@L1709-L1710 | the KMSW procedure (encoding)
EDGE: eq:1.6 | source/paper.txt#walk-Z@L1711-L1712 | increments have law nu as in (1.6)
EDGE: eq:3.4 | source/paper.txt#walk-Z@L1711-L1712 | increments take values in the step set I
EDGE: ext:bgw26a-prop2.11 | source/paper.txt#walk-Z@L1710-L1712 | [BGW26a, Prop 2.11]: the encoding walk of the infinite map is i.i.d. with law nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Folded: the sentence "Then Z is a random walk with i.i.d. increments with law nu" (L1710-L1711) is asserted by reference to Section 1.3.2 / (1.6) (see def:3.3#cell-M0n for the finite analogue). The frozen model takes the walk itself as the primary object (Zwalk of the step sequence), the map being derived.

NODE: def:tauNeg
KIND: definition
TITLE: Stopping time tau = inf{n>=1 : L(n) < 0} (4.7)
STATEMENT_SOURCE: source/paper.txt#eq-4.7@L1711-L1713
PROOF_SOURCE: -
CONTRACT_ID: paper.tauNeg
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) the KMSW encoding walk of (M_{0,inf},lambda_0), Z(0)=(0,0)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: tau := inf{n>=1 : L(n) < 0}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/tauNeg.lean
FROZEN_DECL: BipolarUniversality.tauNeg
FROZEN_ANCHOR_ID: def.tauNeg.v1
FROZEN_ABI_SHA256: 391ef2ec8c348fd628f4c23b8dfe984d6db2d1d55ecf1842f6d8f054a768e104
DEPS: def:4.3#walk
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.3#walk | source/paper.txt#eq-4.7@L1709-L1713 | the walk whose first coordinate L defines tau
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (slice B owns it; inventory item eq:4.7 maps here). tau takes values in N union {infinity}; tau < infinity a.s. is asserted at L1845 (see prop:4.5#as-finite).

NODE: def:EEvent
KIND: definition
TITLE: Events E^k_{ij} = {L(tau) = -k and Z(tau)-Z(tau-1) = (-i,j)} (4.8)
STATEMENT_SOURCE: source/paper.txt#eq-4.8@L1714-L1718
PROOF_SOURCE: -
CONTRACT_ID: paper.EEvent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i >= k >= 1 and j >= 0; tau as in (4.7)
SOURCE_QUANTIFIERS: i,k,j integers with i>=k>=1, j>=0
SOURCE_CONCLUSION: E^k_{ij} := {L(tau) = -k and Z(tau) - Z(tau-1) = (-i,j)}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/EEvent.lean
FROZEN_DECL: BipolarUniversality.EEvent
FROZEN_ANCHOR_ID: def.EEvent.v1
FROZEN_ABI_SHA256: 8e0287119e4446d83a10d4900552670f512a6efbe239674c457c3d8c8f8b7710
DEPS: def:tauNeg, def:4.3#walk
ROUTES: -
ROUTE_FOR: -
EDGE: def:tauNeg | source/paper.txt#eq-4.8@L1716-L1718 | tau of (4.7) in the definition of the event
EDGE: def:4.3#walk | source/paper.txt#eq-4.8@L1716-L1718 | the walk Z = (L,R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (slice B owns it; inventory item eq:4.8 maps here). Figure 5 illustrates (see prop:4.6#submaps).

NODE: prop:4.5#as-finite
KIND: step
TITLE: Almost sure facts for L: every level l>=1 is hit (tau_l < infinity) and tau < infinity
STATEMENT_SOURCE: source/paper.txt#prop-4.5-proof@L1834-L1850
PROOF_SOURCE: source/paper.txt#prop-4.5-proof@L1834-L1850
CONTRACT_ID: B.prop_4_5_as_finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L the first coordinate of Z, i.i.d. increments of law nu; L centered, non-degenerate, upward skip-free (increments <= 1)
SOURCE_QUANTIFIERS: l >= 1
SOURCE_CONCLUSION: a.s. tau_l = inf{n>=1: L(n)=l} < infinity for every l>=1, and a.s. tau < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, eq:1.7#centered, eq:1.7#sigma-pos, def:tauNeg
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#prop-4.5-proof@L1834-L1836 | first-coordinate increments of nu are <= 1 (skip-free)
EDGE: eq:1.7#centered | source/paper.txt#prop-4.5-proof@L1845-L1845 | L has mean zero, so limsup L = +infinity and liminf L = -infinity
EDGE: eq:1.7#sigma-pos | source/paper.txt#prop-4.5-proof@L1845-L1845 | L is non-degenerate (sigma_L > 0)
EDGE: def:tauNeg | source/paper.txt#prop-4.5-proof@L1845-L1845 | tau < infinity almost surely
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G1(a),(b),(c): the paper uses "tau < infinity almost surely" (Step 5) and that the walk reaches level i-k+1 (Step 4) without proof. Needed: L is upward skip-free, centered and non-degenerate, hence oscillates. Also S_0 < infinity is only obtained a posteriori in Step 5 (order of the argument, G1(c)).

NODE: prop:4.5#last-jump
KIND: step
TITLE: Prop 4.5, Step 1: decomposition according to the last jump
STATEMENT_SOURCE: source/paper.txt#prop-4.5-step1@L1725-L1739
PROOF_SOURCE: source/paper.txt#prop-4.5-step1@L1725-L1739
CONTRACT_ID: B.prop_4_5_step1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i>=k>=1, j>=0; W^k_i(n) = set of walks [0,n] -> Z^2 from (0,0) with steps in I, ending at (i-k,y) for some y, with first coordinate >= 0 on [0,n]
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: P(E^k_ij) = sum_{n>=0} P(tau=n+1, Z restricted to [0,n] in W^k_i(n), Z(n+1)-Z(n)=(-i,j)) = nu(-i,j) sum_{n>=0} P(Z restricted to [0,n] in W^k_i(n))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:EEvent, def:tauNeg, def:4.3#walk, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: def:EEvent | source/paper.txt#prop-4.5-step1@L1725-L1736 | the event E^k_ij is decomposed according to the value of tau
EDGE: def:tauNeg | source/paper.txt#prop-4.5-step1@L1727-L1731 | {tau = n+1} = {L >= 0 on [0,n], L(n+1) < 0}
EDGE: def:4.3#walk | source/paper.txt#prop-4.5-step1@L1733-L1739 | last step independent of the walk up to time n (i.i.d. increments)
EDGE: eq:1.6 | source/paper.txt#prop-4.5-step1@L1733-L1739 | P(Z(n+1)-Z(n)=(-i,j)) = nu(-i,j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: L(n+1) = -k and Z(n+1)-Z(n) = (-i,j) force L(n) = i-k.

NODE: prop:4.5#reversal
KIND: step
TITLE: Prop 4.5, Step 2: time-space reversal
STATEMENT_SOURCE: source/paper.txt#prop-4.5-step2@L1741-L1816
PROOF_SOURCE: source/paper.txt#prop-4.5-step2@L1741-L1816
CONTRACT_ID: B.prop_4_5_step2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z in W^k_i(n); reversal Z-bar(m) = Z(n) - Z(n-m), 0<=m<=n
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: the reversed walks form W-bar^k_i(n) = walks from (0,0) with steps in I ending at (i-k,y) and with first coordinate always weakly below i-k; Z-bar has the law of Z, so P(E^k_ij) = nu(-i,j) S_{i-k} with S_{i-k} := sum_{n>=0} P(Z restricted to [0,n] in W-bar^k_i(n))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5#last-jump, def:4.3#walk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5#last-jump | source/paper.txt#prop-4.5-step2@L1741-L1743 | rewrites the sum obtained in Step 1
EDGE: def:4.3#walk | source/paper.txt#prop-4.5-step2@L1808-L1809 | i.i.d. increments give Z-bar =d Z (reversal of an i.i.d. increment sequence)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier/measure-preserving change: the increments of Z-bar are the increments of Z in reversed order.

NODE: prop:4.5#visits
KIND: step
TITLE: Prop 4.5, Step 3: S_{i-k} is the expected number of visits of L to i-k before tau_{i-k+1}
STATEMENT_SOURCE: source/paper.txt#prop-4.5-step3@L1818-L1833
PROOF_SOURCE: source/paper.txt#prop-4.5-step3@L1818-L1833
CONTRACT_ID: B.prop_4_5_step3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_0 = 0, tau_l = inf{n>=1 : L(n)=l}; i>=k>=1
SOURCE_QUANTIFIERS: l >= 1
SOURCE_CONCLUSION: S_{i-k} = sum_n P(L(n)=i-k, n < tau_{i-k+1}) = E[ sum_n 1{L(n)=i-k, n<tau_{i-k+1}} ]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5#reversal, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5#reversal | source/paper.txt#prop-4.5-step3@L1822-L1829 | the sum S_{i-k} defined in Step 2
EDGE: eq:1.6 | source/paper.txt#prop-4.5-step3@L1822-L1829 | upward skip-free: L weakly below i-k on [0,n] with L(n)=i-k iff n < tau_{i-k+1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The equivalence of "L weakly below i-k on [0,n]" with "n < tau_{i-k+1}" is implicit and uses that L cannot jump over a level upward.

NODE: prop:4.5#skip-free
KIND: step
TITLE: Prop 4.5, Step 4: S_{i-k} = S_0 independent of the level (upward skip-freeness, strong Markov at tau_{i-k})
STATEMENT_SOURCE: source/paper.txt#prop-4.5-step4@L1834-L1843
PROOF_SOURCE: source/paper.txt#prop-4.5-step4@L1834-L1843
CONTRACT_ID: B.prop_4_5_step4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i>=k>=1 (so i-k>=0); S_0 = E[number of visits of L at 0 before tau_1]
SOURCE_QUANTIFIERS: i>=k>=1, j>=0
SOURCE_CONCLUSION: S_{i-k} = S_0 for all i>=k>=1, hence P(E^k_ij) = nu(-i,j) S_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5#visits, prop:4.5#as-finite, ext:standard-strong-markov, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5#visits | source/paper.txt#prop-4.5-step4@L1834-L1838 | S_{i-k} as an expected number of visits
EDGE: prop:4.5#as-finite | source/paper.txt#prop-4.5-step4@L1835-L1836 | tau_{i-k} < infinity a.s. so that the strong Markov property applies at tau_{i-k}
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.5-step4@L1836-L1838 | "by the strong Markov property at time tau_{i-k}"
EDGE: eq:1.6 | source/paper.txt#prop-4.5-step4@L1834-L1836 | upward skip-freeness: to reach i-k+1 the walk first hits i-k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G1 (strong Markov at tau_{i-k} requires tau_{i-k} < infinity a.s. and the identification of visits at i-k before tau_{i-k+1} after tau_{i-k} with visits at 0 before tau_1; S_0 < infinity only a posteriori). The paper asserts the claim in two sentences.

NODE: prop:4.5#constant
KIND: step
TITLE: Prop 4.5, Step 5: determining the constant S_0 = 1/nu(1,-1)
STATEMENT_SOURCE: source/paper.txt#prop-4.5-step5@L1845-L1868
PROOF_SOURCE: source/paper.txt#prop-4.5-step5@L1845-L1868
CONTRACT_ID: B.prop_4_5_step5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau < infinity a.s.; E[L] = 0 (1.7); P(E^k_ij) = nu(-i,j) S_0
SOURCE_QUANTIFIERS: i>=k>=1, j>=0
SOURCE_CONCLUSION: sum_{i>=k>=1} sum_{j>=0} P(E^k_ij) = 1; hence 1 = S_0 sum_{i>=1} sum_{j>=0} i nu(-i,j) = S_0 nu(1,-1) (using E[L]=0), so S_0 = 1/nu(1,-1) and P(E^k_ij) = nu(-i,j)/nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5#skip-free, prop:4.5#as-finite, eq:1.7#centered, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5#skip-free | source/paper.txt#prop-4.5-step5@L1852-L1854 | "Using the formula above": P(E^k_ij) = nu(-i,j) S_0
EDGE: prop:4.5#as-finite | source/paper.txt#prop-4.5-step5@L1845-L1845 | "Since tau < infinity almost surely": the events E^k_ij (disjoint over i>=k>=1, j>=0) exhaust {tau<infinity}
EDGE: eq:1.7#centered | source/paper.txt#prop-4.5-step5@L1860-L1863 | E[L]=0 gives sum_{i>=1} sum_{j>=0} i nu(-i,j) = nu(1,-1)
EDGE: eq:1.6 | source/paper.txt#prop-4.5-step5@L1854-L1863 | values nu(-i,j), nu(1,-1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The count of k with 1<=k<=i equals i. The disjointness of the E^k_ij and the covering of {tau<infinity} (L(tau) = -k with k<=i since the last step of L is >= -i from level >= 0) is implicit.

NODE: prop:4.5
KIND: theorem
TITLE: Proposition 4.5: P(E^k_ij) = nu(-i,j)/nu(1,-1)
STATEMENT_SOURCE: source/paper.txt#prop-4.5@L1719-L1722
PROOF_SOURCE: source/paper.txt#prop-4.5-proof@L1724-L1868
CONTRACT_ID: paper.prop_4_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i >= k >= 1 and j >= 0; E^k_ij as in (4.8) for the KMSW encoding walk Z of (M_{0,inf},lambda_0); nu as in (1.6)
SOURCE_QUANTIFIERS: i,k,j fixed integers with i>=k>=1, j>=0
SOURCE_CONCLUSION: P(E^k_ij) = nu(-i,j) / nu(1,-1)
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_5.lean
FROZEN_DECL: BipolarUniversality.prop_4_5
FROZEN_ANCHOR_ID: thm.prop_4_5.v1
FROZEN_ABI_SHA256: b99ff30824dbbb389f5963d7d6097479c78d90e601fc84ba6ed47bf69cdf1b49
DEPS: def:EEvent, eq:1.6
ROUTES: prop:4.5#route-paper, prop:4.5#route-x
ROUTE_FOR: -
EDGE: def:EEvent | source/paper.txt#prop-4.5@L1719-L1722 | the event E^k_ij
EDGE: eq:1.6 | source/paper.txt#prop-4.5@L1719-L1722 | nu and nu(1,-1) = c
EDGE: prop:4.5#route-paper | source/paper.txt#prop-4.5-proof@L1724-L1868 | the paper five-step proof
EDGE: prop:4.5#route-x | source/paper.txt#prop-4.5-proof@L1724-L1868 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Walk-only statement (no map content). Alternative routes: AUTO-10 `route-x`. S1 G1 gaps are in prop:4.5#as-finite and prop:4.5#skip-free. The anchor has no hypothesis on nu(-i,j) > 0 (both sides vanish together).

NODE: prop:4.5#route-paper
KIND: route
TITLE: Proposition 4.5, the paper route (five steps of the proof)
STATEMENT_SOURCE: source/paper.txt#prop-4.5@L1719-L1722
PROOF_SOURCE: source/paper.txt#prop-4.5-proof@L1724-L1868
CONTRACT_ID: B.prop_4_5_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P(E^k_ij) = nu(-i,j)/nu(1,-1) by Steps 1-5 of the proof
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5#skip-free, prop:4.5#constant
ROUTES: -
ROUTE_FOR: prop:4.5
EDGE: prop:4.5#skip-free | source/paper.txt#prop-4.5-proof@L1842-L1843 | P(E^k_ij) = nu(-i,j) S_0 (end of Step 4)
EDGE: prop:4.5#constant | source/paper.txt#prop-4.5-proof@L1864-L1868 | S_0 = 1/nu(1,-1), conclusion "as claimed"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain: constant -> skip-free -> visits -> reversal -> last-jump; as-finite supplies the a.s. facts.

NODE: prop:4.5#route-x
KIND: route
TITLE: Proposition 4.5, AUTO-10 re-route (Route X), modelled by its top-level inputs
STATEMENT_SOURCE: source/paper.txt#prop-4.5@L1719-L1722
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L5-L27
CONTRACT_ID: B.prop_4_5_route_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P(E^k_ij) = nu(-i,j)/nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:EEvent, def:tauNeg, def:4.3#walk, eq:1.6, prop:4.5#visits, prop:4.5#as-finite, ext:standard-strong-markov
ROUTES: -
ROUTE_FOR: prop:4.5
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L7-L10 | events E^k_ij = {L(tau)=-k, step_tau = face i j}
EDGE: def:tauNeg | review/plans/funceq-design.md#route-x@L7-L10 | tau = inf{n>=1 : L(n)<0}
EDGE: def:4.3#walk | review/plans/funceq-design.md#route-x@L7-L10 | walk with i.i.d. increments of law nu (fresh walk after tau)
EDGE: eq:1.6 | review/plans/funceq-design.md#route-x@L10-L11 | law nu; nu(face i j), nu(east) = nu(1,-1); skip-free first coordinate
EDGE: prop:4.5#as-finite | review/plans/funceq-design.md#route-x@L10-L11 | a.s. finiteness of tau (and hitting times) for the strong Markov step and the recursion for S_0
EDGE: ext:standard-strong-markov | review/plans/funceq-design.md#route-x@L10-L11 | strong Markov property at tau
EDGE: prop:4.5#visits | review/plans/funceq-design.md#route-x@L10-L11 | Route X replaces only Steps 4-5; Steps 1-3 give P(E^k_ij) = nu(-i,j) S_{i-k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10: Route X for Prop 4.5 keeps Steps 1-3 of the paper proof and replaces Steps 4-5 by the recursion S_0 = 1 + (1 - nu(east)) S_0 (S1 G1 simpler replacement), so no summation of P(E) and no direct use of E[L] = 0 (it enters only through prop:4.5#as-finite).

NODE: eq:4.9
KIND: display
TITLE: The three Busemann increments I_{x0,y_{i+1-k}}, I_{y_{i+1-k},x_{-1}}, I_{z0,z1} (4.9)
STATEMENT_SOURCE: source/paper.txt#eq-4.9@L1877-L1884
PROOF_SOURCE: -
CONTRACT_ID: B.eq_4_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i>=k>=1, j>=0; X of Prop 1.5, Y of Prop 4.2 along {y_k}, Y_{-1} of Prop 4.2 along {z_k}
SOURCE_QUANTIFIERS: i,k,j fixed
SOURCE_CONCLUSION: I_{x0,y_{i+1-k}} := Y(0)-Y(i+1-k); I_{y_{i+1-k},x_{-1}} := Y(i+1-k)-X(-1); I_{z0,z1} := Y_{-1}(0)-Y_{-1}(1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.2.exists_y, prop:4.2.exists_z, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.2.exists_y | source/paper.txt#eq-4.9@L1879-L1880 | Y appears in the first two increments
EDGE: prop:4.2.exists_z | source/paper.txt#eq-4.9@L1880-L1884 | Y_{-1} appears in the third increment
EDGE: prop:1.5 | source/paper.txt#eq-4.9@L1879-L1880 | X(-1) appears in the second increment
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 5 caption: the I are the differences of lengths of leftmost XDP geodesics to infinity, up to a common coalescence vertex, started from x_0 and y_{i+1-k}; y_{i+1-k} and x_{-1}; z_0 and z_1 (used by prop:4.6#I-measurable).

NODE: prop:4.6#J-index
KIND: step
TITLE: On E^k_ij the exit index J of beta_0^V from M_{0,tau} equals i+1-k (y_J = y_{i+1-k})
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1912-L1917
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1912-L1917
CONTRACT_ID: B.prop_4_6_J_index
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij = {L(tau)=-k, Z(tau)-Z(tau-1)=(-i,j)}
SOURCE_QUANTIFIERS: i>=k>=1, j>=0; J random index, deterministic on E
SOURCE_CONCLUSION: defining J by: y_J is the vertex where beta_0^V exits M_{0,tau}, on E^k_ij one has J = i+1-k, so y_J = y_{i+1-k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:EEvent, def:3.3, def:4.1#paths-yz, def:1.4#kmsw-explored, def:4.3#walk
ROUTES: -
ROUTE_FOR: -
EDGE: def:EEvent | source/paper.txt#prop-4.6-proof@L1913-L1917 | the event on which J is computed
EDGE: def:3.3 | source/paper.txt#prop-4.6-proof@L1912-L1917 | face added at time tau has type (j+1,i+1) with k new missing edges and i+1-k edges of the upper-left boundary on its right boundary (Fig 5)
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L1912-L1917 | the labelled vertices y_k of beta_0^V
EDGE: def:1.4#kmsw-explored | source/paper.txt#prop-4.6-proof@L1912-L1913 | M_{0,tau} is the stage-tau cell of M_{0,inf}
EDGE: def:4.3#walk | source/paper.txt#prop-4.6-proof@L1912-L1913 | tau and E^k_ij defined through the walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G2, G3: needs L(n) = #UL(m_n) - 1 - #LL(m_n) so that tau is the first time LL becomes non-empty, and that the upper-left boundary of m_n from x_0 (while LL is empty) is an initial segment of the leftmost directed path beta_0^V. Not stated in the paper or [BGW26a].

NODE: prop:4.6#submaps
KIND: step
TITLE: Construction of P_{y_J} and the five submaps M_I, M_II, M_III, M_IV, M_V of M_{0,inf}
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1918-L1941
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1918-L1941
CONTRACT_ID: B.prop_4_6_submaps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij; P_{y_J} the leftmost directed XDP geodesic from y_J to infinity in M_{0,inf}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M_I = the single face added at time tau (its boundary edges are all missing except the one for lambda_tau); M_II = M_{0,tau} minus M_I; M_III = vertices and edges of M_{tau,inf} between beta_{-1}^V and beta_0^V; M_IV = those between beta_0^V and P_{y_J}; M_V = those east of P_{y_J}; M_{tau,inf} = M_III union M_IV union M_V union gray part, M_{0,tau} = M_I union M_II
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#J-index, ext:bgw26a-lem4.4, def:3.3, def:3.2, ext:bgw26a-lem2.13
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#J-index | source/paper.txt#prop-4.6-proof@L1918-L1919 | y_J, the starting point of the geodesic P_{y_J}
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#prop-4.6-proof@L1918-L1919 | existence and uniqueness of the leftmost XDP geodesic P_{y_J}
EDGE: def:3.3 | source/paper.txt#prop-4.6-proof@L1920-L1928 | faces added by the KMSW procedure; missing edges
EDGE: def:3.2 | source/paper.txt#prop-4.6-proof@L1922-L1928 | upper-right boundary of M_{0,tau} (missing edges) in M_II
EDGE: ext:bgw26a-lem2.13 | source/paper.txt#prop-4.6-proof@L1929-L1940 | M_{tau,inf} as a submap of M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (step threshold: submaps M_I..M_V). Figure 5 (caption and bottom row) shows the five submaps and is used only through these definitions (inventory item figure:5 is mapped to this node).

NODE: eq:4.10
KIND: display
TITLE: Measurability (4.10): (M_I,M_II) in sigma(Z|[0,tau]) and (M_III,M_IV,M_V) in sigma(shifted walk, J)
STATEMENT_SOURCE: source/paper.txt#eq-4.10@L1942-L1946
PROOF_SOURCE: source/paper.txt#eq-4.10@L1942-L1946
CONTRACT_ID: B.eq_4_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij; the five submaps of prop:4.6#submaps
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_I,M_II) in sigma(Z restricted to [0,tau]); (M_III,M_IV,M_V) in sigma((Z(.+tau)-Z(tau)) restricted to [0,inf), J)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#submaps, ext:bgw26a-lem2.13, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#submaps | source/paper.txt#eq-4.10@L1942-L1946 | the five submaps whose measurability is asserted
EDGE: ext:bgw26a-lem2.13 | source/paper.txt#eq-4.10@L1944-L1946 | M_{tau,inf} and the geodesic P_{y_J} are read off the post-tau walk
EDGE: def:3.3 | source/paper.txt#eq-4.10@L1942-L1946 | KMSW procedure applied to the pre-tau and post-tau pieces of the walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G5(a), G6, T3: needs that P_{y_J} and beta_0^V after y_J are computed in M_{tau,inf} (distances/geodesics from y_J in M_{0,inf} equal those in M_{tau,inf}); the symbol J in (4.10) should be the label j+1 of y_J = x^tau_{j+1} in M_{tau,inf} (T3), deterministic on E^k_ij.

NODE: prop:4.6#strong-markov
KIND: step
TITLE: Strong Markov at tau and conditional independence (M_I,M_II) indep. of (M_III,M_IV,M_V) given E^k_ij
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1949-L1958
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1949-L1958
CONTRACT_ID: B.prop_4_6_sm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij in F_tau := sigma(Z restricted to [0,tau]); J = i+1-k on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the post-tau walk is independent of F_tau, also under the conditional law given E^k_ij; J is deterministic under it; hence (M_I,M_II) and (M_III,M_IV,M_V) are conditionally independent given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.10, ext:standard-strong-markov, prop:4.5#as-finite, prop:4.6#J-index, def:EEvent
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.10 | source/paper.txt#prop-4.6-proof@L1956-L1958 | "it follows from (4.10)"
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.6-proof@L1949-L1951 | strong Markov property at tau
EDGE: prop:4.5#as-finite | source/paper.txt#prop-4.6-proof@L1949-L1951 | tau < infinity a.s.
EDGE: prop:4.6#J-index | source/paper.txt#prop-4.6-proof@L1954-L1956 | J deterministic on E^k_ij
EDGE: def:EEvent | source/paper.txt#prop-4.6-proof@L1951-L1953 | E^k_ij in F_tau
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conditioning on an F_tau-event of positive probability (Prop 4.5 gives P(E)>0 from nu(-i,j)>0).

NODE: prop:4.6#prop47-application
KIND: application
TITLE: Apply Prop 4.7 to M_{tau,inf} with k = j+1 under E^k_ij: (M_III,M_IV) conditionally independent of M_V
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1961-L1967
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1961-L1967
CONTRACT_ID: B.prop_4_6_p47
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij; (Z(.+tau)-Z(tau)) restricted to [tau,inf) has the law of Z; y_J = x^tau_{j+1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_III,M_IV) and M_V are conditionally independent given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.7, ext:standard-strong-markov, prop:4.6#submaps, prop:4.6#J-index
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.7 | source/paper.txt#prop-4.6-proof@L1961-L1965 | Prop 4.7 for M_{tau,inf} (same law as M_{0,inf}) with k = j+1
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.6-proof@L1961-L1962 | M_{tau,inf} =d M_{0,inf} by the strong Markov property
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L1961-L1966 | left/right of P_{y_J} in M_{tau,inf} are M_III union M_IV (plus gray part) and M_V
EDGE: prop:4.6#J-index | source/paper.txt#prop-4.6-proof@L1964-L1965 | y_J = x^tau_{j+1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 G5(b): "left of P" contains M_III union M_IV union the gray part and "right of P" is M_V; P lies on both sides; fine as stated. Premise discharge: k = j+1 requires y_J = x^tau_{j+1}, the sink of the new face.

NODE: eq:4.11
KIND: display
TITLE: Joint conditional independence (M_I,M_II), (M_III,M_IV), M_V given E^k_ij (4.11)
STATEMENT_SOURCE: source/paper.txt#eq-4.11@L1968-L1977
PROOF_SOURCE: source/paper.txt#eq-4.11@L1968-L1977
CONTRACT_ID: B.eq_4_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_I,M_II), (M_III,M_IV), M_V are conditionally jointly independent given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#strong-markov, prop:4.6#prop47-application
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#strong-markov | source/paper.txt#eq-4.11@L1968-L1970 | "From the last two displayed facts": (M_I,M_II) indep. of (M_III,M_IV,M_V)
EDGE: prop:4.6#prop47-application | source/paper.txt#eq-4.11@L1968-L1970 | (M_III,M_IV) indep. of M_V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary combination: A independent of (B,C) and B independent of C give mutual independence (S1 G5(c)).

NODE: prop:4.6#geo-x0
KIND: claim
TITLE: Leftmost infinite XDP geodesic from x_0 lies in M_II union M_V
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1979-L1983
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1979-L1983
CONTRACT_ID: B.prop_4_6_geo_x0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the leftmost infinite XDP geodesic from x_0 to infinity in M_{0,inf} is contained in M_II union M_V (beta_0^V is the leftmost directed path from x_0 and leftmost XDP geodesics cannot cross)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#submaps, def:4.1#paths-yz, ext:bgw26a-lem4.4
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L1979-L1983 | the submaps M_II, M_V
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L1980-L1982 | beta_0^V is the leftmost directed path from x_0
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#prop-4.6-proof@L1981-L1983 | leftmost XDP geodesics: existence, uniqueness, non-crossing
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G4 (largest gap of section 4, size L): the written argument only gives containment in M_II union M_IV union M_V; excluding M_IV needs that a geodesic from x_0 entering the region between beta_0^V and P_{y_J} passes through y_J and then follows P_{y_J} (a sub-path of a leftmost geodesic is the leftmost geodesic from its start). Non-crossing of leftmost geodesics is cited as known.

NODE: prop:4.6#geo-xm1
KIND: claim
TITLE: Leftmost infinite XDP geodesic from x_{-1}=z_0 lies in M_III union M_IV
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1985-L1992
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1985-L1992
CONTRACT_ID: B.prop_4_6_geo_xm1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the leftmost infinite XDP geodesic from x_{-1} = z_0 to infinity in M_{0,inf} is contained in M_III union M_IV, because (i) the boundary of M_{0,tau} east of lambda_tau is the rightmost path from x_{-1}, (ii) beta_{-1}^V is the leftmost directed path from x_{-1}, and (iii) leftmost XDP geodesics do not cross
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#submaps, def:1.1#paths, def:4.1#paths-yz, ext:bgw26a-lem4.4, ext:standard-strong-markov
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L1985-L1992 | the submaps M_III, M_IV
EDGE: def:1.1#paths | source/paper.txt#prop-4.6-proof@L1986-L1990 | beta_0^R rightmost path from x_1 in M_{-inf,inf}; leftmost/rightmost path conventions
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L1989-L1990 | beta_{-1}^V leftmost directed path from x_{-1}
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#prop-4.6-proof@L1985-L1992 | leftmost XDP geodesic from x_{-1}
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.6-proof@L1987-L1989 | M_{tau,inf} =d M_{0,inf}: the boundary of M_{0,tau} east of lambda_tau is the image of beta_0^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The proof now invokes non-crossing at L1992. Apply it to P_{y_J} to exclude M_V (x_{-1} is west of y_J). The formal proof uses Route X (AUTO-10).

NODE: prop:4.6#geo-z1
KIND: claim
TITLE: Leftmost infinite XDP geodesic from z_1 lies in M_III union M_IV
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1991-L1994
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1991-L1994
CONTRACT_ID: B.prop_4_6_geo_z1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the leftmost infinite XDP geodesic from z_1 to infinity in M_{0,inf} is contained in M_III union M_IV "for the same reasons as in the previous item"
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#geo-xm1, def:4.1#paths-yz
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#geo-xm1 | source/paper.txt#prop-4.6-proof@L1991-L1994 | same argument as for x_{-1}; z_1 lies on beta_{-1}^V
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L1991-L1994 | z_1 is the second vertex of beta_{-1}^V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G4 (as geo-xm1).

NODE: prop:4.6#I-measurable
KIND: step
TITLE: On E^k_ij: I_{x0,y} in sigma(M_II,M_V); I_{y,x-1} and I_{z0,z1} in sigma(M_III,M_IV)
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1996-L2000
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1996-L2000
CONTRACT_ID: B.prop_4_6_I_meas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: I_{x0,y_{i+1-k}} in sigma(M_II,M_V), I_{y_{i+1-k},x_{-1}} in sigma(M_III,M_IV), I_{z0,z1} in sigma(M_III,M_IV)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#geo-x0, prop:4.6#geo-xm1, prop:4.6#geo-z1, eq:4.9, def:4.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#geo-x0 | source/paper.txt#prop-4.6-proof@L1996-L2000 | I_{x0,y} is read from geodesics started at x_0 and y_{i+1-k}
EDGE: prop:4.6#geo-xm1 | source/paper.txt#prop-4.6-proof@L1996-L2000 | geodesics from x_{-1}
EDGE: prop:4.6#geo-z1 | source/paper.txt#prop-4.6-proof@L1996-L2000 | geodesics from z_1
EDGE: eq:4.9 | source/paper.txt#prop-4.6-proof@L1996-L2000 | the increments are differences of Busemann values = differences of lengths of leftmost XDP geodesics up to a common coalescence vertex (Figure 5 caption, L1777-L1780)
EDGE: def:4.1 | source/paper.txt#prop-4.6-proof@L1996-L2000 | Busemann increments equal XDP distance differences to far vertices (4.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G4 (second part): XDP distances inside the submaps must equal those in M_{0,inf} (competing paths through the excluded region must not be better; excursions can be replaced by P_{y_J}); the Figure 5 caption statement that the I are length differences up to a common coalescence vertex is the only justification.

NODE: eq:4.12
KIND: display
TITLE: I_{x0,y_{i+1-k}} conditionally independent of (I_{y,x_{-1}}, I_{z0,z1}) given E^k_ij (4.12)
STATEMENT_SOURCE: source/paper.txt#eq-4.12@L2002-L2008
PROOF_SOURCE: source/paper.txt#eq-4.12@L2002-L2008
CONTRACT_ID: B.eq_4_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: I_{x0,y_{i+1-k}} is conditionally independent of (I_{y_{i+1-k},x_{-1}}, I_{z0,z1}) given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.11, prop:4.6#I-measurable
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.11 | source/paper.txt#eq-4.12@L2002-L2004 | "recalling (4.11)": conditional independence of (M_II,M_V) from (M_III,M_IV)
EDGE: prop:4.6#I-measurable | source/paper.txt#eq-4.12@L1996-L2004 | the three increments are measurable with respect to the respective pieces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.6#laws-yz
KIND: step
TITLE: Conditional law of (I_{y,x-1}, I_{z0,z1}) given E^k_ij is that of (X(j+1)-X(0), Y(0)-Y(1)) for independent copies
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L2011-L2023
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L2011-L2023
CONTRACT_ID: B.prop_4_6_laws_yz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij; M_{tau,inf} =d M_{0,inf}; M_I has j+1 edges on its left boundary
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (I_{y_{i+1-k},x_{-1}}, I_{z0,z1} given E^k_ij) =d (X(j+1)-X(0), Y(0)-Y(1)) with X, Y independent copies (X independent of the events, Y of the pair)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-strong-markov, prop:4.6#submaps, prop:4.6#I-measurable, prop:4.2.exists_z, prop:1.5, eq:4.9
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.6-proof@L2011-L2013 | "once again" M_{tau,inf} =d M_{0,inf}
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L2011-L2016 | M_III union M_IV union M_V is contained in M_{tau,inf}; M_I has j+1 left-boundary edges
EDGE: prop:4.6#I-measurable | source/paper.txt#prop-4.6-proof@L2011-L2016 | the increments are functionals of M_III union M_IV union M_V
EDGE: prop:4.2.exists_z | source/paper.txt#prop-4.6-proof@L2016-L2020 | Y_{-1} (via z_0=x_{-1}, z_1) in M_{tau,inf} has the law of Y
EDGE: prop:1.5 | source/paper.txt#prop-4.6-proof@L2016-L2020 | X in M_{tau,inf} has the law of X
EDGE: eq:4.9 | source/paper.txt#prop-4.6-proof@L2011-L2020 | definition of the increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G6: uses x^tau_0 = x_{-1} (source of the new face), x^tau_{j+1} = y_J (sink), beta^V_{0,tau} = beta^V_{-1}, and that distances from x_{-1}, y_J, z_1 in M_{0,inf} equal those in M_{tau,inf} (paths from x_{-1} cannot use M_{0,tau}: the missing edges of the new face are not edges and y_J is the only common vertex).

NODE: eq:4.13
KIND: display
TITLE: I_{y,x-1} and I_{z0,z1} conditionally independent given E^k_ij (4.13)
STATEMENT_SOURCE: source/paper.txt#eq-4.13@L2021-L2029
PROOF_SOURCE: source/paper.txt#eq-4.13@L2021-L2029
CONTRACT_ID: B.eq_4_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: I_{y_{i+1-k},x_{-1}} and I_{z0,z1} are conditionally independent given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#laws-yz, prop:4.2.v
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#laws-yz | source/paper.txt#eq-4.13@L2011-L2021 | the conditional joint law is that of (X(j+1)-X(0), Y(0)-Y(1))
EDGE: prop:4.2.v | source/paper.txt#eq-4.13@L2021-L2023 | Y is independent of X restricted to Z>=0 (Prop 4.2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.6#joint
KIND: step
TITLE: Joint conditional independence of the three increments given E^k_ij
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L2031-L2032
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L2031-L2032
CONTRACT_ID: B.prop_4_6_joint
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (I_{x0,y_{i+1-k}}, I_{y_{i+1-k},x_{-1}}, I_{z0,z1}) are conditionally jointly independent given E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.12, eq:4.13
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.12 | source/paper.txt#prop-4.6-proof@L2031-L2032 | first versus the other two
EDGE: eq:4.13 | source/paper.txt#prop-4.6-proof@L2031-L2032 | second versus third
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.6#E-measurable
KIND: step
TITLE: M-hat_{0,inf} = M_II union M_IV union M_V and E^k_ij is measurable with respect to M-hat prime_{0,inf}
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L2034-L2052
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L2034-L2052
CONTRACT_ID: B.prop_4_6_E_meas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M-hat_{0,inf} (resp. M-hat prime) the submap of M_{0,inf} to the right (resp. left) of beta_0^L union beta_0^V, including beta_0^V (resp. beta_0^L union beta_0^V)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M-hat_{0,inf} equals M_II union M_IV union M_V; E^k_ij belongs to sigma(M-hat prime_{0,inf}) because it is the event that the face M_I in M-hat prime has type (j+1,i+1), with k missing edges along beta_0^L and i+1-k non-missing edges along beta_0^V
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#submaps, prop:4.6#J-index, def:1.1#paths, def:4.1#paths-yz
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L2040-L2048 | identification M-hat = M_II union M_IV union M_V
EDGE: prop:4.6#J-index | source/paper.txt#prop-4.6-proof@L2045-L2051 | the face M_I has k missing edges along beta_0^L and i+1-k edges along beta_0^V
EDGE: def:1.1#paths | source/paper.txt#prop-4.6-proof@L2040-L2044 | beta_0^L, definition of the two sides
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L2040-L2044 | beta_0^V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G2, G5(d): identification of E^k_ij with the type and boundary composition of the first face of M-hat prime (Figure 5), asserted by reference to the figure.

NODE: prop:4.6#law-x0
KIND: application
TITLE: Apply [BGW26a, Prop 4.1]: M_II union M_IV union M_V independent of E^k_ij, so (I_{x0,y} given E) =d Y(0)-Y(i+1-k)
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L2034-L2057
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L2034-L2057
CONTRACT_ID: B.prop_4_6_law_x0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability; M-hat_{0,inf}, M-hat prime_{0,inf} independent by [BGW26a, Prop 4.1]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (I_{x0,y_{i+1-k}} given E^k_ij) =d Y(0)-Y(i+1-k) for an independent copy of Y (the index i+1-k being deterministic)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-prop4.1, prop:4.6#E-measurable, prop:4.6#I-measurable, prop:4.6#J-index, eq:4.9
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop4.1 | source/paper.txt#prop-4.6-proof@L2034-L2040 | "[BGW26a, Proposition 4.1] says that M-hat and M-hat prime are independent"
EDGE: prop:4.6#E-measurable | source/paper.txt#prop-4.6-proof@L2040-L2051 | premise: E in sigma(M-hat prime) and M-hat = M_II union M_IV union M_V
EDGE: prop:4.6#I-measurable | source/paper.txt#prop-4.6-proof@L2051-L2056 | I_{x0,y} is a function of M_II union M_V, hence of M-hat
EDGE: prop:4.6#J-index | source/paper.txt#prop-4.6-proof@L2051-L2056 | the index i+1-k is deterministic
EDGE: eq:4.9 | source/paper.txt#prop-4.6-proof@L2051-L2056 | I_{x0,y_{i+1-k}} = Y(0)-Y(i+1-k)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premise discharge: [BGW26a, Prop 4.1] is a statement about the unconditioned map; the law of I_{x0,y} in M-hat equals that of Y(0)-Y(m) since M-hat has the quadrant law (second claim of Prop 4.1).

NODE: prop:4.6
KIND: theorem
TITLE: Proposition 4.6: conditional independence and laws of the three Busemann increments given E^k_ij
STATEMENT_SOURCE: source/paper.txt#prop-4.6@L1875-L1903
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1912-L2057
CONTRACT_ID: paper.prop_4_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu(-i,j) > 0 so that P(E^k_ij) > 0 (i>=k>=1, j>=0); E^k_ij as in (4.8); I_{x0,y_{i+1-k}}, I_{y_{i+1-k},x_{-1}}, I_{z0,z1} as in (4.9)
SOURCE_QUANTIFIERS: i,k,j fixed; conditioning on E^k_ij
SOURCE_CONCLUSION: conditionally on E^k_ij the three random variables are jointly independent, and (I_{x0,y_{i+1-k}} given E) =d Yp(0)-Yp(i+1-k), (I_{y_{i+1-k},x_{-1}} given E) =d Xp(j+1)-Xp(0), (I_{z0,z1} given E) =d Ypp(0)-Ypp(1), where Yp, Ypp are independent copies of Y and Xp is an independent copy of X (the paper writes Y with one prime, Y with two primes, X with one prime), all independent of all events E^k_ij
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_6.lean
FROZEN_DECL: BipolarUniversality.prop_4_6
FROZEN_ANCHOR_ID: thm.prop_4_6.v1
FROZEN_ABI_SHA256: 85d12c7b5599ff3d9c8ec7db2b6f2b58acc1d32862276d9de88255313d5d96c9
DEPS: eq:4.9, def:EEvent, prop:4.5, prop:1.5, prop:4.2.exists_y, prop:4.2.exists_z
ROUTES: prop:4.6#route-paper, prop:4.6#route-x
ROUTE_FOR: -
EDGE: eq:4.9 | source/paper.txt#prop-4.6@L1877-L1884 | the three increments
EDGE: def:EEvent | source/paper.txt#prop-4.6@L1875-L1877 | conditioning event E^k_ij
EDGE: prop:4.5 | source/paper.txt#prop-4.6@L1875-L1876 | "so that P(E^k_ij) > 0": positivity of the conditioning event from nu(-i,j) > 0
EDGE: prop:1.5 | source/paper.txt#prop-4.6@L1879-L1884 | X in I_{y,x-1} and in the law of the second increment
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.6@L1879-L1890 | Y in the first two increments and the laws
EDGE: prop:4.2.exists_z | source/paper.txt#prop-4.6@L1880-L1898 | Y_{-1} in the third increment
EDGE: prop:4.6#route-paper | source/paper.txt#prop-4.6-proof@L1912-L2057 | the paper submap route (M_I..M_V)
EDGE: prop:4.6#route-x | source/paper.txt#prop-4.6@L1875-L1906 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (one statement: joint independence plus the three laws). Hypothesis nu(-i,j) > 0 is the paper premise. Routes: paper submap route (M_I..M_V) and AUTO-10 Route X.

NODE: prop:4.6#route-paper
KIND: route
TITLE: Proposition 4.6, the paper route (five submaps M_I..M_V)
STATEMENT_SOURCE: source/paper.txt#prop-4.6@L1875-L1903
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1912-L2057
CONTRACT_ID: B.prop_4_6_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: joint conditional independence and the three conditional laws by the submap decomposition
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#joint, prop:4.6#law-x0, prop:4.6#laws-yz
ROUTES: -
ROUTE_FOR: prop:4.6
EDGE: prop:4.6#joint | source/paper.txt#prop-4.6-proof@L2031-L2032 | joint conditional independence of the three increments
EDGE: prop:4.6#law-x0 | source/paper.txt#prop-4.6-proof@L2034-L2057 | law of the first increment
EDGE: prop:4.6#laws-yz | source/paper.txt#prop-4.6-proof@L2011-L2023 | laws of the second and third increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain of the paper proof: submaps -> (4.10) -> (4.11) -> geodesic locality -> (4.12), (4.13) and the laws; the SOURCE_GAP nodes are J-index (G2,G3), eq:4.10 (G5a,G6,T3), geo-* and I-measurable (G4), laws-yz (G6), E-measurable (G2,G5d).

NODE: prop:4.6#route-x
KIND: route
TITLE: Proposition 4.6, AUTO-10 re-route (Route X, entry-vertex formula), modelled by its top-level inputs
STATEMENT_SOURCE: source/paper.txt#prop-4.6@L1875-L1903
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L5-L27
CONTRACT_ID: B.prop_4_6_route_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: joint conditional independence and the three conditional laws
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#route-x-locality, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A, ext:bgw26a-lem4.4, prop:4.2.v, prop:4.2.exists_y, prop:4.2.exists_z, prop:1.5, prop:4.5#as-finite, prop:1.7.i, prop:4.5
ROUTES: -
ROUTE_FOR: prop:4.6
EDGE: ext:bgw26a-lem4.4 | review/plans/funceq-design.md#route-x@L12-L12 | leftmost path of M' and leftmost XDP geodesics
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L18-L19 | Y' independent of X' restricted to N (record step 6)
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L13-L13 | Y in the increments A, B
EDGE: prop:4.2.exists_z | review/plans/funceq-design.md#route-x@L13-L13 | Y_{-1} in the increment C
EDGE: prop:1.5 | review/plans/funceq-design.md#route-x@L13-L13 | X in A + B = X(0)-X(-1)
EDGE: prop:4.5#as-finite | review/plans/funceq-design.md#route-x@L10-L11 | a.s. finiteness of tau
EDGE: prop:1.7.i | review/plans/funceq-design.md#route-x@L18-L19 | independent increments of X' (record step 6)
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L10-L10 | P(E) > 0 for the conditioning
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L12-L15 | locality and strong Markov
EDGE: prop:4.6#route-x-entry-formula | review/plans/funceq-design.md#route-x@L16-L17 | A as a function of F_tau data and the increments of X' with index >= j+2
EDGE: prop:4.6#route-x-law-of-A | review/plans/funceq-design.md#route-x@L20-L22 | law of the first increment given E
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A): section 4 map side follows Route X instead of the paper submap route (M_I..M_V); Prop 4.6 is kept as stated. Modelled only by top-level inputs visible in the paper (the map-side tools and the Busemann inputs); the submap steps of the paper route are deliberately absent. The design documents are not sources, so the orchestrator should refine this edge set against Route X when merging.

NODE: prop:4.7
KIND: theorem
TITLE: Proposition 4.7 ([BGW26a, Prop 3.7 and Lemma 4.5]): independence of the two sides of the leftmost XDP geodesic from x_k
STATEMENT_SOURCE: source/paper.txt#prop-4.7@L1907-L1911
PROOF_SOURCE: source/paper.txt#prop-4.7@L1907-L1911
CONTRACT_ID: paper.prop_4_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; P_{x_k} the leftmost XDP geodesic in M_{0,inf} from x_k to infinity; M-ring^L_{x_k,inf}, M-ring^R_{x_k,inf} the submaps of M_{0,inf} lying to the left and to the right of P_{x_k}, including the vertices and edges on P_{x_k}
SOURCE_QUANTIFIERS: XDP in {LDP,SDP} outermost; for every k in Z
SOURCE_CONCLUSION: M-ring^L_{x_k,inf} and M-ring^R_{x_k,inf} are independent
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_7.lean
FROZEN_DECL: BipolarUniversality.prop_4_7
FROZEN_ANCHOR_ID: thm.prop_4_7.v1
FROZEN_ABI_SHA256: 381b3af3c6e9c33df375b9cad6a3fcb49c99090f496a47fc3cae9f594ba5574f
DEPS: ext:bgw26a-prop3.7, ext:bgw26a-lem4.5, ext:bgw26a-lem4.4, def:1.4, def:1.4#xk, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop3.7 | source/paper.txt#prop-4.7@L1907-L1907 | re-export: the quadrant version [BGW26a, Proposition 3.7]
EDGE: ext:bgw26a-lem4.5 | source/paper.txt#prop-4.7@L1907-L1907 | re-export: the M_{0,inf} version [BGW26a, Lemma 4.5]
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#prop-4.7@L1908-L1908 | existence and uniqueness of the leftmost XDP geodesic P_{x_k}
EDGE: def:1.4 | source/paper.txt#prop-4.7@L1908-L1910 | the map M_{0,inf}
EDGE: def:1.4#xk | source/paper.txt#prop-4.7@L1908-L1908 | the vertices x_k
EDGE: def:1.2 | source/paper.txt#prop-4.7@L1908-L1908 | XDP geodesics (shortest or longest directed paths) of Definition 1.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13). Used in prop:4.6#prop47-application. The frozen statement has an additional almost-sure definedness conjunct taken from the dependency (S1 Q5: no issue).

NODE: eq:4.14
KIND: display
TITLE: Stationarity: (M_{1,inf}, lambda_1) has the same law as (M_{0,inf}, lambda_0) (4.14)
STATEMENT_SOURCE: source/paper.txt#eq-4.14@L2061-L2065
PROOF_SOURCE: -
CONTRACT_ID: B.eq_4_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in {0,1}; (M_{n,inf},lambda_n) the infinite rooted map from the KMSW procedure applied to Z restricted to [n,inf); Z stationary
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_{1,inf}, lambda_1) =d (M_{0,inf}, lambda_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, rem:3.4, def:4.3#walk, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#eq-4.14@L2061-L2063 | KMSW procedure applied to Z restricted to [n,inf)
EDGE: rem:3.4 | source/paper.txt#eq-4.14@L2061-L2063 | KMSW map m_{n,inf} for one-sided infinite walks and its root edge lambda_n
EDGE: def:4.3#walk | source/paper.txt#eq-4.14@L2063-L2065 | i.i.d. increments: Z restricted to [1,inf) shifted has the law of Z
EDGE: eq:1.6 | source/paper.txt#eq-4.14@L2063-L2065 | law nu of the increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stationarity of the walk; the map is a function of the increments only (translation invariance, def:3.3 note).

NODE: prop:4.3#setup-M1
KIND: step
TITLE: Busemann functions X^1, Y^1, Y^1_{-1} of (M_{1,inf},lambda_1) with the same laws as X, Y, Y_{-1}
STATEMENT_SOURCE: source/paper.txt#prop-4.3-setup@L2066-L2080
PROOF_SOURCE: source/paper.txt#prop-4.3-setup@L2066-L2080
CONTRACT_ID: B.prop_4_3_setup_M1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x^1_k the boundary vertices of M_{1,inf} with an outgoing edge (left to right), lambda_1 from x^1_0 to x^1_1; beta^{V,1}_{-1}, beta^{V,1}_0 the leftmost directed paths from x^1_{-1}, x^1_0 labelled {z^1_k}, {y^1_k}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X^1, Y^1, Y^1_{-1} defined as X, Y, Y_{-1} with (M_{1,inf},lambda_1) in place of (M_{0,inf},lambda_0) exist and have the same laws as X, Y, Y_{-1} (thanks to (4.14))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.14, prop:1.5, prop:4.2.exists_y, prop:4.2.exists_z, def:4.1#paths-yz, def:1.4#xk
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.14 | source/paper.txt#prop-4.3-setup@L2078-L2080 | "thanks to (4.14)": same law
EDGE: prop:1.5 | source/paper.txt#prop-4.3-setup@L2072-L2078 | definition/existence of X^1
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.3-setup@L2072-L2078 | definition/existence of Y^1
EDGE: prop:4.2.exists_z | source/paper.txt#prop-4.3-setup@L2072-L2078 | definition/existence of Y^1_{-1}
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.3-setup@L2066-L2072 | paths beta^{V,1} and labels y^1_k, z^1_k
EDGE: def:1.4#xk | source/paper.txt#prop-4.3-setup@L2066-L2068 | labelling x^1_k of the boundary vertices of M_{1,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (Figure 6, right, excluded as a figure). The existence for M_{1,inf} is by transfer through (4.14).

NODE: eq:4.15
KIND: display
TITLE: Characteristic function of X(1)-Y(1): G times conj(H) (4.15)
STATEMENT_SOURCE: source/paper.txt#eq-4.15@L2083-L2091
PROOF_SOURCE: source/paper.txt#eq-4.15@L2083-L2091
CONTRACT_ID: B.eq_4_15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP (LDP identical with e^{-itk} in place of e^{itk}); X(1)-X(0) and Y(1)-Y(0) independent (Prop 4.2)
SOURCE_QUANTIFIERS: t real
SOURCE_CONCLUSION: E[exp(it(X(1)-Y(1)))] = G(t) conj(H(t)) (SDP, PDF; the transcript drops the bar, ERRATA E-4), where X(1)-Y(1) = (X(1)-X(0)) - (Y(1)-Y(0)); LDP: E[exp(it(X(1)-Y(1)))] = conj(G(t)) H(t)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.2.v, def:charFunG, def:charFunH, prop:1.5, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.2.v | source/paper.txt#eq-4.15@L2086-L2087 | X(1)-X(0) and Y(1)-Y(0) are independent (Prop 4.2 (v))
EDGE: def:charFunG | source/paper.txt#eq-4.15@L2088-L2090 | G is the characteristic function of X(1)-X(0)
EDGE: def:charFunH | source/paper.txt#eq-4.15@L2088-L2090 | H is the characteristic function of Y(1)-Y(0)
EDGE: prop:1.5 | source/paper.txt#eq-4.15@L2085-L2086 | X
EDGE: prop:4.2.exists_y | source/paper.txt#eq-4.15@L2085-L2086 | Y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA E-4: the conjugate bar in (4.15) is dropped by paper.txt; the PDF reads G(t) conj(H)(t). S1 T1, P6: for the LDP case (e^{-itk} convention) the identical computation gives the conjugate of (4.5); both forms are equivalent for real t, and the printed (4.5) corresponds to multiplying by e^{+itk}.

NODE: eq:4.16
KIND: display
TITLE: First-step decomposition of P(X(1)-Y(1)=k) over Z(1)-Z(0) in I (4.16)
STATEMENT_SOURCE: source/paper.txt#eq-4.16@L2093-L2098
PROOF_SOURCE: source/paper.txt#eq-4.16@L2093-L2098
CONTRACT_ID: B.eq_4_16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; the possible increments in I are (-i,j) with i,j>=0 and (1,-1)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: P(X(1)-Y(1)=k) = sum over steps (-i,j) (i,j>=0) and (1,-1) of nu(-i,j) P(X(1)-Y(1)=k given Z(1)-Z(0)=(-i,j))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.3#walk, eq:1.6, eq:3.4, prop:1.5, prop:4.2.exists_y
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.3#walk | source/paper.txt#eq-4.16@L2090-L2098 | conditioning on the first increment of the i.i.d. walk Z
EDGE: eq:1.6 | source/paper.txt#eq-4.16@L2093-L2098 | P(Z(1)-Z(0) = step) = nu(step)
EDGE: eq:3.4 | source/paper.txt#eq-4.16@L2093-L2098 | the step set I
EDGE: prop:1.5 | source/paper.txt#eq-4.16@L2093-L2094 | X
EDGE: prop:4.2.exists_y | source/paper.txt#eq-4.16@L2093-L2094 | Y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Law of total probability (conditioning on positive-probability first steps; steps with nu=0 contribute zero). S1 G12: formally X(1)-Y(1) is a function of the walk, whose first step is independent of the shifted walk; small.

NODE: prop:4.3#case1-setup
KIND: step
TITLE: Case 1 setup: eta = inf{n>=1 : L(n) <= 0} = 1 + tau^1 given Z(1)-Z(0) = (1,-1); events E-tilde^0_ij and E-tilde^{<0}
STATEMENT_SOURCE: source/paper.txt#prop-4.3-case1@L2140-L2153
PROOF_SOURCE: source/paper.txt#prop-4.3-case1@L2140-L2153
CONTRACT_ID: B.prop_4_3_case1_setup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(1)-Z(0) = (1,-1); tau^1 as in (4.7) for the walk (Z(t+1)-Z(1))_{t>=0}
SOURCE_QUANTIFIERS: i>=1, j>=0
SOURCE_CONCLUSION: eta = 1 + tau^1 under the conditioning; E-tilde^0_ij := {L(eta)=0, Z(eta)-Z(eta-1)=(-i,j)} (i>=1, j>=0), E-tilde^{<0} := {L(eta)<0}; E-tilde^{<0} is the complement of the union of the E-tilde^0_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:tauNeg, def:EEvent, def:4.3#walk, eq:4.16
ROUTES: -
ROUTE_FOR: -
EDGE: def:tauNeg | source/paper.txt#prop-4.3-case1@L2140-L2148 | tau^1 is defined as in (4.7)
EDGE: def:EEvent | source/paper.txt#prop-4.3-case1@L2148-L2153 | E-tilde^0_ij corresponds to E^1_ij of the shifted walk
EDGE: def:4.3#walk | source/paper.txt#prop-4.3-case1@L2140-L2148 | walk after time 1 is an independent copy of Z
EDGE: eq:4.16 | source/paper.txt#prop-4.3-case1@L2140-L2141 | conditioning on the first step (1,-1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 G7(i): checked: after step 1, L = 1 and L <= 0 is first reached by a face step with i >= 1, so {L(eta)=0} is the disjoint union of the E-tilde^0_ij and {L(eta)<0} is the complement.

NODE: eq:4.17
KIND: display
TITLE: Prop 4.5 applied to the shifted walk with k=1: P(E-tilde^0_ij given first step (1,-1)) = nu(-i,j)/nu(1,-1) (4.17)
STATEMENT_SOURCE: source/paper.txt#eq-4.17@L2155-L2165
PROOF_SOURCE: source/paper.txt#eq-4.17@L2155-L2165
CONTRACT_ID: B.eq_4_17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i>=1, j>=0; conditioning on Z(1)-Z(0) = (1,-1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P(E-tilde^0_ij given Z(1)-Z(0)=(1,-1)) = nu(-i,j)/nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5, prop:4.3#case1-setup, def:4.3#walk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5 | source/paper.txt#eq-4.17@L2155-L2157 | Prop 4.5 with k = 1 for the walk (Z(t)-Z(1))_{t>=1}
EDGE: prop:4.3#case1-setup | source/paper.txt#eq-4.17@L2155-L2157 | identification of E-tilde^0_ij with E^1_ij of the shifted walk
EDGE: def:4.3#walk | source/paper.txt#eq-4.17@L2155-L2157 | the shifted walk has the law of Z and is independent of the first step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premises of Prop 4.5 (i >= k = 1, j >= 0) hold; the shifted walk is independent of the conditioned first step.

NODE: eq:4.18
KIND: display
TITLE: On E-tilde^0_ij and first step (1,-1): X(1)-Y(1) = X^1(0)-X^1(-1)-Y^1_{-1}(1), split into three Busemann increments (4.18)
STATEMENT_SOURCE: source/paper.txt#eq-4.18@L2166-L2186
PROOF_SOURCE: source/paper.txt#eq-4.18@L2166-L2186
CONTRACT_ID: B.eq_4_18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditioning on E-tilde^0_ij and Z(1)-Z(0) = (1,-1) (Figure 6 top right); x_1 = x^1_0, y_1 = z^1_1, x^1_0 = y^1_0, x^1_{-1} = z^1_0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X(1)-Y(1) = X^1(0)-X^1(-1)-Y^1_{-1}(1) = (Y^1(0)-Y^1(i)) + (Y^1(i)-X^1(-1)) + (Y^1_{-1}(0)-Y^1_{-1}(1))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#setup-M1, prop:4.3#case1-setup, def:3.3, def:4.1#paths-yz, def:1.4#xk, def:4.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#setup-M1 | source/paper.txt#eq-4.18@L2171-L2186 | the Busemann functions of M_{1,inf}
EDGE: prop:4.3#case1-setup | source/paper.txt#eq-4.18@L2166-L2168 | the event E-tilde^0_ij
EDGE: def:3.3 | source/paper.txt#eq-4.18@L2166-L2169 | KMSW procedure: the face added at time eta uses exactly the one missing edge lambda_0, its source is x_0 (Figure 6)
EDGE: def:4.1#paths-yz | source/paper.txt#eq-4.18@L2185-L2186 | y_1 = z^1_1 and x^1_0 = y^1_0, x^1_{-1} = z^1_0
EDGE: def:1.4#xk | source/paper.txt#eq-4.18@L2185-L2186 | x_1 = x^1_0
EDGE: def:4.1 | source/paper.txt#eq-4.18@L2171-L2175 | Busemann differences are XDP distance differences to far vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 P8, G7(ii), G8 (paper route, map side). X(1)-X(0) and X^1(0)-X^1(-1) differ in general (lambda_0 is absent from M_{1,inf}; LDP: X(1)-X(0) = min(-1, X^1(0)-X^1(-1))); the identity (4.18) is true only for the difference X(1)-Y(1) = XDP(x_1,w) - XDP(y_1,w) (the terms for x_0 = y_0 cancel; distances from x_1 and y_1 do not use lambda_0 by acyclicity), and needs a sequence w_j good simultaneously for all vertices in M_0 and M_1 (coalescence). Formalize as XDP(x_1,w)-XDP(y_1,w).

NODE: eq:4.19
KIND: display
TITLE: Case 1 on E-tilde^0_ij: X(1)-Y(1) =d X^1(j+1)-Y^1(i+1); joint probability formula (4.19)
STATEMENT_SOURCE: source/paper.txt#eq-4.19@L2186-L2209
PROOF_SOURCE: source/paper.txt#eq-4.19@L2186-L2209
CONTRACT_ID: B.eq_4_19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditioning on E-tilde^0_ij and Z(1)-Z(0) = (1,-1); k in Z
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the three summands of (4.18) are independent with Y^1(i)-X^1(-1) =d X^1(j+1)-X^1(0) and Y^1_{-1}(0)-Y^1_{-1}(1) =d Y^1(0)-Y^1(1); since Y^1 has independent increments X(1)-Y(1) =d X^1(j+1)-Y^1(i+1); hence P(X(1)-Y(1)=k, E-tilde^0_ij given first step (1,-1)) = nu(-i,j)/nu(1,-1) P(X^1(j+1)-Y^1(i+1)=k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.18, prop:4.6, eq:4.14, prop:4.2.i, prop:4.2.ii, prop:4.2.v, eq:4.17, prop:4.3#setup-M1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.18 | source/paper.txt#eq-4.19@L2186-L2188 | the decomposition into three summands
EDGE: prop:4.6 | source/paper.txt#eq-4.19@L2186-L2192 | Prop 4.6 for M_{1,inf}: the summands are conditionally independent with the stated laws
EDGE: eq:4.14 | source/paper.txt#eq-4.19@L2186-L2192 | Prop 4.6 transfers to M_{1,inf} because it has the law of M_{0,inf}
EDGE: prop:4.2.i | source/paper.txt#eq-4.19@L2195-L2200 | Y^1 has independent increments
EDGE: prop:4.2.ii | source/paper.txt#eq-4.19@L2195-L2200 | increments of Y^1 identically distributed, so the sum of the independent pieces has the law of Y^1(i+1)
EDGE: eq:4.17 | source/paper.txt#eq-4.19@L2202-L2209 | "Consequently (recall (4.17))": probability of the event
EDGE: prop:4.3#setup-M1 | source/paper.txt#eq-4.19@L2186-L2200 | the processes X^1, Y^1, Y^1_{-1}
EDGE: prop:4.2.v | source/paper.txt#eq-4.19@L2195-L2200 | X^1 and Y^1 independent, so the pair (X^1(j+1), Y^1(i+1)) has the product law and P(X^1(j+1)-Y^1(i+1)=k) is the convolution
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premise discharge: Prop 4.6 is applied only for (i,j) with nu(-i,j) > 0 (then P(E-tilde^0_ij | first step) > 0 by eq:4.17). For nu(-i,j) = 0 both sides of the joint-probability formula are 0 by eq:4.17. The laws used: Y(0)-Y(i) from Prop 4.6 first law with index i+1-k at k=1 (index i), X(j+1)-X(0), Y(0)-Y(1). (4.19) has no label in the mechanical inventory (added as inv:L2205:eq4.19).

NODE: prop:4.3#case1-Eless
KIND: step
TITLE: Case 1 on E-tilde^{<0}: x_1 = y_1, hence X(1)-Y(1) = 0
STATEMENT_SOURCE: source/paper.txt#prop-4.3-case1@L2211-L2218
PROOF_SOURCE: source/paper.txt#prop-4.3-case1@L2211-L2218
CONTRACT_ID: B.prop_4_3_case1_Eless
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditioning on E-tilde^{<0} and Z(1)-Z(0) = (1,-1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the edges of the boundary of M_{0,inf} from x_{-1} to x_0 and from x_0 to x_1 lie on the boundary of the same face (added at time 1+tau^1), so x_0 -> x_1 is the leftmost outgoing edge from x_0 and x_1 = y_1; hence X(1)-Y(1) = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#case1-setup, def:3.3, def:1.4#xk, def:4.1#paths-yz, def:4.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#case1-setup | source/paper.txt#prop-4.3-case1@L2211-L2212 | the event E-tilde^{<0}
EDGE: def:3.3 | source/paper.txt#prop-4.3-case1@L2212-L2215 | definition of the KMSW bijection: the face added at time 1+tau^1 contains both boundary edges
EDGE: def:1.4#xk | source/paper.txt#prop-4.3-case1@L2213-L2216 | x_1 and the edge from x_0 to x_1
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.3-case1@L2215-L2216 | y_1 is the second vertex of the leftmost path beta_0^V
EDGE: def:4.1 | source/paper.txt#prop-4.3-case1@L2216-L2218 | X(1)-Y(1) = 0 since x_1 = y_1 and x_0 = y_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G7(ii) (paper route, map side): geometric claim read off Figure 6; the face right boundary contains two consecutive edges into and out of x_0, so lambda_0 is the leftmost outgoing edge of x_0.

NODE: eq:4.20
KIND: display
TITLE: Case 1 conditional law of X(1)-Y(1) given first step (1,-1) (4.20)
STATEMENT_SOURCE: source/paper.txt#eq-4.20@L2220-L2237
PROOF_SOURCE: source/paper.txt#eq-4.20@L2220-L2237
CONTRACT_ID: B.eq_4_20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; conditioning on Z(1)-Z(0) = (1,-1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P(X(1)-Y(1)=k given first step (1,-1)) = sum_{j>=0} sum_{i>=1} nu(-i,j)/nu(1,-1) P(X^1(j+1)-Y^1(i+1)=k) + 1{k=0}(1 - sum_{j>=0} sum_{i>=1} nu(-i,j)/nu(1,-1))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.19, prop:4.3#case1-Eless, eq:4.17, prop:4.3#case1-setup
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.19 | source/paper.txt#eq-4.20@L2220-L2229 | contributions of the events E-tilde^0_ij
EDGE: prop:4.3#case1-Eless | source/paper.txt#eq-4.20@L2220-L2236 | contribution of E-tilde^{<0}: X(1)-Y(1) = 0
EDGE: eq:4.17 | source/paper.txt#eq-4.20@L2220-L2236 | P(E-tilde^{<0}) = 1 - sum of P(E-tilde^0_ij)
EDGE: prop:4.3#case1-setup | source/paper.txt#eq-4.20@L2220-L2222 | E-tilde^{<0} is the complement of the union of E-tilde^0_ij
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 G7(iv): sum_{i>=1,j>=0} nu(-i,j)/nu(1,-1) = P(L(eta)=0) <= 1 (equivalently P(L<=-1) <= E[L^-] = nu(1,-1)).

NODE: eq:4.21
KIND: display
TITLE: Case 2 (first step (0,j)): P(X(1)-Y(1)=k given first step (0,j)) = P(X^1(j+1)-Y^1(1)=k) (4.21)
STATEMENT_SOURCE: source/paper.txt#eq-4.21@L2239-L2248
PROOF_SOURCE: source/paper.txt#eq-4.21@L2239-L2248
CONTRACT_ID: B.eq_4_21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(1)-Z(0) = (0,j), j>=0; x_1 = x^1_{j+1} and y_1 = y^1_1 (Figure 6 middle right)
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: X(1)-Y(1) = X^1(j+1)-Y^1(1), hence P(X(1)-Y(1)=k given first step (0,j)) = P(X^1(j+1)-Y^1(1)=k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#xk, def:4.1#paths-yz, def:4.1, eq:4.14
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#setup-M1 | source/paper.txt#eq-4.21@L2239-L2248 | X^1, Y^1
EDGE: def:3.3 | source/paper.txt#eq-4.21@L2239-L2244 | KMSW procedure: the first face has type (j+1,1) with right boundary lambda_0
EDGE: def:1.4#xk | source/paper.txt#eq-4.21@L2244-L2244 | x_1 = x^1_{j+1}
EDGE: def:4.1#paths-yz | source/paper.txt#eq-4.21@L2244-L2244 | y_1 = y^1_1
EDGE: def:4.1 | source/paper.txt#eq-4.21@L2240-L2242 | Busemann differences as XDP distance differences
EDGE: eq:4.14 | source/paper.txt#eq-4.21@L2245-L2248 | (M_{1,inf},lambda_1) independent of the first step and of the law of (M_{0,inf},lambda_0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G7(ii), P8 (paper route, map side): only x_1 and y_1 matter; the identification x_1 = x^1_{j+1} (sink of the new face), y_1 = y^1_1 is read off Figure 6.

NODE: eq:4.22
KIND: display
TITLE: Case 3 (first step (-i,j), i>=1): x_1 = y_1, so X(1)-Y(1) = 0 (4.22)
STATEMENT_SOURCE: source/paper.txt#eq-4.22@L2250-L2257
PROOF_SOURCE: source/paper.txt#eq-4.22@L2250-L2257
CONTRACT_ID: B.eq_4_22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z(1)-Z(0) = (-i,j) with i>=1, j>=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the edges from x_{-1} to x_0 and from x_0 to x_1 lie on the boundary of the same face (added at time 1), so x_0 -> x_1 is the leftmost outgoing edge from x_0, x_1 = y_1 and X(1)-Y(1) = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, def:1.4#xk, def:4.1#paths-yz, def:4.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#eq-4.22@L2250-L2254 | the face added at time 1 contains both boundary edges (Figure 6 bottom right)
EDGE: def:1.4#xk | source/paper.txt#eq-4.22@L2250-L2254 | x_1
EDGE: def:4.1#paths-yz | source/paper.txt#eq-4.22@L2253-L2254 | y_1
EDGE: def:4.1 | source/paper.txt#eq-4.22@L2254-L2256 | X(1)-Y(1) = 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G7(ii) (paper route, map side), as prop:4.3#case1-Eless.

NODE: prop:4.3#combine
KIND: step
TITLE: Combination of the three cases: P(X(1)-Y(1)=k) = 1{k=0} nu(1,-1) + sum_{i,j>=0} nu(-i,j) P(X^1(j+1)-Y^1(i+1)=k)
STATEMENT_SOURCE: source/paper.txt#prop-4.3-combine@L2261-L2289
PROOF_SOURCE: source/paper.txt#prop-4.3-combine@L2261-L2289
CONTRACT_ID: B.prop_4_3_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the three case formulas (4.20), (4.21), (4.22); k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: P(X(1)-Y(1)=k) = 1{k=0} nu(1,-1) + sum_{j>=0} sum_{i>=0} nu(-i,j) P(X^1(j+1)-Y^1(i+1)=k) (terms from different step types combine, "unexpected")
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.16, eq:4.20, eq:4.21, eq:4.22
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.16 | source/paper.txt#prop-4.3-combine@L2261-L2263 | weights nu(step) of the three step types
EDGE: eq:4.20 | source/paper.txt#prop-4.3-combine@L2261-L2272 | Case 1 term, weight nu(1,-1)
EDGE: eq:4.21 | source/paper.txt#prop-4.3-combine@L2274-L2277 | Case 2 terms, weights nu(0,j)
EDGE: eq:4.22 | source/paper.txt#prop-4.3-combine@L2279-L2283 | Case 3 terms, weights nu(-i,j), i>=1 (X(1)-Y(1)=0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Algebraic regrouping: the i=0 terms come from Case 2 (step (0,j)), the 1{k=0} sum over i>=1 combines with the Case 1 remainder. L2289-L2291 (the remark that the combination "was unexpected and has no a priori explanation") is excluded commentary.

NODE: prop:4.3#cf-identity
KIND: step
TITLE: Characteristic function of X(1)-Y(1): E[e^{it(X(1)-Y(1))}] = sum nu(-i,j) E[e^{it(X^1(j+1)-Y^1(i+1))}] + nu(1,-1)
STATEMENT_SOURCE: source/paper.txt#prop-4.3-cf@L2291-L2299
PROOF_SOURCE: source/paper.txt#prop-4.3-cf@L2291-L2299
CONTRACT_ID: B.prop_4_3_cf_identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the formula of prop:4.3#combine for all k; t real
SOURCE_QUANTIFIERS: t real
SOURCE_CONCLUSION: E[exp(it(X(1)-Y(1)))] = sum_{i,j>=0} nu(-i,j) E[exp(it(X^1(j+1)-Y^1(i+1)))] + nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#combine
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#combine | source/paper.txt#prop-4.3-cf@L2291-L2295 | "Multiplying the last expression by e^{itk} and summing over k"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit interchange: summation over k and over (i,j) (absolutely convergent, nu a probability measure and all terms are probabilities).

NODE: prop:4.3#GH-identity
KIND: step
TITLE: Functional equation in un-divided form: G conj(H) = sum_{i,j>=0} nu(-i,j) G^{j+1} conj(H)^{i+1} + nu(1,-1)
STATEMENT_SOURCE: source/paper.txt#prop-4.3-gh@L2300-L2310
PROOF_SOURCE: source/paper.txt#prop-4.3-gh@L2300-L2310
CONTRACT_ID: B.prop_4_3_GH_identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP written (LDP: conjugate roles); t real
SOURCE_QUANTIFIERS: t real
SOURCE_CONCLUSION: G(t) conj(H(t)) = sum_{i,j>=0} nu(-i,j) G(t)^{j+1} conj(H(t))^{i+1} + nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#cf-identity, eq:4.15, eq:4.14, prop:4.3#setup-M1, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii, prop:4.2.v, def:charFunG, def:charFunH
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#cf-identity | source/paper.txt#prop-4.3-gh@L2293-L2300 | the identity for E[exp(it(X(1)-Y(1)))]
EDGE: eq:4.15 | source/paper.txt#prop-4.3-gh@L2300-L2301 | left-hand side equals G conj(H) "as we already explained in (4.15)"
EDGE: eq:4.14 | source/paper.txt#prop-4.3-gh@L2301-L2302 | X =d X^1 and Y =d Y^1
EDGE: prop:4.3#setup-M1 | source/paper.txt#prop-4.3-gh@L2301-L2302 | laws of X^1, Y^1
EDGE: prop:1.7.i | source/paper.txt#prop-4.3-gh@L2302-L2303 | X restricted to s>=0 has independent increments
EDGE: prop:1.7.ii | source/paper.txt#prop-4.3-gh@L2302-L2303 | ... identically distributed (characteristic function G), so X^1(j+1) has cf G^{j+1}
EDGE: prop:4.2.i | source/paper.txt#prop-4.3-gh@L2303-L2304 | Y has independent increments
EDGE: prop:4.2.ii | source/paper.txt#prop-4.3-gh@L2303-L2304 | ... identically distributed (cf H), so Y^1(i+1) has cf H^{i+1}
EDGE: prop:4.2.v | source/paper.txt#prop-4.3-gh@L2303-L2304 | Y is independent of X restricted to s>=0, so the cf of X^1(j+1)-Y^1(i+1) factorizes
EDGE: def:charFunG | source/paper.txt#prop-4.3-gh@L2302-L2303 | G
EDGE: def:charFunH | source/paper.txt#prop-4.3-gh@L2303-L2304 | H
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA E-4: the PDF has conj(H) (SDP) throughout (transcript drops the bars). The factorization E[exp(it(X^1(j+1)-Y^1(i+1)))] = G^{j+1} conj(H)^{i+1} uses independence of X^1 and Y^1 (Prop 4.2 (v) for M_{1,inf}).

NODE: prop:4.3#r-choice
KIND: step
TITLE: Choice of r > 0 with G(t) and H(t) non-zero on (-r,r)
STATEMENT_SOURCE: source/paper.txt#prop-4.3-gh@L2311-L2312
PROOF_SOURCE: source/paper.txt#prop-4.3-gh@L2311-L2312
CONTRACT_ID: B.prop_4_3_r_choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G, H continuous; G(0) = H(0) = 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is r > 0 such that G(t) != 0 and H(t) != 0 for all t in (-r,r)
CONSTANT_SCOPE: r depends on Omega and XDP only (continuity of G, H and G(0)=H(0)=1; S1 P7)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:charFunG, def:charFunH
ROUTES: -
ROUTE_FOR: -
EDGE: def:charFunG | source/paper.txt#prop-4.3-gh@L2311-L2312 | G continuous with G(0) = 1 (characteristic function of an integer random variable)
EDGE: def:charFunH | source/paper.txt#prop-4.3-gh@L2311-L2312 | H continuous with H(0) = 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (step threshold). The frozen statement additionally asserts non-vanishing of G, H on (-r,r) so that the negative powers are the paper powers.

NODE: prop:4.3#divide
KIND: step
TITLE: Division by G conj(H) on (-r,r) gives the functional equation (4.5)/(4.6), with summability
STATEMENT_SOURCE: source/paper.txt#prop-4.3-gh@L2311-L2312
PROOF_SOURCE: source/paper.txt#prop-4.3-gh@L2311-L2312
CONTRACT_ID: B.prop_4_3_divide
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r as in prop:4.3#r-choice; t in (-r,r)
SOURCE_QUANTIFIERS: t in (-r,r)
SOURCE_CONCLUSION: sum_{(i,j) in I} nu(i,j) G(t)^j conj(H(t))^{-i} = 1 (SDP, (4.6)); LDP: sum nu(i,j) conj(G(t))^j H(t)^{-i} = 1 (4.5); the series converges (abs(G),abs(H) <= 1 and only the step (1,-1) has negative powers)
CONSTANT_SCOPE: r from prop:4.3#r-choice
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#GH-identity, prop:4.3#r-choice
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#GH-identity | source/paper.txt#prop-4.3-gh@L2311-L2312 | "Dividing by G(t)H(t)": the un-divided identity
EDGE: prop:4.3#r-choice | source/paper.txt#prop-4.3-gh@L2311-L2312 | G and H non-zero on (-r,r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 P6: for XDP = LDP the same computation with e^{-itk} gives the conjugate of (4.5); both are equivalent for real t. Convergence of the sum is implicit in the paper (S1 P6: abs(G),abs(H)<=1, only (1,-1) has negative powers); the step (1,-1) corresponds to (i,j) = (1,-1) in (4.5)/(4.6).

NODE: prop:4.3.ldp
KIND: theorem
TITLE: Proposition 4.3 (LDP case): the functional equation (4.5)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: source/paper.txt#prop-4.3-proof@L2060-L2312
CONTRACT_ID: paper.prop_4_3_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu as in (1.6); XDP = LDP; G, H as in (4.1)/(4.2)
SOURCE_QUANTIFIERS: exists r outermost; then for all t in (-r,r)
SOURCE_CONCLUSION: there exists r > 0 such that for t in (-r,r): sum_{(i,j) in I} nu(i,j) conj(G(t))^j H(t)^{-i} = 1 (4.5)
CONSTANT_SCOPE: r depends on Omega and XDP only (S1 P7); not on t
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_3_ldp.lean
FROZEN_DECL: BipolarUniversality.prop_4_3_ldp
FROZEN_ANCHOR_ID: thm.prop_4_3_ldp.v1
FROZEN_ABI_SHA256: 1ded04e0a67d35ed9a91e44f83c256f43b1f1a0e575e6e6b3b86dd2035326cc5
DEPS: eq:1.6, eq:3.4, def:charFunG, def:charFunH, eq:4.1, prop:1.5, prop:4.2.exists_y
ROUTES: prop:4.3.ldp#route-paper, prop:4.3.ldp#route-x
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#prop-4.3@L1677-L1677 | "Recall the measure nu from (1.6)"
EDGE: eq:3.4 | source/paper.txt#prop-4.3@L1684-L1695 | index set I
EDGE: def:charFunG | source/paper.txt#prop-4.3@L1677-L1695 | G
EDGE: def:charFunH | source/paper.txt#prop-4.3@L1677-L1695 | H
EDGE: eq:4.1 | source/paper.txt#prop-4.3@L1661-L1695 | G and H as sums over the support of the increments ((4.1) LDP resp. (4.2) SDP; the recalled H of L1661-L1675)
EDGE: prop:1.5 | source/paper.txt#prop-4.3@L1677-L1695 | X behind G
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.3@L1677-L1695 | Y behind H
EDGE: prop:4.3.ldp#route-paper | source/paper.txt#prop-4.3-proof@L2060-L2312 | the paper proof of section 4.4
EDGE: prop:4.3.ldp#route-x | source/paper.txt#prop-4.3-proof@L2060-L2312 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (LDP half of Prop 4.3; split by XDP, AUTO-style conjunct split without shared witness: each half has its own r). The frozen statement adds G(t) != 0, H(t) != 0 and summability as conjuncts. ERRATA E-4: the bar on G ((4.5)) resp. H ((4.6)) is dropped by paper.txt. The proof is written for SDP; LDP "identical" with e^{-itk} in place of e^{itk}; the shared XDP-generic proof steps are the nodes prop:4.3#* and eq:4.14-eq:4.22. Remark 4.4 is excluded.

NODE: prop:4.3.ldp#route-paper
KIND: route
TITLE: Proposition 4.3 (LDP), the paper route (three cases, M_{1,inf} comparison)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: source/paper.txt#prop-4.3-proof@L2060-L2312
CONTRACT_ID: B.prop_4_3_ldp_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.3.ldp)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the functional equation (4.5) via the first-step analysis with cases 1-3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#divide
ROUTES: -
ROUTE_FOR: prop:4.3.ldp
EDGE: prop:4.3#divide | source/paper.txt#prop-4.3-proof@L2311-L2312 | final step: division by G conj(H) yields the equation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain: divide -> GH-identity -> cf-identity -> combine -> eq:4.20, eq:4.21, eq:4.22 -> eq:4.19, case1-Eless -> eq:4.18 / prop:4.6 / prop:4.5. XDP-generic nodes (shared with the other half).

NODE: prop:4.3.ldp#route-x
KIND: route
TITLE: Proposition 4.3 (LDP), AUTO-10 re-route (Route X), modelled by its top-level inputs
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L5-L27
CONTRACT_ID: B.prop_4_3_ldp_route_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.3.ldp)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the functional equation (4.5)
CONSTANT_SCOPE: r from prop:4.3#r-choice
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#route-x-combine, prop:4.3#route-x-case-bridge, prop:4.5, prop:4.6, prop:4.3#r-choice
ROUTES: -
ROUTE_FOR: prop:4.3.ldp
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij)
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws
EDGE: prop:4.3#r-choice | review/plans/funceq-design.md#route-x@L27-L27 | choice of r
EDGE: prop:4.3#route-x-combine | review/plans/funceq-design.md#route-x@L25-L27 | assembly of (4.5)
EDGE: prop:4.3#route-x-case-bridge | review/plans/funceq-design.md#route-x@L23-L24 | M_{1,inf} vs M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A). Route X record steps 8-10 (funceq-design.md L23-L27): first-step analysis on S = X(1)-Y(1) with M_{1,inf} (Case 1: S = A+B+C from the Prop 4.6 laws; Case 2: the shifted walk; Case 3: x_1 = y_1, S = 0), summed against the step law and the independence of Y and X on Z>=0 into the un-divided identity, then divided on (-r,r). The case bridges are proved directly (Route X packet P7) instead of being read off Figure 6, so the paper nodes eq:4.21, eq:4.22, prop:4.3#case1-Eless are not inputs. Orchestrator answer to reviewer-B F3/F4 (record range is L5-L27, not L5-L20); re-checked by the global review.

NODE: prop:4.3.sdp
KIND: theorem
TITLE: Proposition 4.3 (SDP case): the functional equation (4.6)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: source/paper.txt#prop-4.3-proof@L2060-L2312
CONTRACT_ID: paper.prop_4_3_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu as in (1.6); XDP = SDP; G, H as in (4.1)/(4.2)
SOURCE_QUANTIFIERS: exists r outermost; then for all t in (-r,r)
SOURCE_CONCLUSION: there exists r > 0 such that for t in (-r,r): sum_{(i,j) in I} nu(i,j) G(t)^j conj(H(t))^{-i} = 1 (4.6)
CONSTANT_SCOPE: r depends on Omega and XDP only (S1 P7); not on t
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_4_3_sdp.lean
FROZEN_DECL: BipolarUniversality.prop_4_3_sdp
FROZEN_ANCHOR_ID: thm.prop_4_3_sdp.v1
FROZEN_ABI_SHA256: 8d67bd4ea9b397c8e00380c882ee8edcb7d1ba9c0f17b3588b25830ecfa939ed
DEPS: eq:1.6, eq:3.4, def:charFunG, def:charFunH, eq:4.2, prop:1.5, prop:4.2.exists_y
ROUTES: prop:4.3.sdp#route-paper, prop:4.3.sdp#route-x
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#prop-4.3@L1677-L1677 | "Recall the measure nu from (1.6)"
EDGE: eq:3.4 | source/paper.txt#prop-4.3@L1684-L1695 | index set I
EDGE: def:charFunG | source/paper.txt#prop-4.3@L1677-L1695 | G
EDGE: def:charFunH | source/paper.txt#prop-4.3@L1677-L1695 | H
EDGE: eq:4.2 | source/paper.txt#prop-4.3@L1661-L1695 | G and H as sums over the support of the increments ((4.1) LDP resp. (4.2) SDP; the recalled H of L1661-L1675)
EDGE: prop:1.5 | source/paper.txt#prop-4.3@L1677-L1695 | X behind G
EDGE: prop:4.2.exists_y | source/paper.txt#prop-4.3@L1677-L1695 | Y behind H
EDGE: prop:4.3.sdp#route-paper | source/paper.txt#prop-4.3-proof@L2060-L2312 | the paper proof of section 4.4
EDGE: prop:4.3.sdp#route-x | source/paper.txt#prop-4.3-proof@L2060-L2312 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (SDP half of Prop 4.3; split by XDP, AUTO-style conjunct split without shared witness: each half has its own r). The frozen statement adds G(t) != 0, H(t) != 0 and summability as conjuncts. ERRATA E-4: the bar on G ((4.5)) resp. H ((4.6)) is dropped by paper.txt. The proof is written for SDP; LDP "identical" with e^{-itk} in place of e^{itk}; the shared XDP-generic proof steps are the nodes prop:4.3#* and eq:4.14-eq:4.22. Remark 4.4 is excluded.

NODE: prop:4.3.sdp#route-paper
KIND: route
TITLE: Proposition 4.3 (SDP), the paper route (three cases, M_{1,inf} comparison)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: source/paper.txt#prop-4.3-proof@L2060-L2312
CONTRACT_ID: B.prop_4_3_sdp_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.3.sdp)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the functional equation (4.6) via the first-step analysis with cases 1-3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#divide
ROUTES: -
ROUTE_FOR: prop:4.3.sdp
EDGE: prop:4.3#divide | source/paper.txt#prop-4.3-proof@L2311-L2312 | final step: division by G conj(H) yields the equation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain: divide -> GH-identity -> cf-identity -> combine -> eq:4.20, eq:4.21, eq:4.22 -> eq:4.19, case1-Eless -> eq:4.18 / prop:4.6 / prop:4.5. XDP-generic nodes (shared with the other half).

NODE: prop:4.3.sdp#route-x
KIND: route
TITLE: Proposition 4.3 (SDP), AUTO-10 re-route (Route X), modelled by its top-level inputs
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L5-L27
CONTRACT_ID: B.prop_4_3_sdp_route_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of prop:4.3.sdp)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the functional equation (4.6)
CONSTANT_SCOPE: r from prop:4.3#r-choice
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#route-x-combine, prop:4.3#route-x-case-bridge, prop:4.5, prop:4.6, prop:4.3#r-choice
ROUTES: -
ROUTE_FOR: prop:4.3.sdp
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij)
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws of the Busemann increments
EDGE: prop:4.3#r-choice | review/plans/funceq-design.md#route-x@L27-L27 | choice of r
EDGE: prop:4.3#route-x-combine | review/plans/funceq-design.md#route-x@L25-L27 | assembly of (4.6) from the first-step decomposition and the product formula
EDGE: prop:4.3#route-x-case-bridge | review/plans/funceq-design.md#route-x@L23-L24 | M_{1,inf} vs M_{0,inf} and the first-step decomposition
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A). Route X record steps 8-10 (funceq-design.md L23-L27): first-step analysis on S = X(1)-Y(1) with M_{1,inf} (Case 1: S = A+B+C from the Prop 4.6 laws; Case 2: the shifted walk; Case 3: x_1 = y_1, S = 0), summed against the step law and the independence of Y and X on Z>=0 into the un-divided identity, then divided on (-r,r). The case bridges are proved directly (Route X packet P7) instead of being read off Figure 6, so the paper nodes eq:4.21, eq:4.22, prop:4.3#case1-Eless are not inputs. Orchestrator answer to reviewer-B F3/F4 (record range is L5-L27, not L5-L20); re-checked by the global review.

NODE: eq:4.23
KIND: display
TITLE: Telescoping on E^k_ij: X(0)-X(-1) = (Y(0)-Y(i+1-k)) + (Y(i+1-k)-X(-1)) (4.23)
STATEMENT_SOURCE: source/paper.txt#eq-4.23@L2333-L2338
PROOF_SOURCE: -
CONTRACT_ID: B.eq_4_23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditioning on E^k_ij; x_0 = y_0
SOURCE_QUANTIFIERS: i>=k>=1, j>=0
SOURCE_CONCLUSION: X(0)-X(-1) = (Y(0)-Y(i+1-k)) + (Y(i+1-k)-X(-1)) because x_0 = y_0 (X(0)=Y(0)=0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.9, def:4.1#paths-yz
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.9 | source/paper.txt#eq-4.23@L2333-L2338 | the two summands are I_{x0,y_{i+1-k}} and I_{y_{i+1-k},x_{-1}}
EDGE: def:4.1#paths-yz | source/paper.txt#eq-4.23@L2341-L2341 | y_0 = x_0 ("because x_0 = y_0"; so that X(0) = Y(0) = 0 and the telescoping is exact)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary telescoping, retained as a display node because Cor 4.8 and Section 5.4/6.3 refer to it.

NODE: cor:4.8#conditional-law
KIND: step
TITLE: Conditional law of X(0)-X(-1) given E^k_ij is that of (Y(0)-Y(i+1-k)) + (X(j+1)-X(0)) for independent copies
STATEMENT_SOURCE: source/paper.txt#cor-4.8-proof@L2341-L2348
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2341-L2348
CONTRACT_ID: B.cor_4_8_conditional_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij of positive probability; i>=k>=1, j>=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (X(0)-X(-1) given E^k_ij) =d (Y(0)-Y(i+1-k)) + (X(j+1)-X(0)) with independent copies; since Y(0)=X(0)=0 this is -Y(i+1-k)+X(j+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.23, prop:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.23 | source/paper.txt#cor-4.8-proof@L2333-L2341 | splitting X(0)-X(-1) on E^k_ij
EDGE: prop:4.6 | source/paper.txt#cor-4.8-proof@L2341-L2347 | "Using Proposition 4.6": the summands are conditionally independent with laws Y(0)-Y(i+1-k) and X(j+1)-X(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: A sum of independent variables has the law of the sum of the independent copies (convolution).

NODE: cor:4.8#AB-structure
KIND: step
TITLE: A and B are integer-valued, constant equal to (i+1-k, j+1) on E^k_ij; conditioning on all events and (A,B) reduces to conditioning on E^k_ij
STATEMENT_SOURCE: source/paper.txt#cor-4.8@L2315-L2331
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2346-L2348
CONTRACT_ID: B.cor_4_8_AB
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij (i>=k>=1, j>=0) disjoint events; A = sum (i+1-k)1_{E^k_ij}, B = sum (j+1)1_{E^k_ij}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: A and B are nonnegative integer-valued (A>=1, B>=1 a.s. since tau<infinity a.s. and the E^k_ij partition {tau<infinity}); on E^k_ij the pair (A,B) equals the constant (i+1-k,j+1); hence the conditional law given all events and (A,B) is the conditional law given the event E^k_ij
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:EEvent, prop:4.5#as-finite, prop:4.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:EEvent | source/paper.txt#cor-4.8@L2315-L2321 | definition of the events and of A, B
EDGE: prop:4.5#as-finite | source/paper.txt#cor-4.8@L2315-L2318 | tau < infinity a.s.: the E^k_ij exhaust the probability space
EDGE: prop:4.5 | source/paper.txt#cor-4.8@L2315-L2331 | P(E^k_ij) = nu(-i,j)/nu(1,-1): positivity iff nu(-i,j) > 0 and total mass one
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 P-4.2: "conditional on all events E^k_ij and the pair (A,B)" is redundant; the precise statement is: for every (i,k,j) with nu(-i,j)>0, Law(X(0)-X(-1) given E^k_ij) = Law(-Y(i+1-k)+X(j+1)) with X, Y independent; equivalently Law(X(0)-X(-1)) = sum P(E^k_ij) Law(-Y(i+1-k)+X(j+1)). Not stated in the paper (the conclusion "immediately follows"); the mixture form is what the frozen anchor encodes.

NODE: cor:4.8
KIND: theorem
TITLE: Corollary 4.8: X(0)-X(-1) given the events E^k_ij and (A,B) has the law of -Yp(A)+Xp(B)
STATEMENT_SOURCE: source/paper.txt#cor-4.8@L2314-L2331
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2333-L2348
CONTRACT_ID: paper.cor_4_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^k_ij as in (4.8); A := sum_{i>=1,j>=0} sum_{k=1}^i (i+1-k) 1_{E^k_ij}; B := sum_{i>=1,j>=0} sum_{k=1}^i (j+1) 1_{E^k_ij} (nonnegative integer-valued)
SOURCE_QUANTIFIERS: XDP in {LDP,SDP}; conditioning on all events E^k_ij and the pair (A,B)
SOURCE_CONCLUSION: (X(0)-X(-1) given all E^k_ij and (A,B)) =d -Yp(A)+Xp(B), where Yp and Xp are mutually independent copies of Y and X (the paper writes Y with a prime, X with a prime), and (Yp,Xp) is independent of all events E^k_ij and of (A,B)
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/cor_4_8.lean
FROZEN_DECL: BipolarUniversality.cor_4_8
FROZEN_ANCHOR_ID: thm.cor_4_8.v1
FROZEN_ABI_SHA256: 7c7577ed4707c5f170249cc8f8c16caebdd4c59e9e436d08bb18cbcebad67d13
DEPS: def:EEvent, prop:1.5, prop:4.2.exists_y, cor:4.8#AB-structure
ROUTES: cor:4.8#route-paper, cor:4.8#route-x
ROUTE_FOR: -
EDGE: def:EEvent | source/paper.txt#cor-4.8@L2315-L2321 | events E^k_ij in the definition of A, B
EDGE: prop:1.5 | source/paper.txt#cor-4.8@L2327-L2329 | X
EDGE: prop:4.2.exists_y | source/paper.txt#cor-4.8@L2327-L2329 | Y
EDGE: cor:4.8#AB-structure | source/paper.txt#cor-4.8@L2323-L2331 | meaning of conditioning on (A,B)
EDGE: cor:4.8#route-paper | source/paper.txt#cor-4.8-proof@L2333-L2348 | the paper proof (telescoping and Prop 4.6)
EDGE: cor:4.8#route-x | source/paper.txt#cor-4.8-proof@L2333-L2348 | AUTO-10 re-route (ERRATA AUTO-10), inputs only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The frozen form is the per-event statement (S1 P-4.2): for each (i,k,j) with nu(-i,j)>0 the conditional law of X(0)-X(-1) given E^k_ij is the law of -Y(i+1-k)+X(j+1). Remark 4.9 is excluded. Consumers: Sections 5.4 and 6.3 (slices C, D).

NODE: cor:4.8#route-paper
KIND: route
TITLE: Corollary 4.8, the paper route (telescoping plus Prop 4.6)
STATEMENT_SOURCE: source/paper.txt#cor-4.8@L2314-L2331
PROOF_SOURCE: source/paper.txt#cor-4.8-proof@L2333-L2348
CONTRACT_ID: B.cor_4_8_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of cor:4.8)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: conditional law of X(0)-X(-1) as stated
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8#conditional-law
ROUTES: -
ROUTE_FOR: cor:4.8
EDGE: cor:4.8#conditional-law | source/paper.txt#cor-4.8-proof@L2341-L2348 | "The conclusion immediately follows, recalling Y(0)=X(0)=0"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses Prop 4.6 (an anchor with its own two routes, so the AUTO-10 alternative is inherited through prop:4.6).

NODE: cor:4.8#route-x
KIND: route
TITLE: Corollary 4.8, AUTO-10 re-route (Route X), modelled by its top-level inputs
STATEMENT_SOURCE: source/paper.txt#cor-4.8@L2314-L2331
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L5-L27
CONTRACT_ID: B.cor_4_8_route_x
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none (hypotheses of cor:4.8)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: conditional law of X(0)-X(-1) as stated
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6, prop:4.5, prop:4.5#as-finite, eq:4.23, def:EEvent
ROUTES: -
ROUTE_FOR: cor:4.8
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L13-L13 | laws and joint independence of A, B, C given E (Prop 4.6); A + B = X(0)-X(-1)
EDGE: def:EEvent | source/paper.txt#cor-4.8@L2316-L2321 | events E^k_ij of the statement
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L10-L10 | P(E^k_ij) > 0 and the values P(E^k_ij) for the mixture
EDGE: prop:4.5#as-finite | source/paper.txt#cor-4.8@L2316-L2321 | tau < infinity a.s.: the E^k_ij exhaust the probability space
EDGE: eq:4.23 | review/plans/funceq-design.md#route-x@L13-L13 | telescoping X(0)-X(-1) = A + B at x_0 = y_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA AUTO-10 (2026-12-07, M1, D-A): section 4 map side follows Route X; Cor 4.8 is kept as stated. Route X derives Cor 4.8 by telescoping A + B (eq:4.23) from the laws in Prop 4.6, with P(E) > 0 and tau < inf a.s. from Prop 4.5. The walk, tau and strong Markov inputs are inside the closure of prop:4.6 and are not repeated.

NODE: prop:4.3#route-x-case-bridge
KIND: step
TITLE: Route X bridge: Busemann functions of M_{1,inf} have the laws of M_{0,inf}; case split on the first step
STATEMENT_SOURCE: review/plans/funceq-design.md#route-x@L23-L24
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L23-L24
CONTRACT_ID: B.prop_4_3_route_x_case_bridge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; M_{1,inf} built from the walk shifted by one step
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the Busemann functions of M_{1,inf} have the laws of those of M_{0,inf}; and the first-step decomposition P(X(1)-Y(1)=m) = 1_{m=0} nu(east) + sum_{i,j>=0} nu(face i j) P(X'(j+1)-Y'(i+1)=m) holds (Route X record step 9), obtained by the case analysis of record step 8 with nu(east) P(E^1_ij) = nu(face i j) and the conditional laws of Prop 4.6
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#kmsw-explored, prop:4.6, prop:4.2.i, prop:4.2.ii, prop:4.2.v, prop:4.5, def:EEvent, eq:4.16
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3#setup-M1 | review/plans/funceq-design.md#route-x@L23-L24 | Busemann functions of M_{1,inf} with the laws of X, Y, Y_{-1}
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L23-L24 | KMSW procedure: lambda_0 is the only edge of time < 1 so distances from vertices other than x_0 agree in M_0 and M_1
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L23-L24 | M_{0,inf} as the KMSW map
EDGE: prop:4.6 | review/plans/funceq-design.md#route-x@L23-L24 | conditional independence and laws of the three increments used for A+B+C
EDGE: prop:4.2.i | review/plans/funceq-design.md#route-x@L23-L24 | iid increments of Y
EDGE: prop:4.2.ii | review/plans/funceq-design.md#route-x@L23-L24 | identically distributed increments of Y
EDGE: prop:4.2.v | review/plans/funceq-design.md#route-x@L23-L24 | independence of Y and X restricted to the nonnegative integers
EDGE: prop:4.5 | review/plans/funceq-design.md#route-x@L23-L24 | P(E^1_ij) = nu(face i j)/nu(east) weights the cases
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L23-L24 | the events E^1_ij of the shifted walk
EDGE: eq:4.16 | review/plans/funceq-design.md#route-x@L25-L25 | law of total probability over the first step Z(1)-Z(0) giving the decomposition of P(X(1)-Y(1)=m)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-1 (fix F1), completed by the orchestrator: Route X record step 8 (L23-L24); case bridges proved directly (packet P7) instead of being read off Figure 6. reviewer-global-3: the case labels of record step 8 (which first step gives S = 0) contradict record step 9 and the printed (4.5)/(4.6); the conclusion above follows step 9, which is the only reading consistent with (4.6) times G conj(H); the author should confirm (see global-3 review, question 3).

NODE: prop:4.3#route-x-combine
KIND: step
TITLE: Route X assembly of the functional equation (4.5)
STATEMENT_SOURCE: source/paper.txt#prop-4.3@L1677-L1696
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L25-L27
CONTRACT_ID: B.prop_4_3_route_x_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; XDP in {LDP, SDP}
SOURCE_QUANTIFIERS: exists r > 0, for all t in (-r, r)
SOURCE_CONCLUSION: the functional equation (4.5) (LDP) / (4.6) (SDP) as printed, from the un-divided identity PQ = nu(east) + sum nu(face x y) P^{y+1} Q^{x+1} divided by GH on (-r, r)
CONSTANT_SCOPE: r depends only on the weights
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.15, prop:4.3#route-x-case-bridge, prop:4.3#r-choice, def:charFunG, def:charFunH, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii, prop:4.2.v
ROUTES: -
ROUTE_FOR: -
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-1 (fix F1), completed by the orchestrator; reviewer-global-3 added the five edges for the product formula P^{j+1} Q^{i+1} of record step 9 (without them the node used ingredients that were not DEPS). Route X record steps 9-10 (L25-L27).

NODE: prop:4.6#route-x-locality
KIND: step
TITLE: Route X locality: x'_0 = x_{-1}, x'_{j+1} = y_J and the z-path are determined by the walk up to tau; every path from x_{-1} stays in M_{tau,inf}
STATEMENT_SOURCE: source/paper.txt#prop-4.6@L1875-L1903
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L12-L15
CONTRACT_ID: B.prop_4_6_route_x_locality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; on E^k_ij with 1 <= k <= i
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: on E^k_ij with 1 <= k <= i the entry vertex data of M_{tau,inf} in M_{0,inf} (x'_0 = x_{-1}, x'_{j+1} = y_J with J = i+1-k, the z-path equal to the leftmost path of M') are functions of the walk up to tau; every directed path from x_{-1} uses only edges of time >= tau, hence B = X'(j+1) and C = -Y'(1); with the strong Markov property at tau the walk after tau is independent of the walk up to tau and has the law of Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, def:1.4#kmsw-explored, def:4.3#walk, def:tauNeg, def:EEvent, ext:bgw26a-lem2.13, ext:bgw26a-lem4.2, ext:standard-strong-markov, prop:4.6#J-index
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:1.4#kmsw-explored | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:4.3#walk | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:tauNeg | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L12-L15 | input of prop:4.6#route-x-locality (Route X record)
EDGE: ext:bgw26a-lem2.13 | review/plans/funceq-design.md#route-x@L12-L15 | M_{tau,inf} as the submap explored by KMSW after time tau
EDGE: ext:standard-strong-markov | review/plans/funceq-design.md#route-x@L8-L8 | the walk after tau is fresh and independent of F_tau
EDGE: prop:4.6#J-index | review/plans/funceq-design.md#route-x@L12-L12 | J = i+1-k so y_J = y_{i+1-k}
EDGE: ext:bgw26a-lem4.2 | review/plans/funceq-design.md#route-x@L14-L15 | Claim R: the vertices reachable from x_{-1} = lambda_tau^- lie in the submap of time >= tau (reachability, BG25 Lemma 5.2 analogue)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-1 (fix F2), completed by the orchestrator; reviewer-global-3 restricted it to record steps 2-4 (L12-L15) and added the reachability input ext:bgw26a-lem4.2 for Claim R (record step 4). Record step 5 is node prop:4.6#route-x-entry-formula, step 7 is node prop:4.6#route-x-law-of-A.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-3 (fix F5). Route X record step 5 ("the new idea"); the paper uses the submap route instead. Exposed as a step because the joint independence of A, B, C (record step 6) is read off this formula and no other node states it. SOURCE_GAP: the planar-topology part (paths from x_0 enter the future region only through {x'_m : m >= j+1}; Lean exists_ring_dart) has no source-level dependency; the design record is not a source (EXTRACTION_SPEC section 3).

NODE: prop:4.6#route-x-law-of-A
KIND: step
TITLE: Route X law of A: Y(J) is a function of the hat-map and 1_E an event of the dual hat-map, so A given E has the law of Y(0) - Y(i+1-k)
STATEMENT_SOURCE: review/plans/funceq-design.md#route-x@L20-L22
PROOF_SOURCE: review/plans/funceq-design.md#route-x@L20-L22
CONTRACT_ID: B.prop_4_6_route_x_law_of_A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; XDP in {LDP, SDP}; nu(-i,j) > 0, E^k_ij with 1 <= k <= i
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for fixed i >= k >= 1, j >= 0: Y(i+1-k) is a measurable function of the hat-map of M_{0,inf} (directed paths from the vertices y_m stay in the submap of vertices reachable from x_0), and 1_E is an event of the dual hat-map (the face left of the root edge has type (j+1,i+1), k = number of its right-boundary edges before x_0); by the independence of the two hat-maps Y(i+1-k) is independent of E, and J = i+1-k on E, so the law of A = Y(0)-Y(J) given E is the law of Y'(0)-Y'(i+1-k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-prop4.1, ext:bgw26a-lem4.2, prop:4.6#route-x-locality, prop:4.6#J-index, def:EEvent, prop:4.2.exists_y, def:4.1#paths-yz, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop4.1 | review/plans/funceq-design.md#route-x@L20-L22 | the hat-map and the dual hat-map of M_{0,inf} are independent
EDGE: prop:4.6#route-x-locality | review/plans/funceq-design.md#route-x@L20-L22 | strong Markov at tau and shift invariance of the walk after tau
EDGE: prop:4.6#J-index | review/plans/funceq-design.md#route-x@L20-L20 | J = i+1-k on E
EDGE: def:EEvent | review/plans/funceq-design.md#route-x@L21-L22 | the event E^k_ij read as a ball event of the dual hat-map
EDGE: prop:4.2.exists_y | review/plans/funceq-design.md#route-x@L20-L21 | Y along beta_0^V
EDGE: def:4.1#paths-yz | review/plans/funceq-design.md#route-x@L20-L21 | the path beta_0^V and its labelling y_k
EDGE: def:3.3 | review/plans/funceq-design.md#route-x@L21-L22 | KMSW face of type (j+1,i+1) added at time tau
EDGE: ext:bgw26a-lem4.2 | review/plans/funceq-design.md#route-x@L20-L21 | the submap of M_{0,inf} reachable from x_0 contains every directed path from y_{i+1-k}, so Y(i+1-k) is a function of the hat-map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-3 (fix F6). Route X record step 7, the bridges (L-A2) and (L-A3) that the record calls the riskiest part. SOURCE_GAP: neither bridge is in the paper or in [BGW26a]; the design record is not a source.


## Coverage

ITEM: inv:heading:L1553
KIND: heading
SOURCE: source/paper.txt#heading_L1553@L1553-L1553
DISPOSITION: EXCLUDED
REASON: section heading (structure only; content covered by the section nodes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.1
KIND: display
SOURCE: source/paper.txt#eq_4_1@L1565-L1568
DISPOSITION: NODE eq:4.1, def:charFunG, def:charFunH
REASON: (4.1) LDP sums for G and H: display node eq:4.1, identified with the frozen definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.2
KIND: display
SOURCE: source/paper.txt#eq_4_2@L1572-L1575
DISPOSITION: NODE eq:4.2, def:charFunG, def:charFunH
REASON: (4.2) SDP sums for G and H: display node eq:4.2, identified with the frozen definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1579
KIND: heading
SOURCE: source/paper.txt#heading_L1579@L1579-L1579
DISPOSITION: EXCLUDED
REASON: subsection heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:definition:4.1
KIND: definition
SOURCE: source/paper.txt#definition_4_1@L1580-L1596
DISPOSITION: NODE def:4.1
REASON: Definition 4.1 (Busemann function along {u_k}) incl. the displays (4.3), (4.4), folded into one definition node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.3
KIND: display
SOURCE: source/paper.txt#eq_4_3@L1590-L1590
DISPOSITION: NODE def:4.1
REASON: (4.3) U : K -> Z is the Busemann function: folded into def:4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.4
KIND: display
SOURCE: source/paper.txt#eq_4_4@L1595-L1595
DISPOSITION: NODE def:4.1
REASON: (4.4) increment identity of the Busemann function: folded into def:4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:4.2
KIND: proposition
SOURCE: source/paper.txt#proposition_4_2@L1615-L1658
DISPOSITION: NODE prop:4.2.exists_y, prop:4.2.exists_z, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.iv, prop:4.2.v, prop:4.2.law_z, ext:bgw26a-prop1.8
REASON: re-export of [BGW26a, Prop 1.8]: eight frozen anchors (existence of Y and of Y_{-1}, items (i)-(v), Y_{-1} =d Y) fed by the external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1615:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L1615_BGW26a@L1615-L1615
DISPOSITION: NODE ext:bgw26a-prop1.8
REASON: [BGW26a, Proposition 1.8]: external leaf (the re-export roots depend on it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:figure:4
KIND: display
SOURCE: source/paper.txt#figure_4@L1637-L1641
DISPOSITION: EXCLUDED
REASON: Figure 4 (illustration of beta_0^V, beta_{-1}^V, x_k, y_k, z_k and some geodesics): content stated in the text (labels y_k, z_k, y_0 = x_0, z_0 = x_{-1}); no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1660
KIND: heading
SOURCE: source/paper.txt#heading_L1660@L1660-L1660
DISPOSITION: EXCLUDED
REASON: subsection heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:4.3
KIND: proposition
SOURCE: source/paper.txt#proposition_4_3@L1677-L1696
DISPOSITION: NODE prop:4.3.ldp, prop:4.3.sdp, prop:4.3.ldp#route-paper, prop:4.3.ldp#route-x, prop:4.3.sdp#route-paper, prop:4.3.sdp#route-x, prop:4.3#route-x-case-bridge, prop:4.3#route-x-combine
REASON: Prop 4.3 split into the LDP and SDP anchors, each with the paper route and the AUTO-10 Route X
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.5
KIND: display
SOURCE: source/paper.txt#eq_4_5@L1684-L1687
DISPOSITION: NODE prop:4.3.ldp
REASON: (4.5) the LDP functional equation, the conclusion of prop:4.3.ldp (PDF carries conj(G), ERRATA E-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.6
KIND: display
SOURCE: source/paper.txt#eq_4_6@L1692-L1695
DISPOSITION: NODE prop:4.3.sdp
REASON: (4.6) the SDP functional equation, the conclusion of prop:4.3.sdp (PDF carries conj(H), ERRATA E-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:remark:4.4
KIND: claim
SOURCE: source/paper.txt#remark_4_4@L1698-L1706
DISPOSITION: EXCLUDED
REASON: pre-marked in INVENTORY.md: Remark 4.4 (ruling R2); comparison with [BG25, Section 6], not used by any proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1698:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1698_BG25@L1698-L1698
DISPOSITION: EXCLUDED
REASON: pre-marked in INVENTORY.md: Remark 4.4 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1700:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1700_BG25@L1700-L1700
DISPOSITION: EXCLUDED
REASON: pre-marked in INVENTORY.md: Remark 4.4 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1708
KIND: heading
SOURCE: source/paper.txt#heading_L1708@L1708-L1708
DISPOSITION: EXCLUDED
REASON: subsection heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.7
KIND: display
SOURCE: source/paper.txt#eq_4_7@L1711-L1713
DISPOSITION: NODE def:tauNeg
REASON: (4.7) tau := inf{n>=1 : L(n)<0}: the frozen definition anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.8
KIND: display
SOURCE: source/paper.txt#eq_4_8@L1715-L1718
DISPOSITION: NODE def:EEvent
REASON: (4.8) events E^k_ij: the frozen definition anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:4.5
KIND: proposition
SOURCE: source/paper.txt#proposition_4_5@L1719-L1722
DISPOSITION: NODE prop:4.5, prop:4.5#route-paper, prop:4.5#route-x
REASON: Prop 4.5: frozen anchor with the paper route and the AUTO-10 Route X
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1724
KIND: proof-region
SOURCE: source/paper.txt#proof_L1724@L1724-L1868
DISPOSITION: NODE prop:4.5#last-jump, prop:4.5#reversal, prop:4.5#visits, prop:4.5#skip-free, prop:4.5#constant, prop:4.5#as-finite, prop:4.5#route-paper
REASON: five-step proof of Prop 4.5 as five step nodes plus the SOURCE_GAP node for the a.s. facts (S1 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:figure:5
KIND: display
SOURCE: source/paper.txt#figure_5@L1770-L1782
DISPOSITION: NODE prop:4.6#submaps, prop:4.6#J-index, eq:4.9, prop:4.6#I-measurable
REASON: Figure 5 caption states the type of the yellow face on E^k_ij, its right boundary (k missing edges, i+1-k edges along beta_0^V), the five submaps and the interpretation of the I as geodesic-length differences, all used by Prop 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:4.6
KIND: proposition
SOURCE: source/paper.txt#proposition_4_6@L1875-L1903
DISPOSITION: NODE prop:4.6, prop:4.6#route-paper, prop:4.6#route-x, prop:4.6#route-x-locality, prop:4.6#route-x-entry-formula, prop:4.6#route-x-law-of-A
REASON: Prop 4.6: frozen anchor with the paper route and the AUTO-10 Route X (locality, entry formula and law-of-A steps)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-global-3/sonnet
REVIEWER: reviewer-global-4/sonnet

ITEM: inv:eq:4.9
KIND: display
SOURCE: source/paper.txt#eq_4_9@L1877-L1884
DISPOSITION: NODE eq:4.9
REASON: (4.9) the three Busemann increments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1905:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L1905_BGW26a@L1904-L1905
DISPOSITION: NODE prop:4.7
REASON: "result from our companion paper [BGW26a]" announcing Prop 4.7: the re-export anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:4.7
KIND: proposition
SOURCE: source/paper.txt#proposition_4_7@L1907-L1911
DISPOSITION: NODE prop:4.7
REASON: Prop 4.7: frozen re-export anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L1907:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L1907_BGW26a@L1907-L1907
DISPOSITION: NODE ext:bgw26a-prop3.7, ext:bgw26a-lem4.5
REASON: [BGW26a, Proposition 3.7 and Lemma 4.5]: two external leaves
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1912
KIND: proof-region
SOURCE: source/paper.txt#proof_L1912@L1912-L2057
DISPOSITION: NODE prop:4.6#J-index, prop:4.6#submaps, eq:4.10, prop:4.6#strong-markov, prop:4.6#prop47-application, eq:4.11, prop:4.6#geo-x0, prop:4.6#geo-xm1, prop:4.6#geo-z1, prop:4.6#I-measurable, eq:4.12, prop:4.6#laws-yz, eq:4.13, prop:4.6#joint, prop:4.6#E-measurable, prop:4.6#law-x0, prop:4.6#route-paper
REASON: proof of Prop 4.6: J-index, five submaps, measurability, strong Markov, Prop 4.7 application, geodesic locality, laws, independence and the application of [BGW26a, Prop 4.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.10
KIND: display
SOURCE: source/paper.txt#eq_4_10@L1944-L1946
DISPOSITION: NODE eq:4.10
REASON: (4.10) measurability of the submaps (SOURCE_GAP S1 G5a, T3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.11
KIND: display
SOURCE: source/paper.txt#eq_4_11@L1975-L1977
DISPOSITION: NODE eq:4.11
REASON: (4.11) joint conditional independence of the three groups of submaps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.12
KIND: display
SOURCE: source/paper.txt#eq_4_12@L2006-L2008
DISPOSITION: NODE eq:4.12
REASON: (4.12) conditional independence of I_{x0,y} from the other two increments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.13
KIND: display
SOURCE: source/paper.txt#eq_4_13@L2025-L2029
DISPOSITION: NODE eq:4.13
REASON: (4.13) conditional independence of I_{y,x-1} and I_{z0,z1}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L2034:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L2034_BGW26a@L2034-L2034
DISPOSITION: NODE prop:4.6#law-x0, ext:bgw26a-prop4.1
REASON: "corollary of [BGW26a, Proposition 4.1]": the application node; the external leaf is owned by slice A
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:cite:L2040:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L2040_BGW26a@L2040-L2040
DISPOSITION: NODE prop:4.6#law-x0, prop:4.6#E-measurable
REASON: "[BGW26a, Proposition 4.1] says that M-hat and M-hat prime are independent": premise discharge and application
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L2059
KIND: heading
SOURCE: source/paper.txt#heading_L2059@L2059-L2059
DISPOSITION: EXCLUDED
REASON: subsection heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.14
KIND: display
SOURCE: source/paper.txt#eq_4_14@L2063-L2065
DISPOSITION: NODE eq:4.14
REASON: (4.14) stationarity (M_{1,inf},lambda_1) =d (M_{0,inf},lambda_0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L2082
KIND: proof-region
SOURCE: source/paper.txt#proof_L2082@L2082-L2312
DISPOSITION: NODE prop:4.3#setup-M1, eq:4.15, eq:4.16, prop:4.3#case1-setup, eq:4.17, eq:4.18, eq:4.19, prop:4.3#case1-Eless, eq:4.20, eq:4.21, eq:4.22, prop:4.3#combine, prop:4.3#cf-identity, prop:4.3#GH-identity, prop:4.3#r-choice, prop:4.3#divide, prop:4.3.ldp#route-paper, prop:4.3.sdp#route-paper
REASON: proof of Prop 4.3 in section 4.4: setup, characteristic function, first-step decomposition, the three cases, combination and division
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.15
KIND: display
SOURCE: source/paper.txt#eq_4_15@L2088-L2091
DISPOSITION: NODE eq:4.15
REASON: (4.15) E[exp(it(X(1)-Y(1)))] = G conj(H) (PDF; E-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.16
KIND: display
SOURCE: source/paper.txt#eq_4_16@L2094-L2098
DISPOSITION: NODE eq:4.16
REASON: (4.16) first-step decomposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:figure:6
KIND: display
SOURCE: source/paper.txt#figure_6@L2133-L2137
DISPOSITION: NODE eq:4.18, eq:4.21, eq:4.22, prop:4.3#case1-Eless
REASON: Figure 6 shows the maps M_{0,inf} and M_{1,inf} for the three first steps; the identifications x_1 = x^1_0, y_1 = z^1_1, x_1 = x^1_{j+1}, x_1 = y_1 are stated in the text but justified only by the figure, and the SOURCE_GAP notes of these four nodes record that
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.17
KIND: display
SOURCE: source/paper.txt#eq_4_17@L2163-L2165
DISPOSITION: NODE eq:4.17
REASON: (4.17) Prop 4.5 applied with k=1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.18
KIND: display
SOURCE: source/paper.txt#eq_4_18@L2174-L2177
DISPOSITION: NODE eq:4.18
REASON: (4.18) decomposition of X(1)-Y(1) (SOURCE_GAP S1 P8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.20
KIND: display
SOURCE: source/paper.txt#eq_4_20@L2235-L2237
DISPOSITION: NODE eq:4.20
REASON: (4.20) Case 1 conditional law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.21
KIND: display
SOURCE: source/paper.txt#eq_4_21@L2246-L2248
DISPOSITION: NODE eq:4.21
REASON: (4.21) Case 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.22
KIND: display
SOURCE: source/paper.txt#eq_4_22@L2256-L2257
DISPOSITION: NODE eq:4.22
REASON: (4.22) Case 3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:corollary:4.8
KIND: corollary
SOURCE: source/paper.txt#corollary_4_8@L2314-L2331
DISPOSITION: NODE cor:4.8, cor:4.8#route-paper, cor:4.8#route-x, cor:4.8#AB-structure
REASON: Cor 4.8: frozen anchor with the paper route and the AUTO-10 Route X; the (A,B) bookkeeping as a step (S1 P-4.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L2333
KIND: proof-region
SOURCE: source/paper.txt#proof_L2333@L2333-L2348
DISPOSITION: NODE cor:4.8#conditional-law, eq:4.23, cor:4.8#route-paper, cor:4.8#AB-structure
REASON: proof of Cor 4.8: telescoping, Prop 4.6 and the closing reduction sentence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:4.23
KIND: display
SOURCE: source/paper.txt#eq_4_23@L2337-L2338
DISPOSITION: NODE eq:4.23
REASON: (4.23) telescoping
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:remark:4.9
KIND: claim
SOURCE: source/paper.txt#remark_4_9@L2350-L2373
DISPOSITION: EXCLUDED
REASON: pre-marked in INVENTORY.md: Remark 4.9 (ruling R2); comparison with leftmost directed paths and motivation of the holomorphic extension, not used by any proof (including its footnote 17, L2392)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1555:footnote16
KIND: claim
SOURCE: source/paper.txt#L1555_footnote16@L1555-L1556
DISPOSITION: EXCLUDED
REASON: footnote 16 ("these maps have no missing edges") belongs to Lemma 3.5 (slice A, cited in its NOTE) although it falls in the line range of slice B; no section-4 proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1554:xdp-fixed
KIND: claim
SOURCE: source/paper.txt#L1554_xdp-fixed@L1554-L1554
DISPOSITION: EXCLUDED
REASON: scoping sentence "We fix XDP in {LDP,SDP}": every node of the packet carries XDP as outermost quantifier
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1562:main-goal
KIND: claim
SOURCE: source/paper.txt#L1562_main-goal@L1562-L1563
DISPOSITION: EXCLUDED
REASON: statement of purpose of the section (exposition); the content is Prop 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1577:more-busemann
KIND: claim
SOURCE: source/paper.txt#L1577_more-busemann@L1577-L1577
DISPOSITION: EXCLUDED
REASON: "we first need to introduce some additional Busemann functions": transition sentence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1597:recall-paths
KIND: claim
SOURCE: source/paper.txt#L1597_recall-paths@L1597-L1600
DISPOSITION: EXCLUDED
REASON: recall of beta_0^R, beta_0^L and the labelling x_k: owned by slice A (def:1.1#paths, def:1.4#xk)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1600:X-along-xk
KIND: claim
SOURCE: source/paper.txt#L1600_X-along-xk@L1600-L1604
DISPOSITION: NODE def:4.1#X-busemann-along
REASON: "From Proposition 1.5 we know X is the Busemann function along {x_k}; in particular X restricted to Z>=0 along lambda_0 union beta_0^R": bridge with SOURCE_GAP S1 P10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1605:paths-yz
KIND: definition
SOURCE: source/paper.txt#L1605_paths-yz@L1605-L1612
DISPOSITION: NODE def:4.1#paths-yz
REASON: definition of beta_0^V, beta_{-1}^V and the labelled vertices y_k, z_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1655:Y1-part
KIND: claim
SOURCE: source/paper.txt#L1655_Y1-part@L1655-L1658
DISPOSITION: NODE prop:4.2.exists_z, prop:4.2.law_z
REASON: second half of Prop 4.2: existence of Y_{-1} and Y_{-1} =d Y
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1661:H-restated
KIND: display
SOURCE: source/paper.txt#L1661_H-restated@L1661-L1675
DISPOSITION: NODE eq:4.1, eq:4.2, def:charFunH
REASON: restatement of H as sum_{k<=-1} h(k)e^{-itk} = sum_{k>=1} h(-k)e^{itk} (LDP) and sum_{k>=-1} h(k)e^{itk} (SDP), h(k) = P(Y(1)-Y(0)=k)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1709:walk-Z
KIND: definition
SOURCE: source/paper.txt#L1709_walk-Z@L1709-L1712
DISPOSITION: NODE def:4.3#walk
REASON: the KMSW encoding walk Z of (M_{0,inf},lambda_0), a random walk with i.i.d. increments of law nu
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1725:p45-step1
KIND: proof-region
SOURCE: source/paper.txt#L1725_p45-step1@L1725-L1739
DISPOSITION: NODE prop:4.5#last-jump
REASON: Step 1 of the proof of Prop 4.5 with its two-line display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1741:p45-step2
KIND: proof-region
SOURCE: source/paper.txt#L1741_p45-step2@L1741-L1816
DISPOSITION: NODE prop:4.5#reversal
REASON: Step 2: time-space reversal, W-bar, the displays (Z-bar increments, P(E)=nu(-i,j) S_{i-k}) and the definition of S_{i-k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1818:p45-step3
KIND: proof-region
SOURCE: source/paper.txt#L1818_p45-step3@L1818-L1833
DISPOSITION: NODE prop:4.5#visits
REASON: Step 3: S_{i-k} as the expected number of visits before tau_{i-k+1}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1834:p45-step4
KIND: proof-region
SOURCE: source/paper.txt#L1834_p45-step4@L1834-L1843
DISPOSITION: NODE prop:4.5#skip-free, prop:4.5#as-finite, ext:standard-strong-markov
REASON: Step 4: S_{i-k} = S_0 by upward skip-freeness and the strong Markov property (S1 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1845:p45-step5
KIND: proof-region
SOURCE: source/paper.txt#L1845_p45-step5@L1845-L1868
DISPOSITION: NODE prop:4.5#constant, prop:4.5#as-finite
REASON: Step 5: determination of S_0 = 1/nu(1,-1) from sum P(E)=1 and E[L]=0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1870:z-labelling-recall
KIND: claim
SOURCE: source/paper.txt#L1870_z-labelling-recall@L1870-L1872
DISPOSITION: EXCLUDED
REASON: recall of the labelling z_k of beta_{-1}^V: covered by def:4.1#paths-yz (this item is a repetition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1886:p46-laws
KIND: display
SOURCE: source/paper.txt#L1886_p46-laws@L1886-L1902
DISPOSITION: NODE prop:4.6
REASON: the three conditional laws and the independence-of-all-events clause in the statement of Prop 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1912:p46-J-index
KIND: proof-region
SOURCE: source/paper.txt#L1912_p46-J-index@L1912-L1917
DISPOSITION: NODE prop:4.6#J-index
REASON: definition of the exit index J and J = i+1-k on E^k_ij (S1 G2, G3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1918:p46-submaps
KIND: proof-region
SOURCE: source/paper.txt#L1918_p46-submaps@L1918-L1941
DISPOSITION: NODE prop:4.6#submaps
REASON: P_{y_J} and the five submaps M_I..M_V
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1949:p46-strong-markov
KIND: proof-region
SOURCE: source/paper.txt#L1949_p46-strong-markov@L1949-L1958
DISPOSITION: NODE prop:4.6#strong-markov
REASON: strong Markov property at tau and (M_I,M_II) independent of (M_III,M_IV,M_V) given E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1961:p46-prop47
KIND: proof-region
SOURCE: source/paper.txt#L1961_p46-prop47@L1961-L1967
DISPOSITION: NODE prop:4.6#prop47-application
REASON: application of Prop 4.7 to M_{tau,inf} with k = j+1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1979:p46-geodesic-bullets
KIND: proof-region
SOURCE: source/paper.txt#L1979_p46-geodesic-bullets@L1979-L1994
DISPOSITION: NODE prop:4.6#geo-x0, prop:4.6#geo-xm1, prop:4.6#geo-z1
REASON: the three bullet claims on the location of leftmost XDP geodesics (S1 G4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1996:p46-I-measurable
KIND: proof-region
SOURCE: source/paper.txt#L1996_p46-I-measurable@L1996-L2000
DISPOSITION: NODE prop:4.6#I-measurable
REASON: "Hence, on E^k_ij" the three increments are measurable with respect to the stated submaps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2011:p46-laws
KIND: proof-region
SOURCE: source/paper.txt#L2011_p46-laws@L2011-L2023
DISPOSITION: NODE prop:4.6#laws-yz
REASON: second strong Markov argument: conditional law of (I_{y,x-1}, I_{z0,z1}) (S1 G6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2031:p46-joint
KIND: proof-region
SOURCE: source/paper.txt#L2031_p46-joint@L2031-L2032
DISPOSITION: NODE prop:4.6#joint
REASON: combination of (4.12) and (4.13) into conditional joint independence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2034:p46-E-measurable
KIND: proof-region
SOURCE: source/paper.txt#L2034_p46-E-measurable@L2034-L2057
DISPOSITION: NODE prop:4.6#E-measurable, prop:4.6#law-x0
REASON: last paragraph: M-hat = M_II union M_IV union M_V, E measurable with respect to M-hat prime, application of [BGW26a, Prop 4.1] to the law of I_{x0,y}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2061:p43-setup
KIND: proof-region
SOURCE: source/paper.txt#L2061_p43-setup@L2061-L2080
DISPOSITION: NODE eq:4.14, prop:4.3#setup-M1
REASON: setup of section 4.4: M_{n,inf}, labelling of M_{1,inf}, X^1, Y^1, Y^1_{-1} with the same laws
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2082:p43-start
KIND: proof-region
SOURCE: source/paper.txt#L2082_p43-start@L2082-L2092
DISPOSITION: NODE eq:4.15, prop:4.3#GH-identity
REASON: start of the proof of Prop 4.3: XDP = SDP, X(1)-Y(1) and its characteristic function, strategy of recomputation by conditioning on the first step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2140:p43-case1-setup
KIND: proof-region
SOURCE: source/paper.txt#L2140_p43-case1-setup@L2140-L2153
DISPOSITION: NODE prop:4.3#case1-setup
REASON: Case 1: eta = 1 + tau^1 and the events E-tilde^0_ij, E-tilde^{<0}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2155:p43-prop45
KIND: proof-region
SOURCE: source/paper.txt#L2155_p43-prop45@L2155-L2162
DISPOSITION: NODE eq:4.17
REASON: application of Prop 4.5 to the shifted walk with k=1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2166:p43-case1-decomp
KIND: proof-region
SOURCE: source/paper.txt#L2166_p43-case1-decomp@L2166-L2186
DISPOSITION: NODE eq:4.18
REASON: identification x_1 = x^1_0, y_1 = z^1_1 and the decomposition (4.18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2186:p43-prop46
KIND: proof-region
SOURCE: source/paper.txt#L2186_p43-prop46@L2186-L2209
DISPOSITION: NODE eq:4.19
REASON: application of Prop 4.6 and independence of increments of Y^1; the displays for the law of X(1)-Y(1) and (4.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2205:eq4.19
KIND: display
SOURCE: source/paper.txt#L2205_eq4_19@L2205-L2209
DISPOSITION: NODE eq:4.19
REASON: display (4.19) (missing from the mechanical inventory)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2211:p43-Eless
KIND: proof-region
SOURCE: source/paper.txt#L2211_p43-Eless@L2211-L2218
DISPOSITION: NODE prop:4.3#case1-Eless
REASON: Case 1 on E-tilde^{<0}: x_1 = y_1, X(1)-Y(1) = 0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2220:p43-case1-assemble
KIND: proof-region
SOURCE: source/paper.txt#L2220_p43-case1-assemble@L2220-L2237
DISPOSITION: NODE eq:4.20
REASON: assembly of the Case 1 law (4.20) from (4.17)-(4.19) and the complement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2239:p43-case2
KIND: proof-region
SOURCE: source/paper.txt#L2239_p43-case2@L2239-L2248
DISPOSITION: NODE eq:4.21
REASON: Case 2 paragraph
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2250:p43-case3
KIND: proof-region
SOURCE: source/paper.txt#L2250_p43-case3@L2250-L2257
DISPOSITION: NODE eq:4.22
REASON: Case 3 paragraph
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2261:p43-combine
KIND: display
SOURCE: source/paper.txt#L2261_p43-combine@L2261-L2288
DISPOSITION: NODE prop:4.3#combine
REASON: combination of the three cases (unlabeled display chain)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2289:p43-unexpected
KIND: claim
SOURCE: source/paper.txt#L2289_p43-unexpected@L2289-L2291
DISPOSITION: EXCLUDED
REASON: parenthetical remark that the terms combine unexpectedly and without a priori explanation: commentary, no mathematical content beyond the combination (recorded in the NOTE of prop:4.3#combine)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2291:p43-cf
KIND: display
SOURCE: source/paper.txt#L2291_p43-cf@L2291-L2299
DISPOSITION: NODE prop:4.3#cf-identity
REASON: multiplication by e^{itk} and summation over k: characteristic function identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2300:p43-GH
KIND: display
SOURCE: source/paper.txt#L2300_p43-GH@L2300-L2310
DISPOSITION: NODE prop:4.3#GH-identity
REASON: G conj(H) = sum nu(-i,j) G^{j+1} conj(H)^{i+1} + nu(1,-1) using (4.14), Prop 1.7 and Prop 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2311:p43-r-divide
KIND: proof-region
SOURCE: source/paper.txt#L2311_p43-r-divide@L2311-L2312
DISPOSITION: NODE prop:4.3#r-choice, prop:4.3#divide
REASON: choice of r by continuity and division by G conj(H)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2314:cor48-intro
KIND: claim
SOURCE: source/paper.txt#L2314_cor48-intro@L2314-L2314
DISPOSITION: NODE cor:4.8
REASON: sentence announcing Cor 4.8 as a fact used in Sections 5.4 and 6.3: consumers are in slices C and D
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2315:cor48-AB
KIND: display
SOURCE: source/paper.txt#L2315_cor48-AB@L2315-L2321
DISPOSITION: NODE cor:4.8#AB-structure
REASON: definition of the integer-valued random variables A and B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L2341:cor48-law
KIND: proof-region
SOURCE: source/paper.txt#L2341_cor48-law@L2341-L2348
DISPOSITION: NODE cor:4.8#conditional-law, cor:4.8#AB-structure
REASON: application of Prop 4.6 and the conclusion using Y(0) = X(0) = 0 (L2348)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

## Report

**Source ranges read.** paper.txt L1553-L2373 in full (Section 4), with L1066-L1075 and L1100-L1112 (the (2.1)/(2.4) definitions of G, H behind `def:charFunG/H`). Formulas checked in `source/universality.pdf` pp. 26-38 (transcript agrees except for the dropped conjugate bars of (4.5), (4.6), (4.15), ERRATA E-4; the PDF carries conj(G) in (4.5), conj(H) in (4.6) and (4.15)). Secondary: `source/busemann.txt` only to identify the cited items (Prop 1.8 L445-L487, Prop 3.7 L1610, Prop 4.1 L2172, Lemma 4.5 L2409); BG25 is cited in this slice only inside the excluded Remark 4.4. Also read: ERRATA.md, EXTRACTION_SPEC.md, INVENTORY.md (slice B), `review/source-audit/S1.md` (section 1.4 findings G1-G12, P-4.1, P-4.2, P6-P8, T1, T3, T4, Q3, Q5), the full `graph/packets/slice-A.md` node list (reused IDs, plus the blocks of eq:1.6, eq:3.x, def:3.x, def:1.4*, prop:1.5, prop:1.7.*, ext:bgw26a-prop4.1, lem4.4, thm1.6/1.7), and the statement parts of the 18 frozen declaration files owned by B.

**Counts.** 81 nodes: 18 frozen anchors (14 `theorem`: `prop:4.2.exists_y`, `.exists_z`, `.i`, `.ii`, `.iii`, `.iv`, `.v`, `.law_z`, `prop:4.3.ldp`, `prop:4.3.sdp`, `prop:4.5`, `prop:4.6`, `prop:4.7`, `cor:4.8`; 4 `definition`: `def:charFunG`, `def:charFunH`, `def:tauNeg`, `def:EEvent`), 4 externals, 10 route nodes, 17 displays, 23 steps, 3 applications, 3 claims, and the remaining 3 unfrozen definitions (`def:4.1`, `def:4.1#paths-yz`, `def:4.3#walk`). 345 `EDGE` lines (335 DEPS entries plus 10 ROUTES entries). Coverage: 95 `ITEM` records = 50 inventory items of slice B plus 45 added `inv:Lnnn:slug` items; 77 map to nodes, 18 are EXCLUDED (11 inventory items: headings, Figures 4 and 6, Remarks 4.4 and 4.9 with their citations; 7 added items: footnote 16, scoping and transition sentences, recalls, the "unexpected combination" remark). Every own node is named by at least one coverage item and reachable from one of the 14 theorem roots (checked mechanically with a throwaway script outside the project; no cycles; every DEPS/ROUTES entry has exactly one EDGE line).

**Cross-slice edges (canonical IDs not owned here, all owned by slice A).** `asm:*` is reached only through `eq:1.6`. Used: `eq:1.6`, `eq:1.7#centered`, `eq:1.7#sigma-pos`, `eq:3.4`, `def:1.1#paths`, `def:1.4`, `def:1.4#xk`, `def:1.4#kmsw-explored`, `def:3.2`, `def:3.3`, `rem:3.4`, `prop:1.5`, `prop:1.7.i`, `prop:1.7.ii`, `prop:1.7.iii`, `ext:bgw26a-lem2.13`, `ext:bgw26a-lem4.4`, `ext:bgw26a-prop2.11`, `ext:bgw26a-prop4.1`. No edge to slices C-E IDs. Inbound expectations (satisfied here): A's `def:charFunG`, `def:charFunH`, `prop:4.2.iii`, `prop:4.2.exists_y`. Folded display IDs other slices may cite: `eq:4.3`, `eq:4.4` live inside `def:4.1`; `eq:4.5` = conclusion of `prop:4.3.ldp`; `eq:4.6` = conclusion of `prop:4.3.sdp`; `eq:4.7` = `def:tauNeg`; `eq:4.8` = `def:EEvent` (the merger should alias them). Consumers elsewhere should cite `cor:4.8`, `prop:4.3.*`, `prop:4.5`, `prop:4.2.*`.

**Alternate routes (10 route nodes, all AUTO-10, `KIND: route`, each cited in NOTE).** `prop:4.5#route-paper` / `#route-x`; `prop:4.6#route-paper` / `#route-x`; `prop:4.3.ldp#route-paper` / `#route-x` and `prop:4.3.sdp#route-paper` / `#route-x` (the two XDP halves share the XDP-generic proof nodes `prop:4.3#*`, `eq:4.14`-`eq:4.22`); `cor:4.8#route-paper` / `#route-x`. Route-X nodes carry only top-level inputs (walk-side tools, Props 4.5/4.6/4.7, [BGW26a] leaves, Busemann inputs), with `PROOF_SOURCE: -`.

**SOURCE_GAP nodes (15).** `def:4.1#X-busemann-along` (S1 P10), `prop:4.5#as-finite` (G1a-c), `prop:4.5#skip-free` (G1), `prop:4.6#J-index` (G2, G3), `eq:4.10` (G5a, G6, T3), `prop:4.6#geo-x0`, `#geo-xm1`, `#geo-z1`, `#I-measurable` (G4, the largest gap), `prop:4.6#laws-yz` (G6), `prop:4.6#E-measurable` (G2, G5d), `eq:4.18` (P8, G7ii, G8), `prop:4.3#case1-Eless`, `eq:4.21`, `eq:4.22` (G7ii, P8). Smaller bridges recorded in NOTE only: G12 (`eq:4.16`), G7(i) (`prop:4.3#case1-setup`), G7(iv) (`eq:4.20`), G5(b),(c) (`prop:4.6#prop47-application`, `eq:4.11`), P-4.2 (`cor:4.8#AB-structure`).

**New `ext:` IDs (4).** `ext:bgw26a-prop1.8`, `ext:bgw26a-prop3.7`, `ext:bgw26a-lem4.5`, `ext:standard-strong-markov` (explicitly invoked at L1836, L1949, L2011). `ext:bgw26a-prop4.1`, `-lem4.4`, `-lem2.13`, `-prop2.11` are slice A's.

**Uncertainty list.**
1. Route X is modelled by inputs only, as instructed; since the design documents were not read, the edge sets of the five `#route-x` nodes are my best reading of "top-level inputs visible in the paper" and the merger should reconcile them against the design (in particular for Prop 4.5 the paper proof is already walk-only, so `prop:4.5#route-x` repeats the paper inputs, and `cor:4.8#route-x` reuses the Prop 4.6 Route-X inputs instead of depending on `prop:4.6`).
2. Prop 4.3 modelling: two anchors share XDP-generic step nodes (written for SDP as in the paper; LDP differs by the sign convention, with the E-4/S1 P6 caveat that the printed (4.5) corresponds to multiplying by e^{+itk}); `eq:4.15` records both conjugation patterns. If the reviewer wants separate LDP/SDP steps, the nodes `eq:4.15`, `prop:4.3#GH-identity`, `prop:4.3#divide` are the ones to split.
3. `eq:4.1`/`eq:4.2` depend on `prop:1.7.iii`/`prop:4.2.iii` (support, identifying the paper sum with the frozen integral definitions) and are DEPS of `prop:4.3.*` (statement-level); `def:charFunG` depends on `prop:1.5` and `def:charFunH` on `prop:4.2.exists_y` (topology only).
4. Statement-level edges: every root about X, Y, Y_{-1} depends on `prop:1.5` / `prop:4.2.exists_*` although the frozen statements take them as hypotheses (as in slice A, say if they should be dropped). `prop:4.6` depends on `prop:4.5` for the premise "so that P(E)>0".
5. Footnote 16 (L1555-L1556) is attached to Lemma 3.5 (slice A) although it lies in B's line range: item `inv:L1555:footnote16` is EXCLUDED here, A cites it in a NOTE. Footnote 17 (L2392) sits in the excluded Remark 4.9 and slice C's range.
6. Leftmost XDP geodesics and XDP distances (Defs 1.1-1.2, in the R2-excluded overview) have no node (same as slice A uncertainty 3); non-crossing of leftmost geodesics is not a cited lemma in the paper, so it is absorbed into the SOURCE_GAP nodes `prop:4.6#geo-*` (with `ext:bgw26a-lem4.4` as the nearest leaf).
7. `def:4.3#walk` (the sentence "Z is a random walk with i.i.d. increments of law nu") is a node because Section 4 treats the walk as given; it depends on A's `def:1.4#kmsw-explored`, `def:3.3`, `eq:1.6`, `ext:bgw26a-prop2.11`.
8. The anchor-table locator for `def:charFunG/H` is L1066-L1075 (slice A's range); I kept it and added (4.1)/(4.2) as separate display nodes.
9. The frozen files of the four re-export-style anchors I opened (`prop_4_2_*`, `prop_4_7`) contain a one-line `by exact` proof inside the same file; I read only the statements and did not interpret or record the bodies.

**Confirmations.** No Lean evidence was sought: only the statements in the 18 frozen files of slice B (`Frozen/Anchors/prop_4_2_*`, `prop_4_3_{ldp,sdp}`, `prop_4_5`, `prop_4_6`, `prop_4_7`, `cor_4_8`; `Frozen/Defs/charFunG`, `charFunH`, `tauNeg`, `EEvent`) were read; nothing under `Internal/`, `Infrastructure/`, `.lake/`, `review/plans/`, `review/approvals/`, `tools/ref/`, no `STATUS.md`, no axioms or proof status. No anchor ABI was edited or inferred: all `FROZEN_*` fields and contract IDs/versions were copied programmatically from `graph/anchor-table.md`. The only project file written is `graph/packets/slice-B.md` (scratch scripts lived in the session scratchpad); `slice-C.md` and every other file are untouched; no commit, no Lean run, no subagents.
