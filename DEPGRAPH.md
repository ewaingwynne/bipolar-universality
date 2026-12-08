# Proof dependency database: Universality of directed distances in bipolar-oriented planar maps

GRAPH_VERSION: 4
ROOTS: thm:1.6.ldp, thm:1.6.sdp, prop:1.5, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:1.7.iv, thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, def:1.10.wd, def:1.10.prob, cor:1.11, cor:1.12, cor:1.13, prop:1.14, ex:1.4.triangulation, ex:1.4.baxter, ex:1.4.kangulation, ex:1.4.schnyder, ex:1.4.strong_baxter, ex:1.4.poset_edges, ex:1.4.poset_vertices, prop:2.1, prop:2.3, lem:3.5, prop:4.2.exists_y, prop:4.2.exists_z, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.iv, prop:4.2.v, prop:4.2.law_z, prop:4.3.ldp, prop:4.3.sdp, prop:4.5, prop:4.6, prop:4.7, cor:4.8, prop:5.7.a, prop:5.7.b, lem:7.1.integrable, def:7.2.wd, def:7.2.prob, cor:7.3, lem:8.1, lem:8.2
CORPUS: source/paper.txt sha256:692e4fe425914bf435140999ca28b4d0d6735c56a8d9fe089f3641fbb4a52d49; secondary source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt (hash in source/SHA256SUMS); re-route record (PROOF_SOURCE of the AUTO-10 route-x nodes) review/plans/funceq-design.md sha256:3ad05081adf53e74f4409e73db447c7dc17e4232b363d51ac9c50d4dbbe44309
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R4, AUTO-1-AUTO-14, errata E-1-E-4, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:weights, asm:weights0
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); companion-paper results are ext:bgw26a-* leaves; adopted re-routes are KIND route alternatives beside the source's route; routine facts below the step threshold are not nodes
FROZEN_ANCHORS: thm:1.6.ldp, thm:1.6.sdp, prop:1.5, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:1.7.iv, thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered, def:1.10.wd, def:1.10.prob, cor:1.11, cor:1.12, cor:1.13, prop:1.14, ex:1.4.triangulation, ex:1.4.baxter, ex:1.4.kangulation, ex:1.4.schnyder, ex:1.4.strong_baxter, ex:1.4.poset_edges, ex:1.4.poset_vertices, prop:2.1, prop:2.3, lem:3.5, prop:4.2.exists_y, prop:4.2.exists_z, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.iv, prop:4.2.v, prop:4.2.law_z, prop:4.3.ldp, prop:4.3.sdp, prop:4.5, prop:4.6, prop:4.7, cor:4.8, prop:5.7.a, prop:5.7.b, lem:7.1.integrable, def:7.2.wd, def:7.2.prob, cor:7.3, lem:8.1, lem:8.2, def:rhoOfGamma, def:gammaOf, def:dL, def:dS, def:skL, def:skS, def:stableExponent, def:LevyPartitionLaw, def:IsStrictStableLaw, def:IsNegStableSubordinatorLaw, def:IsSpectrallyPositiveStableLaw, def:busemannScalingPath, def:laplacePsi, def:laplacePhi, def:FacesIn, def:weightRepJ, def:MRight, def:leftTiltedMass, def:leftTiltedTotal, def:leftTiltedLaw, def:StageVtx, def:instQuiverStageVtx, def:IsLowerBdyVtx, def:IsUpperBdyVtx, def:HasOutEdge, def:HasInEdge, def:IsLRHeadVtx, def:IsRightBdyVtx, def:DiagWeights, def:DiagWeights.c, def:DiagWeights.nuMass, def:DiagWeights.nu, def:DiagWeights.lawZ, def:DiagWeights.sigmaL, def:diamL, def:diamS, def:maxDrawup, def:charFunG, def:charFunH, def:tauNeg, def:EEvent, def:halfDiskOpen, def:halfDiskPunctured, def:drawupMax, def:MRightMarked, def:uJump, def:uTiltedMass, def:uTiltedTotal, def:uTiltedLaw
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:de5a46be505c7cd8200cfafa0712b40fa45ad4fd439c34c54b85e872176318e6
WRITER: orchestrator/opus-5.5/session-87d54917
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive. `ROUTES` lists alternative `KIND: route`
nodes; one route is sufficient. Lean fields are initialized planning metadata and are not evaluated here. Node schema:
see `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.
NODE: asm:weights
KIND: assumption
TITLE: Standing weights Omega with (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#asm-weights@L233-L249
PROOF_SOURCE: -
CONTRACT_ID: A.asm_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} >= 0 for all (a,b) in Z_{>=1}^2 (1.1); exists eta in (0,1) with sum_{a,b>=1} (a^{2+eta}+b^{2+eta}) omega_{a,b} < infinity (1.3); sum_{a,b} (a-1) omega_{a,b} = sum_{a,b} (b-1) omega_{a,b} = 1 (1.4); exists a != b with omega_{a,b} != 0 (1.5)
SOURCE_QUANTIFIERS: Omega fixed once and for all for the rest of the paper; eta fixed with Omega
SOURCE_CONCLUSION: standing assumption (no conclusion)
CONSTANT_SCOPE: Omega, eta global constants; every later constant may depend on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standing assumption (spec section 4). The sealed structure BipolarBusemann.Weights packages exactly (1.1),(1.3),(1.4),(1.5). Also the hypothesis of Def 1.3 only requires (1.1); (1.3)-(1.5) are imposed from L233 on.

NODE: asm:weights0
KIND: assumption
TITLE: Standing weights Omega^0 of Section 1.5 (gamma = 0)
STATEMENT_SOURCE: source/paper.txt#sec-1.5-omega0@L879-L884
PROOF_SOURCE: -
CONTRACT_ID: A.asm_weights0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 = (omega^0_{a,b}) satisfies (1.3) and (1.4); omega^0_{a,b} != 0 implies a = b (so (1.5) fails)
SOURCE_QUANTIFIERS: Omega^0 fixed for Section 1.5 and Section 8
SOURCE_CONCLUSION: standing assumption (no conclusion)
CONSTANT_SCOPE: Omega^0 global constants for Section 1.5 and Section 8
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standing assumption (spec section 4). Frozen DiagWeights packages it (see def:DiagWeights).

NODE: def:1.3
KIND: definition
TITLE: Random Omega-weighted bipolar-oriented planar map M_n of size n (with eqs (1.1), (1.2))
STATEMENT_SOURCE: source/paper.txt#def-1.3@L210-L231
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z_{>=1}; M_{n,l,r} = set of bipolar-oriented planar maps with n edges, l left boundary edges, r right boundary edges, assumed non-empty; weights omega_{a,b} >= 0 (1.1); f_{a,b}(m) = number of non-external faces of type (a,b); product of omega^f positive for at least one m (footnote 3)
SOURCE_QUANTIFIERS: n, l, r fixed; m ranges over M_{n,l,r}
SOURCE_CONCLUSION: P(M_n = m) = prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)} / C_{n,l,r} for m in M_{n,l,r}, 0 otherwise (1.2), C_{n,l,r} > 0 a normalizing constant
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Faces of type (a,b): left boundary path has a edges, right has b (L203-208, inline definition, covered here). Footnote 3 positivity assumption and the remark that (1.2) is well defined 'thanks to Lemma 3.5' (L264) are recorded here: well-definedness is elementary (finite non-empty set, positive total weight); the remark's use of lem:3.5 is not modelled as an edge because no root consumes it. No frozen anchor.

NODE: def:1.1#infinite-map
KIND: definition
TITLE: Infinite Omega-weighted bipolar-oriented planar map (M_{-inf,inf}, lambda_0)
STATEMENT_SOURCE: source/paper.txt#infinite-map@L298-L302
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_1_infinite_map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies the standing assumptions; Z bi-infinite walk with iid steps in I of law nu (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M_{-inf,inf}, lambda_0) is an infinite bipolar-oriented planar map with directed root edge lambda_0, no source or sink (source at -inf, sink at +inf), the directed Benjamini-Schramm local limit of random Omega-weighted maps of size n rooted at a uniform edge; realized by the bi-infinite KMSW procedure applied to Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-prop2.11, rem:3.4, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop2.11 | source/paper.txt#infinite-map@L300-L302 | local-limit identification with the bi-infinite KMSW map is cited as [BGW26a, Proposition 2.11] (L302)
EDGE: rem:3.4 | source/paper.txt#infinite-map@L619-L624 | bi-infinite KMSW procedure m_{-inf,inf} used to realize the infinite map (see also L619-620)
EDGE: eq:1.6 | source/paper.txt#infinite-map@L620-L624 | step law nu of the encoding walk Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper defines the map as a local limit and, in L616-624, as the KMSW image of the bi-infinite walk Z with iid steps of law nu; the identification is [BGW26a, Prop 2.11]. The frozen model uses the second description only.

NODE: def:1.1#paths
KIND: definition
TITLE: Leftmost/rightmost directed paths and the paths beta_0^L, beta_0^R
STATEMENT_SOURCE: source/paper.txt#leftmost-paths@L303-L324
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_1_paths
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v a vertex of M_{-inf,inf}; edges at v in cyclic order consist of one group of incoming edges followed by one group of outgoing edges
SOURCE_QUANTIFIERS: v ranges over vertices; beta_0^R from the terminal vertex of lambda_0 to infinity; beta_0^L from -infinity to the initial vertex of lambda_0
SOURCE_CONCLUSION: the leftmost directed path beta from v to infinity (repeatedly the leftmost outgoing edge), the rightmost directed path, and (by reversing orientation) leftmost/rightmost paths from -infinity to v are defined; beta_0^R = rightmost path from the terminal vertex of lambda_0, beta_0^L = leftmost path from -infinity to the initial vertex of lambda_0; beta_0^L + lambda_0 + beta_0^R is an infinite directed simple path (acyclic orientation)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:kmsw19-sec1.2, def:1.1#infinite-map
ROUTES: -
ROUTE_FOR: -
EDGE: ext:kmsw19-sec1.2 | source/paper.txt#leftmost-paths@L304-L306 | cyclic-order structure of edges at a vertex ([KMSW19, Section 1.2]) makes the leftmost outgoing edge well defined
EDGE: def:1.1#infinite-map | source/paper.txt#leftmost-paths@L298-L302 | paths live in the infinite map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Terminology 'northwest path' ([KMSW19]) is attribution only. Also records the left/right conventions of L201-208.

NODE: def:1.4
KIND: definition
TITLE: Rooted submap (M_{0,inf}, lambda_0) of M_{-inf,inf} (to the left of beta_0^R + lambda_0 + beta_0^L)
STATEMENT_SOURCE: source/paper.txt#def-1.4@L326-L337
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{-inf,inf}, lambda_0), beta_0^L, beta_0^R as in L321-324
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M_{0,inf} = rooted submap consisting of the vertices, edges and faces of M_{-inf,inf} lying to the left of beta_0^R + lambda_0 + beta_0^L; all vertices on the path, lambda_0 and the edges of beta_0^R are in M_{0,inf}, edges of beta_0^L are missing edges; hence an infinite acyclically oriented map with missing boundary edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.1#paths, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1#paths | source/paper.txt#def-1.4@L321-L328 | uses beta_0^R, beta_0^L
EDGE: def:3.1 | source/paper.txt#def-1.4@L337-L338 | 'missing boundary edges' per Definition 3.1 (footnote 5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 1 illustrates and is excluded.

NODE: def:1.4#kmsw-explored
KIND: application
TITLE: M_{0,inf} is the submap of M_{-inf,inf} explored by the KMSW procedure after time 0
STATEMENT_SOURCE: source/paper.txt#m0inf-kmsw@L368-L370
PROOF_SOURCE: source/paper.txt#m0inf-kmsw@L368-L370
CONTRACT_ID: A.def_1_4_kmsw_explored
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z bi-infinite walk with iid steps of law nu; M_{-inf,inf} its bi-infinite KMSW map
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: M_{0,inf} of Definition 1.4 coincides with the map m_{0,inf} built from Z restricted to [0,inf) by the KMSW procedure (Remark 3.4) with the same root edge
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.13, def:1.4, rem:3.4
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.13 | source/paper.txt#m0inf-kmsw@L368-L370 | the identification is [BGW26a, Lemma 2.13]
EDGE: def:1.4 | source/paper.txt#m0inf-kmsw@L368-L369 | M_{0,inf} (left side of the identification) is the map of Definition 1.4
EDGE: rem:3.4 | source/paper.txt#m0inf-kmsw@L368-L369 | the map explored by the KMSW procedure after time 0 is m_{0,inf} of Remark 3.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Bridge justifying the KMSW-based model of M_{0,inf}, x_k, boundary notions used by every frozen statement (S1 Q3). Stated in the paper as the reason M_{0,inf} is natural; proof is the citation.

NODE: def:1.4#xk
KIND: definition
TITLE: Boundary vertices {x_k} of M_{0,inf} having an outgoing edge, enumerated from west to east
STATEMENT_SOURCE: source/paper.txt#xk-enumeration@L371-L378
PROOF_SOURCE: -
CONTRACT_ID: A.def_1_4_xk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,inf} as in Def 1.4; steps (-x,y) with x >= 2 may leave vertices of beta_0^L without outgoing edge
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: {x_k}_{k in Z} = vertices on the boundary of M_{0,inf} that have an outgoing edge, in directed order, with lambda_0 from x_0 to x_1; there is a directed path from every x_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.4
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.4 | source/paper.txt#xk-enumeration@L375-L376 | boundary of M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: L371-374 (why not all boundary vertices have an outgoing edge) folded in.

NODE: eq:1.6
KIND: display
TITLE: Step law nu on I (eq 1.6) and constant c
STATEMENT_SOURCE: source/paper.txt#eq-1.6@L250-L264
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.4) (standing)
SOURCE_QUANTIFIERS: x, y in Z_{>=0} or x = y = -1; I = {(1,-1)} union {(-x,y): x,y in Z_{>=0}}
SOURCE_CONCLUSION: nu(-x,y) = c * omega_{y+1,x+1} for x,y >= 0, nu(1,-1) = c, with c = (1 + sum_{a,b} omega_{a,b})^{-1} < infinity (so nu is a probability distribution on I); centering and the (2+eta)-moment bounds are the claims eq:1.7#centered, eq:1.7#sigma-pos, eq:1.8, not part of this node
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-1.6@L250-L264 | c < infinity from (1.3) and the centering of nu from (1.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Also gives 'In particular, thanks to Lemma 3.5, (1.2) is well defined' (L264, see def:1.3). The Lean model uses Weights.nuMass for nu(1,-1)=nuMass east and nu(-x,y)=nuMass(face x y). Probability-measure property (total mass c(1+sum omega)=1) is immediate and not a separate node.

NODE: eq:1.7#centered
KIND: step
TITLE: E[L] = E[R] = 0 for (L,R) ~ nu
STATEMENT_SOURCE: source/paper.txt#eq-1.7-centered@L267-L270
PROOF_SOURCE: source/paper.txt#eq-1.7-centered@L267-L270
CONTRACT_ID: A.eq_1_7_centered
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu of (1.6); (1.3), (1.4)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[L] = c - c sum (b-1) omega_{a,b} = 0 and E[R] = -c + c sum (a-1) omega_{a,b} = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-1.7-centered@L250-L254 | (1.4) gives the two centering identities; (1.3) gives absolute convergence
EDGE: eq:1.6 | source/paper.txt#eq-1.7-centered@L259-L262 | mass of nu computed from (1.6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 G13(b). The paper asserts the centering as a consequence of (1.3)-(1.4) ('ensure that there exists a centered probability distribution') without computation.

NODE: eq:1.8
KIND: display
TITLE: (2+eta)-moments of the marginals of nu (eq 1.8)
STATEMENT_SOURCE: source/paper.txt#eq-1.8@L250-L272
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu of (1.6); eta from (1.3)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[abs(L)^{2+eta}] < infinity and E[abs(R)^{2+eta}] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-1.8@L250-L254 | (1.3) bounds the moments (S1 G13(c))
EDGE: eq:1.6 | source/paper.txt#eq-1.8@L259-L262 | law of (L,R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 G13(c).

NODE: eq:1.7#sigma-pos
KIND: step
TITLE: 0 < sigma_L, sigma_R < infinity
STATEMENT_SOURCE: source/paper.txt#eq-1.7-sigma@L267-L270
PROOF_SOURCE: source/paper.txt#eq-1.7-sigma@L267-L270
CONTRACT_ID: A.eq_1_7_sigma_pos
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu; L, R centered with finite (2+eta)-moments
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: 0 < Var(L), Var(R) < infinity, so sigma_L = sqrt(Var L), sigma_R = sqrt(Var R) are well defined and positive
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.8, eq:1.7#centered, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.8 | source/paper.txt#eq-1.7-sigma@L267-L272 | finiteness of the variances from the (2+eta)-moments
EDGE: eq:1.7#centered | source/paper.txt#eq-1.7-sigma@L267-L269 | L, R centered, so variance = second moment
EDGE: eq:1.6 | source/paper.txt#eq-1.7-sigma@L259-L262 | L takes the value 1 with probability c > 0 and has mean 0, hence is not a.s. constant (same for R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G13(d). Positivity of sigma_L, sigma_R is asserted ('0 < sqrt(Var L)') with no argument; the argument is that nu has mass c on (1,-1) and mean 0.

NODE: eq:1.7
KIND: display
TITLE: sigma_L, sigma_R and centering (eq 1.7)
STATEMENT_SOURCE: source/paper.txt#eq-1.7@L267-L270
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu of (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[L] = E[R] = 0, 0 < sqrt(Var L) =: sigma_L < infinity, 0 < sqrt(Var R) =: sigma_R < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.7#centered, eq:1.7#sigma-pos
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.7#centered | source/paper.txt#eq-1.7@L267-L269 | first claim of (1.7)
EDGE: eq:1.7#sigma-pos | source/paper.txt#eq-1.7@L267-L270 | second claim of (1.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID for sigma_L, sigma_R used in (1.17), (1.21), (2.3), (2.7), (2.9), Section 5-6.

NODE: eq:1.9#rho-range
KIND: step
TITLE: Cov(L,R) = rho sigma_L sigma_R with rho in (-1,0) (uses (1.5))
STATEMENT_SOURCE: source/paper.txt#eq-1.9-range@L273-L284
PROOF_SOURCE: source/paper.txt#eq-1.9-range@L273-L284
CONTRACT_ID: A.eq_1_9_rho_range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu with centered marginals, sigma_L, sigma_R in (0,inf); omega_{a,b} != 0 for some a != b (1.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the correlation rho = Cov(L,R)/(sigma_L sigma_R) lies in the open interval (-1,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.7, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#eq-1.9-range@L273-L275 | (1.5) gives rho > -1; the mass c at (1,-1) with L*R = -1 gives rho < 0 (S1 G13(e))
EDGE: eq:1.7 | source/paper.txt#eq-1.9-range@L273-L275 | sigma_L, sigma_R
EDGE: eq:1.6 | source/paper.txt#eq-1.9-range@L259-L262 | joint law of (L,R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G13(e). The paper says 'thanks to the assumption in (1.5)' only. rho < 0 strictly because E[LR] = -c - c sum (a-1)(b-1) omega < 0; rho > -1 iff R is not a.s. a negative multiple of L iff (1.5) (case rho = -1 is Section 1.5).

NODE: eq:1.9
KIND: display
TITLE: Correlation rho = rho(Omega) in (-1,0) (eq 1.9)
STATEMENT_SOURCE: source/paper.txt#eq-1.9@L273-L275
PROOF_SOURCE: -
CONTRACT_ID: A.eq_1_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R) ~ nu of (1.6); (1.5)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Cov(L,R) = rho sigma_L sigma_R for some rho = rho(Omega) in (-1,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9#rho-range, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9#rho-range | source/paper.txt#eq-1.9@L273-L275 | the interval (-1,0)
EDGE: eq:1.7 | source/paper.txt#eq-1.9@L273-L275 | sigma_L sigma_R normalization
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID for rho(Omega).

NODE: eq:1.10#gamma-exists
KIND: step
TITLE: Existence and uniqueness of gamma in (0,sqrt 2) with rho = -cos(gamma^2 pi/4)
STATEMENT_SOURCE: source/paper.txt#eq-1.10-gamma@L283-L287
PROOF_SOURCE: source/paper.txt#eq-1.10-gamma@L283-L287
CONTRACT_ID: A.eq_1_10_gamma_exists
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho in (-1,0) as in (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is a unique gamma in (0, sqrt 2) with rho = -cos(gamma^2 pi/4) (= gammaOf: gamma = sqrt((4/pi) arccos(-rho)))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, def:rhoOfGamma
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#eq-1.10-gamma@L283-L287 | rho in (-1,0) is the input
EDGE: def:rhoOfGamma | source/paper.txt#eq-1.10-gamma@L285-L287 | gamma -> -cos(gamma^2 pi/4) is a strictly increasing bijection (0,sqrt 2) -> (-1,0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G13(f), T6. The paper says 'we also fix gamma in (0,sqrt 2) so that' (1.10) without noting existence/uniqueness; the PDF prints (0, sqrt 2) (the transcript loses the radical). The case rho = -1, gamma = 0 of Section 1.5 is a convention (S1 T6), see asm:weights0.

NODE: def:rhoOfGamma
KIND: definition
TITLE: rho as a function of gamma: rho(gamma) = -cos(gamma^2 pi/4) (1.10)
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L283-L287
PROOF_SOURCE: -
CONTRACT_ID: paper.rhoOfGamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0, sqrt 2)
SOURCE_QUANTIFIERS: gamma real
SOURCE_CONCLUSION: rho(gamma) = -cos(gamma^2 pi / 4), in (-1,0) for gamma in (0, sqrt 2)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/rhoOfGamma.lean
FROZEN_DECL: BipolarUniversality.rhoOfGamma
FROZEN_ANCHOR_ID: def.rhoOfGamma.v1
FROZEN_ABI_SHA256: 17a75f3b353e12b311f38cd1590c75b6ca62dcfe0c7578a1fc9ae0a49848a6c0
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Used by sk_L, sk_S in (1.13).

NODE: def:gammaOf
KIND: definition
TITLE: The parameter gamma = gamma(Omega) of (1.10)
STATEMENT_SOURCE: source/paper.txt#eq-1.10@L283-L287
PROOF_SOURCE: -
CONTRACT_ID: paper.gammaOf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho = rho(Omega) in (-1,0) from (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma in (0, sqrt 2) with rho = -cos(gamma^2 pi/4); equivalently gamma = sqrt((4/pi) arccos(-rho))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/gammaOf.lean
FROZEN_DECL: BipolarUniversality.gammaOf
FROZEN_ANCHOR_ID: def.gammaOf.v1
FROZEN_ABI_SHA256: 3170b93006acb729c4190e6175f5c1bb22e55a02670edbf06d53405c393a7378
DEPS: eq:1.9, eq:1.10#gamma-exists, def:rhoOfGamma
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#eq-1.10@L283-L287 | rho(Omega)
EDGE: eq:1.10#gamma-exists | source/paper.txt#eq-1.10@L283-L287 | well-definedness: the solution exists and is unique, so gamma is a function of Omega
EDGE: def:rhoOfGamma | source/paper.txt#eq-1.10@L285-L287 | the defining relation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The Lean model uses the explicit inverse formula (S1 G13(f)); the defining relation is the source's.

NODE: def:dL
KIND: definition
TITLE: LDP exponent d_L(gamma) = 2 - gamma^2/2 (1.13)
STATEMENT_SOURCE: source/paper.txt#eq-1.13@L411-L416
PROOF_SOURCE: -
CONTRACT_ID: paper.dL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,sqrt 2)
SOURCE_QUANTIFIERS: gamma real
SOURCE_CONCLUSION: d_L(gamma) = 2 - gamma^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/dL.lean
FROZEN_DECL: BipolarUniversality.dL
FROZEN_ANCHOR_ID: def.dL.v1
FROZEN_ABI_SHA256: 8c2d209a040badaf65893d8346ec522b809ae5e258d0317dc2730db461d7c290
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:dS
KIND: definition
TITLE: SDP exponent d_S(gamma) = 2 + gamma^2/2 (1.13)
STATEMENT_SOURCE: source/paper.txt#eq-1.13@L411-L416
PROOF_SOURCE: -
CONTRACT_ID: paper.dS
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,sqrt 2)
SOURCE_QUANTIFIERS: gamma real
SOURCE_CONCLUSION: d_S(gamma) = 2 + gamma^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/dS.lean
FROZEN_DECL: BipolarUniversality.dS
FROZEN_ANCHOR_ID: def.dS.v1
FROZEN_ABI_SHA256: 86143b122da40f8d991feb15d2844b110bddf7876f334a95c62ebb7cf30d22e6
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:skL
KIND: definition
TITLE: LDP skewness sk_L(gamma) = (1+2 rho)/(1-2 rho) (1.13)
STATEMENT_SOURCE: source/paper.txt#eq-1.13@L411-L416
PROOF_SOURCE: -
CONTRACT_ID: paper.skL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,sqrt 2), rho = -cos(gamma^2 pi/4)
SOURCE_QUANTIFIERS: gamma real
SOURCE_CONCLUSION: sk_L(gamma) = (1 + 2 rho)/(1 - 2 rho)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/skL.lean
FROZEN_DECL: BipolarUniversality.skL
FROZEN_ANCHOR_ID: def.skL.v1
FROZEN_ABI_SHA256: 7b19ac7f332e9e8139d7e3efad9b325ccddac5e26276dfa45f75f3b9adc4fee8
DEPS: def:rhoOfGamma
ROUTES: -
ROUTE_FOR: -
EDGE: def:rhoOfGamma | source/paper.txt#eq-1.13@L414-L416 | rho = rho(gamma) from (1.10)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:skS
KIND: definition
TITLE: SDP skewness sk_S(gamma) = -(1+2 rho)/(1-2 rho) (1.13)
STATEMENT_SOURCE: source/paper.txt#eq-1.13@L411-L416
PROOF_SOURCE: -
CONTRACT_ID: paper.skS
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,sqrt 2), rho = -cos(gamma^2 pi/4)
SOURCE_QUANTIFIERS: gamma real
SOURCE_CONCLUSION: sk_S(gamma) = -(1 + 2 rho)/(1 - 2 rho)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/skS.lean
FROZEN_DECL: BipolarUniversality.skS
FROZEN_ANCHOR_ID: def.skS.v1
FROZEN_ABI_SHA256: 5ad994167bdfdf6b0d7eb01747f54a3459af045631130e21574dff073e82e648
DEPS: def:rhoOfGamma
ROUTES: -
ROUTE_FOR: -
EDGE: def:rhoOfGamma | source/paper.txt#eq-1.13@L414-L416 | rho = rho(gamma) from (1.10)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:stableExponent
KIND: definition
TITLE: Characteristic exponent of a strictly alpha-stable Levy process with scale c and skewness beta
STATEMENT_SOURCE: source/paper.txt#footnote-8@L446-L452
PROOF_SOURCE: -
CONTRACT_ID: paper.stableExponent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (0,2), alpha != 1, c > 0, beta in [-1,1]
SOURCE_QUANTIFIERS: u real
SOURCE_CONCLUSION: Psi(u) = c abs(u)^alpha (1 - i beta tan(pi alpha/2) sign(u)), parametrization in which beta = (C^+ - C^-)/(C^+ + C^-) for Levy measure alpha C^{+/-} abs(x)^{-alpha-1} dx (footnote 8: E[N_u^+(t)]/E[N_u^+(t)+N_u^-(t)] = (1+beta)/2)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/stableExponent.lean
FROZEN_DECL: BipolarUniversality.stableExponent
FROZEN_ANCHOR_ID: def.stableExponent.v1
FROZEN_ABI_SHA256: 08524624b6c3dfb38eb4be6f4730c0571532cf0c4d9e8da67a06fc54562d39fd
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Models footnote 8 and 'strictly stable' of Thm 1.6 (R4 P1 convention).

NODE: def:LevyPartitionLaw
KIND: definition
TITLE: Law of a Levy process with prescribed characteristic exponent
STATEMENT_SOURCE: source/paper.txt#thm-1.6-stable@L417-L426
PROOF_SOURCE: -
CONTRACT_ID: paper.LevyPartitionLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Psi : R -> C a characteristic exponent
SOURCE_QUANTIFIERS: mu a law on cadlag paths started at 0
SOURCE_CONCLUSION: mu is the law of a process with stationary independent increments, E exp(i u (X_t - X_s)) = exp(-(t-s) Psi(u)), described by joint characteristic functions over partitions
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/LevyPartitionLaw.lean
FROZEN_DECL: BipolarUniversality.LevyPartitionLaw
FROZEN_ANCHOR_ID: def.LevyPartitionLaw.v1
FROZEN_ABI_SHA256: 1a819d4c6d7b2cafc9317a60396cc756553e2dd9d88621d281dd867cacafedaf
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (vocabulary for 'stable Levy process' in Thm 1.6).

NODE: def:IsStrictStableLaw
KIND: definition
TITLE: mu is the law of a strictly alpha-stable Levy process with scale c and skewness beta
STATEMENT_SOURCE: source/paper.txt#thm-1.6-stable@L417-L426
PROOF_SOURCE: -
CONTRACT_ID: paper.IsStrictStableLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (0,2), alpha != 1, c > 0, beta in [-1,1]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: mu is the law of the Levy process with characteristic exponent stableExponent(alpha,c,beta)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsStrictStableLaw.lean
FROZEN_DECL: BipolarUniversality.IsStrictStableLaw
FROZEN_ANCHOR_ID: def.IsStrictStableLaw.v1
FROZEN_ABI_SHA256: 787f87dc6311daea75cf9598daecb1b4633763044d464136604ad5f57a3314c5
DEPS: def:stableExponent, def:LevyPartitionLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:stableExponent | source/paper.txt#thm-1.6-stable@L417-L426 | exponent of the strictly stable process
EDGE: def:LevyPartitionLaw | source/paper.txt#thm-1.6-stable@L417-L426 | law of a Levy process with that exponent
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. 'here, all stable processes are strictly stable' (L418).

NODE: def:IsNegStableSubordinatorLaw
KIND: definition
TITLE: mu is the law of the negative of an alpha-stable subordinator
STATEMENT_SOURCE: source/paper.txt#thm-1.6-ldp@L416-L419
PROOF_SOURCE: -
CONTRACT_ID: paper.IsNegStableSubordinatorLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha < 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: -X is an alpha-stable subordinator, i.e. a strictly alpha-stable process with skewness -1 (all jumps downward)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsNegStableSubordinatorLaw.lean
FROZEN_DECL: BipolarUniversality.IsNegStableSubordinatorLaw
FROZEN_ANCHOR_ID: def.IsNegStableSubordinatorLaw.v1
FROZEN_ABI_SHA256: 08d230251eaec3ae910aa7721444571ef56139b9a7735920c79137b458379b40
DEPS: def:IsStrictStableLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsStrictStableLaw | source/paper.txt#thm-1.6-ldp@L416-L419 | strictly stable with skewness -1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (LDP bullet of Thm 1.6).

NODE: def:IsSpectrallyPositiveStableLaw
KIND: definition
TITLE: mu is the law of an alpha-stable Levy process with only upward jumps
STATEMENT_SOURCE: source/paper.txt#thm-1.6-sdp@L420-L424
PROOF_SOURCE: -
CONTRACT_ID: paper.IsSpectrallyPositiveStableLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 1 < alpha < 2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: strictly alpha-stable Levy process with skewness 1 (only upward jumps)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsSpectrallyPositiveStableLaw.lean
FROZEN_DECL: BipolarUniversality.IsSpectrallyPositiveStableLaw
FROZEN_ANCHOR_ID: def.IsSpectrallyPositiveStableLaw.v1
FROZEN_ABI_SHA256: 75f67573ca304f21bf915beff470d90508054a2b0b4fb8b275aefd93d90c90de
DEPS: def:IsStrictStableLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsStrictStableLaw | source/paper.txt#thm-1.6-sdp@L420-L424 | strictly stable with skewness 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (SDP bullet of Thm 1.6).

NODE: def:busemannScalingPath
KIND: definition
TITLE: Rescaled Busemann path {k^{-2/d} X(floor(kt))}_{t in R}
STATEMENT_SOURCE: source/paper.txt#thm-1.6-scaling@L408-L424
PROOF_SOURCE: -
CONTRACT_ID: paper.busemannScalingPath
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d > 0, X : Z -> Z, k > 0
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: t -> k^{-2/d} X(floor(k t)), a cadlag path on R (point of the whole-line space with the local Skorokhod metric)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/busemannScalingPath.lean
FROZEN_DECL: BipolarUniversality.busemannScalingPath
FROZEN_ANCHOR_ID: def.busemannScalingPath.v1
FROZEN_ABI_SHA256: dd99afd87498f45da2299255558d7d3cdc5a1fa641f28d118951c8b981ca9e42
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. d = d_L (LDP) or d_S (SDP).

NODE: eq:3.1
KIND: display
TITLE: Convention: square root C -> closed upper half-plane (3.1), H^+ and closed H
STATEMENT_SOURCE: source/paper.txt#eq-3.1@L1343-L1354
PROOF_SOURCE: -
CONTRACT_ID: A.eq_3_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z = r e^{i theta}, theta in [0,2pi)
SOURCE_QUANTIFIERS: z in C
SOURCE_CONCLUSION: H^+ = {Im z > 0}, bar H^+ = {Im z >= 0}; sqrt(0) = 0, sqrt(z) = sqrt(r) e^{i theta/2} for theta in [0,2pi), z != 0; holomorphic on C minus [0,inf)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention node for Sections 5-6 and Appendix A. Differs from the principal root on Im z < 0 (S1 T-3.1). No consumer in slice A; consumed by C/D nodes.

NODE: eq:3.2
KIND: display
TITLE: Convention: argument arg C minus {0} -> (-pi,pi] (3.2)
STATEMENT_SOURCE: source/paper.txt#eq-3.2@L1356-L1360
PROOF_SOURCE: -
CONTRACT_ID: A.eq_3_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z = abs(z) e^{i theta}, theta in (-pi,pi]
SOURCE_QUANTIFIERS: z != 0
SOURCE_CONCLUSION: arg z = theta; continuous on C minus (-inf,0]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention node; consumed by C/D nodes.

NODE: eq:3.3
KIND: display
TITLE: Convention: principal logarithm Log z = log abs(z) + i arg z (3.3)
STATEMENT_SOURCE: source/paper.txt#eq-3.3@L1362-L1367
PROOF_SOURCE: -
CONTRACT_ID: A.eq_3_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z != 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Log z = log abs(z) + i arg z; holomorphic on C minus (-inf,0]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:3.2 | source/paper.txt#eq-3.3@L1362-L1366 | arg in the definition of Log
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention node; consumed by C/D nodes.

NODE: eq:3.4
KIND: display
TITLE: Step set I = {(1,-1)} union {(-x,y): x,y in Z_{>=0}} (3.4)
STATEMENT_SOURCE: source/paper.txt#eq-3.4@L1409-L1413
PROOF_SOURCE: -
CONTRACT_ID: A.eq_3_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: I = {(1,-1)} union {(-x,y) : x, y in Z_{>=0}}, the possible increments of the KMSW encoding walk
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 15 (left/right reflected relative to [KMSW19], west-to-east drawing) is a modelling convention recorded in def:3.3 NOTE.

NODE: def:3.1
KIND: definition
TITLE: Planar map with missing edges; directed planar map with missing edges
STATEMENT_SOURCE: source/paper.txt#def-3.1@L1377-L1387
PROOF_SOURCE: -
CONTRACT_ID: A.def_3_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a planar map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m has missing and non-missing edges; missing edges lie on the boundary of the external face and are not in E(m) and not oriented; E(m) carries an acyclic orientation; the external face boundary consists of four (possibly empty) sets of consecutive all-missing or all-non-missing edges, alternating when all non-empty
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Notation V(m), E(m), F(m) (L1374-1375) folded in. Figure 3 illustrates (excluded).

NODE: def:3.2
KIND: definition
TITLE: Upper-left/lower-right/upper-right/lower-left boundaries and active edge
STATEMENT_SOURCE: source/paper.txt#def-3.2@L1389-L1408
PROOF_SOURCE: -
CONTRACT_ID: A.def_3_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m an oriented planar map with missing edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: upper-left (resp. lower-right) boundary = edges of E(m) on the external face boundary oriented so that the external face is immediately to the left (resp. right); upper-right (resp. lower-left) boundary = consecutive missing edges between the terminal (resp. initial) vertices of the upper-left and lower-right boundaries; for bipolar m without missing edges the upper-left/lower-right boundaries are called left/right boundary; a distinguished edge on the upper-left boundary is the active edge
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#def-3.2@L1389-L1392 | maps with missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R4 P2: Def 3.2 boundary reading with x_1 included in 'right of lambda_0' (Cor 1.13). Boundaries are simple directed paths for all maps considered (asserted, L1395-1396).

NODE: def:3.3
KIND: definition
TITLE: KMSW procedure: map m_n built from a walk Z with increments in I
STATEMENT_SOURCE: source/paper.txt#def-3.3@L1417-L1503
PROOF_SOURCE: -
CONTRACT_ID: A.def_3_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z : [0,n] cap Z -> Z^2 with Z(j) - Z(j-1) in I
SOURCE_QUANTIFIERS: inductive construction j = 1,...,n
SOURCE_CONCLUSION: (m_0,lambda_0) single directed active edge (west to east); for step (1,-1): add the missing upper-right edge east of lambda_{j-1} (if the upper-right boundary is non-empty) else add a new active edge starting at the terminal vertex of lambda_{j-1}; for step (-x,y), x,y >= 0: add a face f_j of type (y+1,x+1) with right boundary lambda_{j-1} plus x edges to its west (new missing edges if fewer than x are available) and left boundary a new path of y+1 edges, first edge lambda_j, others missing; m = m_n; m depends only on the increments of Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1, def:3.2, eq:3.4
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#def-3.3@L1420-L1503 | output is a map with missing edges
EDGE: def:3.2 | source/paper.txt#def-3.3@L1423-L1503 | upper-left, upper-right boundaries and active edge
EDGE: eq:3.4 | source/paper.txt#def-3.3@L1417-L1419 | increments in I
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Translation invariance (L1504-1505) folded in. Footnote 15: map reflected relative to [KMSW19] so the first (resp. second) coordinate is the left (resp. right) boundary length; drawn west to east. The case split on the step and the sub-case x <= or > available upper-left edges are part of the definition, not separate nodes.

NODE: rem:3.4
KIND: definition
TITLE: KMSW procedure for one-sided and bi-infinite walks (m_{n,inf}, m_{-inf,inf})
STATEMENT_SOURCE: source/paper.txt#rem-3.4@L1508-L1524
PROOF_SOURCE: -
CONTRACT_ID: A.rem_3_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z; Z : Z_{>=n} -> Z^2 (resp. Z : Z -> Z^2) with increments in I
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m_{n,inf} = increasing union of the maps m_j (j >= n) with root edge the initial active edge lambda_n; its four boundary intervals are the sets of edges belonging to the corresponding boundary of m_j for infinitely many j; m_{-inf,inf} = union of the increasing (as n decreases) maps m_{n,inf} with root edge lambda_0; all four boundary intervals may be empty
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#rem-3.4@L1508-L1511 | the finite procedure iterated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 3.4 is a graph node by ruling R2. KIND definition because it constructs the infinite maps.

NODE: def:3.3#cell-M0n
KIND: definition
TITLE: Size-n KMSW cell M_{0,n} (Section 1.3.2)
STATEMENT_SOURCE: source/paper.txt#cell-M0n@L616-L629
PROOF_SOURCE: -
CONTRACT_ID: A.def_3_3_cell_M0n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z_{>=1}; Z the walk on Z^2 encoding M_{-inf,inf} with iid increments in I of law nu (1.6)
SOURCE_QUANTIFIERS: n fixed
SOURCE_CONCLUSION: M_{0,n} = directed map (with missing edges, Definition 3.1) obtained by applying the KMSW procedure of Definition 3.3 to Z restricted to [0,n]; it is the submap of (M_{-inf,inf},lambda_0) explored by the KMSW procedure between time 0 and time n; M_{0,n} need not be bipolar-oriented
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, def:1.1#infinite-map, eq:1.6, ext:bgw26a-prop2.11
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#cell-M0n@L617-L620 | the procedure applied to Z restricted to [0,n]
EDGE: def:1.1#infinite-map | source/paper.txt#cell-M0n@L616-L620 | ambient infinite map
EDGE: eq:1.6 | source/paper.txt#cell-M0n@L620-L624 | increments iid of law nu
EDGE: ext:bgw26a-prop2.11 | source/paper.txt#cell-M0n@L624-L625 | [BGW26a, Proposition 2.11] for the encoding of M_{-inf,inf} by Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The Lean model is the frozen stage state (stage xi 0 n) with the quiver of present edges (def:StageVtx, def:instQuiverStageVtx). L627-629 (heuristic similarity to bulk behaviour) EXCLUDED separately.

NODE: def:3.3#cell-M0n-diag
KIND: definition
TITLE: gamma = 0 KMSW cell M^0_{0,n} (Section 1.5)
STATEMENT_SOURCE: source/paper.txt#cell-M0n-diag@L911-L914
PROOF_SOURCE: -
CONTRACT_ID: A.def_3_3_cell_M0n_diag
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 as in asm:weights0; Z^0 the walk with iid increments of law nu^0 (1.25)
SOURCE_QUANTIFIERS: n fixed
SOURCE_CONCLUSION: M^0_{0,n} = directed map (with missing edges) obtained by applying the KMSW procedure of Definition 3.3 to Z^0 restricted to [0,n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, def:DiagWeights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#cell-M0n-diag@L911-L913 | the procedure
EDGE: def:DiagWeights.lawZ | source/paper.txt#cell-M0n-diag@L911-L913 | law of Z^0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: gamma = 0 version of M_{0,n}.

NODE: ext:kmsw19-sec1.2
KIND: external
TITLE: [KMSW19, Section 1.2]: cyclic structure of edges at a vertex of a bipolar-oriented map
STATEMENT_SOURCE: external:KMSW19#sec1.2
PROOF_SOURCE: external:KMSW19#proof
CONTRACT_ID: A.ext_kmsw19_sec1_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bipolar-oriented planar map (here the infinite map without source or sink)
SOURCE_QUANTIFIERS: each vertex
SOURCE_CONCLUSION: edges incident to v in cyclic order consist of a single group of incoming edges followed by a single group of outgoing edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L304-306; used only to make the leftmost outgoing edge well defined.

NODE: ext:kmsw19-thm2
KIND: external
TITLE: [KMSW19, Theorem 2]: the KMSW bijection
STATEMENT_SOURCE: external:KMSW19#thm2
PROOF_SOURCE: external:KMSW19#proof
CONTRACT_ID: A.ext_kmsw19_thm2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the KMSW procedure restricts to a bijection between walks with increments in I from (0,0) to (l-1,-r+1) of n-1 steps staying in [0,inf) x [-r+1,inf) and bipolar-oriented planar maps with n edges, l left and r right boundary edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited in the heading of Lemma 3.5 (L1526). Peer-reviewed external.

NODE: ext:bgw26a-thm2.5
KIND: external
TITLE: [BGW26a, Theorem 2.5]: KMSW bijection (J = I case of Lemma 3.5, part 1)
STATEMENT_SOURCE: external:BGW26a#thm2.5
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_thm2_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r in Z_{>=1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the KMSW procedure restricts to a bijection between walks with increments in I starting at (0,0), ending at (l-1,-r+1), with n-1 steps staying in [0,inf) x [-r+1,inf), and bipolar-oriented planar maps of size n with left boundary length l and right boundary length r (no missing edges)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (formalized in bipolarbusemann). busemann.txt L702-710.

NODE: ext:bgw26a-cor2.6
KIND: external
TITLE: [BGW26a, Corollary 2.6]: law of the KMSW image of the conditioned walk (J = I case of Lemma 3.5, part 2)
STATEMENT_SOURCE: external:BGW26a#cor2.6
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_cor2_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, l, r >= 1; Omega satisfies (1.3)-(1.5); nu as in (1.6); P(E(n,l,r)) > 0 where E(n,l,r) = {Z(n-1) = (l-1,-r+1), Z stays in the cone}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: conditionally on E(n,l,r) the image M_n of Z restricted to [0,n-1] under KMSW is a random Omega-weighted bipolar-oriented planar map of size n with l left and r right boundary edges (Def 1.3); C_{n,l,r} = P(E(n,l,r))/c^{n-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency. busemann.txt L719-727.

NODE: ext:bgw26a-prop2.11
KIND: external
TITLE: [BGW26a, Proposition 2.11]: local limit and KMSW encoding by an iid walk
STATEMENT_SOURCE: external:BGW26a#prop2.11
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_prop2_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega satisfies (1.3)-(1.5)
SOURCE_QUANTIFIERS: some l, r >= 1 and a sequence n_k
SOURCE_CONCLUSION: E(n_k,l,r) has probability at least c_1 exp(-c_2 n_k^alpha) and the random Omega-weighted map of size n_k rooted at a uniform edge converges locally to the infinite map M_{-inf,inf}, encoded by the bi-infinite walk with iid steps of law nu (1.6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L918-925. Also row of Table 1 ([BG25, Proposition 3.9]).

NODE: ext:bgw26a-lem2.13
KIND: external
TITLE: [BGW26a, Lemma 2.13]: M_{n,inf} is the submap explored by KMSW after time n
STATEMENT_SOURCE: external:BGW26a#lem2.13
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem2_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: almost surely, for all n in Z
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: boundaries of M_{n,j} and M_{-j,n} increase to beta_n^L, {lambda_n} + beta_n^R, ...; M_{n,inf} is the submap of M_{-inf,inf} weakly left of beta_n^L + lambda_n + beta_n^R, with the edges of beta_n^L missing
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L970-990. Row [BG25, Lemma 3.10] of Table 1 is printed as [BGW26a, Lemma 2.12] but must read Lemma 2.13 (E-3).

NODE: def:FacesIn
KIND: definition
TITLE: Maps all of whose non-external faces have types from a step subset J
STATEMENT_SOURCE: source/paper.txt#lem-3.5@L1526-L1534
PROOF_SOURCE: -
CONTRACT_ID: paper.FacesIn
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J subset I containing (1,-1); n, l, r >= 1
SOURCE_QUANTIFIERS: classes c of maps in M_{n,l,r}
SOURCE_CONCLUSION: every non-external face of c has type (y+1,-x+1) for some step (x,y) in J minus {(1,-1)} (step-vector convention x <= 0; = type (y'+1,x'+1) for the face step (-x',y'))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/FacesIn.lean
FROZEN_DECL: BipolarUniversality.FacesIn
FROZEN_ANCHOR_ID: def.FacesIn.v1
FROZEN_ABI_SHA256: 893b7e014fd4915942f2c6e514c6f05fd0bce64d5331b9690277c17680aad17e
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Notation clash T2 in S1: (x,y) in Lemma 3.5 is the step vector (x <= 0), whereas (3.4), Def 3.3, (1.6) write face steps (-x,y), x >= 0.

NODE: def:weightRepJ
KIND: definition
TITLE: Weight prod_{(x,y) in J minus {(1,-1)}} (omega_{y+1,-x+1})^{f_{y+1,-x+1}(m)} of (3.5)
STATEMENT_SOURCE: source/paper.txt#eq-3.5@L1540-L1546
PROOF_SOURCE: -
CONTRACT_ID: paper.weightRepJ
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J subset I containing (1,-1); omega as in (1.1)
SOURCE_QUANTIFIERS: m in M_{n,l,r} with faces from J
SOURCE_CONCLUSION: prod over (x,y) in J minus {(1,-1)} of omega_{y+1,-x+1} raised to the number f_{y+1,-x+1}(m) of non-external faces of type (y+1,-x+1)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/weightRepJ.lean
FROZEN_DECL: BipolarUniversality.weightRepJ
FROZEN_ANCHOR_ID: def.weightRepJ.v1
FROZEN_ABI_SHA256: 3e8d40da68212ea276f0fe5451f2d541101e7700e1d5c62622ebc6e4b88860b1
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: lem:3.5#j-bijection
KIND: step
TITLE: J-restriction of the KMSW bijection
STATEMENT_SOURCE: source/paper.txt#lem-3.5-bij@L1526-L1535
PROOF_SOURCE: source/paper.txt#lem-3.5-bij@L1526-L1535
CONTRACT_ID: A.lem_3_5_j_bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J subset I containing (1,-1); n, l, r >= 1
SOURCE_QUANTIFIERS: walks w with all steps in J; classes c of M_{n,l,r}
SOURCE_CONCLUSION: the KMSW procedure restricts to a bijection between walks with increments in J from (0,0) to (l-1,-r+1) with n-1 steps staying in [0,inf) x [-r+1,inf) and bipolar maps with n edges, l left and r right boundary edges having only non-external faces of types from J minus {(1,-1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-thm2.5, ext:kmsw19-thm2, def:FacesIn, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm2.5 | source/paper.txt#lem-3.5-bij@L1526-L1535 | the J = I case; each face step creates exactly one face of the corresponding type and a (1,-1) step none, so the bijection restricts
EDGE: ext:kmsw19-thm2 | source/paper.txt#lem-3.5-bij@L1526-L1526 | original [KMSW19, Theorem 2]
EDGE: def:FacesIn | source/paper.txt#lem-3.5-bij@L1533-L1534 | faces from J
EDGE: def:3.3 | source/paper.txt#lem-3.5-bij@L1526-L1528 | the KMSW procedure that restricts to the bijection
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 P9, G9. The lemma is cited to [KMSW19, Thm 2] and [BGW26a, Thm 2.5, Cor 2.6], but only the case J = I is in those sources; the restriction to J (faces of the image = face steps of the walk, preimage of a J-face map is a J-walk) is not argued. (S1 P9(a): bijection is with maps without missing edges, the closing of missing edges is implicit.)

NODE: lem:3.5#j-law
KIND: step
TITLE: Law of the KMSW image of the J-conditioned walk
STATEMENT_SOURCE: source/paper.txt#lem-3.5-law@L1536-L1550
PROOF_SOURCE: source/paper.txt#lem-3.5-law@L1536-L1550
CONTRACT_ID: A.lem_3_5_j_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z restricted to [0,n-1] random walk from (0,0) with iid steps of law nu (1.6), conditioned on: all increments in J, Z(n-1) = (l-1,-r+1), Z stays in [0,inf) x [-r+1,inf); the conditioning event has positive probability
SOURCE_QUANTIFIERS: every map m_{n-1} as in the second item
SOURCE_CONCLUSION: P(M_n = m_{n-1}) = (C^J_{n,l,r})^{-1} prod_{(x,y) in J minus {(1,-1)}} (omega_{y+1,-x+1})^{f_{y+1,-x+1}(m_{n-1})} with C^J_{n,l,r} > 0; i.e. M_n is a random Omega-weighted map conditioned to have only face types from J
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.5#j-bijection, ext:bgw26a-cor2.6, eq:1.6, def:weightRepJ, def:1.3, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.5#j-bijection | source/paper.txt#lem-3.5-law@L1536-L1539 | the conditioned walk is uniform-weighted over J-walks, which biject with J-face maps
EDGE: ext:bgw26a-cor2.6 | source/paper.txt#lem-3.5-law@L1536-L1550 | the J = I conditioning computation of [BGW26a, Cor 2.6] adapted to the conditioning on steps in J (not literally applicable since nu is not supported on J)
EDGE: eq:1.6 | source/paper.txt#lem-3.5-law@L1536-L1538 | step law and nu(1,-1)^{n-1-#faces} * prod omega factors
EDGE: def:weightRepJ | source/paper.txt#lem-3.5-law@L1540-L1546 | the weight in (3.5)
EDGE: def:1.3 | source/paper.txt#lem-3.5-law@L1547-L1550 | identification with the Omega-weighted map law (1.2) conditioned on J-faces
EDGE: def:3.3 | source/paper.txt#lem-3.5-law@L1538-L1540 | the image M_n of Z under the KMSW procedure
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G9. Probabilistic part of the J-version, not in [BGW26a]: P(Z=w given steps in J, E) = prod nu(step)/P(...) with positive-probability assumption.

NODE: lem:3.5
KIND: lemma
TITLE: KMSW bijection and the law of the encoded map for walks with steps in J
STATEMENT_SOURCE: source/paper.txt#lem-3.5@L1526-L1550
PROOF_SOURCE: source/paper.txt#lem-3.5-proof@L1526-L1550
CONTRACT_ID: paper.lemma_3_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: J subset I with (1,-1) in J; l, r, n in Z_{>=1}; for the second claim: Z restricted to [0,n-1] random walk from (0,0) with iid steps of law nu (1.6) conditioned on steps in J, endpoint (l-1,-r+1) and staying in [0,inf) x [-r+1,inf), the conditioning event having positive probability
SOURCE_QUANTIFIERS: J, l, r, n fixed; two conjuncts sharing only (J,n,l,r)
SOURCE_CONCLUSION: (1) KMSW restricts to a bijection between J-walks (start (0,0), end (l-1,-r+1), n-1 steps, in the cone) and bipolar maps (no missing edges) with n edges, l left, r right boundary edges and only faces of type (y+1,-x+1), (x,y) in J minus {(1,-1)}; (2) the image M_n has law (3.5) = (C^J_{n,l,r})^{-1} prod (omega_{y+1,-x+1})^{f_{y+1,-x+1}(m)}, C^J_{n,l,r} > 0
CONSTANT_SCOPE: C^J_{n,l,r} depends on J, n, l, r and Omega
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/lemma_3_5.lean
FROZEN_DECL: BipolarUniversality.lemma_3_5
FROZEN_ANCHOR_ID: thm.lemma_3_5.v1
FROZEN_ABI_SHA256: c44582701138bdeffe990a9576c34c2a7db6f8edc7ae5a9391679123c36df746
DEPS: lem:3.5#j-bijection, lem:3.5#j-law, def:FacesIn, def:weightRepJ, def:3.3, def:1.3, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.5#j-bijection | source/paper.txt#lem-3.5@L1526-L1535 | claim (1)
EDGE: lem:3.5#j-law | source/paper.txt#lem-3.5@L1536-L1550 | claim (2)
EDGE: def:FacesIn | source/paper.txt#lem-3.5@L1533-L1534 | statement uses faces from J
EDGE: def:weightRepJ | source/paper.txt#lem-3.5@L1540-L1546 | weight in (3.5)
EDGE: def:3.3 | source/paper.txt#lem-3.5@L1526-L1530 | the KMSW procedure
EDGE: def:1.3 | source/paper.txt#lem-3.5@L1547-L1550 | conclusion refers to Def 1.3
EDGE: eq:1.6 | source/paper.txt#lem-3.5@L1536-L1538 | nu in (1.6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (one anchor, two conjuncts: the J-version, S1 G9). Footnote 16 (L1555-1556, page break; slice B range): 'these maps have no missing edges'. No other result of the paper cites the J-version; the J = I case is used at L264 and L291 only for well-definedness and the encoding.

NODE: ext:bgw26a-thm1.6
KIND: external
TITLE: [BGW26a, Theorem 1.6]: existence (and uniqueness) of the Busemann function X along {x_k}
STATEMENT_SOURCE: external:BGW26a#thm1.6
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_thm1_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {x_k} the boundary vertices of M_{0,inf} with an outgoing edge
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the Busemann function X : Z -> Z of M_{0,inf} along {x_k} almost surely exists in the sense of [BGW26a, Definition 1.5] (X(0)=0, X(k')-X(k) = XDP(x_k',w_j)-XDP(x_k,w_j) for large j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (bipolarbusemann thm_1_6). busemann.txt L379-384. Re-exported as prop:1.5 (packaging differs: S1 P10).

NODE: ext:bgw26a-thm1.7
KIND: external
TITLE: [BGW26a, Theorem 1.7]: properties (i)-(iv) of the Busemann function X
STATEMENT_SOURCE: external:BGW26a#thm1.7
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_thm1_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; X the Busemann function of [BGW26a, Theorem 1.6]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (i) increments {X(k)-X(k-1)}_{k in Z} independent; (ii) increments for k >= 1 identically distributed and for k <= 0 identically distributed; (iii) LDP: X(k)-X(k-1) <= -1, SDP: X(k)-X(k-1) >= -1 for k >= 1; (iv) the support of X(1) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed dependency (bipolarbusemann thm_1_7_i..iv). S1 P12: statement identical to Prop 1.7.

NODE: ext:bgw26a-lem2.7.1
KIND: external
TITLE: [BGW26a, Lemma 2.7(1)]: boundary lengths of KMSW maps from a walk
STATEMENT_SOURCE: external:BGW26a#lem2.7.1
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem2_7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = (L,R) walk on [0,n] with increments in I; m_{a,b} built from Z restricted to [a,b]
SOURCE_QUANTIFIERS: 0 <= a <= b <= n
SOURCE_CONCLUSION: the lengths of the boundaries of m_{a,b} are L(a) - min_{[a,b]} L, R(a) - min_{[a,b]} R + 1 (lower), L(b) - min L + 1, R(b) - min R (upper)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Lemma 3.6] of Table 1. busemann.txt L786-800.

NODE: ext:bgw26a-def3.1
KIND: external
TITLE: [BGW26a, Definition 3.1]: the quadrant map (M-hat, lambda-hat_0)
STATEMENT_SOURCE: external:BGW26a#def3.1
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_def3_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z-hat from (0,0) with the law of the walk with first coordinate conditioned to stay non-negative
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (M-hat, lambda-hat_0) = infinite bipolar-oriented planar map obtained from Z-hat by the infinite KMSW procedure
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Definition 4.1] of Table 1. busemann.txt L1455-1459.

NODE: ext:bgw26a-lem3.10
KIND: external
TITLE: [BGW26a, Lemma 3.10] ([CC08, Lemma 4.1])
STATEMENT_SOURCE: external:BGW26a#lem3.10
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem3_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U as in (3.2) of [BGW26a]; (x,y) in Z_{>=0} x Z, s in [0,x] cap Z
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P_(x,y)[L-hat(j) >= x - s for all j >= 0] = U(s)/..., the conditioned-walk harmonic function identity (busemann.txt L1793-1800)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Lemma 4.10] of Table 1.

NODE: ext:bgw26a-lem3.11
KIND: external
TITLE: [BGW26a, Lemma 3.11]: scaling limit of the conditioned walk
STATEMENT_SOURCE: external:BGW26a#lem3.11
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem3_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the step law nu of Z satisfies (1.9)
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: the rescaled conditioned walk (n^{-1/2} L-hat(tn)/sigma_L, n^{-1/2} R-hat(tn)/sigma_R) converges in law, uniformly on compacts of [0,inf), to a 2d Brownian motion of correlation rho conditioned to stay in the closed right half plane
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Lemma 4.11] of Table 1. busemann.txt L1812-1816.

NODE: ext:bgw26a-prop4.1
KIND: external
TITLE: [BGW26a, Proposition 4.1]: M_{n,inf} and the quadrant map
STATEMENT_SOURCE: external:BGW26a#prop4.1
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_prop4_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the maps (M-hat_{n,inf}, lambda_n) and M-hat'_{n,inf} are independent and (M_{n,inf}, lambda_n) has the same law as the quadrant map (M-hat, lambda-hat_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Proposition 5.1] of Table 1. busemann.txt L2172-2174.

NODE: ext:bgw26a-lem4.4
KIND: external
TITLE: [BGW26a, Lemma 4.4] ([BG25, Lemma 5.4]): coalescing q-most XDP geodesics
STATEMENT_SOURCE: external:BGW26a#lem4.4
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem4_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; k in Z
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: there is a unique q-most XDP geodesic from x_k to infinity in M_{0,inf}; these coalesce
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Lemma 5.4] of Table 1 (the 'leftmost case' of [BGW26a, Lemma 4.4]). busemann.txt L2342-2346.

NODE: ext:bgw26a-lem4.13
KIND: external
TITLE: [BGW26a, Lemma 4.13]: law of the conditioned walk
STATEMENT_SOURCE: external:BGW26a#lem4.13
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: A.ext_bgw26a_lem4_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: definition of the quadrant map
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the law of Z-hat is exactly the law P-hat_(0,0) of the walk from (0,0) with first coordinate conditioned to stay non-negative (via [Ber93, Theorems 2.3, 2.4(i)])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Row [BG25, Lemma 5.13] of Table 1. busemann.txt L2832-2836.

NODE: ext:whi02-thm4.5.1-4.5.3
KIND: external
TITLE: [Whi02, Theorems 4.5.1-4.5.3]: heavy-tailed functional central limit theorem
STATEMENT_SOURCE: external:Whi02#thm4.5.1-4.5.3
PROOF_SOURCE: external:Whi02#proof
CONTRACT_ID: A.ext_whi02_thm4_5_1_4_5_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: iid summands with regularly varying tails of index alpha in (0,2) (one- or two-sided with tail constants c^+, c^-); centered when alpha > 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the rescaled partial-sum processes {n^{-1/alpha} S_{floor(nt)}} converge in law, in the Skorokhod J_1 topology on D[0,inf), to an alpha-stable Levy process whose Levy measure is determined by (c^+,c^-), with skewness (c^+ - c^-)/(c^+ + c^-)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L517 as 'see e.g.'. The exact version for alpha < 1 (no centering) and alpha in (1,3/2) (mean zero, local-uniform in D) must be pinned by the Lean planner (S1 G10).

NODE: ext:standard-skorokhod-continuous-mapping
KIND: external
TITLE: Continuous mapping theorem (Skorokhod-type topology)
STATEMENT_SOURCE: external:standard#continuous-mapping
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: A.ext_standard_skorokhod_continuous_mapping
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_n converges in law to X in a metric space; g measurable and continuous at almost every point of the support of the law of X
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: g(X_n) converges in law to g(X)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for the gluing/reversal map in Thm 1.6 (S1 G10).

NODE: prop:1.5
KIND: theorem
TITLE: Existence and uniqueness of the Busemann function X of M_{0,inf}
STATEMENT_SOURCE: source/paper.txt#prop-1.5@L389-L403
PROOF_SOURCE: source/paper.txt#prop-1.5@L389-L403
CONTRACT_ID: paper.prop_1_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; {x_k}_{k in Z} the boundary vertices of M_{0,inf} with an outgoing edge
SOURCE_QUANTIFIERS: XDP outermost; almost surely there exists a unique function X : Z -> Z with X(0)=0 such that for all k,k' in Z and every sequence {w_j}_{j>=1} of distinct vertices of M_{0,inf} with x_k and x_k' both joined to each w_j by a directed path: ...
SOURCE_CONCLUSION: X(k') - X(k) = XDP_{M_{0,inf}}(x_k',w_j) - XDP_{M_{0,inf}}(x_k,w_j) for each sufficiently large j (1.12)
CONSTANT_SCOPE: none (no constants)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_5.lean
FROZEN_DECL: BipolarUniversality.prop_1_5
FROZEN_ANCHOR_ID: thm.prop_1_5.v1
FROZEN_ABI_SHA256: dee93ec6e4b02e030f366d50d23ee9d1e222fa23f52a1b0cc5094e8a7d141afa
DEPS: ext:bgw26a-thm1.6, def:1.4, def:1.4#xk, def:1.4#kmsw-explored, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm1.6 | source/paper.txt#prop-1.5@L389-L389 | re-export of [BGW26a, Theorem 1.6]
EDGE: def:1.4 | source/paper.txt#prop-1.5@L389-L391 | the map M_{0,inf}
EDGE: def:1.4#xk | source/paper.txt#prop-1.5@L389-L391 | the boundary vertices x_k
EDGE: def:1.4#kmsw-explored | source/paper.txt#prop-1.5@L389-L391 | KMSW description of M_{0,inf} underlying the frozen model
EDGE: def:1.2 | source/paper.txt#prop-1.5@L389-L403 | XDP in {LDP,SDP} and XDP_{M_{0,inf}}(x_k,w_j) in (1.12)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; AUTO-13, S1 P10: packaging differs from [BGW26a]; the frozen statement adds a measurable version). Heuristic (1.11) (L380-387) excluded. Footnote 6 (L437-440, coalescence gives admissible sequences, [BGW26a, Lemma 2.15]) excluded as non-used.

NODE: prop:1.7.i
KIND: theorem
TITLE: Proposition 1.7(i): independent increments
STATEMENT_SOURCE: source/paper.txt#prop-1.7@L434-L459
PROOF_SOURCE: source/paper.txt#prop-1.7@L434-L459
CONTRACT_ID: paper.prop_1_7_i
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; X the Busemann function of Proposition 1.5
SOURCE_QUANTIFIERS: XDP outermost; X the a.s. unique Busemann function
SOURCE_CONCLUSION: the increments {X(k) - X(k-1)}_{k in Z} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_7_i.lean
FROZEN_DECL: BipolarUniversality.prop_1_7_i
FROZEN_ANCHOR_ID: thm.prop_1_7_i.v1
FROZEN_ABI_SHA256: 822bac13baf4cd419e8cd6314a4f1393d1034ac1885e818c3e1fa5aa9e65cd5a
DEPS: ext:bgw26a-thm1.7, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm1.7 | source/paper.txt#prop-1.7@L434-L434 | re-export of [BGW26a, Theorem 1.7(i)]
EDGE: prop:1.5 | source/paper.txt#prop-1.7@L434-L435 | X is the Busemann function of Proposition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; one anchor per item, AUTO-13). S1 P12: identical to [BGW26a, Theorem 1.7].

NODE: prop:1.7.ii
KIND: theorem
TITLE: Proposition 1.7(ii): stationary increments
STATEMENT_SOURCE: source/paper.txt#prop-1.7@L434-L459
PROOF_SOURCE: source/paper.txt#prop-1.7@L434-L459
CONTRACT_ID: paper.prop_1_7_ii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; X the Busemann function of Proposition 1.5
SOURCE_QUANTIFIERS: XDP outermost; X the a.s. unique Busemann function
SOURCE_CONCLUSION: {X(k)-X(k-1)}_{k>=1} all have the same distribution, and {X(k)-X(k-1)}_{k<=0} all have the same distribution
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_7_ii.lean
FROZEN_DECL: BipolarUniversality.prop_1_7_ii
FROZEN_ANCHOR_ID: thm.prop_1_7_ii.v1
FROZEN_ABI_SHA256: c959167ddb679bb616128734931cd80f240f59129f8481d564ad59857d0d60df
DEPS: ext:bgw26a-thm1.7, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm1.7 | source/paper.txt#prop-1.7@L434-L434 | re-export of [BGW26a, Theorem 1.7(ii)]
EDGE: prop:1.5 | source/paper.txt#prop-1.7@L434-L435 | X is the Busemann function of Proposition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; one anchor per item, AUTO-13). S1 P12: identical to [BGW26a, Theorem 1.7].

NODE: prop:1.7.iii
KIND: theorem
TITLE: Proposition 1.7(iii): bounds on the increments for k >= 1
STATEMENT_SOURCE: source/paper.txt#prop-1.7@L434-L459
PROOF_SOURCE: source/paper.txt#prop-1.7@L434-L459
CONTRACT_ID: paper.prop_1_7_iii
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; X the Busemann function of Proposition 1.5
SOURCE_QUANTIFIERS: XDP outermost; X the a.s. unique Busemann function
SOURCE_CONCLUSION: LDP: X(k) - X(k-1) <= -1 for k >= 1; SDP: X(k) - X(k-1) >= -1 for k >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_7_iii.lean
FROZEN_DECL: BipolarUniversality.prop_1_7_iii
FROZEN_ANCHOR_ID: thm.prop_1_7_iii.v1
FROZEN_ABI_SHA256: f27a4eed09ce6655b92a88b61585b8c8eb9b31ede1d5cae92d364d98a7af866e
DEPS: ext:bgw26a-thm1.7, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm1.7 | source/paper.txt#prop-1.7@L434-L434 | re-export of [BGW26a, Theorem 1.7(iii)]
EDGE: prop:1.5 | source/paper.txt#prop-1.7@L434-L435 | X is the Busemann function of Proposition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; one anchor per item, AUTO-13). S1 P12: identical to [BGW26a, Theorem 1.7].

NODE: prop:1.7.iv
KIND: theorem
TITLE: Proposition 1.7(iv): non-trivial support
STATEMENT_SOURCE: source/paper.txt#prop-1.7@L434-L459
PROOF_SOURCE: source/paper.txt#prop-1.7@L434-L459
CONTRACT_ID: paper.prop_1_7_iv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; X the Busemann function of Proposition 1.5
SOURCE_QUANTIFIERS: XDP outermost; X the a.s. unique Busemann function
SOURCE_CONCLUSION: the support of X(1) = X(1)-X(0) is not a singleton
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_7_iv.lean
FROZEN_DECL: BipolarUniversality.prop_1_7_iv
FROZEN_ANCHOR_ID: thm.prop_1_7_iv.v1
FROZEN_ABI_SHA256: 6063575f476b007fb4fcef38be6db97b4c0153057e160b485687055ed940a518
DEPS: ext:bgw26a-thm1.7, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-thm1.7 | source/paper.txt#prop-1.7@L434-L434 | re-export of [BGW26a, Theorem 1.7(iv)]
EDGE: prop:1.5 | source/paper.txt#prop-1.7@L434-L435 | X is the Busemann function of Proposition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export root; one anchor per item, AUTO-13). S1 P12: identical to [BGW26a, Theorem 1.7].

NODE: thm:1.9.va
KIND: theorem
TITLE: Theorem 1.9(va): tail estimates for the LDP Busemann function (1.14)-(1.17)
STATEMENT_SOURCE: source/paper.txt#thm-1.9@L473-L491
PROOF_SOURCE: source/paper.txt#sec5.4@L3355-L3535
CONTRACT_ID: paper.thm_1_9_va
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; XDP as indicated; X the Busemann function of Proposition 1.5; Omega standing; d_L, d_S as in (1.13); sigma_L, sigma_R, rho, nu as in (1.6)-(1.9)
SOURCE_QUANTIFIERS: exists c_L > 0 (one shared witness) such that, as k -> infinity, (1.14), (1.15), (1.16) hold with c_L^+, c_L^- given by (1.17)
SOURCE_CONCLUSION: P(X(1)-X(0) < -k) = c_L k^{-d_L/2} + o(k^{-d_L/2}) (1.14); P(X(0)-X(-1) > k) = c_L^+ k^{-d_L/2} + o(k^{-d_L/2}) (1.15); P(X(0)-X(-1) < -k) = c_L^- k^{-d_L/2} + o(k^{-d_L/2}) (1.16); c_L^+ = c_L sigma_L sigma_R/(2 nu(1,-1)), c_L^- = c_L (-rho) sigma_L sigma_R/nu(1,-1) (1.17)
CONSTANT_SCOPE: c_L depends only on Omega (and XDP = LDP); fixed before k -> infinity
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/thm_1_9_va.lean
FROZEN_DECL: BipolarUniversality.thm_1_9_va
FROZEN_ANCHOR_ID: thm.thm_1_9_va.v1
FROZEN_ABI_SHA256: c944beb5e7a86fb428d96d4d5b2a12b54d0b0257cd6bfe37f8fde06f538aa30b
DEPS: thm:1.9.va#proof, prop:1.5, def:dL, def:gammaOf, eq:1.6, eq:1.7, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#proof | source/paper.txt#thm-1.9@L473-L491 | proof assembly of (1.14)-(1.17) (Section 5.4; owned by slice C)
EDGE: prop:1.5 | source/paper.txt#thm-1.9@L473-L473 | X is the Busemann function of Proposition 1.5
EDGE: def:dL | source/paper.txt#thm-1.9@L486-L486 | exponent d_L of (1.13)
EDGE: def:gammaOf | source/paper.txt#thm-1.9@L486-L486 | d_L = d_L(gamma) with gamma of (1.10)
EDGE: eq:1.6 | source/paper.txt#thm-1.9@L487-L491 | nu(1,-1) in (1.17)
EDGE: eq:1.7 | source/paper.txt#thm-1.9@L487-L491 | sigma_L, sigma_R in (1.17)
EDGE: eq:1.9 | source/paper.txt#thm-1.9@L487-L491 | rho in (1.17)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-7; one anchor with shared witness c_L, S1 P4; k real, S1 P3). AUTO-9 not relevant. Remark 2.2 (c_L = c_ell/Gamma(1-d_L/2)) is covered by thm:1.9.va#eq1.14 (AUTO-15).

NODE: thm:1.9.vb
KIND: theorem
TITLE: Theorem 1.9(vb): tail estimates for the SDP Busemann function (1.18)-(1.21)
STATEMENT_SOURCE: source/paper.txt#thm-1.9@L493-L511
PROOF_SOURCE: source/paper.txt#vb-proof@L4216-L4545
CONTRACT_ID: paper.thm_1_9_vb
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; XDP as indicated; X the Busemann function of Proposition 1.5; Omega standing; d_L, d_S as in (1.13); sigma_L, sigma_R, rho, nu as in (1.6)-(1.9)
SOURCE_QUANTIFIERS: exists c_S > 0 (one shared witness) such that, as k -> infinity, (1.18), (1.19), (1.20) hold with c_S^+, c_S^- given by (1.21)
SOURCE_CONCLUSION: P(X(1)-X(0) > k) = c_S k^{-d_S/2} + o(k^{-d_S/2}) (1.18); P(X(0)-X(-1) > k) = c_S^+ k^{-d_S/2} + o(k^{-d_S/2}) (1.19); P(X(0)-X(-1) < -k) = c_S^- k^{-d_S/2} + o(k^{-d_S/2}) (1.20); c_S^+ = c_S (-rho) sigma_L sigma_R/nu(1,-1), c_S^- = c_S sigma_L sigma_R/(2 nu(1,-1)) (1.21)
CONSTANT_SCOPE: c_S depends only on Omega (and XDP = SDP)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/thm_1_9_vb.lean
FROZEN_DECL: BipolarUniversality.thm_1_9_vb
FROZEN_ANCHOR_ID: thm.thm_1_9_vb.v1
FROZEN_ABI_SHA256: a9315b4bbd4da4a5bb39eb6810c0adfa22706cda121b232cf5139d4991acfcbc
DEPS: thm:1.9.vb#proof, prop:1.5, def:dS, def:gammaOf, eq:1.6, eq:1.7, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#proof | source/paper.txt#thm-1.9@L493-L511 | proof assembly of (1.18)-(1.21) (Section 6.3; owned by slice D)
EDGE: prop:1.5 | source/paper.txt#thm-1.9@L473-L473 | X is the Busemann function of Proposition 1.5
EDGE: def:dS | source/paper.txt#thm-1.9@L506-L506 | exponent d_S of (1.13)
EDGE: def:gammaOf | source/paper.txt#thm-1.9@L506-L506 | d_S = d_S(gamma) with gamma of (1.10)
EDGE: eq:1.6 | source/paper.txt#thm-1.9@L507-L511 | nu(1,-1) in (1.21)
EDGE: eq:1.7 | source/paper.txt#thm-1.9@L507-L511 | sigma_L, sigma_R in (1.21)
EDGE: eq:1.9 | source/paper.txt#thm-1.9@L507-L511 | rho in (1.21)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-7: split from the 'Moreover' sentence, no shared witness). Remark 2.4 is node rem:2.4.

NODE: thm:1.9.vb_centered
KIND: theorem
TITLE: Theorem 1.9(vb), last sentence: E[X(0)-X(-1)] = E[X(1)-X(0)] = 0 in the SDP case
STATEMENT_SOURCE: source/paper.txt#thm-1.9-centered@L513-L513
PROOF_SOURCE: source/paper.txt#vb-step4@L4546-L4569
CONTRACT_ID: paper.thm_1_9_vb_centered
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; X the Busemann function of Proposition 1.5
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X(0)-X(-1)] = E[X(1)-X(0)] = 0 (the Lean statement adds integrability of both increments)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/thm_1_9_vb_centered.lean
FROZEN_DECL: BipolarUniversality.thm_1_9_vb_centered
FROZEN_ANCHOR_ID: thm.thm_1_9_vb_centered.v1
FROZEN_ABI_SHA256: 703e31ed8c81e4fbe341758e0d38a069decdc49d2049e48f75ec8ae692dfa453
DEPS: thm:1.9.vb_centered#proof, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb_centered#proof | source/paper.txt#thm-1.9-centered@L513-L513 | proof assembly (Lemma 6.3 'zero means' and Section 6.3; owned by slice D)
EDGE: prop:1.5 | source/paper.txt#thm-1.9-centered@L473-L473 | X is the Busemann function of Proposition 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-7). S1 G11: proof deferred to Section 6 (not in slice A).

NODE: thm:1.6#alpha-ranges
KIND: step
TITLE: Tail exponents alpha_L = d_L/2 in (1/2,1) and alpha_S = d_S/2 in (1,3/2)
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_alpha_ranges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,sqrt 2)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: d_L(gamma)/2 = 1 - gamma^2/4 in (1/2,1) and d_S(gamma)/2 = 1 + gamma^2/4 in (1,3/2), placing the tails of (1.14)-(1.21) in the regimes of the heavy-tailed FCLT (no centering for alpha < 1; mean zero for alpha > 1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:dL, def:dS, eq:1.10#gamma-exists
ROUTES: -
ROUTE_FOR: -
EDGE: def:dL | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_L = d_L/2
EDGE: def:dS | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_S = d_S/2
EDGE: eq:1.10#gamma-exists | source/paper.txt#thm-1.6-proof@L516-L518 | gamma in (0,sqrt 2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G10. Needed to pick the FCLT regime; not stated in the proof of Thm 1.6.

NODE: thm:1.6#skew.ldp
KIND: step
TITLE: Skewness of the left half in the LDP case: (c_L^+ - c_L^-)/(c_L^+ + c_L^-) = sk_L
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L517-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L517-L522
CONTRACT_ID: A.thm_1_6_skew_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: c_L^+, c_L^- from (1.17)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (c_L^+ - c_L^-)/(c_L^+ + c_L^-) = (1+2rho)/(1-2rho) = sk_L; the reversed left half then has skewness -sk_L (footnote 8 convention)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va, eq:1.9, def:skL
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va | source/paper.txt#thm-1.6-proof@L517-L522 | tail constants c_L^+, c_L^- of (1.15)-(1.17)
EDGE: eq:1.9 | source/paper.txt#thm-1.6-proof@L517-L522 | rho in (1.17)
EDGE: def:skL | source/paper.txt#thm-1.6-proof@L517-L522 | sk_L of (1.13)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 P1, P5: sign convention of the reversed process (up-jumps of X(-.) are down-jumps of X seen from the right), sk_L checked in tools/ref/examples.py. The formula sk = (c^+ - c^-)/(c^+ + c^-) is stated in the proof of Thm 1.6.

NODE: thm:1.6#skew.sdp
KIND: step
TITLE: Skewness of the left half in the SDP case: (c_S^+ - c_S^-)/(c_S^+ + c_S^-) = sk_S
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L517-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L517-L522
CONTRACT_ID: A.thm_1_6_skew_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: c_S^+, c_S^- from (1.21)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (c_S^+ - c_S^-)/(c_S^+ + c_S^-) = -(1+2rho)/(1-2rho) = sk_S; the reversed left half then has skewness -sk_S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb, eq:1.9, def:skS
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb | source/paper.txt#thm-1.6-proof@L517-L522 | tail constants c_S^+, c_S^- of (1.19)-(1.21)
EDGE: eq:1.9 | source/paper.txt#thm-1.6-proof@L517-L522 | rho in (1.21)
EDGE: def:skS | source/paper.txt#thm-1.6-proof@L517-L522 | sk_S of (1.13)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 P1, P5.

NODE: thm:1.6#fclt-right.ldp
KIND: application
TITLE: Heavy-tailed FCLT for X restricted to [0,inf) in the LDP case: negative alpha_L-stable subordinator
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_fclt_right_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LDP; increments X(k)-X(k-1), k >= 1, iid (Prop 1.7(i),(ii)), <= -1 (Prop 1.7(iii)), with tail P(X(1)-X(0) < -k) ~ c_L k^{-d_L/2} (1.14), alpha_L = d_L/2 in (1/2,1)
SOURCE_QUANTIFIERS: k -> infinity, local Skorokhod topology on [0,inf)
SOURCE_CONCLUSION: {k^{-2/d_L} X(floor(kt))}_{t>=0} converges in law to a process X restricted to [0,inf) such that -X restricted to [0,inf) is a strictly d_L/2-stable subordinator
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, prop:1.7.iii, thm:1.9.va, thm:1.6#alpha-ranges, ext:whi02-thm4.5.1-4.5.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/paper.txt#thm-1.6-proof@L516-L516 | independence of the increments (right half)
EDGE: prop:1.7.ii | source/paper.txt#thm-1.6-proof@L516-L516 | identical distribution of the increments for k >= 1
EDGE: prop:1.7.iii | source/paper.txt#thm-1.6-proof@L516-L516 | increments <= -1: -X is a sum of positive iid variables
EDGE: thm:1.9.va | source/paper.txt#thm-1.6-proof@L516-L517 | regularly varying tail (1.14) with index d_L/2
EDGE: thm:1.6#alpha-ranges | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_L < 1: one-sided FCLT without centering
EDGE: ext:whi02-thm4.5.1-4.5.3 | source/paper.txt#thm-1.6-proof@L517-L517 | heavy-tailed functional central limit theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Prop 1.7(iv) (non-trivial support) is not used here; it enters only through Thm 1.9's proof. Scale constant of the limit is existential (S1 P2).

NODE: thm:1.6#fclt-left.ldp
KIND: application
TITLE: Heavy-tailed FCLT for the time-reversed left half in the LDP case: strictly alpha_L-stable, skewness -sk_L
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_fclt_left_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LDP; increments X(k)-X(k-1), k <= 0, iid (Prop 1.7(i),(ii)) with two-sided tails (1.15),(1.16) of index d_L/2 in (1/2,1)
SOURCE_QUANTIFIERS: k -> infinity, local Skorokhod topology
SOURCE_CONCLUSION: {k^{-2/d_L} X(-floor(kt))}_{t>=0} (with the right-continuous reversal convention) converges in law to a strictly d_L/2-stable Levy process with skewness -sk_L
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, thm:1.9.va, thm:1.6#alpha-ranges, thm:1.6#skew.ldp, ext:whi02-thm4.5.1-4.5.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/paper.txt#thm-1.6-proof@L516-L516 | independence of the increments (left half)
EDGE: prop:1.7.ii | source/paper.txt#thm-1.6-proof@L516-L516 | identical distribution of the increments for k <= 0
EDGE: thm:1.9.va | source/paper.txt#thm-1.6-proof@L516-L517 | two-sided tails (1.15), (1.16) with constants c_L^+, c_L^-
EDGE: thm:1.6#alpha-ranges | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_L < 1: no centering
EDGE: thm:1.6#skew.ldp | source/paper.txt#thm-1.6-proof@L517-L522 | skewness of the limit from the tail ratio
EDGE: ext:whi02-thm4.5.1-4.5.3 | source/paper.txt#thm-1.6-proof@L517-L517 | heavy-tailed functional central limit theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1 P1: 'X(-.) restricted to [0,inf) is a Levy process' read via the right-continuous reversal s -> X((-s)-) (R4 P1).

NODE: thm:1.6#fclt-right.sdp
KIND: application
TITLE: Heavy-tailed FCLT for X restricted to [0,inf) in the SDP case: alpha_S-stable Levy process with only upward jumps
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_fclt_right_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: SDP; increments X(k)-X(k-1), k >= 1, iid (Prop 1.7(i),(ii)), >= -1 (Prop 1.7(iii)), tail P(X(1)-X(0) > k) ~ c_S k^{-d_S/2} (1.18), mean zero, alpha_S = d_S/2 in (1,3/2)
SOURCE_QUANTIFIERS: k -> infinity, local Skorokhod topology on [0,inf)
SOURCE_CONCLUSION: {k^{-2/d_S} X(floor(kt))}_{t>=0} converges in law to a strictly d_S/2-stable Levy process with only upward jumps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, prop:1.7.iii, thm:1.9.vb, thm:1.9.vb_centered, thm:1.6#alpha-ranges, ext:whi02-thm4.5.1-4.5.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/paper.txt#thm-1.6-proof@L516-L516 | independence of the increments (right half)
EDGE: prop:1.7.ii | source/paper.txt#thm-1.6-proof@L516-L516 | identical distribution of the increments for k >= 1
EDGE: prop:1.7.iii | source/paper.txt#thm-1.6-proof@L516-L516 | increments >= -1: no downward tail, so only upward jumps in the limit
EDGE: thm:1.9.vb | source/paper.txt#thm-1.6-proof@L516-L517 | regularly varying upper tail (1.18) of index d_S/2
EDGE: thm:1.9.vb_centered | source/paper.txt#thm-1.6-proof@L516-L517 | zero mean, needed for the centered alpha in (1,2) FCLT (strict stability)
EDGE: thm:1.6#alpha-ranges | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_S in (1,3/2): centered FCLT regime
EDGE: ext:whi02-thm4.5.1-4.5.3 | source/paper.txt#thm-1.6-proof@L517-L517 | heavy-tailed functional central limit theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The use of the mean-zero sentence of Thm 1.9(vb) is implicit in 'immediate from ... Thm 1.9' (S1 G10).

NODE: thm:1.6#fclt-left.sdp
KIND: application
TITLE: Heavy-tailed FCLT for the time-reversed left half in the SDP case: strictly alpha_S-stable, skewness -sk_S
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_fclt_left_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: SDP; increments X(k)-X(k-1), k <= 0, iid with two-sided tails (1.19),(1.20) of index d_S/2 in (1,3/2) and mean zero
SOURCE_QUANTIFIERS: k -> infinity, local Skorokhod topology
SOURCE_CONCLUSION: {k^{-2/d_S} X(-floor(kt))}_{t>=0} (right-continuous reversal) converges in law to a strictly d_S/2-stable Levy process with skewness -sk_S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered, thm:1.6#alpha-ranges, thm:1.6#skew.sdp, ext:whi02-thm4.5.1-4.5.3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/paper.txt#thm-1.6-proof@L516-L516 | independence of the increments (left half)
EDGE: prop:1.7.ii | source/paper.txt#thm-1.6-proof@L516-L516 | identical distribution of the increments for k <= 0
EDGE: thm:1.9.vb | source/paper.txt#thm-1.6-proof@L516-L517 | two-sided tails (1.19), (1.20)
EDGE: thm:1.9.vb_centered | source/paper.txt#thm-1.6-proof@L516-L517 | E[X(0)-X(-1)] = 0
EDGE: thm:1.6#alpha-ranges | source/paper.txt#thm-1.6-proof@L516-L518 | alpha_S in (1,3/2): centered regime
EDGE: thm:1.6#skew.sdp | source/paper.txt#thm-1.6-proof@L517-L522 | skewness of the limit from the tail ratio
EDGE: ext:whi02-thm4.5.1-4.5.3 | source/paper.txt#thm-1.6-proof@L517-L517 | heavy-tailed functional central limit theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Same remark as the LDP left half on the reversal convention (S1 P1).

NODE: thm:1.6#halves-independent
KIND: step
TITLE: The two halves X restricted to [0,inf) and X(-.) restricted to [0,inf) are asymptotically independent
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_halves_independent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X(k)-X(k-1), k in Z, independent (Prop 1.7(i))
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: the pair of rescaled right half and rescaled reversed left half are built from disjoint independent families, so joint convergence holds with the product of the two marginal limits
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/paper.txt#thm-1.6-proof@L516-L516 | independence of increments over all k in Z, in particular across k >= 1 and k <= 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G10. 'two-sided independent halves' is part of the 'immediate' deduction, not argued in the proof.

NODE: thm:1.6#glue.ldp
KIND: application
TITLE: Gluing and reversal of the two limiting halves in the local Skorokhod topology (LDP)
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_glue_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: joint convergence of the right half and the reversed left half (product limit)
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: the whole-line rescaled Busemann function converges in law in the local Skorokhod topology on R to the process X glued at 0 from the two independent halves (right half as is, left half by right-continuous reversal)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#fclt-right.ldp, thm:1.6#fclt-left.ldp, thm:1.6#halves-independent, ext:standard-skorokhod-continuous-mapping
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#fclt-right.ldp | source/paper.txt#thm-1.6-proof@L516-L522 | right half limit
EDGE: thm:1.6#fclt-left.ldp | source/paper.txt#thm-1.6-proof@L516-L522 | left half limit
EDGE: thm:1.6#halves-independent | source/paper.txt#thm-1.6-proof@L516-L522 | product structure of the joint limit
EDGE: ext:standard-skorokhod-continuous-mapping | source/paper.txt#thm-1.6-proof@L516-L522 | continuity of the gluing/reversal map at 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G10, P1, Q2. The paper does not define 'local Skorokhod topology on R' nor argue that gluing at 0 is continuous (DLQG1: continuous_wholeLineGlueZero).

NODE: thm:1.6#glue.sdp
KIND: application
TITLE: Gluing and reversal of the two limiting halves in the local Skorokhod topology (SDP)
STATEMENT_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: A.thm_1_6_glue_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: joint convergence of the right half and the reversed left half (product limit)
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: the whole-line rescaled Busemann function converges in law in the local Skorokhod topology on R to the process X glued at 0 from the two independent halves (right half as is, left half by right-continuous reversal)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#fclt-right.sdp, thm:1.6#fclt-left.sdp, thm:1.6#halves-independent, ext:standard-skorokhod-continuous-mapping
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#fclt-right.sdp | source/paper.txt#thm-1.6-proof@L516-L522 | right half limit
EDGE: thm:1.6#fclt-left.sdp | source/paper.txt#thm-1.6-proof@L516-L522 | left half limit
EDGE: thm:1.6#halves-independent | source/paper.txt#thm-1.6-proof@L516-L522 | product structure of the joint limit
EDGE: ext:standard-skorokhod-continuous-mapping | source/paper.txt#thm-1.6-proof@L516-L522 | continuity of the gluing/reversal map at 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G10, P1, Q2. The paper does not define 'local Skorokhod topology on R' nor argue that gluing at 0 is continuous (DLQG1: continuous_wholeLineGlueZero).

NODE: thm:1.6.ldp
KIND: theorem
TITLE: Theorem 1.6 (LDP): scaling limit of the Busemann function
STATEMENT_SOURCE: source/paper.txt#thm-1.6@L408-L426
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: paper.thm_1_6_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; X the Busemann function of Proposition 1.5; gamma in (0,sqrt 2), rho in (-1,0) from (1.9)-(1.10); d_L, d_S, sk_L, sk_S as in (1.13); all stable processes strictly stable
SOURCE_QUANTIFIERS: k -> infinity (real k); the whole-line local Skorokhod topology on R; the limit process X (scales not named: existential)
SOURCE_CONCLUSION: {k^{-2/d_L} X(floor(kt))}_{t in R} converges in law to a process X : R -> R such that -X restricted to [0,inf) is a d_L/2-stable subordinator; X(-.) restricted to [0,inf) is a d_L/2-stable Levy process with skewness -sk_L independent of X restricted to [0,inf)
CONSTANT_SCOPE: the scale constants of the limiting stable processes depend on Omega and are not named
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/thm_1_6_ldp.lean
FROZEN_DECL: BipolarUniversality.thm_1_6_ldp
FROZEN_ANCHOR_ID: thm.thm_1_6_ldp.v1
FROZEN_ABI_SHA256: 659e05d8b820603e3f1a086451176ac3eaa62134b915a33dc27fbd73f5ab9ca8
DEPS: thm:1.6#glue.ldp, prop:1.5, def:dL, def:gammaOf, def:skL, def:IsNegStableSubordinatorLaw, def:IsStrictStableLaw, def:busemannScalingPath
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#glue.ldp | source/paper.txt#thm-1.6-proof@L516-L522 | proof of Thm 1.6 ('immediate from Prop 1.7, Thm 1.9 and the heavy-tailed FCLT') assembled in the glue step
EDGE: prop:1.5 | source/paper.txt#thm-1.6@L417-L418 | X is the Busemann function of Proposition 1.5
EDGE: def:dL | source/paper.txt#thm-1.6@L411-L413 | exponent in the scaling k^{-2/d}
EDGE: def:gammaOf | source/paper.txt#thm-1.6@L408-L409 | gamma in the exponents
EDGE: def:skL | source/paper.txt#thm-1.6@L414-L416 | skewness parameter
EDGE: def:IsNegStableSubordinatorLaw | source/paper.txt#thm-1.6@L408-L421 | type of the limit on [0,inf)
EDGE: def:IsStrictStableLaw | source/paper.txt#thm-1.6@L417-L421 | stable process for the left half, all strictly stable
EDGE: def:busemannScalingPath | source/paper.txt#thm-1.6@L419-L423 | the rescaled path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P1: right-continuous reversal for negative times, whole-line cadlag space with local J_1, stable laws via the characteristic exponent with footnote-8 skewness, existential scales). The proof is the paragraph L516-522 (heavy-tailed FCLT, [Whi02, 4.5.1-4.5.3]). Prop 1.7(iv) is not a direct input. L427-430 (comparison with [BG25, Thm 1.6]) excluded.

NODE: thm:1.6.sdp
KIND: theorem
TITLE: Theorem 1.6 (SDP): scaling limit of the Busemann function
STATEMENT_SOURCE: source/paper.txt#thm-1.6@L408-L426
PROOF_SOURCE: source/paper.txt#thm-1.6-proof@L516-L522
CONTRACT_ID: paper.thm_1_6_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; X the Busemann function of Proposition 1.5; gamma in (0,sqrt 2), rho in (-1,0) from (1.9)-(1.10); d_L, d_S, sk_L, sk_S as in (1.13); all stable processes strictly stable
SOURCE_QUANTIFIERS: k -> infinity (real k); the whole-line local Skorokhod topology on R; the limit process X (scales not named: existential)
SOURCE_CONCLUSION: {k^{-2/d_S} X(floor(kt))}_{t in R} converges in law to a process X : R -> R such that X restricted to [0,inf) is a d_S/2-stable Levy process with only upward jumps; X(-.) restricted to [0,inf) is a d_S/2-stable Levy process with skewness -sk_S independent of X restricted to [0,inf)
CONSTANT_SCOPE: the scale constants of the limiting stable processes depend on Omega and are not named
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/thm_1_6_sdp.lean
FROZEN_DECL: BipolarUniversality.thm_1_6_sdp
FROZEN_ANCHOR_ID: thm.thm_1_6_sdp.v1
FROZEN_ABI_SHA256: e3a5dcd9489a51e26e220756ec903e100b1050944b09dd723782acc63f95b8f8
DEPS: thm:1.6#glue.sdp, prop:1.5, def:dS, def:gammaOf, def:skS, def:IsSpectrallyPositiveStableLaw, def:IsStrictStableLaw, def:busemannScalingPath
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#glue.sdp | source/paper.txt#thm-1.6-proof@L516-L522 | proof of Thm 1.6 ('immediate from Prop 1.7, Thm 1.9 and the heavy-tailed FCLT') assembled in the glue step
EDGE: prop:1.5 | source/paper.txt#thm-1.6@L417-L418 | X is the Busemann function of Proposition 1.5
EDGE: def:dS | source/paper.txt#thm-1.6@L411-L413 | exponent in the scaling k^{-2/d}
EDGE: def:gammaOf | source/paper.txt#thm-1.6@L408-L409 | gamma in the exponents
EDGE: def:skS | source/paper.txt#thm-1.6@L414-L416 | skewness parameter
EDGE: def:IsSpectrallyPositiveStableLaw | source/paper.txt#thm-1.6@L423-L426 | type of the limit on [0,inf)
EDGE: def:IsStrictStableLaw | source/paper.txt#thm-1.6@L417-L421 | stable process for the left half, all strictly stable
EDGE: def:busemannScalingPath | source/paper.txt#thm-1.6@L419-L423 | the rescaled path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P1: right-continuous reversal for negative times, whole-line cadlag space with local J_1, stable laws via the characteristic exponent with footnote-8 skewness, existential scales). The proof is the paragraph L516-522 (heavy-tailed FCLT, [Whi02, 4.5.1-4.5.3]). Prop 1.7(iv) is not a direct input. L427-430 (comparison with [BG25, Thm 1.6]) excluded.

NODE: def:MRight
KIND: definition
TITLE: M_r: finite bipolar-oriented planar maps with r right boundary edges
STATEMENT_SOURCE: source/paper.txt#def-1.10@L540-L541
PROOF_SOURCE: -
CONTRACT_ID: paper.MRight
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z_{>=1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M_r = set of finite bipolar-oriented planar maps with r right boundary edges (all sizes and left boundary lengths)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/MRight.lean
FROZEN_DECL: BipolarUniversality.MRight
FROZEN_ANCHOR_ID: def.MRight.v1
FROZEN_ABI_SHA256: 05a52b620d5e1c76f662c7479d1bc9922002dabfb2d1f08f02554acb0854ef37
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (disjoint union over n, l of M_{n,l,r}).

NODE: def:leftTiltedMass
KIND: definition
TITLE: Unnormalized left-tilted weight (l(m)+1) c^{s(m)} prod omega^{f}
STATEMENT_SOURCE: source/paper.txt#eq-1.22@L536-L558
PROOF_SOURCE: -
CONTRACT_ID: paper.leftTiltedMass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_r; s(m) = number of edges, l(m) = number of left-boundary edges, f_{a,b}(m) = number of non-external faces of type (a,b); c = (1 + sum omega_{a,b})^{-1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (l(m)+1) c^{s(m)} prod_{a,b>=1} (omega_{a,b})^{f_{a,b}(m)}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/leftTiltedMass.lean
FROZEN_DECL: BipolarUniversality.leftTiltedMass
FROZEN_ANCHOR_ID: def.leftTiltedMass.v1
FROZEN_ABI_SHA256: 9d8241bc8733f55a4f58caa4fd155e76e3216caa0609f42b5b775b9a5450bb41
DEPS: def:MRight, eq:1.6, def:1.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:MRight | source/paper.txt#eq-1.22@L540-L547 | domain M_r
EDGE: eq:1.6 | source/paper.txt#eq-1.22@L558-L559 | c = nu(1,-1) = (1+sum omega)^{-1}
EDGE: def:1.3 | source/paper.txt#eq-1.22@L536-L539 | face types f_{a,b} and weights omega as in Definition 1.3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Notation s(m), f_{a,b}(m), l(m) (L536-539) folded in.

NODE: def:leftTiltedTotal
KIND: definition
TITLE: Normalizing constant C~_r of (1.22)
STATEMENT_SOURCE: source/paper.txt#eq-1.22@L556-L564
PROOF_SOURCE: -
CONTRACT_ID: paper.leftTiltedTotal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z_{>=1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: C~_r = sum_{m in M_r} (l(m)+1) c^{s(m)} prod omega^{f(m)} (total unnormalized mass)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/leftTiltedTotal.lean
FROZEN_DECL: BipolarUniversality.leftTiltedTotal
FROZEN_ANCHOR_ID: def.leftTiltedTotal.v1
FROZEN_ABI_SHA256: 792f7e3d11266d33fa0ff8ad30b22550472cf5cbb3666f5f0336ef53f2212424
DEPS: def:leftTiltedMass
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftTiltedMass | source/paper.txt#eq-1.22@L556-L560 | summand
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Footnote 9 (positivity) at L601-603: see def:1.10.wd.

NODE: def:leftTiltedLaw
KIND: definition
TITLE: Left-tilted random Omega-weighted map M~(r) (Definition 1.10, eq 1.22)
STATEMENT_SOURCE: source/paper.txt#def-1.10@L540-L561
PROOF_SOURCE: -
CONTRACT_ID: paper.leftTiltedLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z_{>=1}; C~_r finite and positive
SOURCE_QUANTIFIERS: m ranges over M_r
SOURCE_CONCLUSION: P[M~(r) = m] = C~_r^{-1} (l(m)+1) c^{s(m)} prod omega_{a,b}^{f_{a,b}(m)} for m in M_r, 0 otherwise
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/leftTiltedLaw.lean
FROZEN_DECL: BipolarUniversality.leftTiltedLaw
FROZEN_ANCHOR_ID: def.leftTiltedLaw.v1
FROZEN_ABI_SHA256: 2ef110720fffef6c8f521e590e16a2777e2c0cb26d189feebe9f483b1e0e55a5
DEPS: def:leftTiltedMass, def:leftTiltedTotal
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftTiltedMass | source/paper.txt#eq-1.22@L544-L553 | numerator of (1.22)
EDGE: def:leftTiltedTotal | source/paper.txt#eq-1.22@L550-L560 | denominator C~_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Well-definedness: def:1.10.wd, def:1.10.prob.

NODE: def:1.10.wd
KIND: theorem
TITLE: Definition 1.10 is well defined: 0 < C~_r < infinity
STATEMENT_SOURCE: source/paper.txt#def-1.10-wd@L556-L564
PROOF_SOURCE: source/paper.txt#lem-7.1@L4640-L4673
CONTRACT_ID: paper.def_1_10_wellDefined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z_{>=1}; Omega standing; footnote 9 (positivity of some weighted map in M_r)
SOURCE_QUANTIFIERS: r in Z_{>=1}
SOURCE_CONCLUSION: 0 < C~_r < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/def_1_10_wellDefined.lean
FROZEN_DECL: BipolarUniversality.def_1_10_wellDefined
FROZEN_ANCHOR_ID: thm.def_1_10_wellDefined.v1
FROZEN_ABI_SHA256: fba270dc05362a5906ede39dc39533458aedd4264f28093abde714357dcb6e31
DEPS: def:1.10.wd#proof, def:leftTiltedTotal
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.10.wd#proof | source/paper.txt#def-1.10-wd@L563-L564 | finiteness: Lemma 7.1 (proof owned by slice E)
EDGE: def:leftTiltedTotal | source/paper.txt#def-1.10-wd@L556-L560 | C~_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement is the well-definedness claim 'see Lemma 7.1', L563-564; positivity from footnote 9, which holds for every Omega via the path of r edges, S1 T5).

NODE: def:1.10.prob
KIND: theorem
TITLE: Definition 1.10 defines a probability law on M_r
STATEMENT_SOURCE: source/paper.txt#def-1.10-prob@L540-L564
PROOF_SOURCE: source/paper.txt#lem-7.1@L4640-L4673
CONTRACT_ID: paper.def_1_10_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z_{>=1}; Omega standing
SOURCE_QUANTIFIERS: r in Z_{>=1}
SOURCE_CONCLUSION: (1.22) is a probability measure on M_r
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/def_1_10_prob.lean
FROZEN_DECL: BipolarUniversality.def_1_10_prob
FROZEN_ANCHOR_ID: thm.def_1_10_prob.v1
FROZEN_ABI_SHA256: 894b2e4dea2af50df2a032ee609cde9c4c39da443d7ad1dec3260ec9f6fe5eb0
DEPS: def:1.10.prob#proof, def:leftTiltedLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.10.prob#proof | source/paper.txt#def-1.10-prob@L563-L564 | proof assembly (owned by slice E)
EDGE: def:leftTiltedLaw | source/paper.txt#def-1.10-prob@L540-L561 | the law (1.22)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO companion of def:1.10.wd).

NODE: def:IsRightBdyVtx
KIND: definition
TITLE: Vertices on the right boundary of a finite bipolar-oriented map
STATEMENT_SOURCE: source/paper.txt#cor-1.11@L577-L580
PROOF_SOURCE: -
CONTRACT_ID: paper.IsRightBdyVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M a finite bipolar-oriented planar map
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v is an endpoint of a right boundary edge of M
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsRightBdyVtx.lean
FROZEN_DECL: BipolarUniversality.IsRightBdyVtx
FROZEN_ANCHOR_ID: def.IsRightBdyVtx.v1
FROZEN_ABI_SHA256: 39f584e819d0699749166fcce055cf7e1fc055c3fba5b38234c070e164f5cc0f
DEPS: def:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2 | source/paper.txt#cor-1.11@L586-L587 | right boundary of a bipolar map (the lower-right boundary without missing edges)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (Cor 1.11 third bullet; convention of [BGW26a, Def 2.2]).

NODE: cor:1.11
KIND: theorem
TITLE: Corollary 1.11: directed distances in the left-tilted map
STATEMENT_SOURCE: source/paper.txt#cor-1.11@L567-L591
PROOF_SOURCE: source/paper.txt#cor-1.11-proof@L4799-L4817
CONTRACT_ID: paper.cor_1_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_L, d_S as in (1.13); r in Z_{>=1}; M~(r) a left-tilted Omega-weighted map with right boundary length r (Def 1.10); Source(r), Sink(r) its source and sink; delta in (0,1)
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta) > 1 (one C for the three bullets); for each r in Z_{>=1}, with probability at least 1 - delta
SOURCE_CONCLUSION: (a) C^{-1} r^{2/d_L} <= LDP_{M~(r)}(Source(r),Sink(r)) <= C r^{2/d_L}; (b) SDP_{M~(r)}(Source(r),Sink(r)) <= C r^{2/d_S}; (c) there exists a vertex y on the right boundary of M~(r) with SDP_{M~(r)}(Source(r),y) >= C^{-1} r^{2/d_S}
CONSTANT_SCOPE: C depends on delta (and Omega) only; not on r
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/cor_1_11.lean
FROZEN_DECL: BipolarUniversality.cor_1_11
FROZEN_ANCHOR_ID: thm.cor_1_11.v1
FROZEN_ABI_SHA256: d9cb9685a0f7a0960b3b2eecb7c52961d9e56935c53a5c7f76788c6693754e55
DEPS: cor:1.11#proof, def:1.10.prob, def:leftTiltedLaw, def:MRight, def:IsRightBdyVtx, def:dL, def:dS, def:gammaOf, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.11#proof | source/paper.txt#cor-1.11@L567-L591 | proof assembly (Cor 7.3 and the [BG25 Section 7] adaptations; owned by slice E)
EDGE: def:1.10.prob | source/paper.txt#cor-1.11@L567-L569 | the law of Definition 1.10 is a probability measure
EDGE: def:leftTiltedLaw | source/paper.txt#cor-1.11@L567-L569 | left-tilted map M~(r)
EDGE: def:MRight | source/paper.txt#cor-1.11@L567-L569 | state space M_r
EDGE: def:IsRightBdyVtx | source/paper.txt#cor-1.11@L586-L587 | right boundary vertex y in the third bullet
EDGE: def:dL | source/paper.txt#cor-1.11@L577-L579 | d_L
EDGE: def:dS | source/paper.txt#cor-1.11@L581-L590 | d_S
EDGE: def:gammaOf | source/paper.txt#cor-1.11@L567-L568 | d_L, d_S as functions of gamma
EDGE: def:1.2 | source/paper.txt#cor-1.11@L577-L590 | LDP and SDP between Source(r) and Sink(r) or y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-12: joint statement, bullet (c) quantified over every representative of the isomorphism class). Edge-count consequence (L594-599, L608-614, via [BG25 Lemma 7.9]) excluded by R2. Definitions 1.1, 1.2 (LDP/SDP, L140-155) are pre-excluded by R2 (the sealed XDPKind.dist models them).

NODE: def:StageVtx
KIND: definition
TITLE: Vertex set V(M_{0,n}) of a KMSW stage map
STATEMENT_SOURCE: source/paper.txt#cell-M0n@L614-L631
PROOF_SOURCE: -
CONTRACT_ID: paper.StageVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s a KMSW state (the map M_{0,n} built from Z restricted to [0,n])
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: V(M_{0,n}) = the vertices of the map produced by the KMSW procedure (including endpoints of missing edges)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/StageVtx.lean
FROZEN_DECL: BipolarUniversality.StageVtx
FROZEN_ANCHOR_ID: def.StageVtx.v1
FROZEN_ABI_SHA256: a156f78b428e8d870df6a3cade9c7c90df402495b86720bd78f90717ebfbf324
DEPS: def:3.3#cell-M0n, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#cell-M0n | source/paper.txt#cell-M0n@L616-L620 | M_{0,n}
EDGE: def:3.1 | source/paper.txt#cell-M0n@L614-L631 | vertices of a map with missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2: StageVtx).

NODE: def:instQuiverStageVtx
KIND: definition
TITLE: Directed edges of the stage map M_{0,n} (non-missing edges only)
STATEMENT_SOURCE: source/paper.txt#cell-M0n@L614-L631
PROOF_SOURCE: -
CONTRACT_ID: paper.instQuiverStageVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s a KMSW state
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E(M_{0,n}) = present (non-missing) edges, each from its tail to its head; directed paths, LDP and SDP of M_{0,n} are those of this graph (missing edges are not edges, Def 3.1)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/instQuiverStageVtx.lean
FROZEN_DECL: BipolarUniversality.instQuiverStageVtx
FROZEN_ANCHOR_ID: def.instQuiverStageVtx.v1
FROZEN_ABI_SHA256: 167d664525d8f7a321ac6e93d1d232dbb2cb12b8e442b8826111593b4dd1f120
DEPS: def:StageVtx, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:StageVtx | source/paper.txt#cell-M0n@L614-L631 | vertex set
EDGE: def:3.1 | source/paper.txt#cell-M0n@L657-L658 | footnote 10: M_{0,n} is a map with missing edges following Definition 3.1; missing edges are not edges of the quiver
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2).

NODE: def:IsLowerBdyVtx
KIND: definition
TITLE: Vertices on the lower boundary of M_{0,n}
STATEMENT_SOURCE: source/paper.txt#cor-1.12-bdy@L639-L642
PROOF_SOURCE: -
CONTRACT_ID: paper.IsLowerBdyVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} a KMSW stage map
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v lies on the lower boundary of M_{0,n} (its intersection with the boundary of M_{0,inf}; alternatively, Definition 3.2: union of the lower-left and lower-right boundaries)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsLowerBdyVtx.lean
FROZEN_DECL: BipolarUniversality.IsLowerBdyVtx
FROZEN_ANCHOR_ID: def.IsLowerBdyVtx.v1
FROZEN_ABI_SHA256: 02a1df21f79d5fda462dff764ec77b485fa2221812d597411c0e5d198a23f4a9
DEPS: def:3.2, def:1.4, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2 | source/paper.txt#cor-1.12-bdy@L641-L642 | 'See Definition 3.2 for an alternative definition'
EDGE: def:1.4 | source/paper.txt#cor-1.12-bdy@L639-L640 | boundary of M_{0,inf}
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.12-bdy@L639-L641 | the cell
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2: Def 3.2 reading).

NODE: def:IsUpperBdyVtx
KIND: definition
TITLE: Vertices on the upper boundary of M_{0,n}
STATEMENT_SOURCE: source/paper.txt#cor-1.12-bdy@L639-L642
PROOF_SOURCE: -
CONTRACT_ID: paper.IsUpperBdyVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} a KMSW stage map
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v lies on the upper boundary of M_{0,n} (its boundary intersected with M_{n,inf}; alternatively, union of the upper-left and upper-right boundaries of Definition 3.2)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsUpperBdyVtx.lean
FROZEN_DECL: BipolarUniversality.IsUpperBdyVtx
FROZEN_ANCHOR_ID: def.IsUpperBdyVtx.v1
FROZEN_ABI_SHA256: 13e3b2fea8ed718bad83c047d9d1e2d167bf065db380907bcb126083cb56f692
DEPS: def:3.2, def:3.3#cell-M0n, def:1.4#kmsw-explored
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2 | source/paper.txt#cor-1.12-bdy@L641-L642 | 'See Definition 3.2 for an alternative definition'
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.12-bdy@L639-L641 | the cell
EDGE: def:1.4#kmsw-explored | source/paper.txt#cor-1.12-bdy@L640-L641 | submap M_{n,inf} explored after time n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2).

NODE: def:HasOutEdge
KIND: definition
TITLE: Vertex with an outgoing non-missing edge
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L647-L648
PROOF_SOURCE: -
CONTRACT_ID: paper.HasOutEdge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} a KMSW stage map
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v is the tail of a non-missing edge
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/HasOutEdge.lean
FROZEN_DECL: BipolarUniversality.HasOutEdge
FROZEN_ANCHOR_ID: def.HasOutEdge.v1
FROZEN_ABI_SHA256: a865e086c835543820f877ba15c48fdcb9f09ea1e968f757d416684471c7615b
DEPS: def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#cor-1.13@L647-L648 | non-missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:HasInEdge
KIND: definition
TITLE: Vertex with an incoming non-missing edge
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L650-L651
PROOF_SOURCE: -
CONTRACT_ID: paper.HasInEdge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} a KMSW stage map
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v is the head of a non-missing edge
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/HasInEdge.lean
FROZEN_DECL: BipolarUniversality.HasInEdge
FROZEN_ANCHOR_ID: def.HasInEdge.v1
FROZEN_ABI_SHA256: a318f556812d924f6ed3c3228ba3290873e87f657a607b63a5a0d6fdfbd208fd
DEPS: def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#cor-1.13@L650-L651 | non-missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:IsLRHeadVtx
KIND: definition
TITLE: Lower boundary vertices to the right of the root edge
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L653-L655
PROOF_SOURCE: -
CONTRACT_ID: paper.IsLRHeadVtx
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} a KMSW stage map with root edge lambda_0 from x_0 to x_1
SOURCE_QUANTIFIERS: v a vertex
SOURCE_CONCLUSION: v lies on the lower boundary of M_{0,n} to the right of lambda_0, i.e. v is the head of an edge of the lower-right boundary chain (x_1 included, R4 P2)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/IsLRHeadVtx.lean
FROZEN_DECL: BipolarUniversality.IsLRHeadVtx
FROZEN_ANCHOR_ID: def.IsLRHeadVtx.v1
FROZEN_ABI_SHA256: 0d12a0f6dd178a47b6305e68a46504155afd03bb50e548390f5036ab2c49ff79
DEPS: def:3.2, def:1.4#xk
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2 | source/paper.txt#cor-1.13@L653-L655 | lower-right boundary
EDGE: def:1.4#xk | source/paper.txt#cor-1.13@L654-L655 | root edge lambda_0 from x_0 to x_1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2: x_1 included in 'right of lambda_0').

NODE: cor:1.12
KIND: theorem
TITLE: Corollary 1.12: LDP diameter of the size-n KMSW cell M_{0,n} (1.23)
STATEMENT_SOURCE: source/paper.txt#cor-1.12@L632-L637
PROOF_SOURCE: source/paper.txt#cor-1.12-proof@L4611-L4615
CONTRACT_ID: paper.cor_1_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_L as in (1.13); delta in (0,1); LDP_{M_{0,n}}(x,y) = -infinity if there is no directed path
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta) > 1; for each n in Z_{>=1}, with probability at least 1 - delta
SOURCE_CONCLUSION: C^{-1} n^{1/d_L} <= sup{LDP_{M_{0,n}}(x,y) : x,y in V(M_{0,n})} <= C n^{1/d_L} (1.23)
CONSTANT_SCOPE: C depends on delta (and Omega) only; not on n
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/cor_1_12.lean
FROZEN_DECL: BipolarUniversality.cor_1_12
FROZEN_ANCHOR_ID: thm.cor_1_12.v1
FROZEN_ABI_SHA256: 1882c308dae62087daadbd369be0e02e45cfba4b0720ef9eaf67ecfeeb20d305
DEPS: cor:1.12#proof, def:dL, def:StageVtx, def:instQuiverStageVtx, def:3.3#cell-M0n, def:gammaOf, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.12#proof | source/paper.txt#cor-1.12@L632-L637 | proof assembly (BG25 Section 7 adaptations; owned by slice E)
EDGE: def:dL | source/paper.txt#cor-1.12@L632-L635 | d_L
EDGE: def:StageVtx | source/paper.txt#cor-1.12@L632-L637 | vertices of M_{0,n}
EDGE: def:instQuiverStageVtx | source/paper.txt#cor-1.12@L632-L637 | edges and directed paths of M_{0,n}
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.12@L633-L635 | the map M_{0,n} in (1.23)
EDGE: def:gammaOf | source/paper.txt#cor-1.12@L632-L633 | d_L as a function of gamma
EDGE: def:1.2 | source/paper.txt#cor-1.12@L635-L637 | LDP_{M_{0,n}}(x,y) and the convention -infinity when there is no directed path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. eq (1.23) folded in. S1 G15: sup over V(M_{0,n}) in EReal.

NODE: cor:1.13
KIND: theorem
TITLE: Corollary 1.13: SDP across the size-n KMSW cell
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L644-L655
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4617-L4637
CONTRACT_ID: paper.cor_1_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_S as in (1.13); delta in (0,1); lower and upper boundaries of M_{0,n} as in Def 3.2; SDP = infinity if no path
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta) > 1 (one C for the three bullets); for each n in Z_{>=1}, with probability at least 1 - delta
SOURCE_CONCLUSION: (a) every vertex x on the lower boundary with an outgoing non-missing edge has a vertex y on the upper boundary with SDP_{M_{0,n}}(x,y) <= C n^{1/d_S}; (b) every vertex y on the upper boundary with an incoming non-missing edge has a vertex x on the lower boundary with SDP_{M_{0,n}}(x,y) <= C n^{1/d_S}; (c) there exists a vertex y on the lower boundary, to the right of the root edge lambda_0 from x_0 to x_1, with SDP_{M_{0,n}}(x_0,y) >= C^{-1} n^{1/d_S}
CONSTANT_SCOPE: C depends on delta (and Omega) only; not on n
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/cor_1_13.lean
FROZEN_DECL: BipolarUniversality.cor_1_13
FROZEN_ANCHOR_ID: thm.cor_1_13.v1
FROZEN_ABI_SHA256: f40574f6e47b676c9af7e726b106ef156ae0487ce04464bad628b8984cd0d698
DEPS: cor:1.13#proof, def:dS, def:IsLowerBdyVtx, def:IsUpperBdyVtx, def:HasOutEdge, def:HasInEdge, def:IsLRHeadVtx, def:StageVtx, def:instQuiverStageVtx, def:3.3#cell-M0n, def:gammaOf, def:1.2
ROUTES: -
ROUTE_FOR: -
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-12 joint statement; R4 P2 Def 3.2 boundary reading).

NODE: ex:1.4.triangulation#weights
KIND: step
TITLE: The uniform bipolar-oriented triangulations weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-triangulation@L665-L675
PROOF_SOURCE: source/paper.txt#ex-triangulation@L665-L675
CONTRACT_ID: A.ex_1_4_triangulation_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{1,2} = omega_{2,1} = 1 and omega_{a,b} = 0 otherwise
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) and (1.4) by finite sums (sum (a-1) omega = omega_{2,1} = 1 = sum (b-1) omega), (1.5) since omega_{1,2} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.triangulation#nu
KIND: step
TITLE: Step law nu of the uniform bipolar-oriented triangulations family
STATEMENT_SOURCE: source/paper.txt#ex-triangulation@L665-L675
PROOF_SOURCE: source/paper.txt#ex-triangulation@L665-L675
CONTRACT_ID: A.ex_1_4_triangulation_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{1,2} = omega_{2,1} = 1 and omega_{a,b} = 0 otherwise; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu(1,-1) = nu(-1,0) = nu(0,1) = 1/3 (all other steps have mass 0) (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.triangulation#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-triangulation@L665-L675 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.triangulation#weights | source/paper.txt#ex-triangulation@L665-L675 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.triangulation#rho
KIND: step
TITLE: Correlation rho of the uniform bipolar-oriented triangulations family
STATEMENT_SOURCE: source/paper.txt#ex-triangulation@L665-L675
PROOF_SOURCE: source/paper.txt#ex-triangulation@L665-L675
CONTRACT_ID: A.ex_1_4_triangulation_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho = -1/2 (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.triangulation#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-triangulation@L665-L675 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-triangulation@L665-L675 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.triangulation#nu | source/paper.txt#ex-triangulation@L665-L675 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.triangulation#gamma
KIND: step
TITLE: Parameter gamma of the uniform bipolar-oriented triangulations family
STATEMENT_SOURCE: source/paper.txt#ex-triangulation@L665-L675
PROOF_SOURCE: source/paper.txt#ex-triangulation@L665-L675
CONTRACT_ID: A.ex_1_4_triangulation_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma = sqrt(4/3) (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.triangulation#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-triangulation@L665-L675 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-triangulation@L665-L675 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.triangulation#rho | source/paper.txt#ex-triangulation@L665-L675 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.triangulation
KIND: theorem
TITLE: Section 1.4 example: uniform bipolar-oriented triangulations
STATEMENT_SOURCE: source/paper.txt#ex-triangulation@L665-L675
PROOF_SOURCE: source/paper.txt#ex-triangulation@L665-L675
CONTRACT_ID: paper.example_triangulation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{1,2} = omega_{2,1} = 1 and omega_{a,b} = 0 otherwise
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: nu(1,-1) = nu(-1,0) = nu(0,1) = 1/3 (all other steps have mass 0); rho = -1/2; gamma = sqrt(4/3)
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_triangulation.lean
FROZEN_DECL: BipolarUniversality.example_triangulation
FROZEN_ANCHOR_ID: thm.example_triangulation.v1
FROZEN_ABI_SHA256: 6e059c67e998e195fe4761b90035a7589eb27f79590ce5cbd1951d733d2010fb
DEPS: ex:1.4.triangulation#weights, ex:1.4.triangulation#nu, ex:1.4.triangulation#rho, ex:1.4.triangulation#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.triangulation#weights | source/paper.txt#ex-triangulation@L665-L675 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.triangulation#nu | source/paper.txt#ex-triangulation@L665-L675 | the stated step law
EDGE: ex:1.4.triangulation#rho | source/paper.txt#ex-triangulation@L665-L675 | the stated rho
EDGE: ex:1.4.triangulation#gamma | source/paper.txt#ex-triangulation@L665-L675 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.baxter#weights
KIND: step
TITLE: The uniform bipolar-oriented maps (Baxter permutations) weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-baxter@L676-L690
PROOF_SOURCE: source/paper.txt#ex-baxter@L676-L690
CONTRACT_ID: A.ex_1_4_baxter_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-(a+b)}, a,b >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) and (1.4) by geometric sums (sum (a-1) 2^{-a-b} = 1/2 * ... = 1), (1.5) since omega_{1,2} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.baxter#nu
KIND: step
TITLE: Step law nu of the uniform bipolar-oriented maps (Baxter permutations) family
STATEMENT_SOURCE: source/paper.txt#ex-baxter@L676-L690
PROOF_SOURCE: source/paper.txt#ex-baxter@L676-L690
CONTRACT_ID: A.ex_1_4_baxter_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-(a+b)}, a,b >= 1; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu(1,-1) = 1/2 and nu(-x,y) = 2^{-x-y-3} for x,y >= 0 (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.baxter#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-baxter@L676-L690 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.baxter#weights | source/paper.txt#ex-baxter@L676-L690 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.baxter#rho
KIND: step
TITLE: Correlation rho of the uniform bipolar-oriented maps (Baxter permutations) family
STATEMENT_SOURCE: source/paper.txt#ex-baxter@L676-L690
PROOF_SOURCE: source/paper.txt#ex-baxter@L676-L690
CONTRACT_ID: A.ex_1_4_baxter_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho = -1/2 (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.baxter#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-baxter@L676-L690 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-baxter@L676-L690 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.baxter#nu | source/paper.txt#ex-baxter@L676-L690 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.baxter#gamma
KIND: step
TITLE: Parameter gamma of the uniform bipolar-oriented maps (Baxter permutations) family
STATEMENT_SOURCE: source/paper.txt#ex-baxter@L676-L690
PROOF_SOURCE: source/paper.txt#ex-baxter@L676-L690
CONTRACT_ID: A.ex_1_4_baxter_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma = sqrt(4/3) (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.baxter#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-baxter@L676-L690 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-baxter@L676-L690 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.baxter#rho | source/paper.txt#ex-baxter@L676-L690 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.baxter
KIND: theorem
TITLE: Section 1.4 example: uniform bipolar-oriented maps (Baxter permutations)
STATEMENT_SOURCE: source/paper.txt#ex-baxter@L676-L690
PROOF_SOURCE: source/paper.txt#ex-baxter@L676-L690
CONTRACT_ID: paper.example_baxter
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-(a+b)}, a,b >= 1
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: nu(1,-1) = 1/2 and nu(-x,y) = 2^{-x-y-3} for x,y >= 0; rho = -1/2; gamma = sqrt(4/3)
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_baxter.lean
FROZEN_DECL: BipolarUniversality.example_baxter
FROZEN_ANCHOR_ID: thm.example_baxter.v1
FROZEN_ABI_SHA256: 0b6c2e587642b5d81d0cbcb20f1ccd3e5920988ebaae0cca3becaed90ebbb402
DEPS: ex:1.4.baxter#weights, ex:1.4.baxter#nu, ex:1.4.baxter#rho, ex:1.4.baxter#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.baxter#weights | source/paper.txt#ex-baxter@L676-L690 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.baxter#nu | source/paper.txt#ex-baxter@L676-L690 | the stated step law
EDGE: ex:1.4.baxter#rho | source/paper.txt#ex-baxter@L676-L690 | the stated rho
EDGE: ex:1.4.baxter#gamma | source/paper.txt#ex-baxter@L676-L690 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.kangulation#weights
KIND: step
TITLE: The bipolar-oriented k-angulations (k >= 3) weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-kangulation@L703-L713
PROOF_SOURCE: source/paper.txt#ex-kangulation@L703-L713
CONTRACT_ID: A.ex_1_4_kangulation_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = (2/((k-1)(k-2))) 1_{a+b=k}, a,b >= 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) finite sum; (1.4) sum (a-1) omega = (2/((k-1)(k-2))) sum_{a=1}^{k-1} (a-1) = 1; (1.5) since omega_{1,k-1} != 0 with k - 1 != 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.kangulation#nu
KIND: step
TITLE: Step law nu of the bipolar-oriented k-angulations (k >= 3) family
STATEMENT_SOURCE: source/paper.txt#ex-kangulation@L703-L713
PROOF_SOURCE: source/paper.txt#ex-kangulation@L703-L713
CONTRACT_ID: A.ex_1_4_kangulation_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = (2/((k-1)(k-2))) 1_{a+b=k}, a,b >= 1; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu(1,-1) = (k-2)/k and nu(-x,y) = (2/(k(k-1))) 1_{x+y=k-2} for x,y >= 0 (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.kangulation#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-kangulation@L703-L713 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.kangulation#weights | source/paper.txt#ex-kangulation@L703-L713 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.kangulation#rho
KIND: step
TITLE: Correlation rho of the bipolar-oriented k-angulations (k >= 3) family
STATEMENT_SOURCE: source/paper.txt#ex-kangulation@L703-L713
PROOF_SOURCE: source/paper.txt#ex-kangulation@L703-L713
CONTRACT_ID: A.ex_1_4_kangulation_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho = -1/2 (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.kangulation#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-kangulation@L703-L713 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-kangulation@L703-L713 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.kangulation#nu | source/paper.txt#ex-kangulation@L703-L713 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.kangulation#gamma
KIND: step
TITLE: Parameter gamma of the bipolar-oriented k-angulations (k >= 3) family
STATEMENT_SOURCE: source/paper.txt#ex-kangulation@L703-L713
PROOF_SOURCE: source/paper.txt#ex-kangulation@L703-L713
CONTRACT_ID: A.ex_1_4_kangulation_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma = sqrt(4/3) (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.kangulation#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-kangulation@L703-L713 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-kangulation@L703-L713 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.kangulation#rho | source/paper.txt#ex-kangulation@L703-L713 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.kangulation
KIND: theorem
TITLE: Section 1.4 example: bipolar-oriented k-angulations (k >= 3)
STATEMENT_SOURCE: source/paper.txt#ex-kangulation@L703-L713
PROOF_SOURCE: source/paper.txt#ex-kangulation@L703-L713
CONTRACT_ID: paper.example_kangulation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 3 fixed; omega_{a,b} = (2/((k-1)(k-2))) 1_{a+b=k}, a,b >= 1
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: nu(1,-1) = (k-2)/k and nu(-x,y) = (2/(k(k-1))) 1_{x+y=k-2} for x,y >= 0; rho = -1/2; gamma = sqrt(4/3)
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_kangulation.lean
FROZEN_DECL: BipolarUniversality.example_kangulation
FROZEN_ANCHOR_ID: thm.example_kangulation.v1
FROZEN_ABI_SHA256: 196af70e703fc2388724035a6b6b19b4fa8c3c59500a529e6575da868cf4ce36
DEPS: ex:1.4.kangulation#weights, ex:1.4.kangulation#nu, ex:1.4.kangulation#rho, ex:1.4.kangulation#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.kangulation#weights | source/paper.txt#ex-kangulation@L703-L713 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.kangulation#nu | source/paper.txt#ex-kangulation@L703-L713 | the stated step law
EDGE: ex:1.4.kangulation#rho | source/paper.txt#ex-kangulation@L703-L713 | the stated rho
EDGE: ex:1.4.kangulation#gamma | source/paper.txt#ex-kangulation@L703-L713 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.schnyder#weights
KIND: step
TITLE: The Schnyder-wood decorated maps (1.24) weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-schnyder@L715-L727
PROOF_SOURCE: source/paper.txt#ex-schnyder@L715-L727
CONTRACT_ID: A.ex_1_4_schnyder_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-a} 1_{b=2}, a,b >= 1 (1.24)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3), (1.4) by geometric sums (sum (a-1) 2^{-a} = 1, sum (b-1) omega = sum_a 2^{-a} = 1), (1.5) since omega_{1,2} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.schnyder#nu
KIND: step
TITLE: Step law nu of the Schnyder-wood decorated maps (1.24) family
STATEMENT_SOURCE: source/paper.txt#ex-schnyder@L715-L727
PROOF_SOURCE: source/paper.txt#ex-schnyder@L715-L727
CONTRACT_ID: A.ex_1_4_schnyder_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-a} 1_{b=2}, a,b >= 1 (1.24); nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu(1,-1) = 1/2 and nu(-1,y) = 2^{-y-2} for y >= 0 (nu(-x,y) = 0 for x != 1) (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.schnyder#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-schnyder@L715-L727 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.schnyder#weights | source/paper.txt#ex-schnyder@L715-L727 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.schnyder#rho
KIND: step
TITLE: Correlation rho of the Schnyder-wood decorated maps (1.24) family
STATEMENT_SOURCE: source/paper.txt#ex-schnyder@L715-L727
PROOF_SOURCE: source/paper.txt#ex-schnyder@L715-L727
CONTRACT_ID: A.ex_1_4_schnyder_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho = -1/sqrt 2 (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.schnyder#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-schnyder@L715-L727 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-schnyder@L715-L727 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.schnyder#nu | source/paper.txt#ex-schnyder@L715-L727 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.schnyder#gamma
KIND: step
TITLE: Parameter gamma of the Schnyder-wood decorated maps (1.24) family
STATEMENT_SOURCE: source/paper.txt#ex-schnyder@L715-L727
PROOF_SOURCE: source/paper.txt#ex-schnyder@L715-L727
CONTRACT_ID: A.ex_1_4_schnyder_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma = 1 (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.schnyder#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-schnyder@L715-L727 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-schnyder@L715-L727 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.schnyder#rho | source/paper.txt#ex-schnyder@L715-L727 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.schnyder
KIND: theorem
TITLE: Section 1.4 example: Schnyder-wood decorated maps (1.24)
STATEMENT_SOURCE: source/paper.txt#ex-schnyder@L715-L727
PROOF_SOURCE: source/paper.txt#ex-schnyder@L715-L727
CONTRACT_ID: paper.example_schnyder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = 2^{-a} 1_{b=2}, a,b >= 1 (1.24)
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: nu(1,-1) = 1/2 and nu(-1,y) = 2^{-y-2} for y >= 0 (nu(-x,y) = 0 for x != 1); rho = -1/sqrt 2; gamma = 1
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_schnyder.lean
FROZEN_DECL: BipolarUniversality.example_schnyder
FROZEN_ANCHOR_ID: thm.example_schnyder.v1
FROZEN_ABI_SHA256: 48359317950a9945060e157256308d3369499a3e7afb38a422e6f67930a37b59
DEPS: ex:1.4.schnyder#weights, ex:1.4.schnyder#nu, ex:1.4.schnyder#rho, ex:1.4.schnyder#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.schnyder#weights | source/paper.txt#ex-schnyder@L715-L727 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.schnyder#nu | source/paper.txt#ex-schnyder@L715-L727 | the stated step law
EDGE: ex:1.4.schnyder#rho | source/paper.txt#ex-schnyder@L715-L727 | the stated rho
EDGE: ex:1.4.schnyder#gamma | source/paper.txt#ex-schnyder@L715-L727 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.strong_baxter#q
KIND: step
TITLE: Existence and uniqueness of the parameter q for the strong Baxter permutations family
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: A.ex_1_4_strong_baxter_q
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q ranges over (0,1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: q in (0,1) the unique solution of q^3 = (1-q)^2 (existence and uniqueness)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(a). Existence/uniqueness of q is asserted ('the unique solution') without argument (monotone function, intermediate value theorem).

NODE: ex:1.4.strong_baxter#weights
KIND: step
TITLE: The strong Baxter permutations weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: A.ex_1_4_strong_baxter_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = q^{a+b} 1_{{a=1} or {b=1}}, with q as in the hypothesis ; q in (0,1) the unique solution of q^3 = (1-q)^2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) by geometric sums; (1.4): sum (a-1) q^{a+b} 1_{a=1 or b=1} = q^3/(1-q)^2 = 1 by the defining equation; (1.5) since omega_{1,2} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ex:1.4.strong_baxter#q
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.strong_baxter#q | source/paper.txt#ex-strong_baxter@L744-L758 | the normalization (1.4) follows from the defining equation of q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.strong_baxter#nu
KIND: step
TITLE: Step law nu of the strong Baxter permutations family
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: A.ex_1_4_strong_baxter_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega_{a,b} = q^{a+b} 1_{{a=1} or {b=1}}, with q as in the hypothesis; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: c = (1-q)/(1-q+q^2+q^3), nu(1,-1) = c, nu(0,0) = c q^2, nu(-x,0) = c q^{x+2} (x >= 1), nu(0,y) = c q^{y+2} (y >= 1) (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.strong_baxter#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-strong_baxter@L744-L758 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.strong_baxter#weights | source/paper.txt#ex-strong_baxter@L744-L758 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.strong_baxter#rho
KIND: step
TITLE: Correlation rho of the strong Baxter permutations family
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: A.ex_1_4_strong_baxter_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho = -(1-q)/2 (approximately -0.215) (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.strong_baxter#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-strong_baxter@L744-L758 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-strong_baxter@L744-L758 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.strong_baxter#nu | source/paper.txt#ex-strong_baxter@L744-L758 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.strong_baxter#gamma
KIND: step
TITLE: Parameter gamma of the strong Baxter permutations family
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: A.ex_1_4_strong_baxter_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma = ((4/pi) arccos((1-q)/2))^{1/2} (approximately 1.313) (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.strong_baxter#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-strong_baxter@L744-L758 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-strong_baxter@L744-L758 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.strong_baxter#rho | source/paper.txt#ex-strong_baxter@L744-L758 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.strong_baxter
KIND: theorem
TITLE: Section 1.4 example: strong Baxter permutations
STATEMENT_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
PROOF_SOURCE: source/paper.txt#ex-strong_baxter@L744-L758
CONTRACT_ID: paper.example_strong_baxter
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q in (0,1) the unique solution of q^3 = (1-q)^2; omega_{a,b} = q^{a+b} 1_{{a=1} or {b=1}}, with q as in the hypothesis
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: c = (1-q)/(1-q+q^2+q^3), nu(1,-1) = c, nu(0,0) = c q^2, nu(-x,0) = c q^{x+2} (x >= 1), nu(0,y) = c q^{y+2} (y >= 1); rho = -(1-q)/2 (approximately -0.215); gamma = ((4/pi) arccos((1-q)/2))^{1/2} (approximately 1.313)
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_strong_baxter.lean
FROZEN_DECL: BipolarUniversality.example_strong_baxter
FROZEN_ANCHOR_ID: thm.example_strong_baxter.v1
FROZEN_ABI_SHA256: ddeebccc2c88f9f7f3165df02aab5d704390b6188edd54a3891367733961392e
DEPS: ex:1.4.strong_baxter#q, ex:1.4.strong_baxter#weights, ex:1.4.strong_baxter#nu, ex:1.4.strong_baxter#rho, ex:1.4.strong_baxter#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.strong_baxter#q | source/paper.txt#ex-strong_baxter@L744-L758 | the family's parameter
EDGE: ex:1.4.strong_baxter#weights | source/paper.txt#ex-strong_baxter@L744-L758 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.strong_baxter#nu | source/paper.txt#ex-strong_baxter@L744-L758 | the stated step law
EDGE: ex:1.4.strong_baxter#rho | source/paper.txt#ex-strong_baxter@L744-L758 | the stated rho
EDGE: ex:1.4.strong_baxter#gamma | source/paper.txt#ex-strong_baxter@L744-L758 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.poset_edges#q
KIND: step
TITLE: Existence and uniqueness of the parameter q for the plane bipolar posets counted by edges family
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: A.ex_1_4_poset_edges_q
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q ranges over (0,1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: q_e in (0,1) the unique solution of q_e^4 = (1-q_e)^3 (existence and uniqueness)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(a). Existence/uniqueness of q is asserted ('the unique solution') without argument (monotone function, intermediate value theorem).

NODE: ex:1.4.poset_edges#weights
KIND: step
TITLE: The plane bipolar posets counted by edges weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: A.ex_1_4_poset_edges_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega^e_{a,b} = q_e^{a+b} 1_{a >= 2, b >= 2} ; q_e in (0,1) the unique solution of q_e^4 = (1-q_e)^3
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) by geometric sums; (1.4): sum_{a,b>=2} (a-1) q_e^{a+b} = q_e^4/(1-q_e)^3 = 1 by the definition of q_e (L799-801); (1.5) since omega^e_{2,3} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ex:1.4.poset_edges#q
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.poset_edges#q | source/paper.txt#ex-poset_edges@L791-L813 | the normalization (1.4) follows from the defining equation of q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.poset_edges#nu
KIND: step
TITLE: Step law nu of the plane bipolar posets counted by edges family
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: A.ex_1_4_poset_edges_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega^e_{a,b} = q_e^{a+b} 1_{a >= 2, b >= 2}; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: c_e = 1/(2-q_e), nu_e(1,-1) = c_e, nu_e(-x,y) = c_e q_e^{x+y+2} for x,y >= 1 (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.poset_edges#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-poset_edges@L791-L813 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.poset_edges#weights | source/paper.txt#ex-poset_edges@L791-L813 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.poset_edges#rho
KIND: step
TITLE: Correlation rho of the plane bipolar posets counted by edges family
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: A.ex_1_4_poset_edges_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho_e = -(2-q_e)/2 (approximately -0.725) (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.poset_edges#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-poset_edges@L791-L813 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-poset_edges@L791-L813 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.poset_edges#nu | source/paper.txt#ex-poset_edges@L791-L813 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.poset_edges#gamma
KIND: step
TITLE: Parameter gamma of the plane bipolar posets counted by edges family
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: A.ex_1_4_poset_edges_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma_e = ((4/pi) arccos((2-q_e)/2))^{1/2} (approximately 0.983) (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.poset_edges#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-poset_edges@L791-L813 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-poset_edges@L791-L813 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.poset_edges#rho | source/paper.txt#ex-poset_edges@L791-L813 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.poset_edges
KIND: theorem
TITLE: Section 1.4 example: plane bipolar posets counted by edges
STATEMENT_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
PROOF_SOURCE: source/paper.txt#ex-poset_edges@L791-L813
CONTRACT_ID: paper.example_poset_edges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q_e in (0,1) the unique solution of q_e^4 = (1-q_e)^3; omega^e_{a,b} = q_e^{a+b} 1_{a >= 2, b >= 2}
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: c_e = 1/(2-q_e), nu_e(1,-1) = c_e, nu_e(-x,y) = c_e q_e^{x+y+2} for x,y >= 1; rho_e = -(2-q_e)/2 (approximately -0.725); gamma_e = ((4/pi) arccos((2-q_e)/2))^{1/2} (approximately 0.983)
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_poset_edges.lean
FROZEN_DECL: BipolarUniversality.example_poset_edges
FROZEN_ANCHOR_ID: thm.example_poset_edges.v1
FROZEN_ABI_SHA256: 60cbaeab7890bd4ac1c981916a78277fde18b38318529af022764ca0212cf40d
DEPS: ex:1.4.poset_edges#q, ex:1.4.poset_edges#weights, ex:1.4.poset_edges#nu, ex:1.4.poset_edges#rho, ex:1.4.poset_edges#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.poset_edges#q | source/paper.txt#ex-poset_edges@L791-L813 | the family's parameter
EDGE: ex:1.4.poset_edges#weights | source/paper.txt#ex-poset_edges@L791-L813 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.poset_edges#nu | source/paper.txt#ex-poset_edges@L791-L813 | the stated step law
EDGE: ex:1.4.poset_edges#rho | source/paper.txt#ex-poset_edges@L791-L813 | the stated rho
EDGE: ex:1.4.poset_edges#gamma | source/paper.txt#ex-poset_edges@L791-L813 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: ex:1.4.poset_vertices#weights
KIND: step
TITLE: The plane bipolar posets counted by vertices and plane permutations weights satisfy (1.1) and (1.3)-(1.5)
STATEMENT_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
PROOF_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
CONTRACT_ID: A.ex_1_4_poset_vertices_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q_v = (3-sqrt 5)/2 and omega^v_{a,b} = (q_v^{a+b-2}/(1-q_v)) 1_{a >= 2, b >= 2}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: omega_{a,b} >= 0 and Omega satisfies (1.3), (1.4), (1.5): (1.3) by geometric sums; (1.4): sum_{a,b>=2} (a-1) q_v^{a+b-2}/(1-q_v) = q_v^2/(1-q_v)^4 = 1 iff q_v^2 - 3 q_v + 1 = 0, true for q_v = (3-sqrt 5)/2; (1.5) since omega^v_{2,3} != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16. The paper states the weights and says 'covered by our framework' without verifying (1.3)-(1.5) (verified exactly by tools/ref/examples.py, S1). Establishes a witness for the Weights structure of the statement.

NODE: ex:1.4.poset_vertices#nu
KIND: step
TITLE: Step law nu of the plane bipolar posets counted by vertices and plane permutations family
STATEMENT_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
PROOF_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
CONTRACT_ID: A.ex_1_4_poset_vertices_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q_v = (3-sqrt 5)/2 and omega^v_{a,b} = (q_v^{a+b-2}/(1-q_v)) 1_{a >= 2, b >= 2}; nu defined by (1.6)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu_v(1,-1) = 1 - q_v and nu_v(-x,y) = q_v^{x+y} for x,y >= 1 (steps not listed have mass 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, ex:1.4.poset_vertices#weights
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/paper.txt#ex-poset_vertices@L824-L865 | nu(-x,y) = c omega_{y+1,x+1}, nu(1,-1) = c, c = (1+sum omega)^{-1}
EDGE: ex:1.4.poset_vertices#weights | source/paper.txt#ex-poset_vertices@L824-L865 | the weights of the family
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(b). Closed forms of c and nu stated without computation.

NODE: ex:1.4.poset_vertices#rho
KIND: step
TITLE: Correlation rho of the plane bipolar posets counted by vertices and plane permutations family
STATEMENT_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
PROOF_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
CONTRACT_ID: A.ex_1_4_poset_vertices_rho
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: step law nu as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: rho_v = -(2-q_v)/2 = -(1+sqrt 5)/4 = -cos(pi/5) (defined by (1.9): Cov(L,R) = rho sigma_L sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7, ex:1.4.poset_vertices#nu
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#ex-poset_vertices@L824-L865 | definition of rho(Omega)
EDGE: eq:1.7 | source/paper.txt#ex-poset_vertices@L824-L865 | sigma_L, sigma_R in the normalization
EDGE: ex:1.4.poset_vertices#nu | source/paper.txt#ex-poset_vertices@L824-L865 | second moments computed from nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). The paper states 'In particular rho = ...' without computing Cov, Var.

NODE: ex:1.4.poset_vertices#gamma
KIND: step
TITLE: Parameter gamma of the plane bipolar posets counted by vertices and plane permutations family
STATEMENT_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
PROOF_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
CONTRACT_ID: A.ex_1_4_poset_vertices_gamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: gamma_v = 2/sqrt 5 (the solution of rho = -cos(gamma^2 pi/4) in (0,sqrt 2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:gammaOf, def:rhoOfGamma, ex:1.4.poset_vertices#rho
ROUTES: -
ROUTE_FOR: -
EDGE: def:gammaOf | source/paper.txt#ex-poset_vertices@L824-L865 | gamma = gamma(Omega) from (1.10)
EDGE: def:rhoOfGamma | source/paper.txt#ex-poset_vertices@L824-L865 | the relation rho = -cos(gamma^2 pi/4)
EDGE: ex:1.4.poset_vertices#rho | source/paper.txt#ex-poset_vertices@L824-L865 | the value of rho
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G16(c). Numerical approximations in the text are not claims.

NODE: ex:1.4.poset_vertices
KIND: theorem
TITLE: Section 1.4 example: plane bipolar posets counted by vertices and plane permutations
STATEMENT_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
PROOF_SOURCE: source/paper.txt#ex-poset_vertices@L824-L865
CONTRACT_ID: paper.example_poset_vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q_v = (3-sqrt 5)/2 and omega^v_{a,b} = (q_v^{a+b-2}/(1-q_v)) 1_{a >= 2, b >= 2}
SOURCE_QUANTIFIERS: exists a weight family Omega satisfying (1.3)-(1.5) with the stated weights (R1: statement formalized as a Weights structure with the stated omega, nu, rho, gamma)
SOURCE_CONCLUSION: nu_v(1,-1) = 1 - q_v and nu_v(-x,y) = q_v^{x+y} for x,y >= 1; rho_v = -(2-q_v)/2 = -(1+sqrt 5)/4 = -cos(pi/5); gamma_v = 2/sqrt 5
CONSTANT_SCOPE: none (explicit values)
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/example_poset_vertices.lean
FROZEN_DECL: BipolarUniversality.example_poset_vertices
FROZEN_ANCHOR_ID: thm.example_poset_vertices.v1
FROZEN_ABI_SHA256: 5bf1eead31b75e7868a34227f0699696c0b32f98887c8af6fc83711b36d136c8
DEPS: ex:1.4.poset_vertices#weights, ex:1.4.poset_vertices#nu, ex:1.4.poset_vertices#rho, ex:1.4.poset_vertices#gamma
ROUTES: -
ROUTE_FOR: -
EDGE: ex:1.4.poset_vertices#weights | source/paper.txt#ex-poset_vertices@L824-L865 | the weights satisfy (1.3)-(1.5)
EDGE: ex:1.4.poset_vertices#nu | source/paper.txt#ex-poset_vertices@L824-L865 | the stated step law
EDGE: ex:1.4.poset_vertices#rho | source/paper.txt#ex-poset_vertices@L824-L865 | the stated rho
EDGE: ex:1.4.poset_vertices#gamma | source/paper.txt#ex-poset_vertices@L824-L865 | the stated gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R1: examples are roots; combinatorial interpretations such as uniformity of the measure, bijections with permutations and the [BGSP26] exponents are out of scope and excluded in coverage). Anchor-table range differs slightly from the true lines.

NODE: def:DiagWeights
KIND: definition
TITLE: Weights Omega^0 of Section 1.5 (omega^0_{a,b} != 0 implies a = b)
STATEMENT_SOURCE: source/paper.txt#sec-1.5-omega0@L879-L884
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (1.3) and (1.4) for Omega^0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: structure consisting of omega^0_{a,b} >= 0, eta > 0, (1.3), (1.4) and omega^0_{a,b} = 0 for a != b (no (1.5))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights.lean
FROZEN_DECL: BipolarUniversality.DiagWeights
FROZEN_ANCHOR_ID: def.DiagWeights.v1
FROZEN_ABI_SHA256: 039b70ade4c5a75b052187ad8aecf3117704ca29531138404cb640fb5cabc1c4
DEPS: asm:weights0
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights0 | source/paper.txt#sec-1.5-omega0@L879-L884 | the standing hypotheses of Section 1.5 packaged as a structure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4: DiagWeights).

NODE: def:DiagWeights.c
KIND: definition
TITLE: c = (1 + sum_{h>=1} omega^0_{h,h})^{-1} of (1.25)
STATEMENT_SOURCE: source/paper.txt#eq-1.25@L886-L897
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights_c
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 diagonal
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: c = (1 + sum_h omega^0_{h,h})^{-1} < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights_c.lean
FROZEN_DECL: BipolarUniversality.DiagWeights.c
FROZEN_ANCHOR_ID: def.DiagWeights_c.v1
FROZEN_ABI_SHA256: fd771ae68d931d51428d5794a442f6337d656b20ac043beba14767887c93312c
DEPS: def:DiagWeights
ROUTES: -
ROUTE_FOR: -
EDGE: def:DiagWeights | source/paper.txt#eq-1.25@L886-L897 | the weights
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:DiagWeights.nuMass
KIND: definition
TITLE: Step masses nu^0 of (1.25)
STATEMENT_SOURCE: source/paper.txt#eq-1.25@L886-L895
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights_nuMass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 diagonal
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu^0(1,-1) = c and nu^0(-h,h) = c omega^0_{h+1,h+1} for h >= 0 (zero off the diagonal)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights_nuMass.lean
FROZEN_DECL: BipolarUniversality.DiagWeights.nuMass
FROZEN_ANCHOR_ID: def.DiagWeights_nuMass.v1
FROZEN_ABI_SHA256: bfea6023a5208bf4204f42ce6d16fdeffcca80092b71b372a93a0e1d03467c8e
DEPS: def:DiagWeights.c
ROUTES: -
ROUTE_FOR: -
EDGE: def:DiagWeights.c | source/paper.txt#eq-1.25@L886-L895 | constant c
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:DiagWeights.nu
KIND: definition
TITLE: Step law nu^0 on I (1.25)
STATEMENT_SOURCE: source/paper.txt#eq-1.25@L886-L895
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights_nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 diagonal
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: nu^0 = sum over steps of nu^0(step) delta_step, a probability on I
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights_nu.lean
FROZEN_DECL: BipolarUniversality.DiagWeights.nu
FROZEN_ANCHOR_ID: def.DiagWeights_nu.v1
FROZEN_ABI_SHA256: 48dfe552ae93c2bcc641737ca6265aefbe86b5c3983c7243ffb096fe05292fbf
DEPS: def:DiagWeights.nuMass
ROUTES: -
ROUTE_FOR: -
EDGE: def:DiagWeights.nuMass | source/paper.txt#eq-1.25@L886-L895 | step masses
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:DiagWeights.lawZ
KIND: definition
TITLE: Law of the walk Z^0 = (L^0, R^0) with iid increments of law nu^0
STATEMENT_SOURCE: source/paper.txt#sec-1.5-walk@L902-L903
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights_lawZ
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu^0 of (1.25)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Z^0 : Z -> Z^2 has iid increments distributed as nu^0
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights_lawZ.lean
FROZEN_DECL: BipolarUniversality.DiagWeights.lawZ
FROZEN_ANCHOR_ID: def.DiagWeights_lawZ.v1
FROZEN_ABI_SHA256: 54dd3199eb805a81a4bdf94a8ccc7016340d1493f43c159471f2f601335c684d
DEPS: def:DiagWeights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: def:DiagWeights.nu | source/paper.txt#sec-1.5-walk@L902-L903 | increment law
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:DiagWeights.sigmaL
KIND: definition
TITLE: sigma_{L^0}: standard deviation of the first coordinate of a nu^0-step
STATEMENT_SOURCE: source/paper.txt#prop-1.14@L939-L942
PROOF_SOURCE: -
CONTRACT_ID: paper.DiagWeights_sigmaL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu^0 of (1.25)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sigma_{L^0}^2 = Var(L^0) for (L^0,R^0) ~ nu^0, 'computed from nu^0 as in (1.7)'
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/DiagWeights_sigmaL.lean
FROZEN_DECL: BipolarUniversality.DiagWeights.sigmaL
FROZEN_ANCHOR_ID: def.DiagWeights_sigmaL.v1
FROZEN_ABI_SHA256: c4c02f52622f7dc6de388650c01c4788ace68648580abb03de3857591bc9db0e
DEPS: def:DiagWeights.nu, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:DiagWeights.nu | source/paper.txt#prop-1.14@L941-L942 | law of the step
EDGE: eq:1.7 | source/paper.txt#prop-1.14@L941-L942 | the recipe of (1.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: eq:1.25#walk-structure
KIND: step
TITLE: Z^0 is a pair of centered random walks with L^0 = -R^0 and sigma_{L^0} > 0
STATEMENT_SOURCE: source/paper.txt#sec-1.5-walk@L902-L904
PROOF_SOURCE: source/paper.txt#sec-1.5-walk@L902-L904
CONTRACT_ID: A.eq_1_25_walk_structure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 satisfies (1.3), (1.4) and is diagonal; nu^0 as in (1.25)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[L^0] = E[R^0] = 0, L^0 = -R^0 on every step of nu^0 (supported on (1,-1) and (-h,h)), and sigma_{L^0} in (0,infinity) (some omega^0_{h,h} > 0 with h >= 2 by (1.4))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights0, def:DiagWeights.nu
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights0 | source/paper.txt#sec-1.5-walk@L902-L904 | (1.3)-(1.4) give centering, moments and a diagonal h >= 2 with positive weight
EDGE: def:DiagWeights.nu | source/paper.txt#sec-1.5-walk@L902-L904 | the step law
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G14. 'just a pair of centered random walks with L^0 = -R^0' and sigma_{L^0} > 0 are asserted. Input to the Donsker part of the proof of Prop 1.14 (slice E).

NODE: def:diamL
KIND: definition
TITLE: LDP diameter diam_L of a KMSW stage map
STATEMENT_SOURCE: source/paper.txt#prop-1.14@L914-L920
PROOF_SOURCE: -
CONTRACT_ID: paper.diamL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M a directed map with missing edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: diam_L(M) = sup over x,y in V(M) of LDP_M(x,y), with LDP_M(x,y) = -infinity if there is no directed path
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/diamL.lean
FROZEN_DECL: BipolarUniversality.diamL
FROZEN_ANCHOR_ID: def.diamL.v1
FROZEN_ABI_SHA256: 5b3ca0e82e68e59a86c3292f9cc628b875c45101168fa8cf6c76dccf340224ee
DEPS: def:StageVtx, def:instQuiverStageVtx, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:StageVtx | source/paper.txt#prop-1.14@L914-L920 | vertices
EDGE: def:instQuiverStageVtx | source/paper.txt#prop-1.14@L914-L920 | directed paths
EDGE: def:1.2 | source/paper.txt#prop-1.14@L914-L922 | LDP_M(x,y) and the convention -infinity when there is no directed path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:diamS
KIND: definition
TITLE: SDP diameter diam_S of a KMSW stage map
STATEMENT_SOURCE: source/paper.txt#prop-1.14@L917-L931
PROOF_SOURCE: -
CONTRACT_ID: paper.diamS
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M a directed map with missing edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: diam_S(M) = sup of SDP_M(x,y) over x,y in V(M) with SDP_M(x,y) < infinity (SDP = infinity if there is no directed path)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/diamS.lean
FROZEN_DECL: BipolarUniversality.diamS
FROZEN_ANCHOR_ID: def.diamS.v1
FROZEN_ABI_SHA256: 5a3b552228ecbc3623a2bd8b16b1dfafa8180821acef1b7b80d2c05a1be635f2
DEPS: def:StageVtx, def:instQuiverStageVtx, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:StageVtx | source/paper.txt#prop-1.14@L917-L928 | vertices
EDGE: def:instQuiverStageVtx | source/paper.txt#prop-1.14@L917-L928 | directed paths
EDGE: def:1.2 | source/paper.txt#prop-1.14@L917-L928 | SDP_M(x,y) and the convention infinity when there is no directed path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:maxDrawup
KIND: definition
TITLE: Maximal drawup functional f -> sup_{t in [0,1]} (f(t) - inf_{s in [0,t]} f(s))
STATEMENT_SOURCE: source/paper.txt#eq-1.26@L936-L942
PROOF_SOURCE: -
CONTRACT_ID: paper.maxDrawup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f a continuous path on [0,1]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sup_{t in [0,1]} (f(t) - inf_{s in [0,t]} f(s))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/maxDrawup.lean
FROZEN_DECL: BipolarUniversality.maxDrawup
FROZEN_ANCHOR_ID: def.maxDrawup.v1
FROZEN_ABI_SHA256: 132cf4cc63499c80339ae056d81bf047e0e969984dc7fbc0a9855a1acadf3769
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Erratum E-2: the proof of Prop 1.14 must use this functional; (1.26) states it correctly.

NODE: prop:1.14
KIND: theorem
TITLE: Proposition 1.14: diameters of the gamma = 0 KMSW cell
STATEMENT_SOURCE: source/paper.txt#prop-1.14@L911-L942
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5165-L5193
CONTRACT_ID: paper.prop_1_14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 as in Section 1.5; M^0_{0,n} the KMSW map of Z^0 restricted to [0,n]; diam_L, diam_S as defined; LDP = -infinity, SDP = infinity without a directed path; B standard Brownian motion; sigma_{L^0} computed from nu^0 as in (1.7)
SOURCE_QUANTIFIERS: n -> infinity; convergence in distribution
SOURCE_CONCLUSION: diam_L(M^0_{0,n})/n^{1/2} = diam_S(M^0_{0,n})/n^{1/2} converges in distribution to sigma_{L^0} sup_{t in [0,1]} (B_t - inf_{s in [0,t]} B_s) (1.26)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_1_14.lean
FROZEN_DECL: BipolarUniversality.prop_1_14
FROZEN_ANCHOR_ID: thm.prop_1_14.v1
FROZEN_ABI_SHA256: 28b90422464a7e8d3fd155415639668708dada813c369ac0906bcc575e909c75
DEPS: prop:1.14#proof, def:3.3#cell-M0n-diag, def:DiagWeights.lawZ, def:DiagWeights.sigmaL, def:diamL, def:diamS, def:maxDrawup
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.14#proof | source/paper.txt#prop-1.14@L911-L942 | proof assembly (Section 8, Lemmas 8.1, 8.2; owned by slice E)
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#prop-1.14@L911-L914 | the cell M^0_{0,n}
EDGE: def:DiagWeights.lawZ | source/paper.txt#prop-1.14@L911-L913 | law of Z^0
EDGE: def:DiagWeights.sigmaL | source/paper.txt#prop-1.14@L939-L942 | sigma_{L^0}
EDGE: def:diamL | source/paper.txt#prop-1.14@L914-L920 | diam_L
EDGE: def:diamS | source/paper.txt#prop-1.14@L921-L928 | diam_S
EDGE: def:maxDrawup | source/paper.txt#prop-1.14@L939-L940 | limiting functional
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R4 P2 Prop 1.14 form; E-2 applies to the proof). Equality of the two ratios is Lemma 8.2. The asm:weights0 conventions rho = -1, gamma = 0 (L896-897) are not used by the statement. S1 G14 for the separate weights structure.

NODE: eq:2.1#support-ldp
KIND: step
TITLE: LDP: X(1)-X(0) and Y(1)-Y(0) are supported on Z_{<=-1}
STATEMENT_SOURCE: source/paper.txt#eq-2.1-support@L1070-L1071
PROOF_SOURCE: source/paper.txt#eq-2.1-support@L1070-L1071
CONTRACT_ID: A.eq_2_1_support_ldp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; X Busemann function of Prop 1.5, Y Busemann function of Prop 4.2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X(1)-X(0) and Y(1)-Y(0) take values in Z_{<=-1} (so G, H extend to the upper half plane and Psi, Phi are Laplace transforms)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.iii, prop:4.2.iii
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.iii | source/paper.txt#eq-2.1-support@L1070-L1071 | Item (iii) of Prop 1.7 for X
EDGE: prop:4.2.iii | source/paper.txt#eq-2.1-support@L1070-L1071 | Item (iii) of Prop 4.2 for Y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Slice B owns prop:4.2.iii.

NODE: eq:2.4#support-sdp
KIND: step
TITLE: SDP: X(1)-X(0) and Y(1)-Y(0) are supported on Z_{>=-1}
STATEMENT_SOURCE: source/paper.txt#eq-2.4-support@L1101-L1102
PROOF_SOURCE: source/paper.txt#eq-2.4-support@L1101-L1102
CONTRACT_ID: A.eq_2_4_support_sdp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; X, Y as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X(1)-X(0) and Y(1)-Y(0) take values in Z_{>=-1} (both signs occur, footnote 13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.iii, prop:4.2.iii
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.iii | source/paper.txt#eq-2.4-support@L1101-L1102 | Item (iii) of Prop 1.7 for X
EDGE: prop:4.2.iii | source/paper.txt#eq-2.4-support@L1101-L1102 | Item (iii) of Prop 4.2 for Y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 13 (L1112-1115) explains consequences for Section 6; excluded as exposition.

NODE: def:laplacePsi
KIND: definition
TITLE: Laplace transform Psi(y) = G(iy), y >= 0 (2.1), (2.5)
STATEMENT_SOURCE: source/paper.txt#eq-2.1@L1066-L1077
PROOF_SOURCE: -
CONTRACT_ID: paper.laplacePsi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; G(t) = E[e^{-itX(1)}] (LDP) or E[e^{itX(1)}] (SDP) with X(1) = X(1)-X(0)
SOURCE_QUANTIFIERS: y in R_{>=0}
SOURCE_CONCLUSION: Psi(y) = G(iy) = E[e^{y X(1)}] (LDP), E[e^{-y X(1)}] (SDP)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/laplacePsi.lean
FROZEN_DECL: BipolarUniversality.laplacePsi
FROZEN_ANCHOR_ID: def.laplacePsi.v1
FROZEN_ABI_SHA256: a5485029c54d033c286b3eef005ddcfa11856bf243ded4e7e6c84a95bafb0f15
DEPS: def:charFunG, eq:2.1#support-ldp, eq:2.4#support-sdp
ROUTES: -
ROUTE_FOR: -
EDGE: def:charFunG | source/paper.txt#eq-2.1@L1071-L1077 | G defined in L1071-1074 (frozen anchor owned by slice B)
EDGE: eq:2.1#support-ldp | source/paper.txt#eq-2.1@L1070-L1077 | support on Z_{<=-1} makes G(iy) finite for y >= 0 (LDP)
EDGE: eq:2.4#support-sdp | source/paper.txt#eq-2.5@L1101-L1109 | support on Z_{>=-1} (SDP)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:laplacePhi
KIND: definition
TITLE: Laplace transform Phi(y) = H(iy), y >= 0 (2.1), (2.5)
STATEMENT_SOURCE: source/paper.txt#eq-2.1@L1066-L1077
PROOF_SOURCE: -
CONTRACT_ID: paper.laplacePhi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; H(t) = E[e^{-itY(1)}] (LDP) or E[e^{itY(1)}] (SDP) with Y(1) = Y(1)-Y(0)
SOURCE_QUANTIFIERS: y in R_{>=0}
SOURCE_CONCLUSION: Phi(y) = H(iy) = E[e^{y Y(1)}] (LDP), E[e^{-y Y(1)}] (SDP)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/laplacePhi.lean
FROZEN_DECL: BipolarUniversality.laplacePhi
FROZEN_ANCHOR_ID: def.laplacePhi.v1
FROZEN_ABI_SHA256: 366828e0d34b088317a0fec71833a7274e3ade3dc3f6a376de9d0ee8eaf9a65e
DEPS: def:charFunH, eq:2.1#support-ldp, eq:2.4#support-sdp
ROUTES: -
ROUTE_FOR: -
EDGE: def:charFunH | source/paper.txt#eq-2.1@L1071-L1077 | H defined in L1071-1074 (frozen anchor owned by slice B)
EDGE: eq:2.1#support-ldp | source/paper.txt#eq-2.1@L1070-L1077 | support on Z_{<=-1} (LDP)
EDGE: eq:2.4#support-sdp | source/paper.txt#eq-2.5@L1101-L1109 | support on Z_{>=-1} (SDP)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: prop:2.1
KIND: theorem
TITLE: Proposition 2.1: Laplace expansions for the LDP case
STATEMENT_SOURCE: source/paper.txt#prop-2.1@L1081-L1089
PROOF_SOURCE: source/paper.txt#prop2.1-proof@L3309-L3353
CONTRACT_ID: paper.prop_2_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = LDP; X Busemann function of Prop 1.5; Y Busemann function of Prop 4.2; Psi(y) = G(iy), Phi(y) = H(iy) (2.1); d_L as in (1.13); sigma_L, sigma_R as in (1.7)
SOURCE_QUANTIFIERS: exists c_ell in R_{>0} (one shared witness) such that, as y down to 0, (2.2) and (2.3) hold
SOURCE_CONCLUSION: Psi(y) = 1 - c_ell y^{d_L/2} (1+o(1)) (2.2); Phi(y) = 1 - (sigma_R/sigma_L) c_ell y^{d_L/2} (1+o(1)) (2.3)
CONSTANT_SCOPE: c_ell depends only on Omega
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_2_1.lean
FROZEN_DECL: BipolarUniversality.prop_2_1
FROZEN_ANCHOR_ID: thm.prop_2_1.v1
FROZEN_ABI_SHA256: 60a07e81cd2154f22ec684c160a0168f5da258fe1c6daa0387c0a494beb8268e
DEPS: prop:2.1#proof, def:laplacePsi, def:laplacePhi, prop:1.5, prop:4.2.exists_y, def:dL, def:gammaOf, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.1#proof | source/paper.txt#prop-2.1@L1081-L1089 | proof assembly (Section 5; owned by slice C)
EDGE: def:laplacePsi | source/paper.txt#eq-2.1@L1077-L1077 | Psi
EDGE: def:laplacePhi | source/paper.txt#eq-2.1@L1077-L1077 | Phi
EDGE: prop:1.5 | source/paper.txt#prop-2.1@L1070-L1073 | X is the Busemann function of Proposition 1.5
EDGE: prop:4.2.exists_y | source/paper.txt#prop-2.1@L1070-L1073 | Y is the Busemann function of Proposition 4.2
EDGE: def:dL | source/paper.txt#prop-2.1@L1089-L1089 | d_L
EDGE: def:gammaOf | source/paper.txt#prop-2.1@L1089-L1089 | d_L = d_L(gamma)
EDGE: eq:1.7 | source/paper.txt#prop-2.1@L1089-L1089 | sigma_L, sigma_R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (the formalized form states Psi - (1 - c y^{d_L/2}) = o(y^{d_L/2}), equivalent since c_ell != 0). The chain Prop 5.2 -> Lemma 5.4 -> Props 5.5/5.6 uses AUTO-4 (r_0 shrinking); see slice C.

NODE: prop:2.3
KIND: theorem
TITLE: Proposition 2.3: Laplace expansions for the SDP case
STATEMENT_SOURCE: source/paper.txt#prop-2.3@L1120-L1128
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4111-L4196
CONTRACT_ID: paper.prop_2_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; X, Y as in Prop 2.1 for SDP; Psi(y) = G(iy), Phi(y) = H(iy) (2.5); d_S as in (1.13); sigma_L, sigma_R as in (1.7)
SOURCE_QUANTIFIERS: exists c_s in R_{>0} (one shared witness) such that, as y down to 0, (2.6) and (2.7) hold
SOURCE_CONCLUSION: Psi(y) = 1 + c_s y^{d_S/2} + o(y^{d_S/2}) (2.6); Phi(y) = 1 + (sigma_R/sigma_L) c_s y^{d_S/2} + o(y^{d_S/2}) (2.7)
CONSTANT_SCOPE: c_s depends only on Omega
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_2_3.lean
FROZEN_DECL: BipolarUniversality.prop_2_3
FROZEN_ANCHOR_ID: thm.prop_2_3.v1
FROZEN_ABI_SHA256: 2ce174d425d7d8473dfe4bcbeba79431d78ecc4397989e20bbbfa801875dff66
DEPS: prop:2.3#proof, def:laplacePsi, def:laplacePhi, prop:1.5, prop:4.2.exists_y, def:dS, def:gammaOf, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#proof | source/paper.txt#prop-2.3@L1120-L1128 | proof assembly (Section 6; owned by slice D)
EDGE: def:laplacePsi | source/paper.txt#eq-2.5@L1109-L1109 | Psi
EDGE: def:laplacePhi | source/paper.txt#eq-2.5@L1109-L1109 | Phi
EDGE: prop:1.5 | source/paper.txt#prop-2.3@L1101-L1103 | X is the Busemann function of Proposition 1.5
EDGE: prop:4.2.exists_y | source/paper.txt#prop-2.3@L1101-L1103 | Y is the Busemann function of Proposition 4.2
EDGE: def:dS | source/paper.txt#prop-2.3@L1128-L1128 | d_S
EDGE: def:gammaOf | source/paper.txt#prop-2.3@L1128-L1128 | d_S = d_S(gamma)
EDGE: eq:1.7 | source/paper.txt#prop-2.3@L1128-L1128 | sigma_L, sigma_R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: app:B#table1
KIND: claim
TITLE: Table 1 (Appendix B): correspondence of results used in [BG25, Section 7] with their counterparts
STATEMENT_SOURCE: source/paper.txt#appendix-B-table1@L5734-L5764
PROOF_SOURCE: source/paper.txt#appendix-B-table1@L5734-L5764
CONTRACT_ID: A.app_B_table1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the results of [BG25, Section 7] cited in the adaptations of Cors 1.11-1.13, Def 7.2, Cor 7.3
SOURCE_QUANTIFIERS: rows of the table
SOURCE_CONCLUSION: [BG25, Thm 1.4] <-> Prop 1.5; Thm 1.6 <-> Thm 1.6; Thm 1.7 <-> Prop 1.7; Thm 1.8 <-> Thm 1.9; 2nd item of Def 1.10 <-> Def 7.2; Thm 1.11 <-> Cor 7.3; Thm 1.12 <-> Cor 1.12; Thm 1.13 <-> Cor 1.13; Def 3.3 <-> Def 3.3; Lemma 3.6 <-> [BGW26a, Lemma 2.7(1)]; Prop 3.9 <-> [BGW26a, Prop 2.11]; Lemma 3.10 <-> [BGW26a, Lemma 2.12 (read: Lemma 2.13)]; Lemma 3.11 <-> Lemma 7.1; Def 4.1 <-> [BGW26a, Def 3.1]; Lemma 4.10 <-> [BGW26a, Lemma 3.10]; Lemma 4.11 <-> [BGW26a, Lemma 3.11]; Prop 5.1 <-> [BGW26a, Prop 4.1]; Lemma 5.4 <-> leftmost case of [BGW26a, Lemma 4.4]; Lemma 5.13 <-> [BGW26a, Lemma 4.13]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.7.1, ext:bgw26a-prop2.11, ext:bgw26a-lem2.13, ext:bgw26a-def3.1, ext:bgw26a-lem3.10, ext:bgw26a-lem3.11, ext:bgw26a-prop4.1, ext:bgw26a-lem4.4, ext:bgw26a-lem4.13
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.7.1 | source/paper.txt#appendix-B-table1@L5749-L5749 | row Lemma 3.6
EDGE: ext:bgw26a-prop2.11 | source/paper.txt#appendix-B-table1@L5750-L5750 | row Proposition 3.9
EDGE: ext:bgw26a-lem2.13 | source/paper.txt#appendix-B-table1@L5751-L5751 | row Lemma 3.10 (printed Lemma 2.12; corrected to 2.13 by E-3)
EDGE: ext:bgw26a-def3.1 | source/paper.txt#appendix-B-table1@L5753-L5753 | row Definition 4.1
EDGE: ext:bgw26a-lem3.10 | source/paper.txt#appendix-B-table1@L5754-L5754 | row Lemma 4.10
EDGE: ext:bgw26a-lem3.11 | source/paper.txt#appendix-B-table1@L5755-L5755 | row Lemma 4.11
EDGE: ext:bgw26a-prop4.1 | source/paper.txt#appendix-B-table1@L5756-L5756 | row Proposition 5.1
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#appendix-B-table1@L5757-L5757 | row Lemma 5.4 (leftmost case)
EDGE: ext:bgw26a-lem4.13 | source/paper.txt#appendix-B-table1@L5758-L5758 | row Lemma 5.13
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Hub node for the BG25-to-paper dictionary; consumed by slice E's bg25:<item> nodes (the orchestrator wires the edges; direction bg25 node -> app:B#table1). In-paper counterparts (Prop 1.5, Thm 1.6, ...) are deliberately not dependencies, to avoid cycles via cor:1.12#proof. Erratum E-3: row [BG25, Lemma 3.10] must point to [BGW26a, Lemma 2.13] (2.12 is a Remark); the [BG25 Section 7] index identities use live-vertex indexing.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F8): Definitions 1.1 and 1.2 were pre-excluded as the section 1 overview, but they are definitions used by statements. Footnote 1 (finite maps always have a source and a sink; the infinite source/sink may be at infinity) is folded in. Figure 1 is excluded.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F8). The sealed XDPKind.dist models it in Lean (cor:1.11 NOTE); the graph still needs the vocabulary node so that roots using LDP/SDP depend on it (F2, F3, F7, F9, F10, F11). Slices B-E nodes that use XDP (e.g. def:4.1, Section 4 onward) should be attached by the orchestrator in the global pass; not required for slice A.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-A (fix F13), ERRATA R2. Consumed by thm:1.9.vb#step1-notation (L4434 "as in Remark 2.4"). Formula read from PDF p. 19: c_S = c_s (d_S/2 - 1) / Gamma(2 - d_S/2).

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
STATEMENT_SOURCE: source/paper.txt#prop-4.6-proof@L1984-L1990
PROOF_SOURCE: source/paper.txt#prop-4.6-proof@L1984-L1990
CONTRACT_ID: B.prop_4_6_geo_xm1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on E^k_ij
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the leftmost infinite XDP geodesic from x_{-1} = z_0 to infinity in M_{0,inf} is contained in M_III union M_IV, because (i) the boundary of M_{0,tau} east of lambda_tau is the rightmost path from x_{-1} and (ii) beta_{-1}^V is the leftmost directed path from x_{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.6#submaps, def:1.1#paths, def:4.1#paths-yz, ext:bgw26a-lem4.4, ext:standard-strong-markov
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.6#submaps | source/paper.txt#prop-4.6-proof@L1984-L1990 | the submaps M_III, M_IV
EDGE: def:1.1#paths | source/paper.txt#prop-4.6-proof@L1986-L1990 | beta_0^R rightmost path from x_1 in M_{-inf,inf}; leftmost/rightmost path conventions
EDGE: def:4.1#paths-yz | source/paper.txt#prop-4.6-proof@L1989-L1990 | beta_{-1}^V leftmost directed path from x_{-1}
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#prop-4.6-proof@L1984-L1985 | leftmost XDP geodesic from x_{-1}
EDGE: ext:standard-strong-markov | source/paper.txt#prop-4.6-proof@L1987-L1989 | M_{tau,inf} =d M_{0,inf}: the boundary of M_{0,tau} east of lambda_tau is the image of beta_0^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 G4: gives only M_III union M_IV union M_V; non-crossing with P_{y_J} is needed (x_{-1} is west of y_J). Figure 5 right-hand side (dark blue path) is cited in the text.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: -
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
DEPS: prop:4.3#setup-M1, def:3.3, def:1.4#kmsw-explored, prop:4.6, prop:4.2.i, prop:4.2.ii, prop:4.2.v, prop:4.5, def:EEvent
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-1/sonnet
REVIEWER: -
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
DEPS: eq:4.16, prop:4.5, eq:4.15, prop:4.3#route-x-case-bridge, prop:4.3#r-choice, def:charFunG, def:charFunH, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii, prop:4.2.v
ROUTES: -
ROUTE_FOR: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-1/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-1/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-/sonnet
REVIEWER: -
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
EXTRACTOR: reviewer-/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-3 (fix F6). Route X record step 7, the bridges (L-A2) and (L-A3) that the record calls the riskiest part. SOURCE_GAP: neither bridge is in the paper or in [BGW26a]; the design record is not a source.

NODE: ext:bgw26a-lem2.7
KIND: external
TITLE: BGW26a Lemma 2.7: KMSW boundary-length formulas
STATEMENT_SOURCE: external:BGW26a#lem2.7
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem2.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) a 2D walk on [0,n] with increments in I; m_{a,b} the KMSW map with missing edges built from Z restricted to [a,b], 0<=a<=b<=n
SOURCE_QUANTIFIERS: n in Z>=0; 0<=a<=b<=n
SOURCE_CONCLUSION: (1) number of upper-right boundary edges of m_{a,b} is R(b) - min_{a<=j<=b} R(j) (and the three companion boundary-length formulas); (2)-(4) monotonicity of boundaries and source/sink property of boundary vertices
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in slice C only for (1), the upper-right boundary length (paper cites Lemma 2.7 (1)). The BGW26a statement for the upper-right boundary reads R(b)-min R(j); paper.txt:L2782-L2787 applies it to M'_{s,0} with a=s,b=0.

NODE: ext:bgw26a-lem2.8
KIND: external
TITLE: BGW26a Lemma 2.8: active edges sharing an endpoint
STATEMENT_SOURCE: external:BGW26a#lem2.8
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem2.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) walk on [0,n] with increments in I; (m_j,lambda_j) the KMSW maps with active edges
SOURCE_QUANTIFIERS: n in Z>=0; s<=t in [0,n]
SOURCE_CONCLUSION: for s<=t, the active edges lambda_s and lambda_t have the same initial endpoint iff L(s)=L(t)=min_{s<=j<=t} L(j) (same terminal endpoint iff R(s)=R(t)=min R(j))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:bgw26a-lem2.14
KIND: external
TITLE: BGW26a Lemma 2.14: reflection symmetry of the infinite weighted map
STATEMENT_SOURCE: external:BGW26a#lem2.14
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem2.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi any orientation-reversing homeomorphism of C; (M_{-inf,inf}, lambda_0) the infinite Omega-weighted bipolar-oriented planar map
SOURCE_QUANTIFIERS: for every orientation-reversing homeomorphism phi
SOURCE_CONCLUSION: phi(M_{-inf,inf}, lambda_0) is an infinite Omega*-weighted bipolar-oriented planar map with root phi(lambda_0), where the dual step law is nu*(-x,y)=nu(-y,x) for x,y>=0 and nu*(1,-1)=nu(1,-1) (BGW26a (2.13))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper.txt:L2751 cites it for the bi-infinite KMSW walk of the reflected map with Z'(0)=(0,0); the BGW26a statement is the reflection symmetry giving the dual weights Omega* and dual law nu*. The mirror-law formula printed in paper.txt:L2728 is a typo (S2 P11); see lem:5.3#mirror-law.

NODE: ext:bgw26a-lem2.15
KIND: external
TITLE: BGW26a Lemma 2.15: coalescence of leftmost/rightmost directed paths
STATEMENT_SOURCE: external:BGW26a#lem2.15
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem2.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M_{-inf,inf}, lambda_0) the infinite Omega-weighted bipolar-oriented planar map
SOURCE_QUANTIFIERS: almost surely; for all vertices x,y
SOURCE_CONCLUSION: almost surely, for all vertices x,y the rightmost directed paths P_x^R, P_y^R to infinity merge (eventually coincide up to a time shift); the same holds for leftmost paths
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:fel71-xii.7-thm1a
KIND: external
TITLE: Feller vol. II, XII.7 Theorem 1a: first ladder epoch tail
STATEMENT_SOURCE: external:Fel71#XII.7-thm1a
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-xii.7-thm1a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_k a random walk with i.i.d. increments for which the first strict (descending) ladder epoch is finite, satisfying the regular-variation hypotheses of the theorem (footnote 18: checked via XVIII.5 Theorem 1)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(first strict ladder epoch >= n) is regularly varying of index -1/2; in particular for a centered non-constant walk with finite variance P(tau >= n) <= C n^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper.txt:L2819-L2822 uses only the consequence P(tau_- >= n) <= C' n^{-1/2} for the first strict descending ladder time of -Lhat (non-constant, centered, finite variance).

NODE: ext:fel71-xviii.5-thm1
KIND: external
TITLE: Feller vol. II, XVIII.5 Theorem 1: domain-of-attraction criterion
STATEMENT_SOURCE: external:Fel71#XVIII.5-thm1
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-xviii.5-thm1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i.i.d. summands with finite variance (non-degenerate)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the summands are in the domain of attraction of the normal law, which verifies the assumptions of XII.7 Theorem 1a
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited only in footnote 18 (paper.txt:L2847-L2849) to verify the hypotheses of [Fel71, XII.7, Thm 1a].

NODE: ext:fel71-example-c-p447
KIND: external
TITLE: Feller vol. II, Example (c) page 447: Tauberian result for Laplace transforms
STATEMENT_SOURCE: external:Fel71#example-c-p447
PROOF_SOURCE: external:Fel71#proof
CONTRACT_ID: ext.fel71-example-c-p447
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real random variable; nu in (0,1); E exp(-yZ) = 1 - C y^nu + o(y^nu) as y down to 0 with C>0
SOURCE_QUANTIFIERS: nu in (0,1); C>0
SOURCE_CONCLUSION: P(Z > k) = C/Gamma(1-nu) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: One of the two source citations for Lemma 5.9 (alternatives joined by 'or', paper.txt:L3361). Statement transcribed from the paper's Lemma 5.9, not from Feller.

NODE: ext:bgt87-cor8.1.7
KIND: external
TITLE: BGT87 Corollary 8.1.7: Tauberian theorem for Laplace transforms
STATEMENT_SOURCE: external:BGT87#cor8.1.7
PROOF_SOURCE: external:BGT87#proof
CONTRACT_ID: ext.bgt87-cor8.1.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real random variable; nu in (0,1); E exp(-yZ) = 1 - C y^nu + o(y^nu) as y down to 0 with C>0
SOURCE_QUANTIFIERS: nu in (0,1); C>0
SOURCE_CONCLUSION: P(Z > k) = C/Gamma(1-nu) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Second source citation for Lemma 5.9 (paper.txt:L3361). Statement transcribed from the paper's Lemma 5.9.

NODE: ext:abr01-thm9.17
KIND: external
TITLE: ABR01 Theorem 9.17: Laurent-type expansion of harmonic functions on an annulus
STATEMENT_SOURCE: external:ABR01#thm9.17
PROOF_SOURCE: external:ABR01#proof
CONTRACT_ID: ext.abr01-thm9.17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u real-valued harmonic on an open annulus {s<|z|<r1}
SOURCE_QUANTIFIERS: for every annulus 0<s<r1
SOURCE_CONCLUSION: u(r e^{i theta}) = a0 + b0 log r + sum_{n>=1} r^n (a_n cos n theta + b_n sin n theta) + r^{-n} (c_n cos n theta + d_n sin n theta) with real coefficients, converging absolutely in the annulus and uniformly on compact subsets
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:abr01-thm2.4-cor2.5
KIND: external
TITLE: ABR01 Theorem 2.4 and Corollary 2.5: interior derivative estimates for harmonic functions
STATEMENT_SOURCE: external:ABR01#thm2.4-cor2.5
PROOF_SOURCE: external:ABR01#proof
CONTRACT_ID: ext.abr01-thm2.4-cor2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u harmonic on a disc B(z0,rho)
SOURCE_QUANTIFIERS: all discs
SOURCE_CONCLUSION: sup over B(z0,rho/2) of the gradient of u is bounded by C/(rho) times sup over B(z0,rho) of abs(u), with C absolute
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper.txt:L3147-L3158 states the bound in the form sup_{B(z0,r1/8)} abs(grad R) <= C/((r1/4)-(r1/8)) sup_{B(z0,r1/4)} abs(R).

NODE: ext:sch14-prop1.21
KIND: external
TITLE: Schlag Prop. 1.21: holomorphic logarithm of a non-vanishing holomorphic function on a disc
STATEMENT_SOURCE: external:Sch14#prop1.21
PROOF_SOURCE: external:Sch14#proof
CONTRACT_ID: ext.sch14-prop1.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f holomorphic and non-vanishing on a simply connected domain (disc)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there is a holomorphic L with exp(L)=f on the domain
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-taylor-integral-remainder
KIND: external
TITLE: Taylor formula with integral remainder
STATEMENT_SOURCE: external:standard#taylor-integral-remainder
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-taylor-integral-remainder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi in C^3 on [0,1]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi(1) = phi(0)+phi'(0)+phi''(0)/2 + integral_0^1 (1-s)(phi''(s)-phi''(0)) ds = ... + (1/2) integral_0^1 (1-s)^2 phi'''(s) ds
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-dominated-convergence
KIND: external
TITLE: Dominated convergence theorem
STATEMENT_SOURCE: external:standard#dominated-convergence
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-dominated-convergence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f_t -> f pointwise (a.s.) as t -> t0 along a limit, abs(f_t) <= g with g integrable
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[f_t] -> E[f]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-doob-maximal-inequality
KIND: external
TITLE: Doob's maximal inequality (L^2 / Kolmogorov form)
STATEMENT_SOURCE: external:standard#doob-maximal-inequality
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-doob-maximal-inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_k a martingale (centered random walk) with E[S_n^2] < infinity
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: E[max_{k<=n} S_k^2] <= 4 E[S_n^2]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-poisson-halfplane
KIND: external
TITLE: Poisson integral on the upper half-plane for bounded continuous data
STATEMENT_SOURCE: external:standard#poisson-halfplane
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-poisson-halfplane
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f bounded continuous on R
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: H(x+iy) = (1/pi) integral y/((x-t)^2+y^2) f(t) dt is harmonic on the open upper half-plane, extends continuously to the closed half-plane, with boundary values H(t)=f(t)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-schwarz-reflection-harmonic
KIND: external
TITLE: Schwarz reflection principle for harmonic functions
STATEMENT_SOURCE: external:standard#schwarz-reflection-harmonic
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-schwarz-reflection-harmonic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u harmonic on an open half-disc, continuous up to the flat boundary segment, vanishing on it
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: u extends by u(x-iy) = -u(x+iy) to a harmonic function across the segment
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-weierstrass-holomorphic-limits
KIND: external
TITLE: Weierstrass theorem on locally uniform limits of holomorphic functions
STATEMENT_SOURCE: external:standard#weierstrass-holomorphic-limits
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-weierstrass-holomorphic-limits
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f_n holomorphic on an open set converging locally uniformly
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the limit is holomorphic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-minimum-principle-harmonic
KIND: external
TITLE: Minimum principle for harmonic functions
STATEMENT_SOURCE: external:standard#minimum-principle-harmonic
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-minimum-principle-harmonic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u harmonic on the open unit disc, continuous on the closed disc, u>=0 on the circle
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: u>=0 on the disc
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:dlqg1-tauberian
KIND: external
TITLE: DLQG1 Laplace-Tauberian chain (AUTO-3 route for Lemma 5.9 / 6.11)
STATEMENT_SOURCE: external:DLQG1#tauberian-chain
PROOF_SOURCE: external:DLQG1#proof
CONTRACT_ID: ext.dlqg1-tauberian
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: integer-valued Z>=0 with probability generating function expansion (1 - sum f_k (1-r)^k)/r^nu -> C as r down to 0, nu in (0,1)
SOURCE_QUANTIFIERS: nu in (0,1)
SOURCE_CONCLUSION: tail asymptotics P(Z > k) ~ C/Gamma(1-nu) k^{-nu} (DLQG1 tendsto_tail_laplace_of_pgf_defect then tendsto_tail_power_of_boundary_expansion)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID given by the spec (AUTO-3, AUTO-5). Defined here (slice C is the first extractor to need it); slice D cites it for Lemma 6.11. Not a paper result and not an anchor.

NODE: eq:5.1
KIND: display
TITLE: Laws f,g,h and characteristic functions G,H (LDP case)
STATEMENT_SOURCE: source/paper.txt#eq5.1@L2377-L2388
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; X Busemann function of Prop 1.5, Y Busemann function of Prop 4.2; f(k)=P(X(0)-X(-1)=k), g(k)=P(X(1)-X(0)=k), h(k)=P(Y(1)-Y(0)=k); f is a law on Z, g and h are laws on Z_{<=-1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: G(s)=sum_{k<=-1} g(k) e^{-isk}, H(t)=sum_{k<=-1} h(k) e^{-itk} for real s,t
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, prop:1.7.iii, prop:4.2.exists_y, prop:4.2.iii, def:charFunG, def:charFunH
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/paper.txt#use-site@L2379-L2381 | X, Busemann function of Prop 1.5, defines f and g
EDGE: prop:1.7.iii | source/paper.txt#use-site@L2381-L2383 | g supported on Z_{<=-1} (LDP case of Prop 1.7(iii))
EDGE: prop:4.2.exists_y | source/paper.txt#use-site@L2379-L2381 | Y, Busemann function of Prop 4.2, defines h
EDGE: prop:4.2.iii | source/paper.txt#use-site@L2381-L2383 | h supported on Z_{<=-1} (LDP case of Prop 4.2(iii))
EDGE: def:charFunG | source/paper.txt#use-site@L2384-L2388 | G is the characteristic function of X(1)-X(0) introduced in 2.1
EDGE: def:charFunH | source/paper.txt#use-site@L2384-L2388 | H is the characteristic function of Y(1)-Y(0) introduced in 4.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assumes def:charFunG / def:charFunH are the LDP characteristic functions of 2.1 / 4.2 (paper.txt:L1066-L1075); orchestrator to confirm. The sign convention e^{-isk} (LDP) differs from the SDP e^{itk} of 2.2. Lean-side carrier note: S2 section 3.

NODE: eq:5.2
KIND: display
TITLE: Definition of eps-bar and delta
STATEMENT_SOURCE: source/paper.txt#eq5.2@L2389-L2394
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: eps-bar(t) := 1 - conj(G(t)) = 1 - G(-t); delta(t) := 1 - H(t); real t
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.1 | source/paper.txt#use-site@L2389-L2394 | G,H as in (5.1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper.txt transcript drops the overline on eps (ERRATA E-4); the PDF has eps-bar(t)=1-conj(G(t))=1-G(-t) (PDF p.38). Everywhere in sections 5.1 the barred eps-bar appears; in 5.3 the unbarred eps(z)=1-G(z) is used and eps-bar(t)=conj(eps(t)).

NODE: eq:5.3
KIND: claim
TITLE: Non-vanishing of eps-bar and delta near 0
STATEMENT_SOURCE: source/paper.txt#eq5.3@L2395-L2402
PROOF_SOURCE: source/paper.txt#eq5.3-proof@L2399-L2402
CONTRACT_ID: C.eq.5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; G,H characteristic functions of laws whose supports are not singletons (Props 1.7(iv), 4.2(iv))
SOURCE_QUANTIFIERS: exists r>0
SOURCE_CONCLUSION: eps-bar(t) != 0 and delta(t) != 0 for every t in (-r,r) minus {0}
CONSTANT_SCOPE: r depends only on the laws g,h (r = min of 2pi/lattice spans, S2 section 1.1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3, prop:1.7.iv, prop:4.2.iv, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3 | source/paper.txt#use-site@L2399-L2402 | zero set of 1-Q on the real axis lies in (2 pi/d)Z, applied to q(n)=g(-n) and h(-n)
EDGE: prop:1.7.iv | source/paper.txt#use-site@L2399-L2400 | support of X(1) not a singleton, hypothesis of Lemma A.3 for g
EDGE: prop:4.2.iv | source/paper.txt#use-site@L2399-L2400 | support of Y(1) not a singleton, hypothesis of Lemma A.3 for h
EDGE: eq:5.2 | source/paper.txt#use-site@L2399-L2402 | eps-bar(t)=1-G(-t) vanishes iff 1-G at -t vanishes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: A.3 is stated for Q(t)=sum q(k)e^{itk}; dictionary q(n)=g(-n) (S2 section 3). Source mentions only the supports not being singletons; the lattice-span step is inside Lemma A.3.

NODE: eq:5.4
KIND: claim
TITLE: Functional equation in the form E[(1-eps-bar)^R (1-delta)^{-L}] = 1
STATEMENT_SOURCE: source/paper.txt#eq5.4@L2404-L2414
PROOF_SOURCE: source/paper.txt#eq5.4-proof@L2404-L2414
CONTRACT_ID: C.eq.5.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; (L,R) ~ nu
SOURCE_QUANTIFIERS: t in a neighbourhood (-r,r) of 0 on which Prop 4.3 holds
SOURCE_CONCLUSION: sum_{(i,j) in I} nu(i,j) conj(G(t))^j H(t)^{-i} = 1, equivalently E[(1-eps-bar(t))^R (1-delta(t))^{-L}] = 1 with (L,R) ~ nu
CONSTANT_SCOPE: none (the equation is Prop 4.3 on the interval where G(t), H(t) are non-zero; no dependence on the r of (5.3))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3.ldp, eq:5.2, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3.ldp | source/paper.txt#use-site@L2404-L2408 | functional equation of Prop 4.3 (LDP) supplies the equation
EDGE: eq:5.2 | source/paper.txt#use-site@L2409-L2414 | rewrite conj(G(t))=1-eps-bar(t), H(t)=1-delta(t)
EDGE: eq:1.6 | source/paper.txt#use-site@L2409-L2414 | (L,R) ~ nu with nu as in (1.6), so the sum over I is the expectation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Overline on G is dropped in paper.txt (E-4); PDF p.39. The equation holds only on (-r,r) (no analytic continuation, S2 section 1.1). r is shrunk so that both the r of Prop 4.3 and (5.3) apply.

NODE: eq:5.6
KIND: display
TITLE: Taylor expansion of (1-u)^m (1-v)^n to second order
STATEMENT_SOURCE: source/paper.txt#eq5.6@L2423-L2431
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m,n) in {(-1,-1)} union Z>=0^2; (u,v) near (0,0)
SOURCE_QUANTIFIERS: (m,n) fixed; (u,v) -> (0,0)
SOURCE_CONCLUSION: (1-u)^m(1-v)^n = 1-mu-nv+m(m-1)/2 u^2+mn uv+n(n-1)/2 v^2+r_{m,n}(u,v), with r_{m,n}(u,v)=O((abs(u)+abs(v))^3) as (u,v)->(0,0)
CONSTANT_SCOPE: implied constant depends on (m,n) only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-taylor-integral-remainder
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-taylor-integral-remainder | source/paper.txt#use-site@L2423-L2427 | Taylor expansion of the analytic function (1-u)^m(1-v)^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Defines the remainder r_{m,n}; used with the specific pair (m,n)=(R,-L).

NODE: eq:5.7
KIND: claim
TITLE: Integral remainder formulas for r_{m,n}
STATEMENT_SOURCE: source/paper.txt#eq5.7@L2428-L2438
PROOF_SOURCE: source/paper.txt#eq5.7-proof@L2428-L2438
CONTRACT_ID: C.eq.5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m,n) != (-1,-1); phi(s)=(1-su)^m(1-sv)^n
SOURCE_QUANTIFIERS: (m,n),(u,v) fixed
SOURCE_CONCLUSION: r_{m,n}(u,v) = integral_0^1 (1-s)(phi''(s)-phi''(0)) ds = (1/2) integral_0^1 (1-s)^2 phi'''(s) ds
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.6, ext:standard-taylor-integral-remainder
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.6 | source/paper.txt#use-site@L2428-L2438 | r_{m,n} defined by (5.6) is the Taylor remainder of phi at s=1
EDGE: ext:standard-taylor-integral-remainder | source/paper.txt#use-site@L2428-L2438 | integral form of the Taylor remainder of order 2 and 3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.1#expectation
KIND: step
TITLE: Expand with (5.6) at (R,-L) and take expectations
STATEMENT_SOURCE: source/paper.txt#lem5.1-expectation@L2440-L2455
PROOF_SOURCE: source/paper.txt#lem5.1-expectation@L2440-L2455
CONTRACT_ID: C.lem.5.1.expectation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R)~nu; t small so that (5.4) holds
SOURCE_QUANTIFIERS: t near 0
SOURCE_CONCLUSION: 0 = -E[R]eps-bar+E[L]delta+(1/2)E[R(R-1)]eps-bar^2-E[LR]eps-bar delta+(1/2)E[L(L+1)]delta^2+E[r_{R,-L}(eps-bar,delta)] with E[L]=E[R]=0, E[R(R-1)]=sigma_R^2, E[L(L+1)]=sigma_L^2, E[LR]=rho sigma_L sigma_R; reduces (5.5) to (5.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.4, eq:5.6, eq:1.7, eq:1.9, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.4 | source/paper.txt#use-site@L2440-L2441 | apply the equation E[(1-eps-bar)^R(1-delta)^{-L}]=1
EDGE: eq:5.6 | source/paper.txt#use-site@L2440-L2444 | apply (5.6) with (m,n)=(R,-L), (u,v)=(eps-bar(t),delta(t))
EDGE: eq:1.7 | source/paper.txt#use-site@L2445-L2449 | E[L]=E[R]=0, E[L^2]=sigma_L^2, E[R^2]=sigma_R^2
EDGE: eq:1.9 | source/paper.txt#use-site@L2449-L2449 | E[LR]=Cov(L,R)=rho sigma_L sigma_R
EDGE: eq:1.8 | source/paper.txt#use-site@L2440-L2444 | finite 2+eta moments make all expectations finite
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses E[r] finite to split the expectation; justified by the polynomial/analytic bounds of the next steps.

NODE: lem:5.1#bound-A
KIND: step
TITLE: Remainder bound for atoms (L,R) != (1,-1)
STATEMENT_SOURCE: source/paper.txt#lem5.1-bound-A@L2456-L2481
PROOF_SOURCE: source/paper.txt#lem5.1-bound-A@L2456-L2481
CONTRACT_ID: C.lem.5.1.bound-A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega=(L,R) in A={(L,R) != (1,-1)}, so R in Z>=0 and -L in Z>=0; eta in (0,1); t small
SOURCE_QUANTIFIERS: constants C,C' independent of t and of omega
SOURCE_CONCLUSION: abs(r_{R,-L}(eps-bar,delta)) <= C min{(R-L)^2 a^2,(R-L)^3 a^3} <= C (R-L)^{2+eta} a^{2+eta}, hence abs(r)/a^{2+eta} 1_A <= C' (abs(R)^{2+eta}+abs(L)^{2+eta}), with a(t)=abs(eps-bar(t))+abs(delta(t))
CONSTANT_SCOPE: C absolute (S2 section 1.2: C=1 works numerically); C' depends on eta only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.7, eq:5.2, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.7 | source/paper.txt#use-site@L2469-L2471 | integral remainder formulas turn derivative bounds into bounds on r
EDGE: eq:5.2 | source/paper.txt#use-site@L2461-L2464 | abs(1-s eps-bar)=abs((1-s)+s conj(G))<=1 and abs(1-s delta)<=1 because abs(G),abs(H)<=1
EDGE: eq:1.8 | source/paper.txt#use-site@L2473-L2475 | eta from the moment condition, reduced to (0,1); min{1,x}<=x^eta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper.txt:L2473 says 'eta from (1.3)'; the same eta is the one of (1.8) (S2 T1). The bounds for abs(phi'') and abs(phi''') are 'a direct computation' of polynomial derivatives (S2 G15). The reduction to eta in (0,1) is used downstream (eta/2 in Prop 5.5).

NODE: lem:5.1#limit-A
KIND: step
TITLE: Pointwise vanishing of the remainder on A
STATEMENT_SOURCE: source/paper.txt#lem5.1-limit-A@L2482-L2488
PROOF_SOURCE: source/paper.txt#lem5.1-limit-A@L2482-L2488
CONTRACT_ID: C.lem.5.1.limit-A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega in A fixed; t -> 0
SOURCE_QUANTIFIERS: for each atom omega in A
SOURCE_CONCLUSION: r_{R,-L}(eps-bar(t),delta(t))/a(t)^{2+eta} 1_A -> 0 as t -> 0 (almost surely, i.e. for every atom of nu in A)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.6, lem:A.1, eq:5.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.6 | source/paper.txt#use-site@L2482-L2487 | (1-eps-bar)^R(1-delta)^{-L} is a polynomial; after removing degree <=2 terms the remainder is O(a^3)
EDGE: lem:A.1 | source/paper.txt#use-site@L2482-L2487 | continuity of G,H at 0 with G(0)=H(0)=1 gives a(t)->0 (used, not stated)
EDGE: eq:5.3 | source/paper.txt#use-site@L2482-L2487 | a(t)>0 for t != 0 so the quotient is defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source precision P1 (S2): uses a(t)->0 and a(t)>0 without saying so. nu is discrete so 'almost surely' means for every atom.

NODE: lem:5.1#atom-complement
KIND: step
TITLE: The atom (L,R)=(1,-1): remainder bound and vanishing
STATEMENT_SOURCE: source/paper.txt#lem5.1-atom-complement@L2489-L2499
PROOF_SOURCE: source/paper.txt#lem5.1-atom-complement@L2489-L2499
CONTRACT_ID: C.lem.5.1.atom-complement
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (L,R)=(1,-1), so (1-eps-bar)^R(1-delta)^{-L}=(1-eps-bar)^{-1}(1-delta)^{-1}; t small
SOURCE_QUANTIFIERS: constant C independent of t
SOURCE_CONCLUSION: r_{R,-L}(eps-bar,delta)/a^{2+eta} 1_{A^c} -> 0 as t->0 and abs(...)<=C for t small
CONSTANT_SCOPE: C depends only on the second-order Taylor remainder of (1-u)^{-1}(1-v)^{-1} on a fixed bidisk
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.6, lem:A.1, eq:5.3, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.6 | source/paper.txt#use-site@L2491-L2494 | second-order Taylor expansion of (1-u)^{-1}(1-v)^{-1} at (0,0), with (m,n)=(-1,-1)
EDGE: lem:A.1 | source/paper.txt#use-site@L2491-L2494 | a(t)->0, so (eps-bar,delta) stays in a small bidisk where abs(1-eps-bar),abs(1-delta)>=1/2
EDGE: eq:5.3 | source/paper.txt#use-site@L2491-L2494 | a(t)>0 so the quotient is defined
EDGE: eq:1.6 | source/paper.txt#use-site@L2489-L2490 | (1,-1) is an atom of nu with positive mass, so no domination is needed for it
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source precision P1: the proof needs abs(eps-bar),abs(delta)<=1/4 for small t so that r_{-1,-1} is the Taylor remainder on a fixed bidisk; the contraction abs(1-s eps-bar)<=1 is not used here (S2 section 1.2).

NODE: eq:5.8
KIND: claim
TITLE: Remainder is o(a^{2+eta}) in expectation
STATEMENT_SOURCE: source/paper.txt#eq5.8@L2450-L2455
PROOF_SOURCE: source/paper.txt#eq5.8-proof@L2456-L2508
CONTRACT_ID: C.eq.5.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; (L,R)~nu with (1.8)
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: E[r_{R,-L}(eps-bar(t),delta(t))] = o(a(t)^{2+eta}) where a(t)=abs(eps-bar(t))+abs(delta(t))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#bound-A, lem:5.1#limit-A, lem:5.1#atom-complement, eq:1.8, ext:standard-dominated-convergence
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#bound-A | source/paper.txt#use-site@L2500-L2503 | uniform domination on A
EDGE: lem:5.1#limit-A | source/paper.txt#use-site@L2500-L2503 | pointwise limit on A
EDGE: lem:5.1#atom-complement | source/paper.txt#use-site@L2500-L2503 | bound and limit on the atom (1,-1)
EDGE: eq:1.8 | source/paper.txt#use-site@L2504-L2507 | C(1+abs(L)^{2+eta}+abs(R)^{2+eta}) is integrable
EDGE: ext:standard-dominated-convergence | source/paper.txt#use-site@L2506-L2508 | dominated convergence along t -> 0 yields (5.8)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Combination step; hypotheses for domination hold for all sufficiently small t.

NODE: lem:5.1
KIND: lemma
TITLE: Asymptotic relation for eps-bar and delta
STATEMENT_SOURCE: source/paper.txt#lem5.1@L2417-L2421
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L2423-L2508
CONTRACT_ID: C.lem.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; the equation (5.4) holds near 0; eta as in (1.8)
SOURCE_QUANTIFIERS: eta in (0,1) fixed; t -> 0
SOURCE_CONCLUSION: (sigma_R^2/2) eps-bar(t)^2 - rho sigma_L sigma_R eps-bar(t) delta(t) + (sigma_L^2/2) delta(t)^2 = o((abs(eps-bar(t))+abs(delta(t)))^{2+eta}) as t -> 0  (5.5)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#expectation, eq:5.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#expectation | source/paper.txt#use-site@L2440-L2455 | expansion and expectation reduce (5.5) to (5.8)
EDGE: eq:5.8 | source/paper.txt#use-site@L2450-L2455 | the remainder estimate (5.8) completes the proof
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 T1: proof says eta from (1.3), statement says (1.8): same eta. The display (5.5) is the conclusion of this lemma (no separate display node). Overlines per PDF p.39.

NODE: eq:5.9
KIND: display
TITLE: The roots lambda_pm of the quadratic
STATEMENT_SOURCE: source/paper.txt#eq5.9@L2510-L2519
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho in (-1,0) as in (1.9)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lambda_pm = (sigma_L/sigma_R)(rho +- i sqrt(1-rho^2)) = (sigma_L/sigma_R) e^{i theta_pm}, theta_pm = +- arccos(rho) in (-pi,-pi/2) union (pi/2,pi); the two solutions of (sigma_R^2/2)lambda^2 - rho sigma_L sigma_R lambda + sigma_L^2/2 = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.9, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.9 | source/paper.txt#use-site@L2510-L2511 | rho in (-1,0) gives Im lambda != 0 and theta in the stated ranges
EDGE: eq:1.7 | source/paper.txt#use-site@L2512-L2519 | 0<sigma_L,sigma_R<infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.13
KIND: display
TITLE: Factorization of the quadratic q
STATEMENT_SOURCE: source/paper.txt#eq5.13@L2544-L2547
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho in (-1,0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: q(z) := (sigma_R^2/2) z^2 - rho sigma_L sigma_R z + sigma_L^2/2 = (sigma_R^2/2)(z-lambda_+)(z-lambda_-)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.9 | source/paper.txt#use-site@L2544-L2547 | lambda_pm are the two roots of q (Vieta)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.14
KIND: claim
TITLE: q(eps-bar/delta) delta^2 = xi_n a^{2+eta} along t_n down to 0
STATEMENT_SOURCE: source/paper.txt#eq5.14@L2548-L2558
PROOF_SOURCE: source/paper.txt#eq5.14-proof@L2548-L2558
CONTRACT_ID: C.eq.5.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (t_n) a sequence with t_n down to 0 and 0<t_n<r, r from (5.3)
SOURCE_QUANTIFIERS: for every such sequence
SOURCE_CONCLUSION: there are complex xi_n -> 0 with q(eps-bar(t_n)/delta(t_n)) delta(t_n)^2 = xi_n a(t_n)^{2+eta}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1, eq:5.4, eq:5.13, eq:5.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1 | source/paper.txt#use-site@L2553-L2554 | o(a^{2+eta}) from (5.5) gives xi_n -> 0
EDGE: eq:5.13 | source/paper.txt#use-site@L2553-L2558 | the left side of (5.5) divided out equals q(zeta)delta^2
EDGE: eq:5.3 | source/paper.txt#use-site@L2548-L2552 | delta(t_n) != 0 so zeta=eps-bar/delta is defined
EDGE: eq:5.4 | source/paper.txt#use-site@L2553-L2554 | discharges the premise of Lemma 5.1 that the equation (5.4) holds near 0, so that (5.5) gives xi_n -> 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2#bounded
KIND: step
TITLE: The ratio eps-bar/delta is bounded along sequences t_n -> 0
STATEMENT_SOURCE: source/paper.txt#prop5.2-bounded@L2559-L2576
PROOF_SOURCE: source/paper.txt#prop5.2-bounded@L2559-L2576
CONTRACT_ID: C.prop.5.2.bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t_n down to 0, (5.14); suppose abs(zeta(t_n)) -> infinity along a subsequence (contradiction)
SOURCE_QUANTIFIERS: t_n any sequence
SOURCE_CONCLUSION: (eps-bar(t_n)/delta(t_n)) is bounded
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.14, eq:5.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.14 | source/paper.txt#use-site@L2563-L2572 | divide (5.14) by eps-bar(t_n)^2 and take absolute values; left side tends to sigma_R^2/2>0 while the right side tends to 0
EDGE: eq:5.3 | source/paper.txt#use-site@L2560-L2563 | eps-bar(t_n) != 0 for the division
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2#limit-roots
KIND: step
TITLE: Subsequential limits of eps-bar/delta are roots of q
STATEMENT_SOURCE: source/paper.txt#prop5.2-limit-roots@L2577-L2587
PROOF_SOURCE: source/paper.txt#prop5.2-limit-roots@L2577-L2587
CONTRACT_ID: C.prop.5.2.limit-roots
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta_{n_k} -> mu in C along a subsequence
SOURCE_QUANTIFIERS: any convergent subsequence
SOURCE_CONCLUSION: abs(q(zeta_{n_k})) = abs(xi_{n_k}) (1+abs(zeta_{n_k}))^2 a(t_{n_k})^eta -> 0 (5.15), so q(mu)=0 and mu in {lambda_+,lambda_-}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.14, prop:5.2#bounded, eq:5.13, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.14 | source/paper.txt#use-site@L2577-L2582 | divide (5.14) by delta(t_{n_k})^2
EDGE: prop:5.2#bounded | source/paper.txt#use-site@L2586-L2587 | boundedness of zeta so the right side of (5.15) tends to 0
EDGE: eq:5.13 | source/paper.txt#use-site@L2586-L2587 | q(mu)=0 iff mu in {lambda_+,lambda_-}
EDGE: lem:A.1 | source/paper.txt#use-site@L2586-L2587 | a(t_n) -> 0 by continuity of G,H at 0 (used, not stated)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2#select-root
KIND: step
TITLE: zeta(t) has a limit lambda in {lambda_+,lambda_-} as t down to 0
STATEMENT_SOURCE: source/paper.txt#prop5.2-select-root@L2588-L2602
PROOF_SOURCE: source/paper.txt#prop5.2-select-root@L2588-L2602
CONTRACT_ID: C.prop.5.2.select-root
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta(t)=eps-bar(t)/delta(t) on (0,r)
SOURCE_QUANTIFIERS: exists r_0, r' with 0<r'<r_0<r
SOURCE_CONCLUSION: zeta is bounded on some (0,r_0); exists r' in (0,r_0) with zeta((0,r')) inside U_+ union U_- (disjoint open balls around lambda_pm); by continuity and connectedness zeta((0,r')) lies in one ball, so zeta(t)->lambda in {lambda_+,lambda_-}
CONSTANT_SCOPE: r_0,r' depend on the laws g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.2#bounded, prop:5.2#limit-roots, eq:5.3, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.2#bounded | source/paper.txt#use-site@L2588-L2593 | contradiction with a sequence with abs(zeta(t_n))->infinity gives boundedness on some (0,r_0)
EDGE: prop:5.2#limit-roots | source/paper.txt#use-site@L2594-L2598 | every limit point of zeta lies in {lambda_+,lambda_-} subset U_+ union U_-
EDGE: eq:5.3 | source/paper.txt#use-site@L2599-L2599 | delta does not vanish on (0,r) so zeta is continuous
EDGE: lem:A.1 | source/paper.txt#use-site@L2599-L2599 | continuity of eps-bar and delta on the real line
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Topological argument (connected image inside a disjoint union of open sets). The choice of lambda in {lambda_+,lambda_-} is existential here and is only fixed in the proof of Prop 2.1 (S2 section 1.3).

NODE: prop:5.2#error-5.10
KIND: step
TITLE: Error term in the first line of (5.10)
STATEMENT_SOURCE: source/paper.txt#prop5.2-error@L2603-L2628
PROOF_SOURCE: source/paper.txt#prop5.2-error@L2603-L2628
CONTRACT_ID: C.prop.5.2.error-5.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t down to 0; lambda' the other root
SOURCE_QUANTIFIERS: for t in a right neighbourhood of 0
SOURCE_CONCLUSION: abs(zeta(t)-lambda) = (2/sigma_R^2) abs(q(zeta(t)))/abs(zeta(t)-lambda') = o(a(t)^eta), so eps-bar(t)/delta(t) = lambda + o((abs(eps-bar)+abs(delta))^eta) as t down to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1, prop:5.2#select-root, eq:5.13
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1 | source/paper.txt#use-site@L2604-L2608 | abs(q(zeta))=o(a^{2+eta}/abs(delta)^2) from (5.5)
EDGE: prop:5.2#select-root | source/paper.txt#use-site@L2609-L2625 | zeta bounded and convergent to lambda; abs(zeta-lambda')>=c for small t
EDGE: eq:5.13 | source/paper.txt#use-site@L2621-L2627 | factorization of q gives abs(zeta-lambda)=2 abs(q(zeta))/(sigma_R^2 abs(zeta-lambda'))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses a(t)^{2+eta}/abs(delta)^2=(1+abs(zeta))^2 a(t)^eta=O(a^eta).

NODE: prop:5.2#arg-5.11
KIND: step
TITLE: Argument asymptotics, first line of (5.11)
STATEMENT_SOURCE: source/paper.txt#prop5.2-arg@L2629-L2633
PROOF_SOURCE: source/paper.txt#prop5.2-arg@L2629-L2633
CONTRACT_ID: C.prop.5.2.arg-5.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: rho in (-1,0) so Im lambda != 0; t down to 0
SOURCE_QUANTIFIERS: t -> 0+
SOURCE_CONCLUSION: arg(eps-bar(t)/delta(t)) = arg(lambda) + o(a(t)^eta) as t down to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.2#error-5.10, eq:5.9, eq:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.2#error-5.10 | source/paper.txt#use-site@L2629-L2633 | arg is C^1 near lambda, so arg(zeta)=arg(lambda)+O(abs(zeta-lambda))
EDGE: eq:5.9 | source/paper.txt#use-site@L2629-L2630 | Im lambda != 0 and Re lambda<0 keep lambda off the branch cut
EDGE: eq:1.9 | source/paper.txt#use-site@L2629-L2630 | rho in (-1,0) gives Im lambda != 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2#modulus-5.12
KIND: step
TITLE: Modulus asymptotics (5.12) as t down to 0
STATEMENT_SOURCE: source/paper.txt#prop5.2-modulus@L2634-L2640
PROOF_SOURCE: source/paper.txt#prop5.2-modulus@L2634-L2640
CONTRACT_ID: C.prop.5.2.modulus-5.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t down to 0
SOURCE_QUANTIFIERS: t -> 0+
SOURCE_CONCLUSION: abs(eps-bar(t))/abs(delta(t)) = sigma_L/sigma_R + o(a(t)^eta) as t down to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.2#error-5.10, eq:5.9
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.2#error-5.10 | source/paper.txt#use-site@L2634-L2640 | reverse triangle inequality abs(abs(zeta)-abs(lambda))<=abs(zeta-lambda)
EDGE: eq:5.9 | source/paper.txt#use-site@L2634-L2640 | abs(lambda)=sigma_L/sigma_R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2#negative-t
KIND: step
TITLE: The case t up to 0 by complex conjugation
STATEMENT_SOURCE: source/paper.txt#prop5.2-negative@L2641-L2648
PROOF_SOURCE: source/paper.txt#prop5.2-negative@L2641-L2648
CONTRACT_ID: C.prop.5.2.negative-t
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: g,h real, so eps-bar(-t)=conj(eps-bar(t)) and delta(-t)=conj(delta(t))
SOURCE_QUANTIFIERS: t>0 replaced by -t
SOURCE_CONCLUSION: eps-bar(-t)/delta(-t) = conj(eps-bar(t)/delta(t)); hence the second lines of (5.10),(5.11) and (5.12) for t up to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.2, prop:5.2#error-5.10, prop:5.2#arg-5.11, prop:5.2#modulus-5.12
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.2 | source/paper.txt#use-site@L2641-L2644 | real coefficients of G,H give eps-bar(-t)=conj(eps-bar(t)), delta(-t)=conj(delta(t))
EDGE: prop:5.2#error-5.10 | source/paper.txt#use-site@L2644-L2648 | first line of (5.10) transported by conjugation
EDGE: prop:5.2#arg-5.11 | source/paper.txt#use-site@L2644-L2648 | first line of (5.11) transported (arg of conjugate is -arg)
EDGE: prop:5.2#modulus-5.12 | source/paper.txt#use-site@L2644-L2648 | (5.12) is even in t
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.2
KIND: proposition
TITLE: Limit of eps-bar/delta: lambda in {lambda_+,lambda_-}
STATEMENT_SOURCE: source/paper.txt#prop5.2@L2510-L2543
PROOF_SOURCE: source/paper.txt#prop5.2-proof@L2544-L2648
CONTRACT_ID: C.prop.5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; rho in (-1,0) as in (1.9); eta as in (1.8)
SOURCE_QUANTIFIERS: exists lambda in {lambda_+,lambda_-} (one choice for both lines); t -> 0
SOURCE_CONCLUSION: eps-bar(t)/delta(t) = lambda + o((abs(eps-bar)+abs(delta))^eta) as t down to 0 and = conj(lambda)+o(...) as t up to 0 (5.10); arg(eps-bar/delta) = +-arg(lambda)+o(...) (5.11); abs(eps-bar)/abs(delta) = sigma_L/sigma_R + o(...) as t->0 (5.12)
CONSTANT_SCOPE: lambda chosen once, depends on the laws g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.9, prop:5.2#error-5.10, prop:5.2#arg-5.11, prop:5.2#modulus-5.12, prop:5.2#negative-t
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.9 | source/paper.txt#use-site@L2510-L2519 | definition of lambda_pm and theta_pm
EDGE: prop:5.2#error-5.10 | source/paper.txt#use-site@L2603-L2628 | (5.10), t down to 0
EDGE: prop:5.2#arg-5.11 | source/paper.txt#use-site@L2629-L2633 | (5.11), t down to 0
EDGE: prop:5.2#modulus-5.12 | source/paper.txt#use-site@L2634-L2640 | (5.12), t down to 0
EDGE: prop:5.2#negative-t | source/paper.txt#use-site@L2641-L2648 | remaining claims for t up to 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Overlines on eps-bar in (5.10)-(5.12) per PDF p.41 (E-4). Displays (5.10)-(5.12) are the conclusion; no separate display nodes. The choice of lambda is existential; it is pinned in prop:2.1#exclude-theta-minus.

NODE: lem:5.3#E01-region
KIND: step
TITLE: Construction of the region E_{0,1} between leftmost directed paths
STATEMENT_SOURCE: source/paper.txt#lem5.3-E01@L2685-L2691
PROOF_SOURCE: source/paper.txt#lem5.3-E01@L2685-L2691
CONTRACT_ID: C.lem.5.3.E01-region
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; M_{0,inf} the one-sided infinite map with root edge lambda_0 from x_0 to x_1; X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: beta_0^V, beta_1^V the leftmost directed paths from x_0, x_1 to infinity in M_{0,inf}; they have a coalescence point; E_{0,1} = set of edges of M_{0,inf} in the region delimited by lambda_0 and beta_0^V, beta_1^V up to coalescence (boundary edges included)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.15
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.15 | source/paper.txt#use-site@L2688-L2690 | existence of the coalescence point of the leftmost paths beta_0^V, beta_1^V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction node (a region defined by two paths). Figure 7 left shows it; the text defines it, so the figure is EXCLUDED.

NODE: lem:5.3#geodesics-coalesce
KIND: step
TITLE: Leftmost LDP geodesics from x_0, x_1 coalesce at a vertex z
STATEMENT_SOURCE: source/paper.txt#lem5.3-geodesics@L2692-L2696
PROOF_SOURCE: source/paper.txt#lem5.3-geodesics@L2692-L2696
CONTRACT_ID: C.lem.5.3.geodesics-coalesce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; M_{0,inf} the one-sided infinite map with root edge lambda_0 from x_0 to x_1; X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P_{x_0}, P_{x_1} the leftmost LDP geodesics to infinity from x_0, x_1; they coalesce, with coalescence vertex z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem4.4
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem4.4 | source/paper.txt#use-site@L2693-L2695 | existence and coalescence of leftmost LDP geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#planarity-w
KIND: step
TITLE: Planarity: P_{x_0} meets beta_1^V at a first point w; segment inside E_{0,1}; w lies between x_0 and z
STATEMENT_SOURCE: source/paper.txt#lem5.3-planarity@L2696-L2704
PROOF_SOURCE: source/paper.txt#lem5.3-planarity@L2696-L2704
CONTRACT_ID: C.lem.5.3.planarity-w
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z is not the starting or terminal vertex of an edge of E_{0,1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P_{x_0} intersects beta_1^V; for the first intersection point w, the segment of P_{x_0} from x_0 to w is contained in E_{0,1}, and w lies between x_0 and z on P_{x_0} (P_{x_1} lies to the right of beta_0^V)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#E01-region, lem:5.3#geodesics-coalesce
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#E01-region | source/paper.txt#use-site@L2696-L2700 | the region E_{0,1} bounded by beta_0^V, beta_1^V and lambda_0
EDGE: lem:5.3#geodesics-coalesce | source/paper.txt#use-site@L2696-L2704 | P_{x_0}, P_{x_1} and their coalescence vertex z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G1. 'By planarity P_{x_0} has to intersect beta_1^V' and the left/right position statements for leftmost paths are Jordan-curve type arguments asserted without proof (numerically confirmed, S2 section 1.4: 35787 pairs, 0 violations). Unproved bridge.

NODE: lem:5.3#z-endpoint-case
KIND: step
TITLE: Case: z is an endpoint of an edge of E_{0,1} (claim immediate)
STATEMENT_SOURCE: source/paper.txt#lem5.3-z-case@L2693-L2696
PROOF_SOURCE: source/paper.txt#lem5.3-z-case@L2693-L2696
CONTRACT_ID: C.lem.5.3.z-endpoint-case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z is the starting or terminal vertex of an edge of E_{0,1}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: abs(X(1)) <= #E_{0,1} in this case
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#geodesics-coalesce, lem:5.3#E01-region
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#geodesics-coalesce | source/paper.txt#use-site@L2693-L2696 | coalescence vertex z of the leftmost LDP geodesics
EDGE: lem:5.3#E01-region | source/paper.txt#use-site@L2693-L2696 | z is an endpoint of an edge of E_{0,1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G1. The paper only says 'the claim is immediate'; no argument is given.

NODE: lem:5.3#length-inequality
KIND: step
TITLE: Length computation: abs(X(1)) <= LDP(x_0,w) <= #E_{0,1}
STATEMENT_SOURCE: source/paper.txt#lem5.3-length@L2705-L2715
PROOF_SOURCE: source/paper.txt#lem5.3-length@L2705-L2715
CONTRACT_ID: C.lem.5.3.length-inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X(1) <= -1; w, z as above; ell = number of edges of beta_1^V between x_1 and w
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X(1)=LDP(x_1,z)-(LDP(x_0,w)+LDP(w,z)); abs(X(1))=LDP(w,z)-LDP(x_1,z)+LDP(x_0,w); LDP(x_1,z)>=ell+LDP(w,z); hence abs(X(1))<=LDP(x_0,w)<=#E_{0,1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, prop:1.7.iii, lem:5.3#planarity-w, lem:5.3#geodesics-coalesce
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/paper.txt#use-site@L2705-L2708 | X(1)-X(0) as a difference of LDP distances to the common point z (the defining property (1.12))
EDGE: prop:1.7.iii | source/paper.txt#use-site@L2706-L2707 | X(1) <= -1 in the LDP case, so abs(X(1)) = -X(1)
EDGE: lem:5.3#planarity-w | source/paper.txt#use-site@L2705-L2715 | w on P_{x_0} with the segment x_0 to w inside E_{0,1}, and w between x_0 and z
EDGE: lem:5.3#geodesics-coalesce | source/paper.txt#use-site@L2705-L2708 | z coalescence vertex, LDP(x_0,z)=LDP(x_0,w)+LDP(w,z) along the geodesic P_{x_0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parentheses of the X(1) display are lost in paper.txt; PDF p.43 has X(1)=LDP(x_1,z)-(LDP(x_0,w)+LDP(w,z)). LDP(x_0,w)<=#E_{0,1} because the geodesic segment lies in E_{0,1}.

NODE: lem:5.3#bound-X1
KIND: claim
TITLE: Step 1: abs(X(1)) <= #E_{0,1}
STATEMENT_SOURCE: source/paper.txt#lem5.3-step1-claim@L2690-L2691
PROOF_SOURCE: source/paper.txt#lem5.3-step1@L2685-L2715
CONTRACT_ID: C.lem.5.3.bound-X1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; M_{0,inf} the one-sided infinite map with root edge lambda_0 from x_0 to x_1; X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: abs(X(1)) <= #E_{0,1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#E01-region, lem:5.3#z-endpoint-case, lem:5.3#planarity-w, lem:5.3#length-inequality
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#E01-region | source/paper.txt#use-site@L2685-L2691 | the set E_{0,1}
EDGE: lem:5.3#z-endpoint-case | source/paper.txt#use-site@L2693-L2696 | case where z is an endpoint of an edge of E_{0,1}
EDGE: lem:5.3#planarity-w | source/paper.txt#use-site@L2696-L2704 | case where it is not: first intersection w
EDGE: lem:5.3#length-inequality | source/paper.txt#use-site@L2705-L2715 | the length computation concluding the bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#mirror-construction
KIND: step
TITLE: Mirror map M' = phi(M_{-inf,inf}), root edge and region E'_{0,1}
STATEMENT_SOURCE: source/paper.txt#lem5.3-mirror@L2720-L2736
PROOF_SOURCE: source/paper.txt#lem5.3-mirror@L2720-L2736
CONTRACT_ID: C.lem.5.3.mirror-construction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi an orientation-reversing homeomorphism of the plane
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M'_{-inf,inf} := phi(M_{-inf,inf}), lambda_0' = phi(lambda_0) from x_0' to x_1', E'_{0,1} := phi(E_{0,1}), N' := #E'_{0,1}; the two maps are coupled by this identity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#E01-region, ext:bgw26a-lem2.14
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#E01-region | source/paper.txt#use-site@L2720-L2728 | E_{0,1} is the set pushed forward by phi
EDGE: ext:bgw26a-lem2.14 | source/paper.txt#use-site@L2720-L2728 | reflection phi(M_{-inf,inf}) is again an infinite weighted bipolar-oriented map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (coupling) node. Typos: stray ':=:=' in paper.txt:L2725 (S2 T6). SOURCE_GAP: carrier change. E_{0,1} is defined from the leftmost paths of the one-sided map M_{0,inf} (L2685-L2689), but E'_{0,1} := phi(E_{0,1}) is taken inside phi(M_{-inf,inf}) (L2720-L2727); the source does not argue that M_{0,inf} sits inside M_{-inf,inf} with the same leftmost paths, so that the two edge sets coincide. Asserted without proof.

NODE: eq:5.16
KIND: claim
TITLE: Coupling identity N' = N
STATEMENT_SOURCE: source/paper.txt#eq5.16@L2731-L2735
PROOF_SOURCE: source/paper.txt#eq5.16-proof@L2731-L2735
CONTRACT_ID: C.eq.5.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi a bijection on edges
SOURCE_QUANTIFIERS: under the coupling of Step 2a
SOURCE_CONCLUSION: N' := #E'_{0,1} = #E_{0,1} =: N
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#mirror-construction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#mirror-construction | source/paper.txt#use-site@L2731-L2735 | phi maps E_{0,1} bijectively onto E'_{0,1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#mirror-law
KIND: step
TITLE: M' has a KMSW encoding whose increments have the mirror law nu'
STATEMENT_SOURCE: source/paper.txt#lem5.3-mirror-law@L2737-L2739
PROOF_SOURCE: source/paper.txt#lem5.3-mirror-law@L2737-L2739
CONTRACT_ID: C.lem.5.3.mirror-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M'_{-inf,inf} is bipolar-oriented
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: M' admits a KMSW encoding (bi-infinite walk Z' with Z'(0)=(0,0)) whose increment law nu' is the mirror image of nu: nu'(-x,y)=nu(-y,x) for x,y>=0, nu'(1,-1)=nu(1,-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.14, lem:3.5, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.14 | source/paper.txt#use-site@L2737-L2739 | phi(M) is an infinite Omega*-weighted map with dual step law nu*
EDGE: lem:3.5 | source/paper.txt#use-site@L2737-L2739 | KMSW encoding of a bipolar-oriented map by a walk with i.i.d. increments
EDGE: eq:1.6 | source/paper.txt#use-site@L2737-L2739 | the law nu on I whose mirror is nu'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: paper.txt:L2728 prints nu'(i,-j)=nu(j,-i): coordinates in the wrong order for the (1.6) convention (S2 P11); read as nu'(-x,y)=nu(-y,x), matching [BGW26a, (2.13)] (dual law nu*). Whether Lemma 2.14 plus Prop 2.11/Lemma 2.13 of BGW26a gives the walk encoding of the reflected map (S2 Q1) is flagged to the orchestrator.

NODE: lem:5.3#E01prime-description
KIND: step
TITLE: phi maps leftmost to rightmost paths: E'_{0,1} is the closed region between rightmost paths
STATEMENT_SOURCE: source/paper.txt#lem5.3-E01prime@L2740-L2746
PROOF_SOURCE: source/paper.txt#lem5.3-E01prime@L2740-L2746
CONTRACT_ID: C.lem.5.3.E01prime-description
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi orientation reversing
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi maps leftmost directed paths to rightmost directed paths; E'_{0,1} is the set of edges in the closed region bounded by the rightmost directed path from x_0' to infinity and the union of lambda_0' with the rightmost directed path from x_1' to infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#mirror-construction, lem:5.3#E01-region, ext:bgw26a-lem2.15
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#mirror-construction | source/paper.txt#use-site@L2740-L2746 | E'_{0,1}=phi(E_{0,1}) with E_{0,1} defined by leftmost paths
EDGE: lem:5.3#E01-region | source/paper.txt#use-site@L2740-L2746 | region E_{0,1} bounded by beta_0^V, beta_1^V and lambda_0
EDGE: ext:bgw26a-lem2.15 | source/paper.txt#use-site@L2740-L2746 | rightmost paths in the reflected map coalesce (the same merging property for rightmost paths)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G2. That an orientation-reversing homeomorphism exchanges left and right (leftmost to rightmost, region to region) is asserted without argument.

NODE: lem:5.3#walk-setup
KIND: step
TITLE: Backward ladder time tau'_-, s = 1 - tau'_-, and L'(s)=L'(0)=0
STATEMENT_SOURCE: source/paper.txt#lem5.3-walk-setup@L2747-L2758
PROOF_SOURCE: source/paper.txt#lem5.3-walk-setup@L2747-L2758
CONTRACT_ID: C.lem.5.3.walk-setup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z'=(L',R') : Z -> Z^2 the bi-infinite KMSW walk of M', Z'(0)=(0,0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: tau'_- := inf{k>=1 : L'(-k)<0}, s := 1 - tau'_-; L'(j)>=0 for j in [s,0]; the only positive first-coordinate increment is 1, hence L'(s)=L'(0)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#mirror-law, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#mirror-law | source/paper.txt#use-site@L2747-L2751 | walk Z' with i.i.d. increments of law nu' normalized by Z'(0)=(0,0)
EDGE: eq:1.6 | source/paper.txt#use-site@L2757-L2758 | the support I of the increments: the only positive value of the first coordinate is 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#stage-map
KIND: step
TITLE: E'_{0,1} = non-missing edges of M'_{s,0} plus edges for the missing upper-right boundary edges
STATEMENT_SOURCE: source/paper.txt#lem5.3-stage-map@L2759-L2775
PROOF_SOURCE: source/paper.txt#lem5.3-stage-map@L2759-L2775
CONTRACT_ID: C.lem.5.3.stage-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M'_{s,0} the finite KMSW map with missing edges built from (Z'(s+j)-Z'(s))_{0<=j<=-s}
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the active edges lambda_s', lambda_0' have the same initial vertex x_0' and lambda_s' is the rightmost outgoing edge from x_0'; E'_{0,1} consists of the non-missing edges of M'_{s,0} together with the edges of M' corresponding to the missing edges on the upper-right boundary of M'_{s,0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#walk-setup, lem:5.3#E01prime-description, ext:bgw26a-lem2.8, def:3.3, def:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#walk-setup | source/paper.txt#use-site@L2759-L2763 | the walk window on [s,0] with L'(s)=L'(0)=0
EDGE: lem:5.3#E01prime-description | source/paper.txt#use-site@L2768-L2775 | E'_{0,1} is the region between rightmost paths from x_0' and x_1'
EDGE: ext:bgw26a-lem2.8 | source/paper.txt#use-site@L2768-L2771 | L'(s)=L'(0)=min L' on [s,0] so lambda_s', lambda_0' share the initial vertex
EDGE: def:3.3 | source/paper.txt#use-site@L2759-L2763 | KMSW procedure applied to the walk window
EDGE: def:3.1 | source/paper.txt#use-site@L2772-L2775 | planar map with missing edges: non-missing versus missing edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G3. The identification of E'_{0,1} with 'the non-missing edges of M'_{s,0} plus the edges of M' for missing upper-right boundary edges' is asserted; numerically it is an equality in all 2100 windows (S2 section 1.4).

NODE: lem:5.3#UR-count
KIND: step
TITLE: Boundary-length count: M'_{s,0} has tau'_- non-missing edges and UR_- = -min R'
STATEMENT_SOURCE: source/paper.txt#lem5.3-UR@L2776-L2789
PROOF_SOURCE: source/paper.txt#lem5.3-UR@L2776-L2789
CONTRACT_ID: C.lem.5.3.UR-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R'(0)=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the interval [s,0] contains tau'_- active edges, so M'_{s,0} has tau'_- non-missing edges; the number UR_- of missing upper-right boundary edges is (R'(0)-R'(s)) - min_{j in [s,0]}(R'(j)-R'(s)) = - min_{j in [s,0]} R'(j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#stage-map, lem:5.3#walk-setup, ext:bgw26a-lem2.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#stage-map | source/paper.txt#use-site@L2776-L2780 | the map M'_{s,0} and its active edges
EDGE: lem:5.3#walk-setup | source/paper.txt#use-site@L2776-L2789 | s=1-tau'_-, so [s,0] contains tau'_- indices; R'(0)=0
EDGE: ext:bgw26a-lem2.7 | source/paper.txt#use-site@L2782-L2787 | upper-right boundary length formula (1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The BGW26a Lemma 2.7(1) boundary-length formula is applied as in the paper; whether it is R(b)-min R or carries a +1 for the upper-right boundary is fixed by BGW26a (2.7).

NODE: eq:5.17
KIND: claim
TITLE: N' <= tau'_- + UR_-
STATEMENT_SOURCE: source/paper.txt#eq5.17@L2790-L2791
PROOF_SOURCE: source/paper.txt#eq5.17-proof@L2759-L2791
CONTRACT_ID: C.eq.5.17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as above
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: N' <= tau'_- + UR_-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#stage-map, lem:5.3#UR-count
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#stage-map | source/paper.txt#use-site@L2772-L2775 | E'_{0,1} is non-missing edges of M'_{s,0} plus edges for missing UR edges
EDGE: lem:5.3#UR-count | source/paper.txt#use-site@L2776-L2791 | tau'_- non-missing edges and UR_- missing ones
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Numerically an equality, N'=tau'_-+UR_- (S2 section 1.4); the source states only the inequality.

NODE: lem:5.3#reversed-walk
KIND: step
TITLE: Time-reversed walk Zhat has i.i.d. nu'-increments; tau'_- and UR_- in terms of Zhat
STATEMENT_SOURCE: source/paper.txt#lem5.3-reversed-walk@L2792-L2818
PROOF_SOURCE: source/paper.txt#lem5.3-reversed-walk@L2792-L2818
CONTRACT_ID: C.lem.5.3.reversed-walk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Zhat(k)=(Lhat(k),Rhat(k)) := -Z'(-k), k in Z>=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: increments of Zhat are i.i.d. with law nu'; Lhat and Rhat are centered random walks with increments having 2+eta moments; tau'_- = inf{k>=1 : Lhat(k)>0}; UR_- = max_{0<=k<=tau'_- -1} Rhat(k) <= max_{0<=k<=tau'_-} abs(Rhat(k))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#mirror-law, lem:5.3#walk-setup, eq:1.7, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#mirror-law | source/paper.txt#use-site@L2792-L2806 | increments of Z' are i.i.d. with law nu'
EDGE: lem:5.3#walk-setup | source/paper.txt#use-site@L2807-L2818 | definition of tau'_- and the relation with the time-reversed walk
EDGE: eq:1.7 | source/paper.txt#use-site@L2808-L2810 | centered with finite variance (marginals of nu' are the swapped marginals of nu)
EDGE: eq:1.8 | source/paper.txt#use-site@L2808-L2810 | 2+eta moments of the increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The Doob step uses variance of Rhat equal to sigma_L^2 (roles swapped, S2 P11); this does not change exponents.

NODE: lem:5.3#ladder-tail
KIND: step
TITLE: Ladder-time tail P(tau'_- >= n) <= C' n^{-1/2}
STATEMENT_SOURCE: source/paper.txt#lem5.3-ladder-tail@L2819-L2822
PROOF_SOURCE: source/paper.txt#lem5.3-ladder-tail@L2819-L2822
CONTRACT_ID: C.lem.5.3.ladder-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: -Lhat is a non-constant centered random walk with finite variance
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(tau'_- >= n) <= C' n^{-1/2}
CONSTANT_SCOPE: C' depends on the law nu'
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#reversed-walk, ext:fel71-xii.7-thm1a, ext:fel71-xviii.5-thm1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#reversed-walk | source/paper.txt#use-site@L2819-L2822 | tau'_- is the first strict descending ladder time of -Lhat, centered with finite variance
EDGE: ext:fel71-xii.7-thm1a | source/paper.txt#use-site@L2819-L2822 | standard estimate for the first strict descending ladder time
EDGE: ext:fel71-xviii.5-thm1 | source/paper.txt#use-site@L2847-L2849 | verifies the hypotheses of XII.7 Thm 1a (footnote 18)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#doob
KIND: step
TITLE: P(UR_- >= n/2, tau'_- < n/2) <= C/n by Doob's maximal inequality
STATEMENT_SOURCE: source/paper.txt#lem5.3-doob@L2823-L2843
PROOF_SOURCE: source/paper.txt#lem5.3-doob@L2823-L2843
CONTRACT_ID: C.lem.5.3.doob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on {tau'_- < n/2}, UR_- <= max_{0<=k<=floor(n/2)} abs(Rhat(k))
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(UR_- >= n/2, tau'_- < n/2) <= P(max_{k<=floor(n/2)} abs(Rhat(k)) >= n/2) <= (4/n^2) E[max abs(Rhat)^2] <= (16/n^2) E[abs(Rhat(floor(n/2)))^2] <= C/n
CONSTANT_SCOPE: C depends on the variance of Rhat
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#reversed-walk, ext:standard-doob-maximal-inequality, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#reversed-walk | source/paper.txt#use-site@L2823-L2843 | UR_- <= max abs(Rhat) and Rhat a centered walk with finite variance
EDGE: ext:standard-doob-maximal-inequality | source/paper.txt#use-site@L2829-L2843 | Doob L^2 maximal inequality for the martingale Rhat
EDGE: eq:1.7 | source/paper.txt#use-site@L2838-L2843 | finite variance E[Rhat(m)^2]=m Var
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#tail-sum
KIND: step
TITLE: P(tau'_- + UR_- >= n) <= C' n^{-1/2}
STATEMENT_SOURCE: source/paper.txt#lem5.3-tail-sum@L2823-L2826
PROOF_SOURCE: source/paper.txt#lem5.3-tail-sum@L2823-L2846
CONTRACT_ID: C.lem.5.3.tail-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(tau'_- + UR_- >= n) <= P(tau'_- >= n/2) + P(UR_- >= n/2, tau'_- < n/2) <= C' n^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#ladder-tail, lem:5.3#doob
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#ladder-tail | source/paper.txt#use-site@L2823-L2828 | first term O(n^{-1/2})
EDGE: lem:5.3#doob | source/paper.txt#use-site@L2829-L2846 | second term O(1/n)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#tail-E01
KIND: step
TITLE: P(#E_{0,1} >= n) <= C' n^{-1/2}
STATEMENT_SOURCE: source/paper.txt#lem5.3-tail-E01@L2716-L2719
PROOF_SOURCE: source/paper.txt#lem5.3-tail-E01@L2845-L2848
CONTRACT_ID: C.lem.5.3.tail-E01
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(#E_{0,1} >= n) <= C' n^{-1/2}, via N = N' <= tau'_- + UR_-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.16, eq:5.17, lem:5.3#tail-sum
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.16 | source/paper.txt#use-site@L2845-L2848 | N = N'
EDGE: eq:5.17 | source/paper.txt#use-site@L2845-L2848 | N' <= tau'_- + UR_-
EDGE: lem:5.3#tail-sum | source/paper.txt#use-site@L2845-L2848 | tail of tau'_- + UR_-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#tail-X1
KIND: step
TITLE: P(X(1) <= -n) <= C' n^{-1/2}
STATEMENT_SOURCE: source/paper.txt#lem5.3-tail-X1@L2677-L2679
PROOF_SOURCE: source/paper.txt#lem5.3-tail-X1@L2677-L2679
CONTRACT_ID: C.lem.5.3.tail-X1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: P(X(1) <= -n) <= C' n^{-1/2}
CONSTANT_SCOPE: C' depends on the weights
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#bound-X1, lem:5.3#tail-E01
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#bound-X1 | source/paper.txt#use-site@L2685-L2691 | abs(X(1)) <= #E_{0,1}, so {X(1)<=-n} subset {#E_{0,1}>=n}
EDGE: lem:5.3#tail-E01 | source/paper.txt#use-site@L2716-L2719 | tail bound for #E_{0,1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.3#reduction
KIND: step
TITLE: Reduction to the tail bound via Lemma A.2 (alpha=1/2, q(n)=g(-n))
STATEMENT_SOURCE: source/paper.txt#lem5.3-reduction@L2677-L2684
PROOF_SOURCE: source/paper.txt#lem5.3-reduction@L2677-L2684
CONTRACT_ID: C.lem.5.3.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: -X(1) is nonnegative integer valued with law P(X(1)=-n)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: if P(X(1)<=-n)<=C' n^{-1/2} then abs(eps(t))=abs(1-G(t))<=C sqrt(abs(t)) for all real t, by Lemma A.2 applied to -X(1)
CONSTANT_SCOPE: C depends only on C'
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, lem:5.3#tail-X1, prop:1.7.iii, eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#use-site@L2680-L2684 | apply with alpha=1/2 to q(n)=g(-n), Q=G
EDGE: lem:5.3#tail-X1 | source/paper.txt#use-site@L2677-L2679 | supplies the hypothesis P(-X(1)>=n)<=C'n^{-1/2} of Lemma A.2
EDGE: prop:1.7.iii | source/paper.txt#use-site@L2680-L2684 | -X(1) in Z>=1, so P(-X(1) in Z>=-1)=1
EDGE: eq:5.1 | source/paper.txt#use-site@L2680-L2684 | law of -X(1) is q(n)=g(-n) and Q(t)=G(t)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Dictionary q(n)=g(-n), Q(t)=sum q(n) e^{itn} = G(t); the sign flip matters (S2 section 3).

NODE: lem:5.3
KIND: lemma
TITLE: Square-root bound for eps(t)
STATEMENT_SOURCE: source/paper.txt#lem5.3@L2652-L2654
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L2677-L2850
CONTRACT_ID: C.lem.5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: exists C>0 (then for all real t)
SOURCE_CONCLUSION: abs(eps(t)) <= C sqrt(abs(t)) for all t in R
CONSTANT_SCOPE: C depends only on the weights
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#reduction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#reduction | source/paper.txt#use-site@L2677-L2684 | Lemma A.2 applied to the tail bound gives the claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: eps here is the unbarred eps(t)=1-G(t); abs(eps)=abs(eps-bar). Figure 7 EXCLUDED (illustration of the construction defined in the text). Map-side content: lem:5.3#bound-X1, mirror coupling, (5.17).

NODE: eq:5.18#GH-extension
KIND: claim
TITLE: Extension of G,H to the closed upper half-plane; eps(z)=1-G(z), delta(z)=1-H(z)
STATEMENT_SOURCE: source/paper.txt#sec5.3-GH@L2855-L2878
PROOF_SOURCE: source/paper.txt#sec5.3-GH@L2866-L2874
CONTRACT_ID: C.eq.5.18.GH-extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; g,h supported on Z_{<=-1}
SOURCE_QUANTIFIERS: z in closed upper half-plane
SOURCE_CONCLUSION: G(z)=sum_{k<=-1} g(k)e^{-ikz} and H(z)=sum_{k<=-1} h(k)e^{-ikz} are holomorphic on the open upper half-plane and continuous on its closure (Lemma A.1 with any xi_0>0); eps(z):=1-G(z), delta(z):=1-H(z); eps-bar(t)=conj(eps(t)); Psi(y)=G(iy)=1-eps(iy), Phi(y)=H(iy)=1-delta(iy)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, eq:5.1, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#use-site@L2869-L2874 | Lemma A.1 with xi_0 arbitrary because g,h live on Z_{<=-1}, dictionary q(n)=g(-n)
EDGE: eq:5.1 | source/paper.txt#use-site@L2856-L2862 | G,H as sums over k<=-1
EDGE: eq:5.2 | source/paper.txt#use-site@L2874-L2874 | eps-bar(t) = conj(eps(t)) relates the barred and unbarred defects
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Dictionary: Q(z)=sum q(k)e^{izk} of Appendix A with q(n)=g(-n) equals G(z) (S2 section 3). The PDF shows 'eps-bar(t)=conj(eps(t))' in the note after (5.2) (the transcript drops the bar, E-4).

NODE: def:5.3.1
KIND: definition
TITLE: Half-disc domains D^o and D^+ with r_0 in (0,1)
STATEMENT_SOURCE: source/paper.txt#sec5.3.1-domains@L2880-L2888
PROOF_SOURCE: -
CONTRACT_ID: C.def.5.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_0 in (0,1)
SOURCE_QUANTIFIERS: r_0 fixed (shrunk later)
SOURCE_CONCLUSION: D^o = {z in H+ : 0<abs(z)<r_0} (open), D^+ = {z in closed H : 0<abs(z)<r_0}; neither contains the origin
CONSTANT_SCOPE: r_0 shrinks along Prop 5.2 -> Lemma 5.4 -> Props 5.5, 5.6 (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The same sets as the frozen def:halfDiskOpen / def:halfDiskPunctured (for r_0 arbitrary); here r_0 in (0,1) is part of the section's convention.

NODE: eq:5.18#regularity
KIND: claim
TITLE: Non-vanishing and Re>=0 of eps,delta on D^+; holomorphy and continuity of Log eps, Log delta, T1, T2
STATEMENT_SOURCE: source/paper.txt#sec5.3.1-regularity@L2898-L2903
PROOF_SOURCE: source/paper.txt#sec5.3.1-regularity@L2898-L2903
CONTRACT_ID: C.eq.5.18.regularity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; r_0 possibly shrunk
SOURCE_QUANTIFIERS: exists r_0 in (0,1)
SOURCE_CONCLUSION: eps(z) != 0, delta(z) != 0 and Re eps(z)>=0, Re delta(z)>=0 on D^+; hence eps,delta avoid (-inf,0], Log eps and Log delta are holomorphic on D^o and continuous on D^+, and T1, T2 are holomorphic on D^o and extend continuously to D^+
CONSTANT_SCOPE: r_0 depends on g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3, lem:A.5, lem:A.4, eq:5.18#GH-extension, def:5.3.1, eq:5.3, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3 | source/paper.txt#use-site@L2898-L2900 | eps(t)!=0 on the real axis near 0 (t != 0)
EDGE: lem:A.5 | source/paper.txt#use-site@L2898-L2900 | Re eps(z)>0 for Im z>0 (q(0)=0<1), so eps !=0 in the open half-plane
EDGE: lem:A.4 | source/paper.txt#use-site@L2900-L2902 | Re eps(t)>=0 on the real axis, so eps avoids the cut on D^+
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L2898-L2903 | eps,delta holomorphic on H+, continuous on closed H+
EDGE: def:5.3.1 | source/paper.txt#use-site@L2898-L2903 | the domains D^o and D^+
EDGE: eq:5.3 | source/paper.txt#use-site@L2898-L2900 | nonvanishing of eps,delta on (-r,r) minus {0}
EDGE: eq:3.3 | source/paper.txt#use-site@L2900-L2902 | principal logarithm Log holomorphic off (-inf,0]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Possibly shrinking r_0' is formalized as exists r_0 (AUTO-4; S2 P3). Both ε and δ are covered by the sentence 'a similar comment holds for Log delta'.

NODE: eq:5.18
KIND: display
TITLE: Definition of T1
STATEMENT_SOURCE: source/paper.txt#eq5.18@L2889-L2893
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; theta = arg(lambda) with lambda in {lambda_+,lambda_-} as in Prop 5.2
SOURCE_QUANTIFIERS: z in D^+
SOURCE_CONCLUSION: T1(z) := Log eps(z) + Log delta(z) - (2 theta/pi) Log(-iz)
CONSTANT_SCOPE: theta is the argument of the lambda supplied by Prop 5.2 (existential); r_0 as in (5.18#regularity)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18#regularity, prop:5.2, def:5.3.1, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18#regularity | source/paper.txt#use-site@L2889-L2903 | Log eps, Log delta well defined on D^+
EDGE: prop:5.2 | source/paper.txt#use-site@L2897-L2897 | theta = arg(lambda) with lambda from Prop 5.2
EDGE: def:5.3.1 | source/paper.txt#use-site@L2889-L2891 | domain D^+
EDGE: eq:3.3 | source/paper.txt#use-site@L2889-L2893 | principal Log of eps, delta, -iz
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.19
KIND: display
TITLE: Definition of T2
STATEMENT_SOURCE: source/paper.txt#eq5.19@L2894-L2896
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; theta as in (5.18)
SOURCE_QUANTIFIERS: z in D^+
SOURCE_CONCLUSION: T2(z) := Log eps(z) - Log delta(z) - log(sigma_L/sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18#regularity, def:5.3.1, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18#regularity | source/paper.txt#use-site@L2894-L2903 | Log eps, Log delta well defined on D^+
EDGE: def:5.3.1 | source/paper.txt#use-site@L2894-L2896 | domain D^+
EDGE: eq:1.7 | source/paper.txt#use-site@L2894-L2896 | 0<sigma_L,sigma_R<infinity so log(sigma_L/sigma_R) is defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.20
KIND: display
TITLE: Real and imaginary parts U_i, V_i of T_i
STATEMENT_SOURCE: source/paper.txt#eq5.20@L2904-L2906
PROOF_SOURCE: -
CONTRACT_ID: C.eq.5.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T1, T2 holomorphic on D^o and continuous on D^+
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: T1=U1+iV1, T2=U2+iV2 with U_i, V_i real-valued harmonic on D^o that extend continuously to D^+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18, eq:5.19, eq:5.18#regularity
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18 | source/paper.txt#use-site@L2904-L2906 | T1 = U1 + i V1
EDGE: eq:5.19 | source/paper.txt#use-site@L2904-L2906 | T2 = U2 + i V2
EDGE: eq:5.18#regularity | source/paper.txt#use-site@L2904-L2906 | holomorphic on D^o and continuous on D^+, so real and imaginary parts are harmonic on D^o and continuous on D^+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.20#boundary-values
KIND: step
TITLE: Boundary values V1(t), U2(t) on the real axis
STATEMENT_SOURCE: source/paper.txt#sec5.3.1-boundary@L2907-L2927
PROOF_SOURCE: source/paper.txt#sec5.3.1-boundary@L2907-L2927
CONTRACT_ID: C.eq.5.20.boundary-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (-r_0,r_0) minus {0}
SOURCE_QUANTIFIERS: t real
SOURCE_CONCLUSION: V1(t)=arg eps(t)+arg delta(t)+theta sgn(t); U2(t)=log(abs(eps(t))/abs(delta(t)))-log(sigma_L/sigma_R), using arg(-it)=-sgn(t)pi/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18, eq:5.19, eq:5.18#regularity, eq:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18 | source/paper.txt#use-site@L2907-L2918 | T1(t) = Log eps(t)+Log delta(t)-(2theta/pi)Log(-it), Im part gives V1
EDGE: eq:5.19 | source/paper.txt#use-site@L2919-L2927 | T2(t), real part gives U2
EDGE: eq:5.18#regularity | source/paper.txt#use-site@L2907-L2927 | values on the real axis are limits of the continuous extension to D^+
EDGE: eq:3.2 | source/paper.txt#use-site@L2915-L2918 | principal arg: arg(-it)=-sgn(t)pi/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.4#arg-sum
KIND: step
TITLE: First bound in (5.21): abs(V1(t)) <= C1 a(t)^eta
STATEMENT_SOURCE: source/paper.txt#lem5.4-arg-sum@L2939-L2948
PROOF_SOURCE: source/paper.txt#lem5.4-arg-sum@L2939-L2948
CONTRACT_ID: C.lem.5.4.arg-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t small
SOURCE_QUANTIFIERS: exists r_0 after shrinking; t in (-r_0,r_0) minus {0}
SOURCE_CONCLUSION: arg eps(t), arg delta(t) in [-pi/2,pi/2], their sum is in [-pi,pi] and congruent mod 2 pi to -arg(eps-bar(t)/delta(t)); by (5.11) the latter is within o(a^eta) of -theta sgn(t) in (-pi,-pi/2) union (pi/2,pi), so arg eps+arg delta equals it and abs(V1(t)) <= C1 a(t)^eta
CONSTANT_SCOPE: C1 depends on the laws g,h; r_0 shrunk
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.4, prop:5.2, eq:5.20#boundary-values, eq:5.18#GH-extension
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.4 | source/paper.txt#use-site@L2939-L2941 | Re eps(t)>=0, so arg eps(t) in [-pi/2,pi/2]; same for delta
EDGE: prop:5.2 | source/paper.txt#use-site@L2943-L2948 | (5.11): arg(eps-bar/delta) = +-arg(lambda) + o(a^eta), stays near -theta sgn(t) strictly inside (-pi,pi)
EDGE: eq:5.20#boundary-values | source/paper.txt#use-site@L2939-L2948 | V1(t)=arg eps+arg delta+theta sgn t
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L2941-L2943 | eps-bar(t)=conj(eps(t)), so arg eps + arg delta == -arg(eps-bar/delta) mod 2 pi
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 section 1.5: arg eps = -arg eps-bar for Re>=0, nonzero; the congruence mod 2 pi is an arg(conj w) computation (S2 G9). 'After possibly shrinking r_0 again' (AUTO-4).

NODE: lem:5.4#U2-bound
KIND: step
TITLE: Second bound in (5.21): abs(U2(t)) <= C1 a(t)^eta
STATEMENT_SOURCE: source/paper.txt#lem5.4-U2@L2948-L2949
PROOF_SOURCE: source/paper.txt#lem5.4-U2@L2948-L2949
CONTRACT_ID: C.lem.5.4.U2-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t small
SOURCE_QUANTIFIERS: exists r_0 after shrinking
SOURCE_CONCLUSION: abs(U2(t)) <= C1 a(t)^eta, from (5.12)
CONSTANT_SCOPE: C1 depends on g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.2, eq:5.20#boundary-values
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.2 | source/paper.txt#use-site@L2948-L2949 | (5.12): abs(eps-bar)/abs(delta) = sigma_L/sigma_R + o(a^eta), logarithm Lipschitz near sigma_L/sigma_R
EDGE: eq:5.20#boundary-values | source/paper.txt#use-site@L2948-L2949 | U2(t)=log(abs(eps)/abs(delta))-log(sigma_L/sigma_R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.4#a-le-sqrt-t
KIND: step
TITLE: a(t) <= C abs(t)^{1/2}, giving (5.22) from (5.21)
STATEMENT_SOURCE: source/paper.txt#lem5.4-522@L2949-L2951
PROOF_SOURCE: source/paper.txt#lem5.4-522@L2949-L2951
CONTRACT_ID: C.lem.5.4.a-le-sqrt-t
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t small; r_0 shrunk
SOURCE_QUANTIFIERS: exists r_0, C2
SOURCE_CONCLUSION: a(t)=abs(eps-bar)+abs(delta) <= C abs(t)^{1/2} (Lemma 5.3 for eps and abs(delta)<=C abs(eps) from (5.12)), hence abs(V1(t)),abs(U2(t)) <= C2 abs(t)^{eta/2}
CONSTANT_SCOPE: C2 depends on g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3, prop:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3 | source/paper.txt#use-site@L2949-L2951 | abs(eps(t)) <= C sqrt(abs(t))
EDGE: prop:5.2 | source/paper.txt#use-site@L2949-L2951 | (5.12) gives abs(delta)<=C abs(eps) for abs(t)<r_0 after shrinking
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 P2: Lemma 5.3 is stated for eps only; the paper's 'follows from Lemma 5.3 and (5.12)' uses abs(delta)<=C abs(eps), valid after shrinking r_0. Lean statement: exists r_0>0.

NODE: lem:5.4
KIND: lemma
TITLE: Boundary bounds for V1 and U2
STATEMENT_SOURCE: source/paper.txt#lem5.4@L2930-L2937
PROOF_SOURCE: source/paper.txt#lem5.4-proof@L2939-L2951
CONTRACT_ID: C.lem.5.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; theta as in (5.18)
SOURCE_QUANTIFIERS: exists C1>0 (r_0 shrunk); t in (-r_0,r_0) minus {0}
SOURCE_CONCLUSION: abs(V1(t)) <= C1 (abs(eps(t))+abs(delta(t)))^eta and abs(U2(t)) <= C1 (abs(eps(t))+abs(delta(t)))^eta (5.21); in particular abs(V1(t)),abs(U2(t)) <= C2 abs(t)^{eta/2} (5.22)
CONSTANT_SCOPE: C1, C2 depend on g,h, and r_0 (after shrinking)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4#arg-sum, lem:5.4#U2-bound, lem:5.4#a-le-sqrt-t
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4#arg-sum | source/paper.txt#use-site@L2939-L2948 | bound on V1 in (5.21)
EDGE: lem:5.4#U2-bound | source/paper.txt#use-site@L2948-L2949 | bound on U2 in (5.21)
EDGE: lem:5.4#a-le-sqrt-t | source/paper.txt#use-site@L2949-L2951 | (5.22) from (5.21)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.21), (5.22) are the conclusion. AUTO-4: 'after possibly shrinking r_0' means exists r_0 (S2 P3).

NODE: eq:5.23
KIND: claim
TITLE: Limits of V1 and U2 at 0 along the real axis; continuity of the extension
STATEMENT_SOURCE: source/paper.txt#eq5.23@L2952-L2958
PROOF_SOURCE: source/paper.txt#eq5.23-proof@L2952-L2958
CONTRACT_ID: C.eq.5.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t in (-r_0,r_0)
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: lim_{t->0} V1(t)=0 and lim_{t->0} U2(t)=0 (5.23); V1,U2 extend continuously to (-r_0,r_0) with V1(0)=U2(0)=0, and are bounded continuous on (-r_0,r_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4, eq:5.20, eq:5.20#boundary-values
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4 | source/paper.txt#use-site@L2952-L2954 | (5.22) forces the limits to be 0
EDGE: eq:5.20 | source/paper.txt#use-site@L2955-L2958 | continuity of V1,U2 on (-r_0,r_0) minus {0} from their continuous extension to D^+
EDGE: eq:5.20#boundary-values | source/paper.txt#use-site@L2952-L2958 | boundary values V1(t),U2(t) on the real axis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 19: this yields a continuous extension only on the real segment, not to a half-disc neighbourhood of 0.

NODE: eq:5.24#imag-axis-positive
KIND: step
TITLE: eps(iy), delta(iy) > 0 for y>0, hence arg eps(iy)=arg delta(iy)=0
STATEMENT_SOURCE: source/paper.txt#sec5.3-imag-axis@L2959-L2967
PROOF_SOURCE: source/paper.txt#sec5.3-imag-axis@L2959-L2967
CONTRACT_ID: C.eq.5.24.imag-axis-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: y>0
SOURCE_QUANTIFIERS: y in (0,r_0)
SOURCE_CONCLUSION: eps(iy)=1-sum_{k<=-1} g(k)e^{yk} > 0 and delta(iy)=1-sum_{k<=-1} h(k)e^{yk} > 0, so arg eps(iy)=arg delta(iy)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.1, eq:5.18#GH-extension
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.1 | source/paper.txt#use-site@L2959-L2962 | g,h are laws on Z_{<=-1}
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L2959-L2962 | eps(iy)=1-G(iy)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 P8: positivity holds for every law on Z_{<=-1} since every term e^{yk}<1; the paper cites the non-singleton supports (Props 1.7(iv), 4.2(iv)) but the argument does not use them, so no edge is recorded.

NODE: eq:5.24
KIND: claim
TITLE: U1 on the imaginary axis
STATEMENT_SOURCE: source/paper.txt#eq5.24@L2968-L2972
PROOF_SOURCE: source/paper.txt#eq5.24-proof@L2965-L2972
CONTRACT_ID: C.eq.5.24
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: y in (0,r_0)
SOURCE_QUANTIFIERS: y in (0,r_0)
SOURCE_CONCLUSION: U1(iy)=Re T1(iy)=log(abs(eps(iy)delta(iy)))-(2theta/pi)log y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18, eq:5.24#imag-axis-positive
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18 | source/paper.txt#use-site@L2965-L2972 | T1(iy)=Log eps(iy)+Log delta(iy)-(2theta/pi)Log(-i(iy)) with -i(iy)=y
EDGE: eq:5.24#imag-axis-positive | source/paper.txt#use-site@L2965-L2967 | Log eps(iy), Log delta(iy) are real logarithms
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:5.25
KIND: claim
TITLE: U2 on the imaginary axis
STATEMENT_SOURCE: source/paper.txt#eq5.25@L2975-L2983
PROOF_SOURCE: source/paper.txt#eq5.25-proof@L2975-L2983
CONTRACT_ID: C.eq.5.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: y in (0,r_0)
SOURCE_QUANTIFIERS: y in (0,r_0)
SOURCE_CONCLUSION: U2(iy)=Re T2(iy)=log(abs(eps(iy))/abs(delta(iy)))-log(sigma_L/sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.19, eq:5.24#imag-axis-positive
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.19 | source/paper.txt#use-site@L2975-L2983 | T2(iy)=Log eps(iy)-Log delta(iy)-log(sigma_L/sigma_R)
EDGE: eq:5.24#imag-axis-positive | source/paper.txt#use-site@L2975-L2983 | eps(iy), delta(iy)>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:halfDiskOpen
KIND: definition
TITLE: Open half-disc D^o of Proposition 5.7
STATEMENT_SOURCE: source/paper.txt#def-halfDiskOpen@L3004-L3010
PROOF_SOURCE: -
CONTRACT_ID: paper.halfDiskOpen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_0 real
SOURCE_QUANTIFIERS: r_0 > 0 (as the radius in Prop 5.7)
SOURCE_CONCLUSION: D^o = {z in H+ : 0 < abs(z) < r_0}, with H+ the open upper half-plane
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/halfDiskOpen.lean
FROZEN_DECL: BipolarUniversality.halfDiskOpen
FROZEN_ANCHOR_ID: def.halfDiskOpen.v1
FROZEN_ABI_SHA256: dc514c3748aec8db01e26244c5b564eac9d1769668b7dd896b0adbd063631951
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor; identity fields copied from graph/anchor-table.md. Same set as def:5.3.1's D^o when r_0<1.

NODE: def:halfDiskPunctured
KIND: definition
TITLE: Punctured closed half-disc D^+ of Proposition 5.7
STATEMENT_SOURCE: source/paper.txt#def-halfDiskPunctured@L3004-L3010
PROOF_SOURCE: -
CONTRACT_ID: paper.halfDiskPunctured
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_0 real
SOURCE_QUANTIFIERS: r_0 > 0 (as the radius in Prop 5.7)
SOURCE_CONCLUSION: D^+ = {z in closed upper half-plane : 0 < abs(z) < r_0}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/halfDiskPunctured.lean
FROZEN_DECL: BipolarUniversality.halfDiskPunctured
FROZEN_ANCHOR_ID: def.halfDiskPunctured.v1
FROZEN_ABI_SHA256: 0d9b1806321cbc253370effd9909ff4c7b0ba76435c8b8786fadea492ef246db
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor; identity fields copied from graph/anchor-table.md.

NODE: prop:5.7#poisson-extension
KIND: step
TITLE: Step 1: bounded continuous extension and the Poisson integral
STATEMENT_SOURCE: source/paper.txt#prop5.7-step1@L3033-L3058
PROOF_SOURCE: source/paper.txt#prop5.7-step1@L3033-L3058
CONTRACT_ID: C.prop.5.7.poisson-extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Assumption (ii): S(t) continuous and bounded on (-r_1,r_1), 0<r_1<r_0
SOURCE_QUANTIFIERS: 0<r_1<r_0
SOURCE_CONCLUSION: there is a bounded continuous S~ : R -> R with S~(t)=S(t) for abs(t)<=r_1 (5.27); the Poisson integral H(x+iy)=(1/pi)int y/((x-t)^2+y^2) S~(t)dt (5.28) is harmonic on the open upper half-plane, continuous on the closed half-plane with boundary limits S~(t) (5.29), and H(t)=S(t) on (-r_1,r_1) (5.30)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-poisson-halfplane
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-poisson-halfplane | source/paper.txt#use-site@L3047-L3056 | Poisson integral of a bounded continuous function: harmonic, continuous up to the boundary with the prescribed boundary values
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.27)-(5.30) are mapped to this node. Symbol clash: H is the Poisson integral here (S2 T3); rename in Lean.

NODE: prop:5.7#reflection-remainder
KIND: step
TITLE: Step 2a: remainder R=S-H, Schwarz reflection, R = o(abs(z)^{-1})
STATEMENT_SOURCE: source/paper.txt#prop5.7-step2a@L3059-L3086
PROOF_SOURCE: source/paper.txt#prop5.7-step2a@L3059-L3086
CONTRACT_ID: C.prop.5.7.reflection-remainder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: assumptions (i),(ii),(iii); R:=S-H on the half-disc D_1^+
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: R is harmonic on D_1^+, continuous on D_1^+ minus {0} up to the real segment, with R=0 on (-r_1,r_1); the reflection R(x+iy):=-R(x-iy) for y<0 is harmonic on B_{r_1}(0) minus {0} and continuous on its closure minus {0}; R(z)=o(abs(z)^{-1}) as z->0 in B_{r_1}(0) (5.31)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#poisson-extension, ext:standard-schwarz-reflection-harmonic, def:halfDiskOpen, def:halfDiskPunctured
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3059-L3069 | S=H on the real segment, H harmonic and continuous up to the boundary
EDGE: ext:standard-schwarz-reflection-harmonic | source/paper.txt#use-site@L3070-L3076 | Schwarz reflection across (-r_1,r_1) where R vanishes
EDGE: def:halfDiskOpen | source/paper.txt#use-site@L3059-L3063 | S harmonic on D^o by assumption (i)
EDGE: def:halfDiskPunctured | source/paper.txt#use-site@L3059-L3063 | S continuous on D^+ by assumption (i)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses (iii) and boundedness of S on the real segment and of H near 0 to get (5.31). R is also named by the second coordinate of the step in section 5 (S2 T3).

NODE: prop:5.7#laurent-removable
KIND: step
TITLE: Step 2b: Laurent expansion kills the singularity; R extends harmonically across 0
STATEMENT_SOURCE: source/paper.txt#prop5.7-step2b@L3085-L3140
PROOF_SOURCE: source/paper.txt#prop5.7-step2b@L3085-L3140
CONTRACT_ID: C.prop.5.7.laurent-removable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R odd under reflection, harmonic on B_{r_1}(0) minus {0}, R=o(abs(z)^{-1})
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (5.32) holds on 0<r<r_1; oddness gives a0=b0=a_n=c_n=0; abs(b_n r^{2n}+d_n)<=2r^n sup_{abs(z)=r}abs(R)=o(r^{n-1}) gives d_n=0; R(z)=sum b_n Im(z^n) extends harmonically across 0 with R(0)=0; hence S=R+H extends continuously to D^+ union {0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#reflection-remainder, ext:abr01-thm9.17, prop:5.7#poisson-extension
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#reflection-remainder | source/paper.txt#use-site@L3089-L3140 | harmonicity of the odd reflection and (5.31)
EDGE: ext:abr01-thm9.17 | source/paper.txt#use-site@L3089-L3099 | Laurent type expansion (5.32) of a harmonic function on each annulus s<r<r_1
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3085-L3090 | S=R+H, with H continuous on the closed half-plane (5.29)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 21: coefficients agree on overlapping annuli by uniqueness (orthogonality). Orthogonality computation of Fourier coefficients and 'little o implies d_n=0 for every n>=1' are inside this node; S2 G7 sizes the Lean work.

NODE: prop:5.7#gradient-remainder
KIND: step
TITLE: Step 2c: R bounded and interior gradient estimate for R near 0
STATEMENT_SOURCE: source/paper.txt#prop5.7-step2c@L3141-L3174
PROOF_SOURCE: source/paper.txt#prop5.7-step2c@L3141-L3174
CONTRACT_ID: C.prop.5.7.gradient-remainder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R harmonic on B_{r_1}(0) and continuous on its closure
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sup over closed B_{r_1}(0) of abs(R) < infinity (5.33); abs(grad R(z)) <= C' sup abs(R) for abs(z)<r_1/2 (5.34); in particular abs(grad R(iy)) <= C' sup abs(R) for abs(y)<=r_1/2
CONSTANT_SCOPE: C' absolute (depends on r_1 only through the scale)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#laurent-removable, ext:abr01-thm2.4-cor2.5
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#laurent-removable | source/paper.txt#use-site@L3141-L3146 | R harmonic on the whole disc B_{r_1}(0) and continuous on its closure
EDGE: ext:abr01-thm2.4-cor2.5 | source/paper.txt#use-site@L3147-L3160 | interior gradient estimate from Cauchy estimates on discs B(z0,r_1/4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Boundedness (5.33): continuous on the compact closed disc.

NODE: prop:5.7#gradient-poisson-integral
KIND: step
TITLE: Step 3a: abs(grad H(iy)) <= C int abs(S~(t))/(t^2+y^2) dt
STATEMENT_SOURCE: source/paper.txt#prop5.7-step3a@L3175-L3199
PROOF_SOURCE: source/paper.txt#prop5.7-step3a@L3175-L3199
CONTRACT_ID: C.prop.5.7.gradient-poisson-integral
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S~ bounded
SOURCE_QUANTIFIERS: 0<y<r_1
SOURCE_CONCLUSION: differentiating (5.35) under the integral sign at x=0 and using 2abs(yt)<=t^2+y^2 and abs(t^2-y^2)<=t^2+y^2: abs(grad H(iy)) <= C int abs(S~(t))/(t^2+y^2) dt (5.36)
CONSTANT_SCOPE: C absolute
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#poisson-extension
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3175-L3199 | the Poisson integral H and the bounded S~
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Differentiation under the integral sign is justified in the source by smoothness of the integrand and boundedness of S~.

NODE: prop:5.7#gradient-poisson-power
KIND: step
TITLE: Step 3b: abs(grad H(iy)) <= C y^{xi-1} under (iv)
STATEMENT_SOURCE: source/paper.txt#prop5.7-step3b@L3200-L3231
PROOF_SOURCE: source/paper.txt#prop5.7-step3b@L3200-L3231
CONTRACT_ID: C.prop.5.7.gradient-poisson-power
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (iv): abs(S(t))<=C abs(t)^xi on (-r_0,r_0), xi in (0,1); S~ bounded
SOURCE_QUANTIFIERS: 0<y<r_1
SOURCE_CONCLUSION: abs(S~(t))<=C0 abs(t)^xi on R; int abs(S~)/(t^2+y^2) dt <= 2C0 y^{xi-1} int_0^inf s^xi/(1+s^2) ds < infinity (xi in (0,1)); hence abs(grad H(iy)) <= C y^{xi-1} for 0<y<r_1
CONSTANT_SCOPE: C depends on S, r_1, xi
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#gradient-poisson-integral, prop:5.7#poisson-extension
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#gradient-poisson-integral | source/paper.txt#use-site@L3200-L3231 | (5.36) reduces the gradient to the integral of abs(S~)/(t^2+y^2)
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3200-L3204 | S~ bounded and equal to S on (-r_1,r_1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Scaling t=ys and convergence of int s^xi/(1+s^2) ds for xi in (0,1) (value pi/(2 cos(pi xi/2)), S2 section 1.6). Bound on abs(S~) for abs(t)>r_1 uses boundedness.

NODE: prop:5.7#gradient-combination
KIND: step
TITLE: Step 4: abs(grad S(iy)) <= abs(grad H(iy)) + abs(grad R(iy)) <= C y^{xi-1}
STATEMENT_SOURCE: source/paper.txt#prop5.7-step4@L3232-L3237
PROOF_SOURCE: source/paper.txt#prop5.7-step4@L3232-L3237
CONTRACT_ID: C.prop.5.7.gradient-combination
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S=H+R on D_1^+
SOURCE_QUANTIFIERS: 0<y<r_1/2
SOURCE_CONCLUSION: abs(grad S(iy)) <= C y^{xi-1} for 0<y<r_1/2 (5.26), using y^{xi-1}>=1 for y<1
CONSTANT_SCOPE: C depends on S, r_1, xi
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7#gradient-remainder, prop:5.7#gradient-poisson-power
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7#gradient-remainder | source/paper.txt#use-site@L3232-L3236 | grad R bounded uniformly for abs(z)<r_1/2
EDGE: prop:5.7#gradient-poisson-power | source/paper.txt#use-site@L3232-L3236 | abs(grad H(iy))<=C y^{xi-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source precision P4/P5: the shrinking of r_0 is only needed for this bound (y<r_1/2) and y^{xi-1}>=1 needs y<1 (r_0<1, as used in Prop 5.5).

NODE: prop:5.7.a
KIND: theorem
TITLE: Prop 5.7 (a): continuous extension of a harmonic function on a half-disc to the origin
STATEMENT_SOURCE: source/paper.txt#prop5.7@L3004-L3028
PROOF_SOURCE: source/paper.txt#prop5.7-proof@L3026-L3237
CONTRACT_ID: paper.prop_5_7_extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_0>0; S real-valued on D^+ union {0}; (i) S harmonic on D^o and continuous on D^+ (no continuity at 0 assumed, footnote 20); (ii) t -> S(t) continuous and bounded on (-r_0,r_0); (iii) S(z)=o(abs(z)^{-1}) as z in D^+ tends to 0
SOURCE_QUANTIFIERS: for all r_0>0 and real-valued S satisfying (i)-(iii): after possibly shrinking r_0
SOURCE_CONCLUSION: S extends continuously to D^+ union {0} = {z in closed H : 0<=abs(z)<r_0}
CONSTANT_SCOPE: no constants; S arbitrary; the source allows shrinking r_0
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_5_7_extension.lean
FROZEN_DECL: BipolarUniversality.prop_5_7_extension
FROZEN_ANCHOR_ID: thm.prop_5_7_extension.v1
FROZEN_ABI_SHA256: 3e8ca7c9a207f78a21143a05e3c850a86820959232a8bddfd66056d30aa2f635
DEPS: def:halfDiskOpen, def:halfDiskPunctured, prop:5.7#poisson-extension, prop:5.7#reflection-remainder, prop:5.7#laurent-removable
ROUTES: -
ROUTE_FOR: -
EDGE: def:halfDiskOpen | source/paper.txt#use-site@L3004-L3008 | D^o in the statement
EDGE: def:halfDiskPunctured | source/paper.txt#use-site@L3004-L3008 | D^+ in the statement
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3033-L3058 | S = H + R with H the Poisson extension continuous on the closed half-plane
EDGE: prop:5.7#reflection-remainder | source/paper.txt#use-site@L3059-L3086 | harmonic reflected remainder R with R=o(abs(z)^{-1})
EDGE: prop:5.7#laurent-removable | source/paper.txt#use-site@L3085-L3140 | R extends harmonically across 0, so S=R+H extends continuously
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-2: first conclusion of Prop 5.7; conjunct split with (b), no shared witness). Identity fields copied from graph/anchor-table.md; the statement fields are normalized from the paper (S2 section 1.6), not from the Lean file. S2 P4/P5: the extension conclusion is S(z)->S(0) as z->0 in D^+. Symbol clash H (Poisson integral vs closed half-plane) and R, see S2 T3.

NODE: prop:5.7.b
KIND: theorem
TITLE: Prop 5.7 (b): gradient bound for a harmonic function on a half-disc
STATEMENT_SOURCE: source/paper.txt#prop5.7-gradient@L3004-L3028
PROOF_SOURCE: source/paper.txt#prop5.7-proof@L3026-L3237
CONTRACT_ID: paper.prop_5_7_gradient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_0>0; S real-valued on D^+ union {0}; (i)-(iii) as in (a); (iv) there exists xi in (0,1) with abs(S(t)) <= C abs(t)^xi for all t in (-r_0,r_0)
SOURCE_QUANTIFIERS: for all r_0>0 and S satisfying (i)-(iv): after possibly shrinking r_0, exists C>0
SOURCE_CONCLUSION: abs(grad S(iy)) <= C y^{xi-1} for all 0<y<r_0  (5.26)
CONSTANT_SCOPE: C depends on S, r_0, xi; r_0 may be shrunk
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/prop_5_7_gradient.lean
FROZEN_DECL: BipolarUniversality.prop_5_7_gradient
FROZEN_ANCHOR_ID: thm.prop_5_7_gradient.v1
FROZEN_ABI_SHA256: 062344dac5ee29b616c3f81721f23c575bc5e0d487b462c9cb907bbe8abbfeb4
DEPS: def:halfDiskOpen, def:halfDiskPunctured, prop:5.7#poisson-extension, prop:5.7#laurent-removable, prop:5.7#gradient-remainder, prop:5.7#gradient-poisson-power, prop:5.7#gradient-combination
ROUTES: -
ROUTE_FOR: -
EDGE: def:halfDiskOpen | source/paper.txt#use-site@L3004-L3008 | D^o in the statement
EDGE: def:halfDiskPunctured | source/paper.txt#use-site@L3004-L3008 | D^+ in the statement
EDGE: prop:5.7#poisson-extension | source/paper.txt#use-site@L3033-L3058 | S = H + R, Poisson part H
EDGE: prop:5.7#laurent-removable | source/paper.txt#use-site@L3085-L3140 | R harmonic across 0 (needs (iii)), used for the uniform gradient bound on R
EDGE: prop:5.7#gradient-remainder | source/paper.txt#use-site@L3141-L3174 | gradient of R bounded for abs(z)<r_1/2
EDGE: prop:5.7#gradient-poisson-power | source/paper.txt#use-site@L3175-L3231 | gradient of H(iy) bounded by C y^{xi-1} under (iv)
EDGE: prop:5.7#gradient-combination | source/paper.txt#use-site@L3232-L3237 | sum of the two gradient bounds gives (5.26)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-2: second conclusion of Prop 5.7; hypotheses (i)-(iv)). Identity fields copied from graph/anchor-table.md; statement normalized from the paper. Display (5.26) is this conclusion. S2 P4: shrinking only needed for the gradient bound (y<r_1/2).

NODE: prop:5.5#V1-bounded
KIND: step
TITLE: V1 is bounded on D^o hence o(abs(z)^{-1}) on D^+
STATEMENT_SOURCE: source/paper.txt#prop5.5-iii@L3246-L3252
PROOF_SOURCE: source/paper.txt#prop5.5-iii@L3246-L3252
CONTRACT_ID: C.prop.5.5.V1-bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V1(z)=Im T1(z)=arg eps(z)+arg delta(z)-(2theta/pi)arg(-iz) on D^o
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: V1 is bounded on D^o (principal arg is bounded), hence bounded on D^+ by continuity, so V1(z)=o(abs(z)^{-1}) as z->0 in D^+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.18, eq:5.20, eq:5.23
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.18 | source/paper.txt#use-site@L3246-L3251 | V1 = Im T1 = arg eps + arg delta - (2theta/pi) arg(-iz)
EDGE: eq:5.20 | source/paper.txt#use-site@L3246-L3252 | V1 continuous on D^+
EDGE: eq:5.23 | source/paper.txt#use-site@L3250-L3252 | V1 bounded on D^+ thanks to item (ii): bounded continuous on (-r_0,r_0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Item (iii) of the proof of Prop 5.5.

NODE: prop:5.5#apply-5.7
KIND: application
TITLE: Apply Proposition 5.7 to S=V1 with xi=eta/2
STATEMENT_SOURCE: source/paper.txt#prop5.5-proof@L3239-L3258
PROOF_SOURCE: source/paper.txt#prop5.5-proof@L3239-L3258
CONTRACT_ID: C.prop.5.5.apply-5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (i) V1 harmonic on D^o, continuous on D^+; (ii) V1 continuous and bounded on (-r_0,r_0); (iii) V1=o(abs(z)^{-1}); (iv) abs(V1(t))<=C abs(t)^{eta/2}
SOURCE_QUANTIFIERS: r_0 shrunk
SOURCE_CONCLUSION: all four hypotheses of Prop 5.7 hold for S=V1 with xi=eta/2 in (0,1/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.20, eq:5.23, prop:5.5#V1-bounded, lem:5.4
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.20 | source/paper.txt#use-site@L3241-L3243 | (i) harmonic on D^o, continuous on D^+
EDGE: eq:5.23 | source/paper.txt#use-site@L3244-L3245 | (ii) continuity and boundedness on (-r_0,r_0)
EDGE: prop:5.5#V1-bounded | source/paper.txt#use-site@L3246-L3252 | (iii) V1 bounded implies o(abs(z)^{-1})
EDGE: lem:5.4 | source/paper.txt#use-site@L3253-L3256 | (iv) bound (5.22) with xi=eta/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: eta in (0,1) is the reduced eta of Lemma 5.1, so xi=eta/2 is in (0,1/2).

NODE: prop:5.5
KIND: proposition
TITLE: V1 extends continuously to 0 with gradient bound on the imaginary axis
STATEMENT_SOURCE: source/paper.txt#prop5.5@L2989-L2994
PROOF_SOURCE: source/paper.txt#prop5.5-proof@L3239-L3258
CONTRACT_ID: C.prop.5.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; theta as in (5.18)
SOURCE_QUANTIFIERS: exists r_0 in (0,1), C>0 (r_0 shrunk)
SOURCE_CONCLUSION: V1 = Im T1 extends continuously to D^+ union {0}; abs(grad V1(iy)) <= C y^{eta/2-1} for all 0<y<r_0
CONSTANT_SCOPE: C depends on g,h and r_0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7.a, prop:5.7.b, prop:5.5#apply-5.7, def:5.3.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7.a | source/paper.txt#use-site@L3239-L3258 | continuous extension to D^+ union {0}
EDGE: prop:5.7.b | source/paper.txt#use-site@L3239-L3258 | gradient bound (5.26) with xi=eta/2
EDGE: prop:5.5#apply-5.7 | source/paper.txt#use-site@L3239-L3258 | hypotheses (i)-(iv) of Prop 5.7 discharged for V1
EDGE: def:5.3.1 | source/paper.txt#use-site@L2989-L2992 | domain D^+ of the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4: 'after possibly shrinking r_0' becomes exists r_0. Lean gradient convention: complex derivative of T1 (S2 G10).

NODE: prop:5.6#U2-growth
KIND: step
TITLE: U2(z)=o(abs(z)^{-1}) on D^+ via Lemma A.7
STATEMENT_SOURCE: source/paper.txt#prop5.6-iii@L3262-L3269
PROOF_SOURCE: source/paper.txt#prop5.6-iii@L3262-L3269
CONTRACT_ID: C.prop.5.6.U2-growth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U2(z)=Re T2(z)=log(abs(eps(z))/abs(delta(z)))-log(sigma_L/sigma_R) on D^+
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: U2(z)=o(abs(z)^{-1}) as z->0 in D^+, from abs(eps(z))>=c abs(z)^2, abs(delta(z))>=c abs(z)^2 (Lemma A.7) and the upper bound abs(eps),abs(delta)<=2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.7, eq:5.19, prop:1.7.iv, prop:4.2.iv, eq:5.18#GH-extension
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.7 | source/paper.txt#use-site@L3262-L3269 | lower bound abs(eps(z))>=c abs(z)^2 and the same for delta (q(0)=0<1)
EDGE: eq:5.19 | source/paper.txt#use-site@L3262-L3266 | U2 = Re T2 = log abs(eps) - log abs(delta) - log(sigma_L/sigma_R)
EDGE: prop:1.7.iv | source/paper.txt#use-site@L3268-L3272 | support of g not a singleton: hypothesis of Lemma A.7 for eps (q(n)=g(-n))
EDGE: prop:4.2.iv | source/paper.txt#use-site@L3268-L3272 | support of h not a singleton: hypothesis of Lemma A.7 for delta (q(n)=h(-n))
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L3268-L3272 | abs(G(z)),abs(H(z))<=1 on the closed half-plane (SOURCE_GAP upper bound abs(eps),abs(delta)<=2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 P9. The paper cites only Lemma A.7 (a lower bound); o(1/abs(z)) also needs an upper bound abs(eps(z))<=2 on closed H (abs(G)<=1 because e^{k Im z}<=1 for k<=-1), which is not stated. Unproved bridge.

NODE: prop:5.6#apply-5.7
KIND: application
TITLE: Apply the first part of Proposition 5.7 to S=U2
STATEMENT_SOURCE: source/paper.txt#prop5.6-proof@L3260-L3275
PROOF_SOURCE: source/paper.txt#prop5.6-proof@L3260-L3275
CONTRACT_ID: C.prop.5.6.apply-5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (i) U2 harmonic on D^o, continuous on D^+; (ii) U2 continuous and bounded on (-r_0,r_0); (iii) U2=o(abs(z)^{-1})
SOURCE_QUANTIFIERS: r_0 shrunk
SOURCE_CONCLUSION: hypotheses (i)-(iii) of Prop 5.7 hold for S=U2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.20, eq:5.23, prop:5.6#U2-growth
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.20 | source/paper.txt#use-site@L3260-L3262 | (i) harmonic on D^o, continuous on D^+
EDGE: eq:5.23 | source/paper.txt#use-site@L3262-L3262 | (ii) continuity and boundedness on (-r_0,r_0)
EDGE: prop:5.6#U2-growth | source/paper.txt#use-site@L3262-L3269 | (iii) growth bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:5.6
KIND: proposition
TITLE: U2 extends continuously to 0
STATEMENT_SOURCE: source/paper.txt#prop5.6@L2996-L3002
PROOF_SOURCE: source/paper.txt#prop5.6-proof@L3260-L3275
CONTRACT_ID: C.prop.5.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: exists r_0 in (0,1) (r_0 shrunk)
SOURCE_CONCLUSION: U2 = Re T2 extends continuously to D^+ union {0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7.a, prop:5.6#apply-5.7, def:5.3.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7.a | source/paper.txt#use-site@L3260-L3275 | first conclusion of Prop 5.7
EDGE: prop:5.6#apply-5.7 | source/paper.txt#use-site@L3260-L3275 | hypotheses (i)-(iii) discharged for U2
EDGE: def:5.3.1 | source/paper.txt#use-site@L2996-L2999 | domain D^+ of the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only the extension part (a) of Prop 5.7 is used; U2(0)=lim_{t->0} U2(t)=0 follows with (5.23).

NODE: lem:5.8#cauchy-riemann-gradient
KIND: step
TITLE: Cauchy-Riemann: abs(grad U1)=abs(grad V1); abs(grad U1(iy)) <= C y^{eta/2-1}
STATEMENT_SOURCE: source/paper.txt#lem5.8-CR@L3282-L3290
PROOF_SOURCE: source/paper.txt#lem5.8-CR@L3282-L3290
CONTRACT_ID: C.lem.5.8.cauchy-riemann-gradient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T1=U1+iV1 holomorphic on D^o
SOURCE_QUANTIFIERS: z in D^o; y in (0,r_0)
SOURCE_CONCLUSION: abs(grad U1(z))=abs(grad V1(z)) on D^o; hence abs(grad U1(iy)) <= C y^{eta/2-1} for y down to 0
CONSTANT_SCOPE: C from Prop 5.5
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.20, prop:5.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.20 | source/paper.txt#use-site@L3282-L3285 | T1 holomorphic on D^o, real and imaginary parts U1,V1 harmonic conjugates
EDGE: prop:5.5 | source/paper.txt#use-site@L3286-L3290 | gradient bound for V1 on the imaginary axis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean: use the complex derivative norm of T1 (S2 G10). Complex-analytic step (Cauchy-Riemann identity).

NODE: lem:5.8#cauchy-limit
KIND: step
TITLE: U1(iy) is Cauchy as y down to 0, hence converges to a finite c_1
STATEMENT_SOURCE: source/paper.txt#lem5.8-cauchy@L3291-L3301
PROOF_SOURCE: source/paper.txt#lem5.8-cauchy@L3291-L3301
CONTRACT_ID: C.lem.5.8.cauchy-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0<y_1<y_2<r_0
SOURCE_QUANTIFIERS: constant C from the gradient bound
SOURCE_CONCLUSION: abs(U1(iy_2)-U1(iy_1)) <= (2C/eta)(y_2^{eta/2}-y_1^{eta/2}) -> 0 as y_1,y_2 down to 0; so lim_{y down to 0} U1(iy)=c_1 exists and is finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.8#cauchy-riemann-gradient
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.8#cauchy-riemann-gradient | source/paper.txt#use-site@L3291-L3300 | integrate the bound abs(grad U1(iy)) <= C y^{eta/2-1} along the vertical segment
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.8#U2-limit
KIND: step
TITLE: lim_{y down to 0} U2(iy)=0
STATEMENT_SOURCE: source/paper.txt#lem5.8-U2@L3302-L3303
PROOF_SOURCE: source/paper.txt#lem5.8-U2@L3302-L3303
CONTRACT_ID: C.lem.5.8.U2-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y down to 0
SOURCE_CONCLUSION: lim_{y down to 0} U2(iy)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.6, eq:5.23
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.6 | source/paper.txt#use-site@L3302-L3302 | continuous extension of U2 to 0 gives a common limit along the imaginary axis
EDGE: eq:5.23 | source/paper.txt#use-site@L3302-L3302 | the value of the extension at 0 is lim_{t->0} U2(t)=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:5.8
KIND: lemma
TITLE: Limits of U1(iy) and U2(iy)
STATEMENT_SOURCE: source/paper.txt#lem5.8@L3277-L3280
PROOF_SOURCE: source/paper.txt#lem5.8-proof@L3282-L3303
CONTRACT_ID: C.lem.5.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: exists a finite c_1 in R
SOURCE_CONCLUSION: lim_{y down to 0} U1(iy)=c_1 and lim_{y down to 0} U2(iy)=0
CONSTANT_SCOPE: c_1 depends on g,h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.8#cauchy-limit, lem:5.8#U2-limit
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.8#cauchy-limit | source/paper.txt#use-site@L3291-L3301 | existence of the finite limit c_1
EDGE: lem:5.8#U2-limit | source/paper.txt#use-site@L3302-L3303 | the limit of U2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:2.1#log-limits
KIND: step
TITLE: Limits (5.37),(5.38) in logarithmic form
STATEMENT_SOURCE: source/paper.txt#prop2.1-log-limits@L3309-L3323
PROOF_SOURCE: source/paper.txt#prop2.1-log-limits@L3309-L3323
CONTRACT_ID: C.prop.2.1.log-limits
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 5.8
SOURCE_QUANTIFIERS: y down to 0
SOURCE_CONCLUSION: log(abs(eps(iy)delta(iy)))-(2theta/pi)log y -> c_1 and log(abs(eps(iy))/abs(delta(iy)))-log(sigma_L/sigma_R) -> 0 as y down to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.8, eq:5.24, eq:5.25
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.8 | source/paper.txt#use-site@L3316-L3323 | limits of U1(iy), U2(iy)
EDGE: eq:5.24 | source/paper.txt#use-site@L3309-L3313 | U1(iy)=log(abs(eps delta))-(2theta/pi)log y (5.37)
EDGE: eq:5.25 | source/paper.txt#use-site@L3309-L3315 | U2(iy)=log(abs(eps)/abs(delta))-log(sigma_L/sigma_R) (5.38)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.37), (5.38) restate (5.24), (5.25); mapped to this node.

NODE: prop:2.1#eps-delta-asymptotics
KIND: step
TITLE: Exponentiate: eps(iy), delta(iy) asymptotics (5.39),(5.40)
STATEMENT_SOURCE: source/paper.txt#prop2.1-exponentiate@L3324-L3343
PROOF_SOURCE: source/paper.txt#prop2.1-exponentiate@L3324-L3343
CONTRACT_ID: C.prop.2.1.eps-delta-asymptotics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eps(iy), delta(iy) real and >= 0 for y>0
SOURCE_QUANTIFIERS: y down to 0
SOURCE_CONCLUSION: eps(iy)=sqrt(sigma_L/sigma_R) e^{c_1/2} y^{theta/pi}(1+o(1)) (5.39) and delta(iy)=sqrt(sigma_R/sigma_L) e^{c_1/2} y^{theta/pi}(1+o(1)) (5.40) as y down to 0
CONSTANT_SCOPE: c_1, theta as above
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.1#log-limits, eq:5.24#imag-axis-positive, eq:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.1#log-limits | source/paper.txt#use-site@L3324-L3332 | exponentiate the two logarithmic limits: abs(eps delta)=e^{c_1}y^{2theta/pi}(1+o(1)) and abs(eps)/abs(delta)=(sigma_L/sigma_R)(1+o(1))
EDGE: eq:5.24#imag-axis-positive | source/paper.txt#use-site@L3333-L3338 | eps(iy),delta(iy) real and non-negative, so abs() can be dropped and the square root taken
EDGE: eq:3.1 | source/paper.txt#use-site@L3336-L3343 | square roots of the positive reals in (5.39),(5.40) (convention (3.1))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Combining a product and a ratio of positive quantities into the individual asymptotics is routine algebra but each factor's (1+o(1)) is used.

NODE: prop:2.1#theta-value
KIND: step
TITLE: Value theta_pm/pi = +-(1-gamma^2/4)
STATEMENT_SOURCE: source/paper.txt#prop2.1-theta@L3345-L3350
PROOF_SOURCE: source/paper.txt#prop2.1-theta@L3345-L3350
CONTRACT_ID: C.prop.2.1.theta-value
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: theta = arg(lambda), lambda in {lambda_+,lambda_-}; rho=-cos(gamma^2 pi/4) with gamma in (0,sqrt 2)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: theta_pm/pi = +-(1/pi)arccos(rho) = +-(1/pi)arccos(-cos(gamma^2 pi/4)) = +-(1-gamma^2/4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.2, eq:5.9, eq:1.10#gamma-exists
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.2 | source/paper.txt#use-site@L3345-L3346 | theta = arg(lambda) with lambda in {lambda_+,lambda_-}
EDGE: eq:5.9 | source/paper.txt#use-site@L3345-L3350 | theta_pm = +-arccos(rho)
EDGE: eq:1.10#gamma-exists | source/paper.txt#use-site@L3347-L3350 | rho=-cos(gamma^2 pi/4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses arccos(-cos x)=pi-x for x=gamma^2 pi/4 in (0,pi/2), i.e. gamma in (0,sqrt 2); in the transcript (1.10) is garbled and shows gamma in (0,2): the PDF has gamma in (0,sqrt 2) (S2 summary). Elementary identity, kept as a step because it fixes d_L/2=theta_+/pi.

NODE: prop:2.1#exclude-theta-minus
KIND: step
TITLE: theta_- is impossible: eps(iy) bounded, so theta = theta_+
STATEMENT_SOURCE: source/paper.txt#prop2.1-exclude@L3351-L3353
PROOF_SOURCE: source/paper.txt#prop2.1-exclude@L3351-L3353
CONTRACT_ID: C.prop.2.1.exclude-theta-minus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Psi(y)=1-eps(iy) continuous on [0,infinity)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: if theta=theta_- then abs(eps(iy)) -> infinity as y down to 0, contradicting continuity of Psi(y)=1-eps(iy) (indeed eps(iy) is in [0,1]); hence theta=theta_+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.1#eps-delta-asymptotics, prop:2.1#theta-value, lem:A.1, eq:5.18#GH-extension
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.1#eps-delta-asymptotics | source/paper.txt#use-site@L3351-L3352 | eps(iy) ~ const y^{theta/pi} with theta/pi<0 blows up
EDGE: prop:2.1#theta-value | source/paper.txt#use-site@L3351-L3352 | theta_-/pi=-(1-gamma^2/4)<0
EDGE: lem:A.1 | source/paper.txt#use-site@L3351-L3352 | continuity of G on the closed half-plane up to the origin, Psi(y)=G(iy)
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L3351-L3352 | Psi(y)=G(iy)=1-eps(iy)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The existential choice of lambda in Prop 5.2 is resolved here.

NODE: prop:2.1#proof
KIND: claim
TITLE: Proof of Proposition 2.1 (assembly)
STATEMENT_SOURCE: source/paper.txt#prop2.1@L1081-L1090
PROOF_SOURCE: source/paper.txt#prop2.1-proof@L3309-L3353
CONTRACT_ID: C.prop.2.1.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; Psi(y)=G(iy), Phi(y)=H(iy) for y>=0 (2.1); d_L as in (1.13); sigma_L,sigma_R as in (1.7)
SOURCE_QUANTIFIERS: exists c_ell>0
SOURCE_CONCLUSION: Psi(y)=1-c_ell y^{d_L/2}(1+o(1)) (2.2) and Phi(y)=1-(sigma_R/sigma_L) c_ell y^{d_L/2}(1+o(1)) (2.3) as y down to 0
CONSTANT_SCOPE: single constant c_ell shared by (2.2),(2.3); c_ell = sqrt(sigma_L/sigma_R) e^{c_1/2}>0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.1#eps-delta-asymptotics, prop:2.1#exclude-theta-minus, prop:2.1#theta-value, def:dL, def:laplacePsi, eq:5.18#GH-extension
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.1#eps-delta-asymptotics | source/paper.txt#use-site@L3324-L3343 | (5.39),(5.40) give Psi=1-eps(iy) and Phi=1-delta(iy) asymptotics
EDGE: prop:2.1#exclude-theta-minus | source/paper.txt#use-site@L3351-L3353 | only theta=theta_+ is admissible
EDGE: prop:2.1#theta-value | source/paper.txt#use-site@L3345-L3350 | theta_+/pi=1-gamma^2/4=d_L/2
EDGE: def:dL | source/paper.txt#use-site@L3345-L3350 | d_L=2-gamma^2/2 so d_L/2=1-gamma^2/4
EDGE: def:laplacePsi | source/paper.txt#use-site@L3304-L3305 | Psi(y)=G(iy), Phi(y)=H(iy)
EDGE: eq:5.18#GH-extension | source/paper.txt#use-site@L3304-L3308 | Psi(y)=1-eps(iy), Phi(y)=1-delta(iy)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root prop:2.1 (owned by slice A; its DEPS should include this node). c_ell:=sqrt(sigma_L/sigma_R)e^{c_1/2} from (5.39); positivity of c_ell is immediate. S2 P8: positivity of eps(iy) does not need non-singleton support.

NODE: lem:5.9
KIND: lemma
TITLE: Tauberian theorem: Laplace transform expansion implies tail asymptotics
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: source/paper.txt#lem5.9-citations@L3361-L3361
CONTRACT_ID: C.lem.5.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real-valued random variable; nu in (0,1); there is a constant C>0 with E[e^{-yZ}] = 1 - C y^nu + o(y^nu) as y down to 0
SOURCE_QUANTIFIERS: C>0 and nu in (0,1) given; k -> infinity (over integers in the application)
SOURCE_CONCLUSION: P(Z>k) = (C/Gamma(1-nu)) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:5.9#route-fel71, lem:5.9#route-bgt87, lem:5.9#route-dlqg1
ROUTE_FOR: -
EDGE: lem:5.9#route-fel71 | source/paper.txt#use-site@L3361-L3361 | source route: [Fel71, Example (c), Page 447]
EDGE: lem:5.9#route-bgt87 | source/paper.txt#use-site@L3361-L3361 | source route (alternative citation): [BGT87, Corollary 8.1.7]
EDGE: lem:5.9#route-dlqg1 | source/paper.txt#use-site@L3361-L3361 | AUTO-3/AUTO-5 route through the DLQG1 Laplace-Tauberian chain
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper gives no proof: the lemma is a cited classical result, with two alternative citations ('or'), hence two source route nodes beside the AUTO-3 route. S2 T2: the exponent nu clashes with the step law nu (rename in Lean). S2 P6/AUTO-5: the lemma is only applied to integer Z>=1; the formalized node is the integer-valued version (graph node keeps the paper's statement). DEPS is empty: any one route suffices.

NODE: lem:5.9#route-fel71
KIND: route
TITLE: Lemma 5.9 via Feller vol. II, Example (c), page 447
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: source/paper.txt#lem5.9-cit-fel71@L3361-L3361
CONTRACT_ID: C.lem.5.9.route-fel71
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real-valued random variable; nu in (0,1); there is a constant C>0 with E[e^{-yZ}] = 1 - C y^nu + o(y^nu) as y down to 0
SOURCE_QUANTIFIERS: as Lemma 5.9
SOURCE_CONCLUSION: P(Z>k) = (C/Gamma(1-nu)) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:fel71-example-c-p447
ROUTES: -
ROUTE_FOR: lem:5.9
EDGE: ext:fel71-example-c-p447 | source/paper.txt#use-site@L3361-L3361 | the cited Tauberian example gives the tail asymptotics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route (first citation).

NODE: lem:5.9#route-bgt87
KIND: route
TITLE: Lemma 5.9 via BGT87, Corollary 8.1.7
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: source/paper.txt#lem5.9-cit-bgt87@L3361-L3361
CONTRACT_ID: C.lem.5.9.route-bgt87
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real-valued random variable; nu in (0,1); there is a constant C>0 with E[e^{-yZ}] = 1 - C y^nu + o(y^nu) as y down to 0
SOURCE_QUANTIFIERS: as Lemma 5.9
SOURCE_CONCLUSION: P(Z>k) = (C/Gamma(1-nu)) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgt87-cor8.1.7
ROUTES: -
ROUTE_FOR: lem:5.9
EDGE: ext:bgt87-cor8.1.7 | source/paper.txt#use-site@L3361-L3361 | the cited Tauberian corollary gives the tail asymptotics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route (second citation, alternative to the first).

NODE: lem:5.9#route-dlqg1
KIND: route
TITLE: Lemma 5.9 via the DLQG1 Laplace-Tauberian chain (integer Z>=1)
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: external:DLQG1#laplace-tauberian-chain
CONTRACT_ID: C.lem.5.9.route-dlqg1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z a non-negative real-valued random variable; nu in (0,1); there is a constant C>0 with E[e^{-yZ}] = 1 - C y^nu + o(y^nu) as y down to 0; formalized for integer-valued Z>=1
SOURCE_QUANTIFIERS: as Lemma 5.9
SOURCE_CONCLUSION: P(Z>k) = (C/Gamma(1-nu)) k^{-nu} + o(k^{-nu}) as k -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dlqg1-tauberian, lem:5.9#step-laplace-to-pgf-adapter
ROUTES: -
ROUTE_FOR: lem:5.9
EDGE: ext:dlqg1-tauberian | source/paper.txt#use-site@L3361-L3361 | DLQG1 pgf-defect to tail chain (tendsto_tail_laplace_of_pgf_defect, tendsto_tail_power_of_boundary_expansion)
EDGE: lem:5.9#step-laplace-to-pgf-adapter | source/paper.txt#use-site@L3361-L3361 | substitution r=e^{-y} (1-r ~ y) converts Psi(y)=1-C y^nu(1+o(1)) into the pgf-defect form
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 / AUTO-5 route: modeled by its top-level input only. An adapter from Psi(y)=1-C y^nu(1+o(1)) (Laplace transform of an integer law, r=1-e^{-y}) to the pgf-defect form is needed (S2 G14). DLQG1 real_tauberian_below_one is NOT the provider (characteristic-function form, S2 G14).

NODE: thm:1.9.va#eq1.14
KIND: step
TITLE: Proof of (1.14): Lemma 5.9 applied to -(X(1)-X(0)) with (2.2); c_L = c_ell/Gamma(1-d_L/2)
STATEMENT_SOURCE: source/paper.txt#va-1.14@L3376-L3381
PROOF_SOURCE: source/paper.txt#va-1.14@L3376-L3381
CONTRACT_ID: C.thm.1.9.va.eq1.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; Prop 2.1 with constant c_ell
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: P(X(1)-X(0) < -k) = c_L k^{-d_L/2} + o(k^{-d_L/2}) with c_L = c_ell/Gamma(1-d_L/2) > 0 (relation of Remark 2.2)
CONSTANT_SCOPE: c_L = c_ell/Gamma(1-d_L/2), the constant of Prop 2.1; this c_L is shared by (1.14)-(1.17)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.9, prop:2.1, def:dL, prop:1.7.iii, def:laplacePsi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.9 | source/paper.txt#use-site@L3376-L3378 | apply with Z=-(X(1)-X(0)), C=c_ell, nu=d_L/2
EDGE: prop:2.1 | source/paper.txt#use-site@L3376-L3378 | the Laplace expansion (2.2) of Psi(y)=E[e^{-yZ}]
EDGE: def:dL | source/paper.txt#use-site@L3376-L3378 | d_L=2-gamma^2/2 so nu=d_L/2 in (1/2,1) subset (0,1)
EDGE: prop:1.7.iii | source/paper.txt#use-site@L3376-L3378 | Z=-(X(1)-X(0)) in Z>=1, non-negative integer valued
EDGE: def:laplacePsi | source/paper.txt#use-site@L3376-L3378 | Psi(y)=G(iy)=E[e^{-yZ}]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 2.2 (no separate node; ERRATA AUTO-15) records exactly the relation c_L=c_ell/Gamma(1-d_L/2) proved here and is covered by this node (coverage item inv:remark:2.2). DEPS point to the root prop:2.1 (its statement).

NODE: eq:5.41
KIND: claim
TITLE: Tail of Y(1)-Y(0): P(Y(1)-Y(0)<-k) = (sigma_R/sigma_L) c_L k^{-d_L/2} + o
STATEMENT_SOURCE: source/paper.txt#eq5.41@L3383-L3390
PROOF_SOURCE: source/paper.txt#eq5.41-proof@L3383-L3390
CONTRACT_ID: C.eq.5.41
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: P(Y(1)-Y(0) < -k) = (sigma_R/sigma_L) c_L k^{-d_L/2} + o(k^{-d_L/2})
CONSTANT_SCOPE: same c_L as in (1.14)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.9, prop:2.1, prop:4.2.iii, thm:1.9.va#eq1.14, def:laplacePsi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.9 | source/paper.txt#use-site@L3383-L3385 | apply to Z=-(Y(1)-Y(0)) with C=(sigma_R/sigma_L)c_ell, nu=d_L/2
EDGE: prop:2.1 | source/paper.txt#use-site@L3383-L3385 | the Laplace expansion (2.3) of Phi(y)=E[e^{-yZ}]
EDGE: prop:4.2.iii | source/paper.txt#use-site@L3383-L3385 | Y(1)-Y(0) <= -1 in the LDP case, so Z in Z>=1
EDGE: thm:1.9.va#eq1.14 | source/paper.txt#use-site@L3383-L3385 | same constant relation c_L=c_ell/Gamma(1-d_L/2)
EDGE: def:laplacePsi | source/paper.txt#use-site@L3383-L3385 | Phi(y)=H(iy)=E[e^{-yZ}]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'In the exact same way' (paper.txt:L3383): a reuse of the (1.14) argument with the constant (sigma_R/sigma_L)c_ell (S2 G11).

NODE: thm:1.9.va#step1-notation
KIND: step
TITLE: Step 1: notation Y_r, X_r, P_Y, P_X, and the tail asymptotics of Y_1, X_1
STATEMENT_SOURCE: source/paper.txt#va-step1@L3393-L3410
PROOF_SOURCE: source/paper.txt#va-step1@L3393-L3410
CONTRACT_ID: C.thm.1.9.va.step1-notation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: notation of Cor 4.8: Y', X' independent copies of Y, X
SOURCE_QUANTIFIERS: a,b in N0, k -> infinity
SOURCE_CONCLUSION: Y_r := -(Y'(r)-Y'(r-1)) in Z>=1, X_r := -(X'(r)-X'(r-1)) in Z>=1, the families (Y_r) and (X_s) independent (Y', X' mutually independent copies, Cor 4.8); P_Y(t)=P(Y_1>t), P_X(t)=P(X_1>t) with P_Y(k)=(sigma_R/sigma_L)c_L k^{-d_L/2}+o(k^{-d_L/2}), P_X(k)=c_L k^{-d_L/2}+o(k^{-d_L/2}); S_a=sum_{r<=a}Y_r, T_b=sum_{s<=b}X_s, S_0=T_0=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8, thm:1.9.va#eq1.14, eq:5.41, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:1.7.i, prop:1.7.ii, prop:1.7.iii
ROUTES: -
ROUTE_FOR: -
EDGE: cor:4.8 | source/paper.txt#use-site@L3393-L3394 | the copies Y',X' and the pair (A,B) of Cor 4.8
EDGE: thm:1.9.va#eq1.14 | source/paper.txt#use-site@L3399-L3402 | P_X(k) from (1.14)
EDGE: eq:5.41 | source/paper.txt#use-site@L3399-L3402 | P_Y(k) from (5.41)
EDGE: prop:4.2.i | source/paper.txt#use-site@L3395-L3396 | Y has independent increments
EDGE: prop:4.2.ii | source/paper.txt#use-site@L3395-L3396 | Y has identically distributed increments, so the Y_r are i.i.d.
EDGE: prop:4.2.iii | source/paper.txt#use-site@L3395-L3396 | Y_r in Z>=1
EDGE: prop:1.7.i | source/paper.txt#use-site@L3395-L3396 | X has independent increments on k>=1
EDGE: prop:1.7.ii | source/paper.txt#use-site@L3395-L3396 | X has stationary increments on k>=1, so the X_s are i.i.d.
EDGE: prop:1.7.iii | source/paper.txt#use-site@L3395-L3396 | X_s in Z>=1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence of S_a and T_b (Prop 4.2(v)) is used in Step 3 (paper.txt:L3464).

NODE: thm:1.9.va#step2-lower
KIND: step
TITLE: Step 2 lower bound: P(S_a>k) >= 1-(1-P_Y(k))^a ~ a P_Y(k)
STATEMENT_SOURCE: source/paper.txt#va-step2-lower@L3415-L3419
PROOF_SOURCE: source/paper.txt#va-step2-lower@L3415-L3419
CONTRACT_ID: C.thm.1.9.va.step2-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a>=1; S_a>k whenever max_{r<=a} Y_r>k
SOURCE_QUANTIFIERS: a in N, k -> infinity
SOURCE_CONCLUSION: P(S_a>k) >= 1-(1-P_Y(k))^a ~ a P_Y(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step1-notation
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3415-L3419 | Y_r i.i.d. in Z>=1 with tail P_Y
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.9.va#step2-upper
KIND: step
TITLE: Step 2 upper bound (5.43): epsilon-parameter split and two-large-jumps estimate
STATEMENT_SOURCE: source/paper.txt#va-step2-upper@L3420-L3434
PROOF_SOURCE: source/paper.txt#va-step2-upper@L3420-L3434
CONTRACT_ID: C.thm.1.9.va.step2-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: epsilon in (0,1); a>=2; P_Y(t)=O(t^{-d_L/2})
SOURCE_QUANTIFIERS: a>=2 fixed, epsilon then k
SOURCE_CONCLUSION: P(S_a>k) <= a P_Y((1-epsilon)k)+C(a,2) P_Y(epsilon k/(a-1))^2; the second term is O(k^{-2 d_L/2})=o(k^{-d_L/2}); limsup k^{d_L/2}P(S_a>k) <= a (sigma_R/sigma_L) c_L (1-epsilon)^{-d_L/2} (5.43); letting epsilon down to 0 gives P(S_a>k) ~ a (sigma_R/sigma_L) c_L k^{-d_L/2}
CONSTANT_SCOPE: epsilon is a free parameter chosen after the limit in k
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step1-notation, def:dL
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3420-L3434 | i.i.d. Y_r and the asymptotics of P_Y, including P_Y(t)=O(t^{-d_L/2})
EDGE: def:dL | source/paper.txt#use-site@L3428-L3433 | d_L/2 in (1/2,1): P_Y(t)=O(t^{-d_L/2}) gives a second term O(k^{-2 d_L/2})=o(k^{-d_L/2}), and (1-eps)^{-d_L/2} -> 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice and limit interchange. On {S_a>k, max Y_r<=(1-epsilon)k} at least two Y_r exceed epsilon k/(a-1). Symbol clash: epsilon is also the characteristic-function defect eps (S2 T3).

NODE: eq:5.42
KIND: claim
TITLE: Tail asymptotics of S_a and T_b for fixed a,b in N0
STATEMENT_SOURCE: source/paper.txt#eq5.42@L3411-L3414
PROOF_SOURCE: source/paper.txt#eq5.42-proof@L3415-L3436
CONTRACT_ID: C.eq.5.42
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case
SOURCE_QUANTIFIERS: each fixed a,b in N0; k -> infinity
SOURCE_CONCLUSION: P(S_a>k)=a (sigma_R/sigma_L) c_L k^{-d_L/2}+o(k^{-d_L/2}) and P(T_b>k)=b c_L k^{-d_L/2}+o(k^{-d_L/2})
CONSTANT_SCOPE: rate of convergence depends on (a,b)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step2-lower, thm:1.9.va#step2-upper, thm:1.9.va#step1-notation
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step2-lower | source/paper.txt#use-site@L3415-L3419 | lower bound for S_a
EDGE: thm:1.9.va#step2-upper | source/paper.txt#use-site@L3420-L3436 | upper bound for S_a
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3414-L3415 | the second relation (T_b with X_s, tail P_X) is the same argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'The second is identical' holds with c_L in place of (sigma_R/sigma_L)c_L (S2 G11). The case a=0 (b=0) is trivial.

NODE: thm:1.9.va#step3-mixture
KIND: step
TITLE: Mixture representation (5.44): X(0)-X(-1) given (A,B)=(a,b) equals S_a-T_b
STATEMENT_SOURCE: source/paper.txt#va-step3-mixture@L3437-L3452
PROOF_SOURCE: source/paper.txt#va-step3-mixture@L3437-L3452
CONTRACT_ID: C.thm.1.9.va.step3-mixture
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A=sum_{i>=1,j>=0}sum_{k<=i}(i+1-k)1_{E^k_ij}, B=sum(j+1)1_{E^k_ij}; P(E^k_ij)=nu(-i,j)/nu(1,-1)
SOURCE_QUANTIFIERS: a,b in N0 (the text says N, S2 P7)
SOURCE_CONCLUSION: (X(0)-X(-1) | A=a,B=b) =d S_a-T_b (5.44); P(X(0)-X(-1)>k | A=a,B=b)=P(S_a-T_b>k); equivalently P(X(0)-X(-1)>k)=sum_{a,b}P(A=a,B=b)P(S_a-T_b>k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8, prop:4.5, def:EEvent
ROUTES: -
ROUTE_FOR: -
EDGE: cor:4.8 | source/paper.txt#use-site@L3437-L3441 | conditional on the events E^k_ij and (A,B), X(0)-X(-1) =d -Y'(A)+X'(B) with (Y',X') independent of (A,B)
EDGE: prop:4.5 | source/paper.txt#use-site@L3447-L3451 | P(E^k_ij)=nu(-i,j)/nu(1,-1)
EDGE: def:EEvent | source/paper.txt#use-site@L3447-L3450 | E^k_ij as in (4.8)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 P7: a=0 and b=0 have positive probability and are used; conditioning on null events must be avoided (use the mixture over the law of (A,B), which is independent of (Y',X')). Aggregates the conditional-law claim of Step 3.

NODE: eq:5.45
KIND: claim
TITLE: Conditional right tail of X(0)-X(-1) given (A,B)=(a,b)
STATEMENT_SOURCE: source/paper.txt#eq5.45@L3453-L3471
PROOF_SOURCE: source/paper.txt#eq5.45-proof@L3453-L3471
CONTRACT_ID: C.eq.5.45
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b in N0
SOURCE_QUANTIFIERS: each fixed (a,b); k -> infinity
SOURCE_CONCLUSION: P(X(0)-X(-1)>k | A=a,B=b) ~ a (sigma_R/sigma_L) c_L k^{-d_L/2}  (5.45)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step3-mixture, eq:5.42, thm:1.9.va#step1-notation, cor:4.8
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step3-mixture | source/paper.txt#use-site@L3453-L3455 | P(. given A=a,B=b)=P(S_a-T_b>k)
EDGE: eq:5.42 | source/paper.txt#use-site@L3454-L3470 | upper bound P(S_a-T_b>k)<=P(S_a>k) since T_b>=0; lower bound P(S_a>(1+epsilon)k)P(T_b<=epsilon k) with P(T_b<=epsilon k)->1 and (5.42)
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3460-L3464 | (Y_r) and (X_s) independent by construction of Y', X' (Cor 4.8), used for P(S_a>(1+eps)k, T_b<=eps k)=P(S_a>(1+eps)k)P(T_b<=eps k)
EDGE: cor:4.8 | source/paper.txt#use-site@L3460-L3464 | Y' and X' are mutually independent copies of Y and X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence of (Y_r) and (X_s) used for the lower bound is in thm:1.9.va#step1-notation (Prop 4.2(v)). epsilon down to 0 at the end.

NODE: thm:1.9.va#step3-left
KIND: step
TITLE: Conditional left tail: P(X(0)-X(-1)<-k | A=a,B=b) = P(T_b-S_a>k) ~ b c_L k^{-d_L/2}
STATEMENT_SOURCE: source/paper.txt#va-step3-left@L3472-L3475
PROOF_SOURCE: source/paper.txt#va-step3-left@L3472-L3475
CONTRACT_ID: C.thm.1.9.va.step3-left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a,b in N0
SOURCE_QUANTIFIERS: each fixed (a,b); k -> infinity
SOURCE_CONCLUSION: P(X(0)-X(-1)<-k | A=a,B=b)=P(T_b-S_a>k) ~ b c_L k^{-d_L/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step3-mixture, eq:5.42, eq:5.45, thm:1.9.va#step1-notation
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step3-mixture | source/paper.txt#use-site@L3472-L3474 | P(. given A=a,B=b)=P(S_a-T_b<-k)=P(T_b-S_a>k)
EDGE: eq:5.42 | source/paper.txt#use-site@L3472-L3475 | same argument with S_a and T_b exchanged, using (5.42) for T_b
EDGE: eq:5.45 | source/paper.txt#use-site@L3472-L3475 | the argument of (5.45) with roles exchanged
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3472-L3475 | independence of (Y_r) and (X_s) in the argument of (5.45) with the roles of S_a and T_b exchanged
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'By the same argument, exchanging the roles'.

NODE: thm:1.9.va#step4-uniform-bound
KIND: step
TITLE: Uniform bound (5.46): P(S_a-T_b>k) <= C a k^{-d_L/2}, P(T_b-S_a>k) <= C b k^{-d_L/2}
STATEMENT_SOURCE: source/paper.txt#va-step4-uniform@L3476-L3507
PROOF_SOURCE: source/paper.txt#va-step4-uniform@L3476-L3507
CONTRACT_ID: C.thm.1.9.va.step4-uniform-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C independent of a,b; k>=1
SOURCE_QUANTIFIERS: C chosen before a,b; all k>=1
SOURCE_CONCLUSION: P(S_a-T_b>k) <= C a k^{-d_L/2} and P(T_b-S_a>k) <= C b k^{-d_L/2} (5.46), via union bound and Markov: P(S_a-T_b>k) <= a P(Y_1>k)+a E[Y_1 1{Y_1<=k}]/k with E[Y_1 1{Y_1<=k}]=O(k^{1-d_L/2})
CONSTANT_SCOPE: C independent of a and b (footnote 22: not a consequence of (5.42))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#step1-notation, def:dL
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#step1-notation | source/paper.txt#use-site@L3482-L3507 | i.i.d. Y_r (X_s) with tail P(Y_1>k)=O(k^{-d_L/2}), d_L/2 in (0,1)
EDGE: def:dL | source/paper.txt#use-site@L3502-L3505 | d_L/2 in (0,1) gives E[Y_1 1{Y_1<=k}]=O(k^{1-d_L/2}) and the bound C a k^{-d_L/2}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The second bound is 'similar' with X_s in place of Y_r (S2 G11). The estimate E[Y_1 1{Y_1<=k}]=O(k^{1-d_L/2}) uses d_L/2 in (0,1).

NODE: thm:1.9.va#step4-moments-AB
KIND: step
TITLE: E[A]=sigma_L^2/(2 nu(1,-1)) and E[B]=-rho sigma_L sigma_R/nu(1,-1)
STATEMENT_SOURCE: source/paper.txt#va-step4-moments@L3513-L3516
PROOF_SOURCE: source/paper.txt#va-step4-moments@L3513-L3516
CONTRACT_ID: C.thm.1.9.va.step4-moments-AB
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A,B as in Cor 4.8; P(E^k_ij)=nu(-i,j)/nu(1,-1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[A]=sigma_L^2/(2 nu(1,-1)) and E[B]=-rho sigma_L sigma_R/nu(1,-1); in particular the dominating variables C A and C B are integrable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.5, cor:4.8, eq:1.7, eq:1.9, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.5 | source/paper.txt#use-site@L3513-L3516 | P(E^k_ij)=nu(-i,j)/nu(1,-1) turns E[A],E[B] into sums over nu
EDGE: cor:4.8 | source/paper.txt#use-site@L3513-L3516 | definitions of A and B
EDGE: eq:1.7 | source/paper.txt#use-site@L3513-L3516 | E[L]=0, E[L^2]=sigma_L^2
EDGE: eq:1.9 | source/paper.txt#use-site@L3513-L3516 | E[LR]=rho sigma_L sigma_R
EDGE: eq:1.6 | source/paper.txt#use-site@L3513-L3516 | the law nu and its atom nu(1,-1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G11. 'A direct computation shows' (about 15 lines each: sum over i>=1,j>=0 of (i(i+1)/2)nu(-i,j)/nu(1,-1) and of i(j+1)nu(-i,j)/nu(1,-1), the (1,-1) atom and i=0 atoms contribute zero). Asserted, not proved in the source.

NODE: thm:1.9.va#step4-dominated
KIND: step
TITLE: Dominated convergence for the mixture: (1.15)-(1.16) with (1.17)
STATEMENT_SOURCE: source/paper.txt#va-step4-dominated@L3517-L3535
PROOF_SOURCE: source/paper.txt#va-step4-dominated@L3517-L3535
CONTRACT_ID: C.thm.1.9.va.step4-dominated
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.44),(5.45),(5.46); E[A],E[B]<infinity
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: k^{d_L/2}P(X(0)-X(-1)>k) -> (sigma_R/sigma_L) c_L E[A] = c_L sigma_L sigma_R/(2 nu(1,-1)) =: c_L^+ and k^{d_L/2}P(X(0)-X(-1)<-k) -> c_L E[B] = -c_L rho sigma_L sigma_R/nu(1,-1) =: c_L^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.45, thm:1.9.va#step3-left, thm:1.9.va#step4-uniform-bound, thm:1.9.va#step4-moments-AB, thm:1.9.va#step3-mixture, ext:standard-dominated-convergence
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.45 | source/paper.txt#use-site@L3517-L3523 | pointwise limit of the conditional right tail for each (a,b)
EDGE: thm:1.9.va#step3-left | source/paper.txt#use-site@L3517-L3523 | pointwise limit of the conditional left tail for each (a,b)
EDGE: thm:1.9.va#step4-uniform-bound | source/paper.txt#use-site@L3508-L3516 | domination by C A (resp. C B)
EDGE: thm:1.9.va#step4-moments-AB | source/paper.txt#use-site@L3514-L3535 | integrability of A,B and the values of E[A],E[B]
EDGE: thm:1.9.va#step3-mixture | source/paper.txt#use-site@L3523-L3530 | the unconditional probability is the mixture sum_{a,b}P(A=a,B=b)P(. given a,b)
EDGE: ext:standard-dominated-convergence | source/paper.txt#use-site@L3523-L3530 | dominated convergence for the countable mixture
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper.txt writes 'E[k^{d_L/2}P(...|A,B)]'; read as the mixture over the law of (A,B) (S2 P7). The values c_L^+, c_L^- match (1.17).

NODE: thm:1.9.va#proof
KIND: claim
TITLE: Proof of Theorem 1.9 (va): (1.14)-(1.17) (assembly)
STATEMENT_SOURCE: source/paper.txt#thm1.9-va@L473-L492
PROOF_SOURCE: source/paper.txt#sec5.4@L3355-L3535
CONTRACT_ID: C.thm.1.9.va.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing asm:weights; LDP case; X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: exists c_L>0 (one constant for (1.14)-(1.17))
SOURCE_CONCLUSION: P(X(1)-X(0)<-k)=c_L k^{-d_L/2}+o(k^{-d_L/2}); P(X(0)-X(-1)>k)=c_L^+ k^{-d_L/2}+o(.); P(X(0)-X(-1)<-k)=c_L^- k^{-d_L/2}+o(.) with c_L^+=c_L sigma_L sigma_R/(2 nu(1,-1)), c_L^-=-c_L rho sigma_L sigma_R/nu(1,-1)
CONSTANT_SCOPE: c_L = c_ell/Gamma(1-d_L/2) from Prop 2.1; depends only on the weights
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.va#eq1.14, thm:1.9.va#step4-dominated
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.va#eq1.14 | source/paper.txt#use-site@L3376-L3381 | (1.14) with c_L=c_ell/Gamma(1-d_L/2)>0
EDGE: thm:1.9.va#step4-dominated | source/paper.txt#use-site@L3392-L3535 | (1.15)-(1.16) with the constants (1.17)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root thm:1.9.va (owned by slice A; its DEPS should include this node). The Tauberian step (Lemma 5.9) enters through thm:1.9.va#eq1.14 and eq:5.41; its source and AUTO-3 routes are on lem:5.9. (5.41) is used inside (1.15)-(1.16) via thm:1.9.va#step1-notation.

NODE: eq:A.1
KIND: display
TITLE: Definition of Q and eps for a Z-valued law with an exponential moment of the negative part
STATEMENT_SOURCE: source/paper.txt#eqA.1@L5225-L5236
PROOF_SOURCE: -
CONTRACT_ID: C.eq.A.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0
SOURCE_QUANTIFIERS: xi_0>0 given
SOURCE_CONCLUSION: Q(z) := sum_{k in Z} q(k)e^{izk}, eps(z) := 1-Q(z), for z in C with 0<=Im z<xi_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standing setup of Appendix A. Dictionary to section 5: q(n)=g(-n) (so Q=G, eps = 1-G; X>=1 and xi_0 arbitrary) and the analogue for h and for the SDP case (S2 section 3). A transcript artifact: the paper's eps in Appendix A is the unbarred defect.

NODE: lem:A.1#uniform-bound
KIND: step
TITLE: Tail estimate: sup_{z in S_xi} abs(R_n(z)) -> 0
STATEMENT_SOURCE: source/paper.txt#lemA.1-proof@L5242-L5290
PROOF_SOURCE: source/paper.txt#lemA.1-proof@L5242-L5290
CONTRACT_ID: C.lem.A.1.uniform-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; 0<xi<xi_0; z=x+iy with 0<=y<=xi
SOURCE_QUANTIFIERS: xi fixed in (0,xi_0)
SOURCE_CONCLUSION: sum_k q(k)abs(e^{izk}) <= sum_{k>=0}q(k)+sum_{k<0}q(k)e^{xi abs(k)} < infinity; tail R_n(z)=sum_{abs(k)>n}q(k)e^{izk} satisfies sup_{z in S_xi}abs(R_n(z)) <= sum_{k>n}q(k)+sum_{k<-n}q(k)e^{xi abs(k)} -> 0
CONSTANT_SCOPE: bound independent of z in the strip
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5242-L5290 | Q(z)=sum q(k)e^{izk} and E[e^{xi_0 X^-}]<infinity with xi<xi_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Weierstrass M-test type estimate; elementary but it is the substantive estimate of the lemma.

NODE: lem:A.1
KIND: lemma
TITLE: Absolute and uniform convergence of Q on closed strips; holomorphy
STATEMENT_SOURCE: source/paper.txt#lemA.1@L5237-L5241
PROOF_SOURCE: source/paper.txt#lemA.1-proof@L5242-L5290
CONTRACT_ID: C.lem.A.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0
SOURCE_QUANTIFIERS: for every 0<xi<xi_0
SOURCE_CONCLUSION: the series Q converges absolutely and uniformly on S_xi={z : 0<=Im z<=xi}; Q is holomorphic on the open strip {0<Im z<xi} and continuous on S_xi
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1#uniform-bound, ext:standard-weierstrass-holomorphic-limits
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1#uniform-bound | source/paper.txt#use-site@L5242-L5290 | absolute and uniform convergence
EDGE: ext:standard-weierstrass-holomorphic-limits | source/paper.txt#use-site@L5282-L5290 | Weierstrass theorem: locally uniform limit of entire terms is holomorphic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in section 5 with xi_0 arbitrary (g,h live on Z_{<=-1}).

NODE: lem:A.2#bound
KIND: step
TITLE: Summation by parts estimate (A.4)-(A.6): abs(Q(t)-1) <= C'' t^alpha for t in (0,1/2)
STATEMENT_SOURCE: source/paper.txt#lemA.2-bound@L5306-L5340
PROOF_SOURCE: source/paper.txt#lemA.2-bound@L5306-L5340
CONTRACT_ID: C.lem.A.2.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P(X in Z>=-1)=1; tail S_n=sum_{k>=n}q(k)<=C n^{-alpha}; t in (0,1/2)
SOURCE_QUANTIFIERS: alpha in (0,1), C>0 given
SOURCE_CONCLUSION: abs(e^{is}-1)<=2abs(s) for abs(s)<=1/2 and <=2 always; abs(Q(t)-1)<=2t q(-1)+2t sum_{k<=floor(1/(2t))}S_k+2S_{floor(1/(2t))+1} <= 2t q(-1)+2C t sum k^{-alpha}+2C t^alpha <= C'' t^alpha
CONSTANT_SCOPE: C'' = C''(C,alpha)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5306-L5340 | Q(t)=sum q(k)e^{ikt} for real t
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary estimate but the key inequality of the lemma; summation by parts as noted in the source.

NODE: lem:A.2#negative-t
KIND: step
TITLE: The case t in (-1/2,0) 'treated similarly'
STATEMENT_SOURCE: source/paper.txt#lemA.2-neg@L5303-L5305
PROOF_SOURCE: source/paper.txt#lemA.2-neg@L5303-L5305
CONTRACT_ID: C.lem.A.2.negative-t
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: q real
SOURCE_QUANTIFIERS: t in (-1/2,0)
SOURCE_CONCLUSION: abs(Q(t)-1)<=C' abs(t)^alpha for t<0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2#bound
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2#bound | source/paper.txt#use-site@L5303-L5305 | the case t>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 G12: 'similar' is complex conjugation, abs(Q(-t)-1)=abs(conj(Q(t))-1) since q is real; trivial but unstated. Reduction to abs(t)<1/2 is also asserted.

NODE: lem:A.2
KIND: lemma
TITLE: Hoelder bound abs(Q(t)-1) <= C' abs(t)^alpha from a tail bound
STATEMENT_SOURCE: source/paper.txt#lemA.2@L5292-L5302
PROOF_SOURCE: source/paper.txt#lemA.2-proof@L5303-L5341
CONTRACT_ID: C.lem.A.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; P(X in Z>=-1)=1; there exist alpha in (0,1), C>0 with sum_{k>=n}q(k)<=C n^{-alpha} for all n in Z>=1 (A.2)
SOURCE_QUANTIFIERS: alpha in (0,1), C>0 given; then exists C'=C'(C,alpha)>0
SOURCE_CONCLUSION: abs(Q(t)-1)<=C' abs(t)^alpha for all t in R (A.3)
CONSTANT_SCOPE: C'=C'(C,alpha)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2#bound, lem:A.2#negative-t
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2#bound | source/paper.txt#use-site@L5306-L5340 | estimate for 0<t<1/2
EDGE: lem:A.2#negative-t | source/paper.txt#use-site@L5303-L5305 | estimate for -1/2<t<0 and the reduction to abs(t)<1/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (A.2), (A.3) are the hypothesis/conclusion; (A.4)-(A.6) are inside lem:A.2#bound. The estimate for abs(t)>=1/2 is trivial from abs(Q(t)-1)<=2.

NODE: lem:A.3#triangle-equality
KIND: step
TITLE: Q(t)=1 forces e^{itk} constant on the support, so t(k-k_0) in 2 pi Z
STATEMENT_SOURCE: source/paper.txt#lemA.3-equality@L5356-L5367
PROOF_SOURCE: source/paper.txt#lemA.3-equality@L5356-L5367
CONTRACT_ID: C.lem.A.3.triangle-equality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eps(t)=0, i.e. Q(t)=1; t real
SOURCE_QUANTIFIERS: t real
SOURCE_CONCLUSION: Q(t)=1 and abs(Q(t))<=sum q(k)abs(e^{itk})=1 give equality in the triangle inequality, so all e^{itk} with q(k)>0 share one argument; fixing k_0 in the support, t(k-k_0) in 2 pi Z for all k in the support
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5356-L5367 | Q(t)=sum q(k)e^{itk}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 T4: the line 'But abs(Q(t))=1' follows from Q(t)=1; cosmetic. Equality case of the triangle inequality for a convex combination of unimodular numbers.

NODE: lem:A.3#gcd
KIND: step
TITLE: Lattice-span argument: t d in 2 pi Z
STATEMENT_SOURCE: source/paper.txt#lemA.3-gcd@L5368-L5384
PROOF_SOURCE: source/paper.txt#lemA.3-gcd@L5368-L5384
CONTRACT_ID: C.lem.A.3.gcd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A={k-k_0 : q(k)>0}, d = gcd of differences of support points
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: d = gcd A, dZ is the subgroup generated by A; since t a in 2 pi Z for every a in A, t d in 2 pi Z, i.e. t in (2 pi/d)Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3#triangle-equality
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3#triangle-equality | source/paper.txt#use-site@L5368-L5384 | t a in 2 pi Z for all a in A
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.3
KIND: lemma
TITLE: Real zeros of eps lie in (2 pi/d)Z
STATEMENT_SOURCE: source/paper.txt#lemA.3@L5343-L5355
PROOF_SOURCE: source/paper.txt#lemA.3-proof@L5356-L5384
CONTRACT_ID: C.lem.A.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; support of q not a singleton; d := gcd{k-l : q(k)>0,q(l)>0} in N
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: {t in R : eps(t)=0} subset (2 pi/d)Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3#triangle-equality, lem:A.3#gcd
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3#triangle-equality | source/paper.txt#use-site@L5356-L5367 | equality case of the triangle inequality
EDGE: lem:A.3#gcd | source/paper.txt#use-site@L5368-L5384 | gcd/subgroup argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The inclusion is not an equality (S2 section 1.9); only the inclusion is used.

NODE: lem:A.4
KIND: lemma
TITLE: Re eps(t) >= 0 on the real axis
STATEMENT_SOURCE: source/paper.txt#lemA.4@L5386-L5388
PROOF_SOURCE: source/paper.txt#lemA.4-proof@L5389-L5403
CONTRACT_ID: C.lem.A.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0
SOURCE_QUANTIFIERS: for every real t
SOURCE_CONCLUSION: Re eps(t) >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5389-L5403 | Re eps(t)=1-sum q(k)cos(kt)=sum q(k)(1-cos kt)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: One-line proof (sum q(k)=1, 1-cos>=0); no step nodes.

NODE: lem:A.5
KIND: lemma
TITLE: Re eps(z) > 0 for Im z > 0 when X>=0 and q(0)<1
STATEMENT_SOURCE: source/paper.txt#lemA.5@L5405-L5415
PROOF_SOURCE: source/paper.txt#lemA.5-proof@L5416-L5433
CONTRACT_ID: C.lem.A.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; P(X in Z>=0)=1 and q(0)<1 (then xi_0 may be any positive number)
SOURCE_QUANTIFIERS: for every z with Im z>0
SOURCE_CONCLUSION: Re eps(z) > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5416-L5433 | Q(z)=sum_{k>=0}q(k)e^{izk}; abs(Q(z))<=q(0)+e^{-y}sum_{k>=1}q(k)<1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Strict triangle inequality: abs(Q(z))<q(0)+sum_{k>=1}q(k)=1.

NODE: lem:A.6#sin-bound
KIND: step
TITLE: sin(kt) <= k sin(t) on (0,pi) for integers k>=1
STATEMENT_SOURCE: source/paper.txt#lemA.6-sin@L5446-L5452
PROOF_SOURCE: source/paper.txt#lemA.6-sin@L5446-L5452
CONTRACT_ID: C.lem.A.6.sin-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z>=1; t in (0,pi)
SOURCE_QUANTIFIERS: all k>=1, all t in (0,pi)
SOURCE_CONCLUSION: sin(kt) <= k sin t on (0,pi)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 G12. The paper asserts this 'follows, for instance, from standard bounds on Chebyshev polynomials'; no proof or citation (S2: induction via abs(sin((k+1)t))<=abs(sin kt)abs(cos t)+abs(cos kt) sin t). Unproved bridge; SDP-only use.

NODE: lem:A.6#imag-part
KIND: step
TITLE: Imaginary part identity (A.7) and nonnegativity
STATEMENT_SOURCE: source/paper.txt#lemA.6-imag@L5439-L5451
PROOF_SOURCE: source/paper.txt#lemA.6-imag@L5439-L5451
CONTRACT_ID: C.lem.A.6.imag-part
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E[X]=0, P(X>=-1)=1; t in (0,pi)
SOURCE_QUANTIFIERS: t in (0,pi)
SOURCE_CONCLUSION: q(-1)=sum_{k>=1}k q(k); Im eps(t)=-sum_{k>=-1}q(k)sin(kt)=sum_{k>=1}q(k)(k sin t-sin(kt))>=0 (A.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.6#sin-bound, eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.6#sin-bound | source/paper.txt#use-site@L5446-L5451 | each summand k sin t - sin kt is nonnegative
EDGE: eq:A.1 | source/paper.txt#use-site@L5439-L5445 | Im eps(t)=-sum q(k) sin(kt)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E[X]=0 implicitly includes E abs(X)<infinity (S2 P10). SDP-only.

NODE: lem:A.6
KIND: lemma
TITLE: Re eps >= 0 and Im eps >= 0 on (0,pi) for centered X>=-1
STATEMENT_SOURCE: source/paper.txt#lemA.6@L5435-L5438
PROOF_SOURCE: source/paper.txt#lemA.6-proof@L5439-L5451
CONTRACT_ID: C.lem.A.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; E[X]=0 (E abs(X)<infinity, S2 P10); P(X>=-1)=1
SOURCE_QUANTIFIERS: for all t in (0,pi)
SOURCE_CONCLUSION: Re eps(t)>=0 and Im eps(t)>=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.4, lem:A.6#imag-part
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.4 | source/paper.txt#use-site@L5439-L5440 | Re eps(t)>=0
EDGE: lem:A.6#imag-part | source/paper.txt#use-site@L5440-L5451 | Im eps(t)>=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not used by the LDP side (section 5); SDP tool for section 6. Display (A.7) is inside lem:A.6#imag-part.

NODE: lem:A.7#lower-bound-estimate
KIND: step
TITLE: Re eps(z) >= q(m)(1-e^{-my}cos(mx)) >= c(y+x^2) >= c abs(z)^2
STATEMENT_SOURCE: source/paper.txt#lemA.7-estimate@L5466-L5492
PROOF_SOURCE: source/paper.txt#lemA.7-estimate@L5466-L5492
CONTRACT_ID: C.lem.A.7.lower-bound-estimate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P(X in Z>=0)=1, q(0)<1; m:=min{k>=1 : q(k)>0}; z=x+iy, y>=0, r>0 small with my<=1, abs(mx)<=1, r<1
SOURCE_QUANTIFIERS: exists r>0, c>0
SOURCE_CONCLUSION: Re eps(z)=sum_{k>=1}q(k)(1-e^{-yk}cos(xk)) >= q(m)(1-e^{-my}cos(mx)); 1-e^{-my}cos(mx)=1-e^{-my}+e^{-my}(1-cos mx) >= c_1 y+c_2 x^2; since y>=y^2 for y<1, abs(eps(z))>=Re eps(z)>=c abs(z)^2
CONSTANT_SCOPE: c depends on q(m) and m; r<=min(1,1/m)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5466-L5492 | eps(z)=sum_{k>=1}q(k)(1-e^{izk})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 P9: the hypothesis 'support not a singleton' is unused in this proof; kept as in the source.

NODE: lem:A.7
KIND: lemma
TITLE: Quadratic lower bound abs(eps(z)) >= c abs(z)^2 near 0 on the closed half-disc
STATEMENT_SOURCE: source/paper.txt#lemA.7@L5453-L5459
PROOF_SOURCE: source/paper.txt#lemA.7-proof@L5460-L5492
CONTRACT_ID: C.lem.A.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; P(X in Z>=0)=1, q(0)<1, support of q not a singleton
SOURCE_QUANTIFIERS: exists r>0 and c>0
SOURCE_CONCLUSION: abs(eps(z)) >= c abs(z)^2 for all z in {z in closed H : 0<abs(z)<r}  (A.8)
CONSTANT_SCOPE: r, c depend on q
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3, lem:A.5, lem:A.7#lower-bound-estimate
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3 | source/paper.txt#use-site@L5460-L5463 | eps(t)!=0 on the real axis near 0 (t != 0)
EDGE: lem:A.5 | source/paper.txt#use-site@L5460-L5463 | Re eps(z)>0 for Im z>0, so eps != 0 in the open half-disc
EDGE: lem:A.7#lower-bound-estimate | source/paper.txt#use-site@L5464-L5492 | the quantitative bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (A.8) is the conclusion. Used in Prop 5.6(iii) with q(n)=g(-n) (and h), S2 P9 for the missing upper bound.

NODE: lem:A.8#moment-setup
KIND: step
TITLE: Exponential-moment radius R, finite mean mu, (A.11),(A.12)
STATEMENT_SOURCE: source/paper.txt#lemA.8-moments@L5519-L5534
PROOF_SOURCE: source/paper.txt#lemA.8-moments@L5519-L5534
CONTRACT_ID: C.lem.A.8.moment-setup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E[exp(xi_0 X^-)]<infinity, E[X]=0, X^- integrable
SOURCE_QUANTIFIERS: R chosen in (1,r_0)
SOURCE_CONCLUSION: there is r_0>1 with sum_{m>=1}q(-m)r_0^m<infinity; for R in (1,r_0), sum_{m>=1}m q(-m)R^m<infinity (A.11); mu:=sum_{n>=1}n q(n)=sum_{m>=1}m q(-m)<infinity (A.12)
CONSTANT_SCOPE: R fixed after r_0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:A.1 | source/paper.txt#use-site@L5519-L5534 | q and the exponential moment of X^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 P10/T5: E[X]=0 implicitly includes E abs(X)<infinity; symbols R, r_0, delta, c are reused with other meanings than in section 5 (rename in Lean).

NODE: lem:A.8#Kn-positivity
KIND: step
TITLE: K_n(u): 2 Re K_n = abs(sum u^r)^2 on abs(u)=1; Re K_n >= 0 on the disc (A.13)
STATEMENT_SOURCE: source/paper.txt#lemA.8-Kn@L5535-L5572
PROOF_SOURCE: source/paper.txt#lemA.8-Kn@L5535-L5572
CONTRACT_ID: C.lem.A.8.Kn-positivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K_n(u):=n/2+sum_{j=1}^{n-1}(n-j)u^j, n>=1
SOURCE_QUANTIFIERS: n>=1
SOURCE_CONCLUSION: for abs(u)=1, 2Re K_n(u)=sum_{j=-(n-1)}^{n-1}(n-abs(j))u^j=abs(sum_{r=0}^{n-1}u^r)^2>=0; by the minimum principle for harmonic Re K_n on the unit disc, Re K_n(u)>=0 for abs(u)<1 (A.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-minimum-principle-harmonic
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-minimum-principle-harmonic | source/paper.txt#use-site@L5565-L5570 | minimum principle for the harmonic function Re K_n on the unit disc
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pair-counting identity (number of (r,s) with r-s=j is n-abs(j)) is part of this node.

NODE: lem:A.8#AB-functions
KIND: step
TITLE: A(u), B(v) holomorphic; Re A >= 0 (A.14); Re B >= c near 1 (A.15)
STATEMENT_SOURCE: source/paper.txt#lemA.8-AB@L5585-L5613
PROOF_SOURCE: source/paper.txt#lemA.8-AB@L5585-L5613
CONTRACT_ID: C.lem.A.8.AB-functions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A(u):=sum_{n>=1}q(n)K_n(u) for abs(u)<1; B(v):=sum_{m>=1}q(-m)K_m(v) for abs(v)<R; X non-constant, E[X]=0
SOURCE_QUANTIFIERS: delta>0, c>0 chosen
SOURCE_CONCLUSION: A, B are holomorphic on the indicated domains (absolute convergence by (A.12), (A.11)); Re A(u)>=0 for abs(u)<1 (A.14); P(X<0)>0 so B(1)=(1/2)sum m^2 q(-m)>0 and there are delta,c>0 with Re B(v)>=c whenever abs(v-1)<delta (A.15)
CONSTANT_SCOPE: delta, c depend on q
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#moment-setup, lem:A.8#Kn-positivity, eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#moment-setup | source/paper.txt#use-site@L5598-L5600 | convergence of the defining series by (A.11),(A.12)
EDGE: lem:A.8#Kn-positivity | source/paper.txt#use-site@L5598-L5601 | Re K_n>=0 gives Re A>=0 and the formula K_m(1)=m^2/2
EDGE: eq:A.1 | source/paper.txt#use-site@L5602-L5611 | X non-constant and E[X]=0 give P(X<0)>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#factorization
KIND: step
TITLE: Identity (A.16): 1-psi(u) = -((1-u)^2/u) M(u), M(u)=A(u)+B(1/u)
STATEMENT_SOURCE: source/paper.txt#lemA.8-factorization@L5614-L5636
PROOF_SOURCE: source/paper.txt#lemA.8-factorization@L5614-L5636
CONTRACT_ID: C.lem.A.8.factorization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: psi(u):=sum_k q(k)u^k; abs(u)<1 and abs(u)>1/R
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: -((1-u)^2/u)K_n(u)=1-u^n+(n/2)(u-1/u) and -((1-u)^2/u)K_n(1/u)=1-u^{-n}-(n/2)(u-1/u); hence 1-psi(u)=sum q(n)(1-u^n)+sum q(-m)(1-u^{-m})=-((1-u)^2/u)A(u)-((1-u)^2/u)B(1/u)=-((1-u)^2/u)M(u), the mu(u-1/u)/2 terms cancelling by (A.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#moment-setup, lem:A.8#AB-functions, lem:A.8#Kn-positivity
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#moment-setup | source/paper.txt#use-site@L5623-L5636 | the centering mu=sum n q(n)=sum m q(-m) cancels the (u-1/u) terms
EDGE: lem:A.8#AB-functions | source/paper.txt#use-site@L5614-L5636 | definitions of A and B
EDGE: lem:A.8#Kn-positivity | source/paper.txt#use-site@L5614-L5622 | definition and algebra of K_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'A direct computation' of the two K_n identities (S2: every identity rechecked numerically); algebraic.

NODE: lem:A.8#M-region
KIND: step
TITLE: Neighbourhood U of 1: Re M >= c (A.17), M != 0, Log M with abs(Im Log M) <= pi/2 (A.18)
STATEMENT_SOURCE: source/paper.txt#lemA.8-Mregion@L5637-L5653
PROOF_SOURCE: source/paper.txt#lemA.8-Mregion@L5637-L5653
CONTRACT_ID: C.lem.A.8.M-region
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U:={u : abs(u)<1, abs(u-1)<xi}, xi small with abs(1/u-1)<delta and abs(1/u)<R on U
SOURCE_QUANTIFIERS: xi chosen
SOURCE_CONCLUSION: M is holomorphic on U and Re M(u)=Re A(u)+Re B(1/u)>=c>0 (A.17); so M != 0 and the principal logarithm Log M(u) is holomorphic on U with abs(Im Log M(u))<=pi/2 (A.18)
CONSTANT_SCOPE: xi depends on delta,R
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#AB-functions, lem:A.8#factorization, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#AB-functions | source/paper.txt#use-site@L5637-L5648 | (A.14) and (A.15) give Re M>=c
EDGE: lem:A.8#factorization | source/paper.txt#use-site@L5637-L5641 | M=A+B(1/u) as in (A.16)
EDGE: eq:3.3 | source/paper.txt#use-site@L5649-L5653 | principal Log is holomorphic where Re>0, with abs(arg)<=pi/2 there
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#epsilon-formula
KIND: step
TITLE: eps(z)=4 sin^2(z/2) M(e^{iz}) on the half-disc, eps != 0
STATEMENT_SOURCE: source/paper.txt#lemA.8-epsilon@L5654-L5668
PROOF_SOURCE: source/paper.txt#lemA.8-epsilon@L5654-L5668
CONTRACT_ID: C.lem.A.8.epsilon-formula
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D^o:={z in H+ : 0<abs(z)<r}, r small so that e^{iz} in U
SOURCE_QUANTIFIERS: exists r>0
SOURCE_CONCLUSION: eps(z)=1-psi(e^{iz})=-((1-e^{iz})^2/e^{iz})M(e^{iz})=4 sin^2(z/2)M(e^{iz}); eps(z) != 0 on D^o since z != 0 and M != 0
CONSTANT_SCOPE: r depends on U
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#factorization, lem:A.8#M-region
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#factorization | source/paper.txt#use-site@L5654-L5662 | (A.16) evaluated at u=e^{iz}
EDGE: lem:A.8#M-region | source/paper.txt#use-site@L5654-L5668 | e^{iz} lies in U and M(e^{iz}) != 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#phi-log
KIND: step
TITLE: phi(z)=4 sin^2(z/2)/z^2 has a holomorphic logarithm L_phi on abs(z)<r
STATEMENT_SOURCE: source/paper.txt#lemA.8-phi@L5666-L5672
PROOF_SOURCE: source/paper.txt#lemA.8-phi@L5666-L5672
CONTRACT_ID: C.lem.A.8.phi-log
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi holomorphic near 0 with phi(0)=1
SOURCE_QUANTIFIERS: after decreasing r
SOURCE_CONCLUSION: there is a holomorphic L_phi on {z : abs(z)<r} with e^{L_phi}=phi
CONSTANT_SCOPE: r decreased
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:sch14-prop1.21
ROUTES: -
ROUTE_FOR: -
EDGE: ext:sch14-prop1.21 | source/paper.txt#use-site@L5670-L5672 | holomorphic logarithm of a non-vanishing holomorphic function on a disc
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#log-definition
KIND: step
TITLE: Definition (A.19) of L_eps and e^{L_eps}=eps
STATEMENT_SOURCE: source/paper.txt#lemA.8-Leps@L5673-L5677
PROOF_SOURCE: source/paper.txt#lemA.8-Leps@L5673-L5677
CONTRACT_ID: C.lem.A.8.log-definition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D^o
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: L_eps(z):=2 Log z+L_phi(z)+Log M(e^{iz}) is holomorphic on D^o and e^{L_eps(z)}=z^2 phi(z) M(e^{iz})=4 sin^2(z/2)M(e^{iz})=eps(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#epsilon-formula, lem:A.8#phi-log, lem:A.8#M-region, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#epsilon-formula | source/paper.txt#use-site@L5673-L5677 | eps(z)=4 sin^2(z/2)M(e^{iz})
EDGE: lem:A.8#phi-log | source/paper.txt#use-site@L5673-L5677 | L_phi with e^{L_phi}=phi
EDGE: lem:A.8#M-region | source/paper.txt#use-site@L5673-L5677 | Log M(e^{iz}) holomorphic
EDGE: eq:3.3 | source/paper.txt#use-site@L5673-L5677 | Log z principal logarithm, holomorphic on H+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#lower-bound
KIND: step
TITLE: Lower bound (A.20): abs(eps(z)) >= c_1 abs(z)^2
STATEMENT_SOURCE: source/paper.txt#lemA.8-A20@L5678-L5685
PROOF_SOURCE: source/paper.txt#lemA.8-A20@L5678-L5685
CONTRACT_ID: C.lem.A.8.lower-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D^o; abs(phi) bounded below on abs(z)<r
SOURCE_QUANTIFIERS: exists c_1>0
SOURCE_CONCLUSION: abs(eps(z))=abs(4 sin^2(z/2))abs(M(e^{iz}))>=c_1 abs(z)^2 for all z in D^o  (A.20)
CONSTANT_SCOPE: c_1 depends on q
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#M-region, lem:A.8#phi-log, lem:A.8#epsilon-formula
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#M-region | source/paper.txt#use-site@L5678-L5684 | Re M(e^{iz})>=c so abs(M)>=c
EDGE: lem:A.8#phi-log | source/paper.txt#use-site@L5678-L5684 | abs(phi)>=c on abs(z)<r
EDGE: lem:A.8#epsilon-formula | source/paper.txt#use-site@L5678-L5684 | eps=4 sin^2(z/2)M(e^{iz})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8#upper-bound
KIND: step
TITLE: Upper bound (A.21): abs(eps(z)) <= C_2 abs(z)
STATEMENT_SOURCE: source/paper.txt#lemA.8-A21@L5686-L5712
PROOF_SOURCE: source/paper.txt#lemA.8-A21@L5686-L5712
CONTRACT_ID: C.lem.A.8.upper-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D^o, u=e^{iz} with abs(u)<=1, abs(u)^{-1}<=R
SOURCE_QUANTIFIERS: exists C_2>0 (r decreased)
SOURCE_CONCLUSION: abs(1-psi(u))<=abs(1-u)(sum n q(n)+sum m R^m q(-m))<=C_1 abs(1-e^{iz}); since (1-e^{iz})/z -> -i, abs(eps(z))<=C_2 abs(z) for all z in D^o  (A.21)
CONSTANT_SCOPE: C_1,C_2 depend on q and R
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#moment-setup, eq:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#moment-setup | source/paper.txt#use-site@L5705-L5707 | (A.11) and (A.12) bound sum n q(n) and sum m R^m q(-m)
EDGE: eq:A.1 | source/paper.txt#use-site@L5686-L5704 | eps(z)=1-psi(e^{iz})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses abs(1-u^n)<=n abs(1-u) for abs(u)<=1 and abs(1-u^{-m})<=m abs(u)^{-m}abs(1-u).

NODE: lem:A.8#re-im-bounds
KIND: step
TITLE: Bounds (A.10): 2 log abs(z)-C <= Re L_eps <= log abs(z)+C, and Im L_eps bounded
STATEMENT_SOURCE: source/paper.txt#lemA.8-A10@L5713-L5733
PROOF_SOURCE: source/paper.txt#lemA.8-A10@L5713-L5733
CONTRACT_ID: C.lem.A.8.re-im-bounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D^o; Re L_eps(z)=log abs(eps(z))
SOURCE_QUANTIFIERS: exists C>0, r decreased
SOURCE_CONCLUSION: c_1abs(z)^2<=abs(eps(z))<=C_2abs(z) gives 2 log abs(z)+log c_1<=Re L_eps<=log abs(z)+log C_2 (A.10); Im L_eps=2 arg z+Im L_phi+Im Log M(e^{iz}) with 0<arg z<pi, L_phi bounded near 0, abs(Im Log M)<=pi/2, hence bounded on D^o
CONSTANT_SCOPE: C depends on q
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#lower-bound, lem:A.8#upper-bound, lem:A.8#log-definition, lem:A.8#M-region, lem:A.8#phi-log
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#lower-bound | source/paper.txt#use-site@L5719-L5724 | (A.20)
EDGE: lem:A.8#upper-bound | source/paper.txt#use-site@L5719-L5724 | (A.21)
EDGE: lem:A.8#log-definition | source/paper.txt#use-site@L5725-L5733 | Im L_eps=2 arg z+Im L_phi+Im Log M(e^{iz}) by (A.19)
EDGE: lem:A.8#M-region | source/paper.txt#use-site@L5728-L5731 | abs(Im Log M)<=pi/2 by (A.18)
EDGE: lem:A.8#phi-log | source/paper.txt#use-site@L5728-L5731 | L_phi holomorphic hence bounded near 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:A.8
KIND: lemma
TITLE: Half-disc logarithm L_eps of eps with controlled real and imaginary parts
STATEMENT_SOURCE: source/paper.txt#lemA.8@L5494-L5508
PROOF_SOURCE: source/paper.txt#lemA.8-proof@L5509-L5733
CONTRACT_ID: C.lem.A.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a Z-valued random variable with law q (P(X=n)=q(n)); there is xi_0>0 with E[e^{xi_0 X^-}]<infinity, X^-=max{-X,0}; Q(z)=sum_k q(k)e^{izk}, eps(z)=1-Q(z) for 0<=Im z<xi_0; X non-constant; E[X]=0 (E abs(X)<infinity, S2 P10)
SOURCE_QUANTIFIERS: exists r>0, a holomorphic L_eps on D^o={z in H+ : 0<abs(z)<r} (A.9), and C>0
SOURCE_CONCLUSION: e^{L_eps(z)}=eps(z) for all z in D^o; Im L_eps is bounded on D^o; 2 log abs(z)-C <= Re L_eps(z) <= log abs(z)+C for all z in D^o  (A.10)
CONSTANT_SCOPE: r, C depend on q
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#log-definition, lem:A.8#re-im-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.8#log-definition | source/paper.txt#use-site@L5673-L5677 | L_eps defined by (A.19) with e^{L_eps}=eps
EDGE: lem:A.8#re-im-bounds | source/paper.txt#use-site@L5713-L5733 | bounds (A.10) and boundedness of Im L_eps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SDP-only tool (E[X]=0 fails in the LDP case); not used by section 5. Displays (A.9), (A.10) are the statement; (A.11)-(A.21) map to the steps. Belongs to section 6's closure.

NODE: lem:5.9#step-laplace-to-pgf-adapter
KIND: step
TITLE: Adapter from the Laplace expansion of an integer law to the pgf-defect form (substitution r=e^{-y}, 1-r = 1-e^{-y} ~ y)
STATEMENT_SOURCE: source/paper.txt#lem5.9@L3361-L3374
PROOF_SOURCE: review/source-audit/S2.md#G14@L460-L462
CONTRACT_ID: C.lem_5_9_step_laplace_to_pgf_adapter
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z integer-valued, Z>=1; E[e^{-yZ}]=1-C y^nu+o(y^nu) as y down to 0; nu in (0,1)
SOURCE_QUANTIFIERS: C>0, nu in (0,1) given
SOURCE_CONCLUSION: E[r^Z]=1-C(1-r)^nu+o((1-r)^nu) as r up to 1 (since 1-e^{-y} ~ y)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-2/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Not in the paper (the paper cites [Fel71]/[BGT87]); required by AUTO-3/AUTO-5 (S2 G14). Plausible but unstated, hence SOURCE_GAP.

NODE: eq:6.1
KIND: display
TITLE: Laws f, g, h and characteristic functions G, H (SDP case)
STATEMENT_SOURCE: source/paper.txt#eq6.1@L3540-L3560
PROOF_SOURCE: -
CONTRACT_ID: D.eq.6.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X the Busemann function of Prop 1.5, Y the Busemann function of Prop 4.2; f(k)=P(X(0)-X(-1)=k), g(k)=P(X(1)-X(0)=k), h(k)=P(Y(1)-Y(0)=k); f is a law on Z, g and h are laws on Z>=-1
SOURCE_QUANTIFIERS: real s, t
SOURCE_CONCLUSION: G(s)=sum_{k>=-1} g(k) e^{isk} and H(t)=sum_{k>=-1} h(k) e^{itk} (6.1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, prop:1.7.iii, prop:4.2.exists_y, prop:4.2.iii, def:charFunG, def:charFunH
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/paper.txt#eq6.1@L3540-L3542 | X is the Busemann function of Proposition 1.5
EDGE: prop:1.7.iii | source/paper.txt#eq6.1@L3543-L3548 | g supported on Z>=-1 (SDP case of Prop 1.7(iii))
EDGE: prop:4.2.exists_y | source/paper.txt#eq6.1@L3540-L3542 | Y is the Busemann function of Proposition 4.2
EDGE: prop:4.2.iii | source/paper.txt#eq6.1@L3543-L3548 | h supported on Z>=-1 (SDP case of Prop 4.2(iii))
EDGE: def:charFunG | source/paper.txt#eq6.1@L3550-L3553 | G is the characteristic function of X(1)-X(0) of (2.4)
EDGE: def:charFunH | source/paper.txt#eq6.1@L3550-L3553 | H is the characteristic function of Y(1)-Y(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SDP sign convention e^{+isk} differs from the LDP e^{-isk} of eq:5.1 (L3556). Orchestrator to confirm def:charFunG/H are the SDP characteristic functions of (2.4)/(4.2) (owned by slice B).

NODE: eq:6.2
KIND: display
TITLE: Defects eps(t)=1-G(t) and delta-bar(t)=1-conj(H(t))=1-H(-t)
STATEMENT_SOURCE: source/paper.txt#eq6.2@L3556-L3560
PROOF_SOURCE: -
CONTRACT_ID: D.eq.6.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; G, H as in (6.1)
SOURCE_QUANTIFIERS: real t
SOURCE_CONCLUSION: eps(t) := 1-G(t); delta-bar(t) := 1-conj(H(t)) = 1-H(-t) (6.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.1 | source/paper.txt#eq6.2@L3556-L3559 | eps and delta-bar are defects of G and of conj(H)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: the transcript L3558 prints 'delta(t) := 1-H(t) = 1-H(-t)' without the bars; PDF p.56 has delta-bar(t) := 1-conj(H(t)). Then delta(t)=1-H(t)=conj(delta-bar(t)) for real t (L3698), which is what the arg bookkeeping of Lemma 6.5 uses (S3 T1, T4).

NODE: eq:6.2#nonvanishing
KIND: claim
TITLE: Non-vanishing of eps and delta-bar near 0
STATEMENT_SOURCE: source/paper.txt#eq6.2-nonvanishing@L3561-L3565
PROOF_SOURCE: source/paper.txt#eq6.2-nonvanishing@L3561-L3565
CONTRACT_ID: D.eq.6.2.nonvanishing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; G, H characteristic functions of laws g, h whose supports are not singletons (Props 1.7(iv), 4.2(iv))
SOURCE_QUANTIFIERS: exists r>0
SOURCE_CONCLUSION: eps(t) != 0 and delta-bar(t) != 0 for every t in (-r,r)\{0}
CONSTANT_SCOPE: r depends only on the laws g, h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.3, prop:1.7.iv, prop:4.2.iv, eq:6.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.3 | source/paper.txt#eq6.2-nonvanishing@L3561-L3563 | real zeros of 1-Q lie in (2 pi/d)Z; applied with q=g (for eps) and q=h at -t (for delta-bar)
EDGE: prop:1.7.iv | source/paper.txt#eq6.2-nonvanishing@L3561-L3562 | support of X(1)-X(0) not a singleton
EDGE: prop:4.2.iv | source/paper.txt#eq6.2-nonvanishing@L3561-L3562 | support of Y(1)-Y(0) not a singleton
EDGE: eq:6.2 | source/paper.txt#eq6.2-nonvanishing@L3563-L3565 | delta-bar(t)=1-H(-t)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SDP analogue of eq:5.3. Appendix-A dictionary q(n)=g(n), q(n)=h(n) (no sign flip, unlike eq:5.3).

NODE: eq:6.3
KIND: claim
TITLE: Functional equation E[(1-eps)^R (1-delta-bar)^{-L}]=1
STATEMENT_SOURCE: source/paper.txt#eq6.3@L3566-L3576
PROOF_SOURCE: source/paper.txt#eq6.3@L3566-L3576
CONTRACT_ID: D.eq.6.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; (L,R) ~ nu
SOURCE_QUANTIFIERS: t in (-r,r)
SOURCE_CONCLUSION: sum_{(i,j) in I} nu(i,j) G(t)^j conj(H(t))^{-i} = 1, equivalently E[(1-eps(t))^R (1-delta-bar(t))^{-L}] = 1 with (L,R) ~ nu (6.3)
CONSTANT_SCOPE: r: the minimum of the r of Prop 4.3 and of eq:6.2#nonvanishing
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.3.sdp, eq:6.2, eq:1.6, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.3.sdp | source/paper.txt#eq6.3@L3566-L3569 | functional equation (4.6) of Prop 4.3 (SDP) supplies the equation
EDGE: eq:6.2 | source/paper.txt#eq6.3@L3571-L3576 | G(t)=1-eps(t), conj(H(t))=1-delta-bar(t)
EDGE: eq:1.6 | source/paper.txt#eq6.3@L3571-L3576 | (L,R) ~ nu with nu as in (1.6): the sum over I is the expectation
EDGE: eq:6.2#nonvanishing | source/paper.txt#eq6.3@L3561-L3565 | r shrunk so that the negative powers are defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: PDF p.57 shows conj(H) in the displayed equation and delta-bar in (6.3); the transcript drops the bars. The equation holds only on (-r,r).

NODE: lem:6.1#expansion
KIND: step
TITLE: Expand (6.3) with the Taylor formula (5.6) at (R,-L) and take expectations
STATEMENT_SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
CONTRACT_ID: D.lem.6.1.expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; (L,R) ~ nu; t small so that (6.3) holds; eta as in (1.8)
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: 0 = -E[R]eps + E[L]delta-bar + (1/2)E[R(R-1)]eps^2 - E[LR] eps delta-bar + (1/2)E[L(L+1)] delta-bar^2 + E[r_{R,-L}(eps,delta-bar)] with E[L]=E[R]=0, E[R(R-1)]=sigma_R^2, E[L(L+1)]=sigma_L^2, E[LR]=rho sigma_L sigma_R; reduces (6.4) to E[r_{R,-L}(eps,delta-bar)] = o((abs(eps)+abs(delta-bar))^{2+eta})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.3, eq:5.6, eq:1.7, eq:1.9, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.3 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | apply the equation E[(1-eps)^R(1-delta-bar)^{-L}]=1
EDGE: eq:5.6 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | Taylor expansion of (1-u)^m(1-v)^n at (m,n)=(R,-L)
EDGE: eq:1.7 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | E[L]=E[R]=0 and the variances sigma_L^2, sigma_R^2
EDGE: eq:1.9 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | covariance rho sigma_L sigma_R
EDGE: eq:1.8 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | (2+eta)-moments of L, R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1. The proof of Lemma 6.1 is omitted ('very similar to the corresponding proofs in the LDP case'); S3 verified that the proof of Lemma 5.1 transfers verbatim with delta replaced by delta-bar (it uses only abs(G)<=1, abs(H)<=1, eq:6.2#nonvanishing and the moments). Not an edge to lem:5.1: the Lean job is one abstract lemma about two functions (S3 section 3 table), shared with Lemma 5.1; the LDP step nodes are the template.

NODE: lem:6.1#remainder
KIND: step
TITLE: The remainder is o(a^{2+eta}) in expectation (dominated convergence over atoms of nu)
STATEMENT_SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
CONTRACT_ID: D.lem.6.1.remainder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; a(t)=abs(eps(t))+abs(delta-bar(t)); eta in (0,1) as in (1.8)
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: E[r_{R,-L}(eps(t),delta-bar(t))] = o(a(t)^{2+eta}): on atoms (L,R) != (1,-1) abs(r) <= C (R-L)^{2+eta} a^{2+eta} (min of the quadratic and cubic bounds) and r/a^{2+eta} -> 0 pointwise, dominated by the (2+eta)-moments; the atom (1,-1) is analytic near 0 since G, H != 0 near 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.7, lem:A.1, eq:6.2#nonvanishing, eq:1.6, eq:1.8, ext:standard-dominated-convergence
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.7 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | integral formula and bound for the Taylor remainder r_{m,n}
EDGE: lem:A.1 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | continuity of eps, delta-bar at 0 (so a(t) -> 0)
EDGE: eq:6.2#nonvanishing | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | a(t) != 0 and (1-eps)^{-1}(1-delta-bar)^{-1} analytic near 0 for the atom (1,-1)
EDGE: eq:1.6 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | the atom (1,-1) of nu
EDGE: eq:1.8 | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | (2+eta)-moments dominate the remainder
EDGE: ext:standard-dominated-convergence | source/paper.txt#lem6.1-proof-omitted@L3580-L3581 | dominated convergence in the expectation over atoms
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (proof omitted; template lem:5.1#bound-A, lem:5.1#limit-A, lem:5.1#atom-complement, eq:5.8 with delta-bar in place of delta). |1-eps|=abs(G)<=1 and |1-delta-bar|=abs(H)<=1 on R.

NODE: lem:6.1
KIND: lemma
TITLE: Asymptotic relation (6.4) for eps and delta-bar
STATEMENT_SOURCE: source/paper.txt#lem6.1@L3582-L3587
PROOF_SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
CONTRACT_ID: D.lem.6.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; the equation (6.3) holds near 0; eta as in (1.8)
SOURCE_QUANTIFIERS: eta in (0,1) fixed; t -> 0
SOURCE_CONCLUSION: (sigma_R^2/2) eps(t)^2 - rho sigma_L sigma_R eps(t) delta-bar(t) + (sigma_L^2/2) delta-bar(t)^2 = o((abs(eps(t))+abs(delta-bar(t)))^{2+eta}) as t -> 0 (6.4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#expansion, lem:6.1#remainder
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1#expansion | source/paper.txt#lem6.1@L3582-L3587 | expansion and expectation reduce (6.4) to the remainder estimate
EDGE: lem:6.1#remainder | source/paper.txt#lem6.1@L3582-L3587 | remainder estimate completes the proof
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: PDF p.57 prints delta-bar in (6.4). Proof omitted by the paper (the gap is recorded on the two step nodes, S3 G1).

NODE: prop:6.2#bounded
KIND: step
TITLE: The ratio eps/delta-bar is bounded along sequences t_n -> 0
STATEMENT_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2.bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; zeta(t)=eps(t)/delta-bar(t) on (0,r)
SOURCE_QUANTIFIERS: t_n down to 0
SOURCE_CONCLUSION: (eps(t_n)/delta-bar(t_n)) is bounded (otherwise (6.4) divided by delta-bar^2 contradicts the lower bound on the quadratic form)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | the quadratic relation (6.4) controls the ratio
EDGE: eq:6.2#nonvanishing | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | delta-bar(t) != 0 so the ratio is defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (template prop:5.2#bounded with delta-bar).

NODE: prop:6.2#limit-roots
KIND: step
TITLE: Subsequential limits of eps/delta-bar are roots of the quadratic
STATEMENT_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2.limit-roots
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; zeta_{n_k} -> mu along a subsequence
SOURCE_QUANTIFIERS: subsequences
SOURCE_CONCLUSION: q(mu)=0 where q(lambda)=(sigma_R^2/2)lambda^2-rho sigma_L sigma_R lambda+sigma_L^2/2, so mu in {lambda_+,lambda_-}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1, prop:6.2#bounded, eq:5.9, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | divide (6.4) by delta-bar^2 and pass to the limit
EDGE: prop:6.2#bounded | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | the ratio stays bounded so limits exist along subsequences
EDGE: eq:5.9 | source/paper.txt#prop6.2-proof-omitted@L3589-L3600 | the two roots lambda_pm of q
EDGE: lem:A.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | (abs(eps)+abs(delta-bar))^eta -> 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (template prop:5.2#limit-roots). Prop 6.2 restates the display eq:5.9 verbatim; the node eq:5.9 (slice C) is reused.

NODE: prop:6.2#select-root
KIND: step
TITLE: eps/delta-bar has a limit lambda in {lambda_+,lambda_-} as t down to 0
STATEMENT_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2.select-root
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; zeta(t)=eps(t)/delta-bar(t) continuous on (0,r)
SOURCE_QUANTIFIERS: t down to 0
SOURCE_CONCLUSION: exists lambda in {lambda_+,lambda_-} with zeta(t) -> lambda as t down to 0 (disjoint balls around lambda_pm, continuity and connectedness of zeta((0,r')))
CONSTANT_SCOPE: one choice of lambda for t down to 0 (and then conj(lambda) for t up to 0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:6.2#bounded, prop:6.2#limit-roots, eq:6.2#nonvanishing, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:6.2#bounded | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | boundedness near 0
EDGE: prop:6.2#limit-roots | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | all subsequential limits lie in {lambda_+,lambda_-}
EDGE: eq:6.2#nonvanishing | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | zeta defined and continuous on (0,r)
EDGE: lem:A.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | continuity of eps, delta-bar on (0,r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (template prop:5.2#select-root). The existential lambda is pinned to lambda_+ in rem:6.4.

NODE: prop:6.2#error-arg-modulus
KIND: step
TITLE: Error term (6.5), argument (6.6) and modulus (6.7) as t down to 0
STATEMENT_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2.error-arg-modulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; lambda as selected; lambda' the other root; rho in (-1,0) so Im lambda != 0
SOURCE_QUANTIFIERS: t down to 0
SOURCE_CONCLUSION: eps(t)/delta-bar(t)=lambda+o(a(t)^eta); arg(eps/delta-bar)=arg(lambda)+o(a(t)^eta); abs(eps)/abs(delta-bar)=sigma_L/sigma_R+o(a(t)^eta), a(t)=abs(eps)+abs(delta-bar)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1, prop:6.2#select-root, eq:5.9, eq:1.9, eq:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | abs(zeta-lambda)=(2/sigma_R^2) abs(q(zeta))/abs(zeta-lambda')=o(a^eta) from (6.4)
EDGE: prop:6.2#select-root | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | zeta -> lambda
EDGE: eq:5.9 | source/paper.txt#prop6.2-proof-omitted@L3589-L3600 | lambda_pm=(sigma_L/sigma_R)e^{i theta_pm}; modulus sigma_L/sigma_R; Im lambda != 0 so arg is smooth at lambda
EDGE: eq:1.9 | source/paper.txt#prop6.2-proof-omitted@L3589-L3600 | rho in (-1,0): non-real roots
EDGE: eq:3.2 | source/paper.txt#prop6.2@L3609-L3614 | principal argument (3.2) is continuous (indeed smooth) at lambda, which is off the cut, turning (6.5) into (6.6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (template prop:5.2#error-5.10, #arg-5.11, #modulus-5.12).

NODE: prop:6.2#negative-t
KIND: step
TITLE: The case t up to 0 by complex conjugation
STATEMENT_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2.negative-t
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; g, h real so eps(-t)=conj(eps(t)) and delta-bar(-t)=conj(delta-bar(t))
SOURCE_QUANTIFIERS: t up to 0
SOURCE_CONCLUSION: eps(-t)/delta-bar(-t)=conj(eps(t)/delta-bar(t)); hence the second lines of (6.5) (conj(lambda)) and (6.6) (-arg(lambda)); (6.7) is even in t
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.2, prop:6.2#error-arg-modulus
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.2 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | real coefficients of G and of conj(H) give the conjugation symmetries
EDGE: prop:6.2#error-arg-modulus | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | first lines transported to t up to 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G1 (template prop:5.2#negative-t).

NODE: prop:6.2
KIND: proposition
TITLE: Limit of eps/delta-bar: lambda in {lambda_+,lambda_-}
STATEMENT_SOURCE: source/paper.txt#prop6.2@L3589-L3617
PROOF_SOURCE: source/paper.txt#prop6.2-proof-omitted@L3580-L3581
CONTRACT_ID: D.prop.6.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; rho in (-1,0) as in (1.9); eta as in (1.8); lambda_pm=(sigma_L/sigma_R)(rho +- i sqrt(1-rho^2))=(sigma_L/sigma_R)e^{i theta_pm}, theta_pm=+-arccos(rho) in (-pi,-pi/2) union (pi/2,pi)
SOURCE_QUANTIFIERS: exists lambda in {lambda_+,lambda_-} (one choice for both lines); t -> 0
SOURCE_CONCLUSION: eps(t)/delta-bar(t)=lambda+o((abs(eps)+abs(delta-bar))^eta) as t down to 0 and =conj(lambda)+o(...) as t up to 0 (6.5); arg(eps/delta-bar)=arg(lambda)+o(...) as t down to 0, =-arg(lambda)+o(...) as t up to 0 (6.6); abs(eps)/abs(delta-bar)=sigma_L/sigma_R+o(...) as t->0 (6.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.9, prop:6.2#bounded, prop:6.2#limit-roots, prop:6.2#select-root, prop:6.2#error-arg-modulus, prop:6.2#negative-t
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.9 | source/paper.txt#prop6.2@L3589-L3600 | definition of lambda_pm and theta_pm (identical display in Prop 5.2)
EDGE: prop:6.2#bounded | source/paper.txt#prop6.2@L3601-L3617 | boundedness of the ratio
EDGE: prop:6.2#limit-roots | source/paper.txt#prop6.2@L3601-L3617 | limits are roots
EDGE: prop:6.2#select-root | source/paper.txt#prop6.2@L3601-L3617 | choice of lambda
EDGE: prop:6.2#error-arg-modulus | source/paper.txt#prop6.2@L3601-L3617 | (6.5)-(6.7) for t down to 0
EDGE: prop:6.2#negative-t | source/paper.txt#prop6.2@L3601-L3617 | t up to 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: PDF p.57 prints delta-bar and conj(lambda) in (6.5). Displays (6.5)-(6.7) are the conclusion. Proof omitted by the paper (the gap is recorded on the five step nodes, S3 G1). Remark: the paper writes lambda_pm with sqrt(1-rho^2) (the transcript's radical is intact here).

NODE: lem:6.3#cut-vertices
KIND: step
TITLE: Infinitely many cut vertices: X(k)<0 and Y(j)<0 for infinitely many k, j
STATEMENT_SOURCE: source/paper.txt#lem6.3-cut-vertices@L3629-L3635
PROOF_SOURCE: source/paper.txt#lem6.3-cut-vertices@L3629-L3635
CONTRACT_ID: D.lem.6.3.cut-vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X, Y Busemann functions of Props 1.5, 4.2; x_0=y_0; x_k, k>=1, boundary vertices of M_{0,inf} east of lambda_0
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: a.s. there are infinitely many k>=1 with X(k)<0 and infinitely many j>=1 with Y(j)<0 (common vertices of the leftmost directed path from x_0 and the rightmost directed path from x_1; XDP is additive through such a cut vertex, so X(k)=-XDP(x_0,x_k)<=-1); hence X(k) does not tend to infinity (nor Y(j))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-prop3.3, ext:bgw26a-prop4.1, prop:1.5, prop:4.2.exists_y, def:1.4#xk
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-prop3.3 | source/paper.txt#lem6.3-cut-vertices@L3629-L3632 | [BGW26a, Prop 3.3]: the leftmost path from x_0 and the rightmost path from x_1 share infinitely many vertices
EDGE: ext:bgw26a-prop4.1 | source/paper.txt#lem6.3-cut-vertices@L3629-L3632 | identification of the quadrant map with the region between beta_0^V and lambda_0 u beta_0^R
EDGE: prop:1.5 | source/paper.txt#lem6.3-cut-vertices@L3632-L3634 | description of X through XDP differences along admissible sequences
EDGE: prop:4.2.exists_y | source/paper.txt#lem6.3-cut-vertices@L3636-L3637 | same argument for Y (y_0=x_0, y_j a common vertex)
EDGE: def:1.4#xk | source/paper.txt#lem6.3-cut-vertices@L3630-L3632 | boundary vertices x_k with outgoing edge
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 P2/P3/G2. The paper's sentence 'the SDP geodesic from x_k to infinity must be a subset of the SDP geodesic from x_0' is not literally meaningful (geodesics are not unique) and [BGW26a, Prop 3.3] alone is about the quadrant map; what is needed is Prop 3.3 + Prop 4.1 and additivity of XDP through a cut vertex, and that the cut vertices form an admissible sequence for (1.12). Modeled by its inputs.

NODE: lem:6.3#mean-nonpositive
KIND: step
TITLE: E[X(1)-X(0)] <= 0 and E[Y(1)-Y(0)] <= 0 (law of large numbers with possibly infinite mean)
STATEMENT_SOURCE: source/paper.txt#lem6.3-slln@L3628-L3637
PROOF_SOURCE: source/paper.txt#lem6.3-slln@L3628-L3637
CONTRACT_ID: D.lem.6.3.mean-nonpositive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X=X(1)-X(0) ~ g and Y=Y(1)-Y(0) ~ h with X>=-1, Y>=-1; the walks X(k)=sum of i.i.d. increments of law g for k>=0, Y likewise
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X] in (-1,+infinity] is either finite or +infinity; if E[X] in (0,+infinity] the strong law gives X(k)->+infinity a.s., contradicting that X(k)<0 infinitely often; hence E[X]<=0, in particular finite; same for Y
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3#cut-vertices, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, ext:standard-slln
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3#cut-vertices | source/paper.txt#lem6.3-slln@L3633-L3637 | X(k)<0 infinitely often
EDGE: prop:1.7.i | source/paper.txt#lem6.3-slln@L3633-L3637 | independent increments of X on k>=1
EDGE: prop:1.7.ii | source/paper.txt#lem6.3-slln@L3633-L3637 | identically distributed increments of X on k>=1
EDGE: prop:1.7.iii | source/paper.txt#lem6.3-slln@L3628-L3629 | X>=-1 so the expectation is finite or +infinity
EDGE: prop:4.2.i | source/paper.txt#lem6.3-slln@L3636-L3637 | independent increments of Y
EDGE: prop:4.2.ii | source/paper.txt#lem6.3-slln@L3636-L3637 | identically distributed increments of Y
EDGE: prop:4.2.iii | source/paper.txt#lem6.3-slln@L3628-L3629 | Y>=-1
EDGE: ext:standard-slln | source/paper.txt#lem6.3-slln@L3634-L3636 | law of large numbers (incl. the infinite-mean case for variables bounded below)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G3. Mathlib-style SLLN needs integrability; the infinite-mean case (X>=-1, E X=+infinity) needs truncation, which the paper does not spell out ('the law of large numbers would contradict').

NODE: lem:6.3#char-fn-taylor
KIND: step
TITLE: G(t)=1+iat+o(t), eps(t)=-iat+o(t), delta-bar(t)=ibt+o(t) with a=E[X], b=E[Y]
STATEMENT_SOURCE: source/paper.txt#lem6.3-taylor@L3638-L3643
PROOF_SOURCE: source/paper.txt#lem6.3-taylor@L3638-L3643
CONTRACT_ID: D.lem.6.3.char-fn-taylor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; a:=E[X], b:=E[Y] finite (E[X]<=0 and X>=-1)
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: G(t)=1+iat+o(t) ([Dur19, Thm 3.3.18]); eps(t)=1-G(t)=-iat+o(t); delta-bar(t)=1-H(-t)=ibt+o(t)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3#mean-nonpositive, ext:dur19-thm3.3.18, eq:6.2, eq:6.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3#mean-nonpositive | source/paper.txt#lem6.3-taylor@L3638-L3641 | E[X], E[Y] finite (E abs(X)<=2 since X>=-1 and E[X]<=0)
EDGE: ext:dur19-thm3.3.18 | source/paper.txt#lem6.3-taylor@L3641-L3643 | expansion of a characteristic function with finite mean
EDGE: eq:6.2 | source/paper.txt#lem6.3-taylor@L3641-L3643 | definitions of eps and delta-bar (delta-bar(t)=1-H(-t))
EDGE: eq:6.1 | source/paper.txt#lem6.3-taylor@L3641-L3643 | G, H are the characteristic functions of g, h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cites [Dur19, Theorem 3.3.18]. G4 of S3: finiteness of E abs(X) follows from E[X]<=0 and X>=-1. Uses the bar convention delta-bar(t)=1-H(-t) (S3 G4).

NODE: lem:6.3#case-split
KIND: step
TITLE: Cases a,b zero or non-zero all contradict (6.5)
STATEMENT_SOURCE: source/paper.txt#lem6.3-cases@L3644-L3664
PROOF_SOURCE: source/paper.txt#lem6.3-cases@L3644-L3664
CONTRACT_ID: D.lem.6.3.case-split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; a=E[X], b=E[Y] with eps=-iat+o(t), delta-bar=ibt+o(t); lambda non-real, finite, non-zero
SOURCE_QUANTIFIERS: case split: (a,b) both non-zero / a=0,b!=0 / a!=0,b=0
SOURCE_CONCLUSION: a!=0,b!=0: eps/delta-bar -> -a/b real; a=0,b!=0: eps/delta-bar -> 0; a!=0,b=0: abs(eps/delta-bar) -> infinity (delta-bar != 0 near 0); each contradicts (6.5); hence a=b=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3#char-fn-taylor, prop:6.2, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3#char-fn-taylor | source/paper.txt#lem6.3-cases@L3644-L3664 | first-order expansions of eps and delta-bar
EDGE: prop:6.2 | source/paper.txt#lem6.3-cases@L3644-L3664 | the limit lambda in (6.5) is finite, non-zero and non-real
EDGE: eq:6.2#nonvanishing | source/paper.txt#lem6.3-cases@L3657-L3664 | delta-bar(t) != 0 for small t != 0, so the ratio is defined when b=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split (threshold: case split).

NODE: lem:6.3
KIND: lemma
TITLE: Zero means: E[X(1)-X(0)]=0 and E[Y(1)-Y(0)]=0
STATEMENT_SOURCE: source/paper.txt#lem6.3@L3622-L3622
PROOF_SOURCE: source/paper.txt#lem6.3-proof@L3628-L3664
CONTRACT_ID: D.lem.6.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X, Y the Busemann functions of Props 1.5 and 4.2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X(1)-X(0)]=0 and E[Y(1)-Y(0)]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3#mean-nonpositive, lem:6.3#case-split
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3#mean-nonpositive | source/paper.txt#lem6.3-proof@L3628-L3637 | first half: E[X]<=0, E[Y]<=0
EDGE: lem:6.3#case-split | source/paper.txt#lem6.3-proof@L3638-L3664 | second half: a=b=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement of the frozen root thm:1.9.vb_centered covers E[X(1)-X(0)]=0 (the Lean statement adds integrability); this lemma also gives E[Y(1)-Y(0)]=0 which is used throughout section 6.

NODE: rem:6.4#arg-ranges
KIND: step
TITLE: arg(eps(t)) in [0,pi/2] and arg(delta-bar(t)) in [-pi/2,0] for t in (0,pi)
STATEMENT_SOURCE: source/paper.txt#rem6.4@L3667-L3669
PROOF_SOURCE: source/paper.txt#rem6.4@L3667-L3669
CONTRACT_ID: D.rem.6.4.arg-ranges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; E[X]=E[Y]=0 (Lemma 6.3), X>=-1, Y>=-1; t in (0,pi)
SOURCE_QUANTIFIERS: t in (0,pi)
SOURCE_CONCLUSION: Re eps(t)>=0 and Im eps(t)>=0, so arg(eps(t)) in [0,pi/2]; delta(t)=conj(delta-bar(t)) has the same property for Y, so arg(delta-bar(t)) in [-pi/2,0]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3, lem:A.6, prop:1.7.iii, prop:4.2.iii, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3 | source/paper.txt#rem6.4@L3667-L3668 | E[X]=E[Y]=0, hypothesis of Lemma A.6
EDGE: lem:A.6 | source/paper.txt#rem6.4@L3667-L3668 | Re eps>=0 and Im eps>=0 on (0,pi) for centered X>=-1
EDGE: prop:1.7.iii | source/paper.txt#rem6.4@L3667-L3668 | X>=-1
EDGE: prop:4.2.iii | source/paper.txt#rem6.4@L3667-L3668 | Y>=-1
EDGE: eq:6.2#nonvanishing | source/paper.txt#rem6.4@L3667-L3668 | arg defined only where eps, delta-bar != 0 (small t)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 P1. The paper states it for all t in (0,pi), but Lemma A.6 gives only the closed first quadrant and the argument needs eps(t), delta-bar(t) != 0; Lemma A.3 gives this only outside (2 pi/d)Z. Unique repair: restrict to t in (0,r) (all that is used) or prove Re eps(t)>0 (Re eps=0 would force e^{itX}=1 a.s.).

NODE: rem:6.4
KIND: claim
TITLE: Remark 6.4: arg(eps/delta-bar) in [0,pi], hence lambda=lambda_+ and theta in (pi/2,pi)
STATEMENT_SOURCE: source/paper.txt#rem6.4@L3667-L3675
PROOF_SOURCE: source/paper.txt#rem6.4@L3667-L3675
CONTRACT_ID: D.rem.6.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Lemma 6.3 and Lemma A.6; Prop 6.2
SOURCE_QUANTIFIERS: t in (0,pi)
SOURCE_CONCLUSION: arg(eps(t)) in [0,pi/2] and arg(delta-bar(t)) in [-pi/2,0] for all t in (0,pi), hence arg(eps(t)/delta-bar(t)) in [0,pi] (6.8); so the only admissible solution in Prop 6.2 is lambda=lambda_+, theta=arg(lambda_+)=arccos(rho) in (pi/2,pi)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:6.4#arg-ranges, prop:6.2, eq:5.9
ROUTES: -
ROUTE_FOR: -
EDGE: rem:6.4#arg-ranges | source/paper.txt#rem6.4@L3667-L3672 | argument ranges give (6.8)
EDGE: prop:6.2 | source/paper.txt#rem6.4@L3672-L3675 | (6.6): arg lambda is the limit of arg(eps/delta-bar), forced into [0,pi] so lambda != lambda_-
EDGE: eq:5.9 | source/paper.txt#rem6.4@L3672-L3675 | theta_pm=+-arccos(rho) with theta_+ in (pi/2,pi)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 6.4 is NOT excluded (R2 'unless a proof uses it'): the proof of Prop 2.3 (L4156) recalls 'lambda=lambda_+ and theta=arccos(rho)' from Prop 6.2 and Remark 6.4, and T1 (6.20) is defined with theta=theta_+. Display (6.8) is the conclusion.

NODE: eq:6.9
KIND: claim
TITLE: Extension of G,H to the closed upper half-plane; eps(z)=1-G(z), delta(z)=1-H(z)
STATEMENT_SOURCE: source/paper.txt#eq6.9@L3677-L3700
PROOF_SOURCE: source/paper.txt#eq6.9@L3694-L3698
CONTRACT_ID: D.eq.6.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; g, h supported on Z>=-1
SOURCE_QUANTIFIERS: z in the closed upper half-plane
SOURCE_CONCLUSION: G(z)=sum_{k>=-1} g(k)e^{ikz} and H(z)=sum_{k>=-1} h(k)e^{ikz} are holomorphic on the open upper half-plane and continuous on its closure (Lemma A.1 with any xi_0>0); eps(z):=1-G(z), delta(z):=1-H(z) (6.9); delta(t)=conj(delta-bar(t)) for real t; Psi(y)=G(iy)=1-eps(iy), Phi(y)=H(iy)=1-delta(iy)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, eq:6.1, eq:6.2, def:laplacePsi, def:laplacePhi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#eq6.9@L3694-L3698 | Lemma A.1 with any xi_0>0 since g, h live on Z>=-1; dictionary q=g, q=h
EDGE: eq:6.1 | source/paper.txt#eq6.9@L3677-L3688 | G, H as sums over k>=-1
EDGE: eq:6.2 | source/paper.txt#eq6.9@L3698-L3698 | delta(t)=conj(delta-bar(t))
EDGE: def:laplacePsi | source/paper.txt#eq6.9@L3906-L3908 | Psi(y)=G(iy)=1-eps(iy) (2.5), (6.9)
EDGE: def:laplacePhi | source/paper.txt#eq6.9@L3906-L3908 | Phi(y)=H(iy)=1-delta(iy) (2.5), (6.9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: L3698 prints 'delta(t) = delta(t)' for what is delta(t)=conj(delta-bar(t)) in the PDF (p.59).

NODE: eq:6.10#route-paper
KIND: route
TITLE: Choice of logarithms via abstract holomorphic logarithms (Lemma A.8), paper route
STATEMENT_SOURCE: source/paper.txt#eq6.10@L3700-L3724
PROOF_SOURCE: source/paper.txt#eq6.10@L3712-L3724
CONTRACT_ID: D.eq.6.10.route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0>0 shrunk; D^o={z in H+: 0<abs(z)<r0}; eps, delta as in (6.9); E[X]=E[Y]=0; supports not singletons
SOURCE_QUANTIFIERS: exists r0>0 (AUTO-4)
SOURCE_CONCLUSION: holomorphic Leps, Ldelta on D^o with e^{Leps}=eps and e^{Ldelta}=delta; Lzeta_p:=Leps+Ldelta (6.10), Lzeta_r:=Leps-Ldelta (6.11); in particular eps, delta are non-zero on D^o
CONSTANT_SCOPE: r0 depends only on g, h (radius of Lemma A.8 for eps and for delta)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8, eq:6.9, lem:6.3, prop:1.7.iii, prop:1.7.iv, prop:4.2.iii, prop:4.2.iv
ROUTES: -
ROUTE_FOR: eq:6.10
EDGE: lem:A.8 | source/paper.txt#eq6.10@L3712-L3716 | Lemma A.8 gives the holomorphic logarithms of eps and of delta on a half-disc (applied to q=g and q=h)
EDGE: eq:6.9 | source/paper.txt#eq6.10@L3712-L3716 | eps, delta as in (6.9)
EDGE: lem:6.3 | source/paper.txt#eq6.10@L3712-L3716 | E[X]=E[Y]=0, hypothesis of Lemma A.8
EDGE: prop:1.7.iii | source/paper.txt#eq6.10@L3696-L3697 | X>=-1, the exponential-moment hypothesis of Lemma A.8 holds
EDGE: prop:1.7.iv | source/paper.txt#eq6.10@L3712-L3716 | X non-constant, hypothesis of Lemma A.8
EDGE: prop:4.2.iii | source/paper.txt#eq6.10@L3696-L3697 | Y>=-1
EDGE: prop:4.2.iv | source/paper.txt#eq6.10@L3712-L3716 | Y non-constant
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route (abstract logarithms; the paper's text 'we will resolve this issue by working with abstract versions of the logarithms'). The S3 observation: Lemma A.8's L_eps is itself explicit (2 Log z + L_phi + Log M(e^{iz})).

NODE: eq:6.10#route-explicit
KIND: route
TITLE: Choice of logarithms via the explicit branch L_eps = 2 Log z + Log(eps/z^2) (AUTO-6)
STATEMENT_SOURCE: source/paper.txt#eq6.10@L3700-L3724
PROOF_SOURCE: source/paper.txt#eq6.10@L3712-L3724
CONTRACT_ID: D.eq.6.10.route-explicit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; same data as the paper route
SOURCE_QUANTIFIERS: exists r0>0
SOURCE_CONCLUSION: same conclusion as eq:6.10: holomorphic Leps:=2 Log z+Log(eps(z)/z^2), Ldelta likewise, with e^{Leps}=eps, e^{Ldelta}=delta on D^o, extending continuously to D^+; Lzeta_p, Lzeta_r as in (6.10)-(6.11); Leps differs from the Lemma A.8 logarithm by a constant in 2 pi i Z, so the bounds (A.10) persist
CONSTANT_SCOPE: r0 depends only on g, h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#epsilon-formula, lem:A.8#M-region, lem:A.8#lower-bound, lem:A.8#upper-bound, lem:A.3, lem:A.4, lem:A.1, eq:6.9, lem:6.3, prop:1.7.iii, prop:1.7.iv, prop:4.2.iii, prop:4.2.iv, eq:3.3
ROUTES: -
ROUTE_FOR: eq:6.10
EDGE: lem:A.8#epsilon-formula | source/paper.txt#eq6.10@L3712-L3716 | eps(z)=4 sin^2(z/2) M(e^{iz}), so eps/z^2=(sin(z/2)/(z/2))^2 M(e^{iz})
EDGE: lem:A.8#M-region | source/paper.txt#eq6.10@L3712-L3716 | Re M>=c>0 so abs(arg(eps/z^2))<=pi/2+o(1) in the interior
EDGE: lem:A.8#lower-bound | source/paper.txt#eq6.10@L3712-L3724 | eps != 0 on D^o, lower bound (A.20)
EDGE: lem:A.8#upper-bound | source/paper.txt#eq6.10@L3712-L3724 | upper bound (A.21)
EDGE: lem:A.3 | source/paper.txt#eq6.10@L3712-L3716 | eps(t) != 0 on the real axis near 0
EDGE: lem:A.4 | source/paper.txt#eq6.10@L3712-L3716 | Re eps(t)>=0 on the real axis; with eps(t) != 0 and Re eps(t)=0 impossible (it would force eps(t)=0), so eps(t)/t^2 is in the open right half-plane
EDGE: lem:A.1 | source/paper.txt#eq6.10@L3712-L3716 | continuity of eps on the closed half-disc extends the sector bound to the real axis
EDGE: eq:6.9 | source/paper.txt#eq6.10@L3712-L3716 | eps, delta as in (6.9)
EDGE: lem:6.3 | source/paper.txt#eq6.10@L3712-L3716 | E[X]=E[Y]=0 (hypothesis of the A.8 factorization)
EDGE: prop:1.7.iii | source/paper.txt#eq6.10@L3696-L3697 | X>=-1
EDGE: prop:1.7.iv | source/paper.txt#eq6.10@L3712-L3716 | X non-constant
EDGE: prop:4.2.iii | source/paper.txt#eq6.10@L3696-L3697 | Y>=-1
EDGE: prop:4.2.iv | source/paper.txt#eq6.10@L3712-L3716 | Y non-constant
EDGE: eq:3.3 | source/paper.txt#eq6.10@L3712-L3716 | principal Log
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 (ERRATA; S3 section 2 'Explicit branch', Q2/P6): re-route that keeps the statements of Prop 2.3 and Thm 1.9; modeled by its top-level inputs only. Not in the source. Must be taken together with lem:6.5#route-explicit and prop:2.3#m-minus-n#route-explicit (they use the same branch).

NODE: eq:6.10
KIND: display
TITLE: Choice of logarithms Leps, Ldelta on D^o; Lzeta_p=Leps+Ldelta, Lzeta_r=Leps-Ldelta
STATEMENT_SOURCE: source/paper.txt#eq6.10@L3700-L3724
PROOF_SOURCE: -
CONTRACT_ID: D.eq.6.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0>0 (shrunk, AUTO-4); D^o={z in H+: 0<abs(z)<r0}; eps, delta as in (6.9)
SOURCE_QUANTIFIERS: exists r0>0
SOURCE_CONCLUSION: holomorphic logarithms Leps, Ldelta of eps, delta on D^o: e^{Leps(z)}=eps(z), e^{Ldelta(z)}=delta(z) for z in D^o; Lzeta_p(z):=Leps(z)+Ldelta(z) (6.10), Lzeta_r(z):=Leps(z)-Ldelta(z) (6.11), so e^{Lzeta_p}=zeta_p=eps delta and e^{Lzeta_r}=zeta_r=eps/delta on D^o; eps, delta non-zero on D^o
CONSTANT_SCOPE: r0 depends only on g, h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.9
ROUTES: eq:6.10#route-paper, eq:6.10#route-explicit
ROUTE_FOR: -
EDGE: eq:6.9 | source/paper.txt#eq6.10@L3700-L3724 | eps, delta are holomorphic on the half-disc
EDGE: eq:6.10#route-paper | source/paper.txt#eq6.10@L3700-L3724 | alternative route: route-paper
EDGE: eq:6.10#route-explicit | source/paper.txt#eq6.10@L3700-L3724 | alternative route: route-explicit
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6: two routes (paper abstract logarithms; explicit branch). Consumers (Lemma 6.6, T1, T2, Props 6.8, 6.9) that use the bounds (A.10) of Lemma A.8 cite lem:A.8 directly, as the paper does. For the explicit branch the transfer of (A.10) holds because any two holomorphic logarithms of eps on the simply connected D^o differ by a constant in 2 pi i Z (affecting only Im, not Re L, and shifting Im by a fixed constant); this transfer is recorded in the consumers' EDGE text for lem:A.8 and must be discharged on the Lean side as a lemma on logarithm uniqueness up to 2 pi i Z (abstract-logarithm infrastructure).

NODE: lem:6.5#arg-bookkeeping
KIND: step
TITLE: zeta_p never vanishes on D^+ and arg(zeta_p(t))=theta+o(a^eta) (t>0), =-theta+o(a^eta) (t<0)
STATEMENT_SOURCE: source/paper.txt#lem6.5-proof@L3745-L3785
PROOF_SOURCE: source/paper.txt#lem6.5-proof@L3745-L3785
CONTRACT_ID: D.lem.6.5.arg-bookkeeping
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; zeta_p=eps delta continuous on D^+; theta=arg(lambda) in (-pi,-pi/2) union (pi/2,pi); a(t):=abs(eps(t))+abs(delta-bar(t)); r0 shrunk
SOURCE_QUANTIFIERS: exists r0>0 (AUTO-4)
SOURCE_CONCLUSION: after shrinking r0, zeta_p(z) != 0 on D^+; arg(zeta_p(t)) = arg(eps(t)/delta-bar(t)) mod 2 pi (delta(t)=conj(delta-bar(t))); arg(eps/delta-bar) stays in a small interval around theta, so arg(zeta_p(t))=theta+o(a(t)^eta) (6.12) for t>0 and =-theta+o(a(t)^eta) (6.13) for -r0<t<0
CONSTANT_SCOPE: r0 <= min(radii of Lemma A.8 for eps and delta, 2 pi/d_G, 2 pi/d_H)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.9, eq:6.10, lem:A.1, lem:A.3, prop:6.2, eq:6.2, eq:3.2, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.9 | source/paper.txt#lem6.5-proof@L3745-L3750 | zeta_p=eps delta continuous on D^+ (Lemma A.1)
EDGE: eq:6.10 | source/paper.txt#lem6.5-proof@L3745-L3751 | eps, delta non-zero on D^o
EDGE: lem:A.1 | source/paper.txt#lem6.5-proof@L3745-L3747 | continuity on D^+
EDGE: lem:A.3 | source/paper.txt#lem6.5-proof@L3747-L3751 | non-vanishing on the real axis after shrinking r0
EDGE: prop:6.2 | source/paper.txt#lem6.5-proof@L3752-L3763 | arg(eps/delta-bar) is close to theta=arg(lambda)
EDGE: eq:6.2 | source/paper.txt#lem6.5-proof@L3752-L3757 | delta(t)=conj(delta-bar(t)), so arg(delta)=-arg(delta-bar)
EDGE: eq:3.2 | source/paper.txt#lem6.5-proof@L3752-L3763 | principal argument; theta not on the cut so arg is continuous at lambda
EDGE: eq:6.2#nonvanishing | source/paper.txt#lem6.5-proof@L3745-L3751 | eps(t), delta-bar(t) != 0 on (-r,r)\{0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 P5/G14/T1: interior non-vanishing of eps, delta on D^o is (A.20) of Lemma A.8 (not Lemma A.3, which controls only the real axis); r0 must be shrunk below the A.8 radii and 2 pi/d. 'arg(zeta_p(t)) == arg(eps(t)) + arg(delta(t)) == arg(eps(t)) - arg(delta-bar(t))' needs the bar (E-4).

NODE: lem:6.5#sector-neighbourhood
KIND: step
TITLE: Construction: sectors S'_+, S_+ and the neighbourhood U_s with zeta_p(U_s) in S_+, U_s^o connected
STATEMENT_SOURCE: source/paper.txt#lem6.5-step1@L3796-L3816
PROOF_SOURCE: source/paper.txt#lem6.5-step1@L3796-L3816
CONTRACT_ID: D.lem.6.5.sector-neighbourhood
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; c>0 with (theta-c,theta+c) in (-pi,pi); 0<s<r0/2; zeta_p continuous on D^+; arg(zeta_p(t)) within c/2 of theta for t in (0,r0) (6.14)
SOURCE_QUANTIFIERS: c, then s, then xi in (0,s/2) chosen
SOURCE_CONCLUSION: S'_+:={rho e^{i phi}: phi in (theta-c/2,theta+c/2)} in S_+:={...phi in (theta-c,theta+c)} in C\(-inf,0]; zeta_p([s,r0-s]) in S'_+ and compactness give xi in (0,s/2) with U_s:={z in D^+: dist(z,[s,r0-s])<xi}, zeta_p(U_s) in S_+ (6.15); U_s^o=U_s cap H+ is connected
CONSTANT_SCOPE: xi depends on s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#arg-bookkeeping, eq:6.9, eq:3.2, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#lem6.5-step1@L3796-L3812 | (6.12) gives (6.14) after shrinking r0
EDGE: eq:6.9 | source/paper.txt#lem6.5-step1@L3808-L3816 | continuity of zeta_p on D^+ and compactness of [s,r0-s]
EDGE: eq:3.2 | source/paper.txt#lem6.5-step1@L3797-L3808 | principal arg; sectors lie in the slit plane
EDGE: eq:3.3 | source/paper.txt#lem6.5-step1@L3808-L3816 | Log continuous on the sector
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (threshold). Connectedness of U_s^o: intersection of a convex neighbourhood of a segment with H+ and the disc (S3 section 2, fact 3). Figure 8 excluded (illustration).

NODE: lem:6.5#integer-constant
KIND: step
TITLE: Lzeta_p = Log(zeta_p)+2 pi i n_s on U_s^o, extension to U_s and (6.17)
STATEMENT_SOURCE: source/paper.txt#lem6.5-step1@L3817-L3844
PROOF_SOURCE: source/paper.txt#lem6.5-step1@L3817-L3844
CONTRACT_ID: D.lem.6.5.integer-constant
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; U_s^o connected; zeta_p(U_s) in S_+; Lzeta_p holomorphic with e^{Lzeta_p}=zeta_p on D^o
SOURCE_QUANTIFIERS: exists n_s in Z
SOURCE_CONCLUSION: Lzeta_p-Log(zeta_p) is holomorphic with exponential 1, hence in 2 pi i Z, hence constant 2 pi i n_s on the connected U_s^o (6.16); Log(zeta_p) is continuous on U_s so Lzeta_p extends continuously to U_s and Im Lzeta_p(t)=arg(zeta_p(t))+2 pi n_s for t in [s,r0-s] (6.17)
CONSTANT_SCOPE: n_s depends on s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#sector-neighbourhood, eq:6.10, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5#sector-neighbourhood | source/paper.txt#lem6.5-step1@L3817-L3825 | zeta_p(U_s) in S_+ so Log(zeta_p) is holomorphic on U_s^o
EDGE: eq:6.10 | source/paper.txt#lem6.5-step1@L3826-L3844 | e^{Lzeta_p}=zeta_p on D^o
EDGE: eq:3.3 | source/paper.txt#lem6.5-step1@L3817-L3844 | principal Log, continuous on S_+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Complex-analytic step (logarithm branch bookkeeping).

NODE: lem:6.5#independence-of-s
KIND: step
TITLE: n_s independent of s; Lzeta_p extends continuously to (0,r0) with (6.18)
STATEMENT_SOURCE: source/paper.txt#lem6.5-step1@L3845-L3859
PROOF_SOURCE: source/paper.txt#lem6.5-step1@L3845-L3859
CONTRACT_ID: D.lem.6.5.independence-of-s
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; 0<s'<s<r0/2; (6.17) holds for each s
SOURCE_QUANTIFIERS: exists n in Z
SOURCE_CONCLUSION: [s,r0-s] in [s',r0-s'] and both formulas (6.17) hold on [s,r0-s], so n_{s'}=n_s=:n; the union of the [s,r0-s] is (0,r0), so Lzeta_p extends continuously to (0,r0) with Im Lzeta_p(t)=arg(zeta_p(t))+2 pi n (6.18); with (6.12): Im Lzeta_p(t)=theta+2 pi n+o(a(t)^eta) as t down to 0
CONSTANT_SCOPE: n independent of s and t
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#integer-constant, lem:6.5#arg-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5#integer-constant | source/paper.txt#lem6.5-step1@L3845-L3852 | the formula (6.17) on each interval
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#lem6.5-step1@L3854-L3859 | (6.12) turns (6.18) into the asymptotic expansion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uniqueness of the continuous extension (density of the open part) makes n_s=n_{s'} (S3 section 2, fact 6).

NODE: lem:6.5#negative-axis
KIND: step
TITLE: Step 2: extension to the negative real axis and the integer m
STATEMENT_SOURCE: source/paper.txt#lem6.5-step2@L3860-L3871
PROOF_SOURCE: source/paper.txt#lem6.5-step2@L3860-L3871
CONTRACT_ID: D.lem.6.5.negative-axis
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; same argument on [-r0+s,-s] with sectors centered at angle -theta; (6.13)
SOURCE_QUANTIFIERS: exists m in Z
SOURCE_CONCLUSION: Lzeta_p extends continuously to (-r0,0) with Im Lzeta_p(t)=arg(zeta_p(t))+2 pi m (6.19) for t in (-r0,0), and Im Lzeta_p(t)=-theta+2 pi m+o(a(t)^eta) as t up to 0
CONSTANT_SCOPE: m independent of s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#independence-of-s, lem:6.5#arg-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5#independence-of-s | source/paper.txt#lem6.5-step2@L3860-L3866 | the same argument as Step 1 with -theta, on [-r0+s,-s]
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#lem6.5-step2@L3860-L3871 | (6.13) replaces (6.12)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'The same argument' with listed changes (threshold: reused intermediate claim).

NODE: lem:6.5#route-paper
KIND: route
TITLE: Lemma 6.5 via sectors and connectedness (paper route, Steps 1-2)
STATEMENT_SOURCE: source/paper.txt#lem6.5@L3728-L3743
PROOF_SOURCE: source/paper.txt#lem6.5-proof@L3745-L3877
CONTRACT_ID: D.lem.6.5.route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; same as lem:6.5
SOURCE_QUANTIFIERS: same as lem:6.5
SOURCE_CONCLUSION: Lzeta_p extends continuously to D^+ and there are integers n,m with Im Lzeta_p(t)=theta+2 pi n+o(a^eta) (t down to 0), -theta+2 pi m+o(a^eta) (t up to 0)
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#sector-neighbourhood, lem:6.5#integer-constant, lem:6.5#independence-of-s, lem:6.5#negative-axis
ROUTES: -
ROUTE_FOR: lem:6.5
EDGE: lem:6.5#sector-neighbourhood | source/paper.txt#lem6.5-step1@L3796-L3816 | sectors and U_s
EDGE: lem:6.5#integer-constant | source/paper.txt#lem6.5-step1@L3817-L3844 | n_s via connectedness
EDGE: lem:6.5#independence-of-s | source/paper.txt#lem6.5-step1@L3845-L3859 | n independent of s
EDGE: lem:6.5#negative-axis | source/paper.txt#lem6.5-step2@L3860-L3871 | m on the negative axis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route.

NODE: lem:6.5#route-explicit
KIND: route
TITLE: Lemma 6.5 via the explicit branch: n=0, m=2 (AUTO-6)
STATEMENT_SOURCE: source/paper.txt#lem6.5@L3728-L3743
PROOF_SOURCE: source/paper.txt#lem6.5-proof@L3745-L3877
CONTRACT_ID: D.lem.6.5.route-explicit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; same as lem:6.5
SOURCE_QUANTIFIERS: same as lem:6.5
SOURCE_CONCLUSION: with Leps=2 Log z+Log(eps/z^2), Ldelta likewise: Lzeta_p extends continuously to D^+ with Im Lzeta_p(t)=Arg eps(t)+Arg delta(t)=arg(zeta_p(t)) for t>0 and 4 pi+Arg eps(t)+Arg delta(t) for t<0, so n=0, m=2
CONSTANT_SCOPE: r0 shrunk
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.8#epsilon-formula, lem:A.8#M-region, lem:A.3, lem:A.4, lem:A.1, eq:6.9, eq:3.2, eq:3.3, prop:6.2
ROUTES: -
ROUTE_FOR: lem:6.5
EDGE: lem:A.8#epsilon-formula | source/paper.txt#lem6.5@L3728-L3743 | eps/z^2=(sin(z/2)/(z/2))^2 M(e^{iz}) near the real axis
EDGE: lem:A.8#M-region | source/paper.txt#lem6.5@L3728-L3743 | Re M>=c>0: eps/z^2 in a closed sector inside the right half-plane up to o(1)
EDGE: lem:A.3 | source/paper.txt#lem6.5@L3728-L3743 | non-vanishing of eps, delta on the real axis near 0
EDGE: lem:A.4 | source/paper.txt#lem6.5@L3728-L3743 | Re eps>=0 on the real axis, so Arg eps in (-pi/2,pi/2) for t>0
EDGE: lem:A.1 | source/paper.txt#lem6.5@L3728-L3743 | continuity on the closed half-disc
EDGE: eq:6.9 | source/paper.txt#lem6.5@L3728-L3743 | eps, delta as in (6.9)
EDGE: eq:3.2 | source/paper.txt#lem6.5-proof@L3745-L3877 | Arg z = pi on t<0 for the principal argument, so Log z jumps by i pi and 2 Log z contributes 2 pi i; with delta this gives the 4 pi shift in m=2
EDGE: eq:3.3 | source/paper.txt#lem6.5@L3728-L3743 | principal Log is continuous on the slit plane, so the explicit branch is continuous on D^+
EDGE: prop:6.2 | source/paper.txt#lem6.5@L3728-L3743 | the sum Arg eps+Arg delta in (-pi,pi) equals the principal argument theta+o(a^eta) of eps/delta-bar
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 re-route (S3 section 2 (a)-(c): n=0, m=2). The 4 pi on t<0 comes from 2 Log z in each of Leps, Ldelta (2 pi + 2 pi), while Log(eps/z^2), Log(delta/z^2) are continuous on closed D^+ because eps/z^2, delta/z^2 lie in a sector in the right half-plane up to o(1) (lem:A.8#M-region). Modeled by top-level inputs only.

NODE: lem:6.5
KIND: lemma
TITLE: Extension of Lzeta_p to D^+ and the integers n, m
STATEMENT_SOURCE: source/paper.txt#lem6.5@L3728-L3743
PROOF_SOURCE: source/paper.txt#lem6.5-proof@L3745-L3877
CONTRACT_ID: D.lem.6.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Lzeta_p as in (6.10); theta=arg(lambda) with lambda as in Prop 6.2; r0 possibly shrunk
SOURCE_QUANTIFIERS: exists r0>0; exist n,m in Z (not canonical, S3 P6)
SOURCE_CONCLUSION: Lzeta_p extends continuously to D^+={z in closed H: 0<abs(z)<r0} and there are n,m in Z with Im Lzeta_p(t)=theta+2 pi n+o((abs(eps(t))+abs(delta-bar(t)))^eta) as t down to 0 and =-theta+2 pi m+o(...) as t up to 0
CONSTANT_SCOPE: r0 shrunk (AUTO-4); n, m not canonical, only m-n and T1 are (S3 P6)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, lem:6.5#arg-bookkeeping, eq:6.9, prop:6.2
ROUTES: lem:6.5#route-paper, lem:6.5#route-explicit
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#lem6.5@L3728-L3743 | Lzeta_p=Leps+Ldelta
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#lem6.5-proof@L3745-L3785 | arg(zeta_p)=+-theta+o(a^eta) on the real axis
EDGE: eq:6.9 | source/paper.txt#lem6.5-proof@L3745-L3747 | continuity of zeta_p on D^+
EDGE: prop:6.2 | source/paper.txt#lem6.5@L3728-L3743 | theta=arg(lambda)
EDGE: lem:6.5#route-paper | source/paper.txt#lem6.5@L3728-L3743 | alternative route: route-paper
EDGE: lem:6.5#route-explicit | source/paper.txt#lem6.5@L3728-L3743 | alternative route: route-explicit
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two routes (AUTO-6): the paper's sectors/connectedness argument (Steps 1-2), or the explicit branch which gives n=0, m=2 directly. Figure 8 EXCLUDED. Transcript L3739 prints the second line with '-theta+2 pi m'.

NODE: lem:6.6#extension
KIND: step
TITLE: Re Lzeta_r = log abs(zeta_r) extends continuously to D^+
STATEMENT_SOURCE: source/paper.txt#lem6.6-proof@L3892-L3899
PROOF_SOURCE: source/paper.txt#lem6.6-proof@L3892-L3899
CONTRACT_ID: D.lem.6.6.extension
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; zeta_r=eps/delta; e^{Lzeta_r}=zeta_r so abs(zeta_r)=e^{Re Lzeta_r}; r0 shrunk
SOURCE_QUANTIFIERS: exists r0>0
SOURCE_CONCLUSION: Re Lzeta_r(z)=log abs(zeta_r(z)) on D^o; after shrinking r0, zeta_r=eps/delta extends continuously to D^+ and is non-zero on D^+ (Lemma A.1, Lemma A.3), so Re Lzeta_r extends continuously to D^+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, eq:6.9, lem:A.1, lem:A.3, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#lem6.6-proof@L3892-L3894 | e^{Lzeta_r}=zeta_r
EDGE: eq:6.9 | source/paper.txt#lem6.6-proof@L3894-L3899 | eps, delta continuous on D^+
EDGE: lem:A.1 | source/paper.txt#lem6.6-proof@L3894-L3899 | continuity on D^+
EDGE: lem:A.3 | source/paper.txt#lem6.6-proof@L3894-L3899 | eps, delta != 0 on the real axis near 0
EDGE: eq:6.2#nonvanishing | source/paper.txt#lem6.6-proof@L3894-L3899 | delta != 0 near 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Nonvanishing of delta on D^o is part of eq:6.10 (A.20 route) and Lemma A.3 on the real axis; r0 shrunk as in lem:6.5#arg-bookkeeping (S3 P5).

NODE: lem:6.6#log-taylor
KIND: step
TITLE: Re Lzeta_r(t)=log(sigma_L/sigma_R)+o(a(t)^eta) from (6.7) and C^1-ness of log
STATEMENT_SOURCE: source/paper.txt#lem6.6-proof@L3900-L3910
PROOF_SOURCE: source/paper.txt#lem6.6-proof@L3900-L3910
CONTRACT_ID: D.lem.6.6.log-taylor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; abs(eps(t))/abs(delta-bar(t))=sigma_L/sigma_R+o(a^eta) (6.7); abs(delta(t))=abs(delta-bar(t)); sigma_L/sigma_R>0
SOURCE_QUANTIFIERS: t -> 0
SOURCE_CONCLUSION: Re Lzeta_r(t)=log abs(eps(t)/delta(t))=log(sigma_L/sigma_R)+o((abs(eps(t))+abs(delta-bar(t)))^eta) as t->0, since log is C^1 near sigma_L/sigma_R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:6.2, eq:1.7, eq:6.10
ROUTES: -
ROUTE_FOR: -
EDGE: prop:6.2 | source/paper.txt#lem6.6-proof@L3900-L3908 | (6.7) for the ratio of moduli
EDGE: eq:1.7 | source/paper.txt#lem6.6-proof@L3900-L3910 | sigma_L, sigma_R>0
EDGE: eq:6.10 | source/paper.txt#lem6.6-proof@L3892-L3894 | Re Lzeta_r=log abs(zeta_r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary calculus (log is C^1 at a positive point) kept as part of this step.

NODE: lem:6.6
KIND: lemma
TITLE: Re Lzeta_r extends continuously to D^+ and Re Lzeta_r(t)=log(sigma_L/sigma_R)+o(a^eta)
STATEMENT_SOURCE: source/paper.txt#lem6.6@L3879-L3890
PROOF_SOURCE: source/paper.txt#lem6.6-proof@L3892-L3910
CONTRACT_ID: D.lem.6.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Lzeta_r as in (6.11); r0 possibly shrunk
SOURCE_QUANTIFIERS: exists r0>0; t -> 0
SOURCE_CONCLUSION: Re Lzeta_r extends continuously to D^+ and Re Lzeta_r(t)=log(sigma_L/sigma_R)+o((abs(eps(t))+abs(delta-bar(t)))^eta) as t->0
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.6#extension, lem:6.6#log-taylor
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.6#extension | source/paper.txt#lem6.6-proof@L3892-L3899 | continuous extension
EDGE: lem:6.6#log-taylor | source/paper.txt#lem6.6-proof@L3900-L3910 | the asymptotic formula
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: PDF p.62 prints delta-bar in the error term.

NODE: eq:6.20
KIND: display
TITLE: Definition of T1
STATEMENT_SOURCE: source/paper.txt#eq6.20@L3929-L3948
PROOF_SOURCE: -
CONTRACT_ID: D.eq.6.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; theta=theta_+=arg(lambda_+) as in Prop 6.2; n, m as in Lemma 6.5; r0 in (0,1)
SOURCE_QUANTIFIERS: z in D^o
SOURCE_CONCLUSION: T1(z):=Lzeta_p(z)-(2((m-n)pi-theta)/pi) Log(-iz)-i(m+n)pi (6.20)
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, lem:6.5, rem:6.4, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#eq6.20@L3929-L3945 | Lzeta_p
EDGE: lem:6.5 | source/paper.txt#eq6.20@L3944-L3948 | n, m and continuity of Lzeta_p on D^+
EDGE: rem:6.4 | source/paper.txt#eq6.20@L3944-L3946 | theta=theta_+=arg(lambda_+) in (pi/2,pi)
EDGE: eq:3.3 | source/paper.txt#eq6.20@L3929-L3945 | principal Log(-iz)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark 6.4 enters through the choice theta=theta_+.

NODE: eq:6.21
KIND: display
TITLE: Definition of T2
STATEMENT_SOURCE: source/paper.txt#eq6.21@L3929-L3948
PROOF_SOURCE: -
CONTRACT_ID: D.eq.6.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0 in (0,1)
SOURCE_QUANTIFIERS: z in D^o
SOURCE_CONCLUSION: T2(z):=Lzeta_r(z)-log(sigma_L/sigma_R) (6.21)
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#eq6.21@L3929-L3945 | Lzeta_r
EDGE: eq:1.7 | source/paper.txt#eq6.21@L3929-L3945 | sigma_L/sigma_R>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.22
KIND: claim
TITLE: T1=U1+iV1, T2=U2+iV2: harmonic parts and continuity on D^+
STATEMENT_SOURCE: source/paper.txt#eq6.22@L3946-L3952
PROOF_SOURCE: source/paper.txt#eq6.22@L3946-L3952
CONTRACT_ID: D.eq.6.22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; T1, T2 holomorphic on D^o; Lemma 6.5, Lemma 6.6
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: T1, T2 are holomorphic on D^o, T1 extends continuously to D^+ and Re T2 extends continuously to D^+; T1=U1+iV1, T2=U2+iV2 with U_i, V_i real-valued harmonic on D^o (harmonic conjugates) and U1, V1, U2 extending continuously to D^+ (6.22)
CONSTANT_SCOPE: r0 shrunk
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.20, eq:6.21, lem:6.5, lem:6.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.20 | source/paper.txt#eq6.22@L3946-L3948 | T1 holomorphic on D^o
EDGE: eq:6.21 | source/paper.txt#eq6.22@L3946-L3948 | T2 holomorphic on D^o
EDGE: lem:6.5 | source/paper.txt#eq6.22@L3946-L3948 | T1 extends continuously to D^+
EDGE: lem:6.6 | source/paper.txt#eq6.22@L3946-L3948 | Re T2 extends continuously to D^+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Real and imaginary parts of a holomorphic function are harmonic: elementary.

NODE: eq:6.22#boundary-values
KIND: step
TITLE: Boundary values of V1 and U2 on the real axis
STATEMENT_SOURCE: source/paper.txt#eq6.22-boundary@L3953-L3971
PROOF_SOURCE: source/paper.txt#eq6.22-boundary@L3953-L3971
CONTRACT_ID: D.eq.6.22.boundary-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; t in (-r0,r0)\{0}; arg(-it)=-sgn(t) pi/2
SOURCE_QUANTIFIERS: t in (-r0,r0)\{0}
SOURCE_CONCLUSION: V1(t)=Im Lzeta_p(t)+((m-n)pi-theta) sgn(t)-(m+n)pi and U2(t)=Re Lzeta_r(t)-log(sigma_L/sigma_R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.22, lem:6.5, lem:6.6, eq:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.22 | source/paper.txt#eq6.22-boundary@L3953-L3958 | T1=U1+iV1 and T2=U2+iV2 on the real axis
EDGE: lem:6.5 | source/paper.txt#eq6.22-boundary@L3953-L3966 | Lzeta_p on the real axis
EDGE: lem:6.6 | source/paper.txt#eq6.22-boundary@L3953-L3971 | Re Lzeta_r on the real axis
EDGE: eq:3.2 | source/paper.txt#eq6.22-boundary@L3958-L3964 | arg(-it)=-sgn(t) pi/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Boundary evaluation of Log(-it)=log abs(t)-i sgn(t) pi/2 (complex-analytic bookkeeping).

NODE: lem:6.7#boundary-estimate
KIND: step
TITLE: (6.23): abs(V1(t)), abs(U2(t)) <= C1 (abs(eps)+abs(delta-bar))^eta on (-r0,r0)\{0}
STATEMENT_SOURCE: source/paper.txt#lem6.7-proof@L3978-L3981
PROOF_SOURCE: source/paper.txt#lem6.7-proof@L3978-L3981
CONTRACT_ID: D.lem.6.7.boundary-estimate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Lemma 6.5, Lemma 6.6 asymptotics; r0 shrunk once more
SOURCE_QUANTIFIERS: exists C1>0
SOURCE_CONCLUSION: abs(V1(t))<=C1 a(t)^eta and abs(U2(t))<=C1 a(t)^eta for all t in (-r0,r0)\{0}
CONSTANT_SCOPE: C1 depends on the shrunk r0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5, lem:6.6, eq:6.22#boundary-values, eq:6.2#nonvanishing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5 | source/paper.txt#lem6.7-proof@L3978-L3981 | V1(t)=o(a^eta) near 0 from the formula for Im Lzeta_p and the values of n, m, theta
EDGE: lem:6.6 | source/paper.txt#lem6.7-proof@L3978-L3981 | U2(t)=o(a^eta) near 0
EDGE: eq:6.22#boundary-values | source/paper.txt#lem6.7-proof@L3978-L3981 | V1 and U2 in terms of Lzeta_p and Lzeta_r
EDGE: eq:6.2#nonvanishing | source/paper.txt#lem6.7-proof@L3978-L3981 | a(t) bounded below on compact subintervals away from 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 P4. The paper says (6.23) 'immediately follows' from Lemmas 6.5/6.6, which are asymptotics as t->0; on r1<=abs(t)<r0 one needs V1, U2 bounded and a(t) bounded below, so r0 must be shrunk once more and C1 depends on that shrink.

NODE: lem:6.7#linear-bound
KIND: step
TITLE: (6.24): abs(V1(t)), abs(U2(t)) <= C2 abs(t)^eta via abs(eps(t))<=abs(t)E[abs(X)]
STATEMENT_SOURCE: source/paper.txt#lem6.7-proof@L3982-L3992
PROOF_SOURCE: source/paper.txt#lem6.7-proof@L3982-L3992
CONTRACT_ID: D.lem.6.7.linear-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; g, h have finite mean (Lemma 6.3); eps(t)=1-G(t)=E[1-e^{itX}]; abs(1-e^{ix})<=abs(x)
SOURCE_QUANTIFIERS: exists C2>0
SOURCE_CONCLUSION: abs(eps(t))<=abs(t) E[abs(X)] and abs(delta-bar(t))<=abs(t) E[abs(Y)], so a(t)<=(E abs(X)+E abs(Y)) abs(t) and (6.23) gives (6.24)
CONSTANT_SCOPE: C2=C1 (E abs(X)+E abs(Y))^eta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7#boundary-estimate, lem:6.3, eq:6.1, eq:6.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7#boundary-estimate | source/paper.txt#lem6.7-proof@L3978-L3981 | (6.23)
EDGE: lem:6.3 | source/paper.txt#lem6.7-proof@L3982-L3984 | g, h have finite mean
EDGE: eq:6.1 | source/paper.txt#lem6.7-proof@L3985-L3992 | eps(t)=E[1-e^{itX}]
EDGE: eq:6.2 | source/paper.txt#lem6.7-proof@L3985-L3992 | delta-bar(t)=1-H(-t)=E[1-e^{-itY}]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The proof for delta is 'identical'.

NODE: lem:6.7
KIND: lemma
TITLE: Boundary bounds (6.23)-(6.24) for V1 and U2
STATEMENT_SOURCE: source/paper.txt#lem6.7@L3972-L3977
PROOF_SOURCE: source/paper.txt#lem6.7-proof@L3978-L3992
CONTRACT_ID: D.lem.6.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0 possibly shrunk
SOURCE_QUANTIFIERS: exists C1>0; exists C2>0
SOURCE_CONCLUSION: abs(V1(t))<=C1(abs(eps(t))+abs(delta-bar(t)))^eta and abs(U2(t))<=C1(...)^eta for all t in (-r0,r0)\{0} (6.23); in particular abs(V1(t))<=C2 abs(t)^eta and abs(U2(t))<=C2 abs(t)^eta (6.24)
CONSTANT_SCOPE: C1, C2 depend on the shrunk r0 (S3 P4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7#boundary-estimate, lem:6.7#linear-bound
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7#boundary-estimate | source/paper.txt#lem6.7@L3978-L3981 | (6.23)
EDGE: lem:6.7#linear-bound | source/paper.txt#lem6.7@L3982-L3992 | (6.24)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-4: PDF p.63 prints delta-bar in (6.23).

NODE: eq:6.25
KIND: claim
TITLE: lim V1(t)=0 and lim U2(t)=0; continuous bounded extensions to (-r0,r0)
STATEMENT_SOURCE: source/paper.txt#eq6.25@L3993-L3998
PROOF_SOURCE: source/paper.txt#eq6.25@L3993-L3998
CONTRACT_ID: D.eq.6.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; (6.24)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lim_{t->0} V1(t)=0 and lim_{t->0} U2(t)=0 (6.25); with V1(0):=0, U2(0):=0, V1 and U2 are bounded continuous functions on (-r0,r0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7, eq:6.22
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7 | source/paper.txt#eq6.25@L3993-L3998 | (6.24) gives the limits
EDGE: eq:6.22 | source/paper.txt#eq6.25@L3993-L3998 | V1, U2 continuous on (-r0,r0)\{0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 23 (L4045-4048): continuity only on the real interval, not on a neighbourhood of 0 in H+; used by Prop 5.7 (ii) only. Footnote EXCLUDED.

NODE: eq:6.26
KIND: claim
TITLE: U1 on the imaginary axis (6.26)
STATEMENT_SOURCE: source/paper.txt#eq6.26@L3999-L4015
PROOF_SOURCE: source/paper.txt#eq6.26@L3999-L4015
CONTRACT_ID: D.eq.6.26
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; y in (0,r0); Re Lzeta_p(iy)=log abs(zeta_p(iy))
SOURCE_QUANTIFIERS: 0<y<r0
SOURCE_CONCLUSION: U1(iy)=Re T1(iy)=log(abs(zeta_p(iy)))-(2((m-n)pi-theta)/pi) log y (6.26)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.20, eq:6.10, eq:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.20 | source/paper.txt#eq6.26@L3999-L4015 | T1(iy) with Log(-i(iy))=log y
EDGE: eq:6.10 | source/paper.txt#eq6.26@L4009-L4013 | zeta_p=e^{Lzeta_p} so Re Lzeta_p(iy)=log abs(zeta_p(iy))
EDGE: eq:3.3 | source/paper.txt#eq6.26@L3999-L4015 | Log(y)=log y for y>0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.27
KIND: claim
TITLE: U2 on the imaginary axis (6.27)
STATEMENT_SOURCE: source/paper.txt#eq6.27@L4016-L4021
PROOF_SOURCE: source/paper.txt#eq6.27@L4016-L4021
CONTRACT_ID: D.eq.6.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; y in (0,r0)
SOURCE_QUANTIFIERS: 0<y<r0
SOURCE_CONCLUSION: U2(iy)=Re Lzeta_r(iy)-log(sigma_L/sigma_R)=log(abs(zeta_r(iy)))-log(sigma_L/sigma_R) (6.27)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.21, eq:6.10
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.21 | source/paper.txt#eq6.27@L4016-L4018 | T2
EDGE: eq:6.10 | source/paper.txt#eq6.27@L4016-L4018 | zeta_r=e^{Lzeta_r}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:6.8#V1-bounded
KIND: step
TITLE: V1 is bounded on D^o and on D^+ (hypothesis (iii) of Prop 5.7)
STATEMENT_SOURCE: source/paper.txt#prop6.8-proof@L4040-L4046
PROOF_SOURCE: source/paper.txt#prop6.8-proof@L4040-L4046
CONTRACT_ID: D.prop.6.8.V1-bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; V1(z)=Im Lzeta_p(z)-(2((m-n)pi-theta)/pi) arg(-iz)-(m+n)pi=Im Leps+Im Ldelta-(...)arg(-iz)-(m+n)pi
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Im Leps, Im Ldelta bounded on D^o (Lemma A.8) and arg(-iz) in (-pi/2,pi/2), so V1 is bounded on D^o; with (ii) bounded on D^+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, lem:A.8, eq:6.20, eq:6.22, eq:6.25
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#prop6.8-proof@L4040-L4046 | Lzeta_p=Leps+Ldelta
EDGE: lem:A.8 | source/paper.txt#prop6.8-proof@L4043-L4045 | Im Leps, Im Ldelta bounded on D^o (for the explicit branch the same bound holds, constant shift)
EDGE: eq:6.20 | source/paper.txt#prop6.8-proof@L4038-L4042 | V1=Im T1
EDGE: eq:6.22 | source/paper.txt#prop6.8-proof@L4038-L4040 | V1=Im T1 as in (6.22)
EDGE: eq:6.25 | source/paper.txt#prop6.8-proof@L4044-L4045 | V1 bounded on the real axis (item (ii)), hence bounded on D^+ = D^o union (-r0,r0)\{0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Part of item (iii); the paper writes arg(-iz) (the transcript L4044 reproduces it).

NODE: prop:6.8#apply-5.7
KIND: step
TITLE: Hypotheses (i)-(iv) of Prop 5.7 hold for S=V1 with xi=eta
STATEMENT_SOURCE: source/paper.txt#prop6.8-proof@L4034-L4056
PROOF_SOURCE: source/paper.txt#prop6.8-proof@L4034-L4056
CONTRACT_ID: D.prop.6.8.apply-5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; S=V1; xi=eta in (0,1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (i) V1 harmonic on D^o and continuous on D^+; (ii) V1(t) continuous and bounded on (-r0,r0); (iii) V1 bounded on D^o (hence on D^+); (iv) abs(V1(t))<=C abs(t)^eta on (-r0,r0)
CONSTANT_SCOPE: xi=eta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.22, eq:6.25, prop:6.8#V1-bounded, lem:6.7
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.22 | source/paper.txt#prop6.8-proof@L4036-L4038 | (i): V1=Im T1 harmonic on D^o, continuous on D^+
EDGE: eq:6.25 | source/paper.txt#prop6.8-proof@L4039-L4040 | (ii): V1 continuous and bounded on (-r0,r0)
EDGE: prop:6.8#V1-bounded | source/paper.txt#prop6.8-proof@L4040-L4046 | (iii): V1 bounded
EDGE: lem:6.7 | source/paper.txt#prop6.8-proof@L4049-L4055 | (iv): (6.24)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Prop 5.7(b) is stated for (i)-(iv); S3 P10: V1(0):=0 must be set explicitly.

NODE: prop:6.8
KIND: proposition
TITLE: V1 extends continuously to D^+ union {0} with gradient bound C y^{eta-1}
STATEMENT_SOURCE: source/paper.txt#prop6.8@L4028-L4033
PROOF_SOURCE: source/paper.txt#prop6.8-proof@L4034-L4056
CONTRACT_ID: D.prop.6.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0 possibly shrunk
SOURCE_QUANTIFIERS: exists r0>0; exists C>0
SOURCE_CONCLUSION: V1=Im T1 extends continuously to D^+ union {0}={z in closed H: 0<=abs(z)<r0}, and abs(grad V1(iy))<=C y^{eta-1} for all 0<y<r0
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7.a, prop:5.7.b, prop:6.8#apply-5.7, def:halfDiskOpen, def:halfDiskPunctured
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7.a | source/paper.txt#prop6.8-proof@L4034-L4034 | continuous extension to 0
EDGE: prop:5.7.b | source/paper.txt#prop6.8-proof@L4034-L4034 | gradient bound with xi=eta
EDGE: prop:6.8#apply-5.7 | source/paper.txt#prop6.8-proof@L4034-L4056 | verification of (i)-(iv)
EDGE: def:halfDiskOpen | source/paper.txt#prop6.8@L4028-L4033 | D^o
EDGE: def:halfDiskPunctured | source/paper.txt#prop6.8@L4028-L4033 | D^+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Gradient convention as in prop:5.5 (S2 G10). Both parts of Prop 5.7 (the anchors prop:5.7.a/b) are used.

NODE: prop:6.9#U2-growth
KIND: step
TITLE: U2=O(log(1/abs(z))) on D^o and D^+ (hypothesis (iii) of Prop 5.7)
STATEMENT_SOURCE: source/paper.txt#prop6.9-proof@L4068-L4074
PROOF_SOURCE: source/paper.txt#prop6.9-proof@L4068-L4074
CONTRACT_ID: D.prop.6.9.U2-growth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; U2=Re Leps-Re Ldelta-log(sigma_L/sigma_R)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: 2 log abs(z)-C<=Re Leps, Re Ldelta<=log abs(z)+C (A.10) give U2(z)=O(log(1/abs(z))) on D^o, hence U2=o(abs(z)^{-1}); the same holds on D^+ by continuity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, lem:A.8, eq:6.21, eq:6.25
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#prop6.9-proof@L4068-L4074 | Lzeta_r=Leps-Ldelta
EDGE: lem:A.8 | source/paper.txt#prop6.9-proof@L4068-L4074 | logarithmic bounds (A.10) on Re Leps, Re Ldelta
EDGE: eq:6.21 | source/paper.txt#prop6.9-proof@L4068-L4074 | U2=Re T2
EDGE: eq:6.25 | source/paper.txt#prop6.9-proof@L4068-L4074 | extension to D^+ via item (ii)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 P10: log(1/abs(z)) is o(abs(z)^{-1}), the exact growth hypothesis of Prop 5.7(iii).

NODE: prop:6.9#apply-5.7
KIND: step
TITLE: Hypotheses (i)-(iii) of the first part of Prop 5.7 hold for S=U2
STATEMENT_SOURCE: source/paper.txt#prop6.9-proof@L4062-L4075
PROOF_SOURCE: source/paper.txt#prop6.9-proof@L4062-L4075
CONTRACT_ID: D.prop.6.9.apply-5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; S=U2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (i) U2 harmonic on D^o and continuous on D^+; (ii) U2(t) continuous and bounded on (-r0,r0); (iii) U2(z)=O(log(1/abs(z)))=o(abs(z)^{-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.22, eq:6.25, prop:6.9#U2-growth
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.22 | source/paper.txt#prop6.9-proof@L4064-L4065 | (i)
EDGE: eq:6.25 | source/paper.txt#prop6.9-proof@L4066-L4067 | (ii)
EDGE: prop:6.9#U2-growth | source/paper.txt#prop6.9-proof@L4068-L4074 | (iii)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:6.9
KIND: proposition
TITLE: U2 extends continuously to D^+ union {0}
STATEMENT_SOURCE: source/paper.txt#prop6.9@L4057-L4061
PROOF_SOURCE: source/paper.txt#prop6.9-proof@L4062-L4075
CONTRACT_ID: D.prop.6.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; r0 possibly shrunk
SOURCE_QUANTIFIERS: exists r0>0
SOURCE_CONCLUSION: U2=Re T2 extends continuously to D^+ union {0}={z in closed H: 0<=abs(z)<r0}
CONSTANT_SCOPE: r0 shrunk (AUTO-4)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.7.a, prop:6.9#apply-5.7, def:halfDiskOpen, def:halfDiskPunctured
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.7.a | source/paper.txt#prop6.9-proof@L4062-L4062 | first part of Prop 5.7
EDGE: prop:6.9#apply-5.7 | source/paper.txt#prop6.9-proof@L4062-L4075 | verification of the hypotheses
EDGE: def:halfDiskOpen | source/paper.txt#prop6.9@L4057-L4061 | D^o
EDGE: def:halfDiskPunctured | source/paper.txt#prop6.9@L4057-L4061 | D^+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only part (a) of Prop 5.7.

NODE: lem:6.10#cauchy-riemann-gradient
KIND: step
TITLE: Cauchy-Riemann: abs(grad U1)=abs(grad V1); abs(grad U1(iy))<=C y^{eta-1}
STATEMENT_SOURCE: source/paper.txt#lem6.10-proof@L4082-L4090
PROOF_SOURCE: source/paper.txt#lem6.10-proof@L4082-L4090
CONTRACT_ID: D.lem.6.10.cauchy-riemann-gradient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; T1=U1+iV1 holomorphic on D^o
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: abs(grad U1(z))=abs(grad V1(z)) on D^o; hence abs(grad U1(iy))<=C y^{eta-1} as y down to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-cauchy-riemann, eq:6.22, prop:6.8
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-cauchy-riemann | source/paper.txt#lem6.10-proof@L4082-L4086 | Cauchy-Riemann equations: gradients of real and imaginary parts of a holomorphic function have equal modulus
EDGE: eq:6.22 | source/paper.txt#lem6.10-proof@L4082-L4083 | T1=U1+iV1 holomorphic on D^o
EDGE: prop:6.8 | source/paper.txt#lem6.10-proof@L4086-L4090 | gradient bound for V1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Complex-analytic step (Cauchy-Riemann identity; S3 G9: not in Mathlib in this form).

NODE: lem:6.10#cauchy-limit
KIND: step
TITLE: U1(iy) is Cauchy as y down to 0, hence converges to a finite c1
STATEMENT_SOURCE: source/paper.txt#lem6.10-proof@L4091-L4100
PROOF_SOURCE: source/paper.txt#lem6.10-proof@L4091-L4100
CONTRACT_ID: D.lem.6.10.cauchy-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; 0<y1<y2<r0
SOURCE_QUANTIFIERS: exists c1 in R
SOURCE_CONCLUSION: abs(U1(iy2)-U1(iy1))<=integral_{y1}^{y2} abs(grad U1(iy)) dy<=(C/eta)(y2^eta-y1^eta)->0 as y1,y2 down to 0; so lim_{y down to 0} U1(iy)=c1 exists and is finite
CONSTANT_SCOPE: c1 depends only on g, h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.10#cauchy-riemann-gradient
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.10#cauchy-riemann-gradient | source/paper.txt#lem6.10-proof@L4091-L4100 | gradient bound along the imaginary axis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Integration along the vertical segment inside D^o (limit passage; threshold).

NODE: lem:6.10#U2-limit
KIND: step
TITLE: lim_{y down to 0} U2(iy)=0
STATEMENT_SOURCE: source/paper.txt#lem6.10-proof@L4101-L4101
PROOF_SOURCE: source/paper.txt#lem6.10-proof@L4101-L4101
CONTRACT_ID: D.lem.6.10.U2-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; U2 continuous on D^+ union {0} with U2(0)=0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lim_{y down to 0} U2(iy)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:6.9, eq:6.25
ROUTES: -
ROUTE_FOR: -
EDGE: prop:6.9 | source/paper.txt#lem6.10-proof@L4101-L4101 | U2 extends continuously to D^+ union {0}
EDGE: eq:6.25 | source/paper.txt#lem6.10-proof@L4101-L4101 | U2(0)=lim U2(t)=0 on the real axis
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:6.10
KIND: lemma
TITLE: Limits of U1(iy) and U2(iy)
STATEMENT_SOURCE: source/paper.txt#lem6.10@L4077-L4080
PROOF_SOURCE: source/paper.txt#lem6.10-proof@L4082-L4101
CONTRACT_ID: D.lem.6.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights
SOURCE_QUANTIFIERS: exists a finite c1 in R
SOURCE_CONCLUSION: lim_{y down to 0} U1(iy)=c1 and lim_{y down to 0} U2(iy)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.10#cauchy-limit, lem:6.10#U2-limit
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.10#cauchy-limit | source/paper.txt#lem6.10-proof@L4091-L4100 | existence of c1
EDGE: lem:6.10#U2-limit | source/paper.txt#lem6.10-proof@L4101-L4101 | limit of U2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:2.3#log-limits
KIND: step
TITLE: Exponentiated limits (6.28)-(6.29) for abs(zeta_p(iy)) and abs(zeta_r(iy))
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4103-L4136
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4103-L4136
CONTRACT_ID: D.prop.2.3.log-limits
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; (6.26), (6.27), Lemma 6.10
SOURCE_QUANTIFIERS: y down to 0
SOURCE_CONCLUSION: log abs(zeta_p(iy))-(2((m-n)pi-theta)/pi) log y -> c1 and log abs(zeta_r(iy))-log(sigma_L/sigma_R) -> 0; exponentiating: abs(zeta_p(iy))=e^{c1} y^{2(m-n)-(2/pi)theta}(1+o(1)) (6.28), abs(zeta_r(iy))=(sigma_L/sigma_R)(1+o(1)) (6.29)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.10, eq:6.26, eq:6.27
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.10 | source/paper.txt#prop2.3-proof@L4103-L4121 | limits c1 and 0 of U1(iy), U2(iy)
EDGE: eq:6.26 | source/paper.txt#prop2.3-proof@L4111-L4121 | U1(iy) in terms of abs(zeta_p(iy))
EDGE: eq:6.27 | source/paper.txt#prop2.3-proof@L4111-L4121 | U2(iy) in terms of abs(zeta_r(iy))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (6.28) is absent from the mechanical inventory (added as inv:L4134:eq-6.28). Limit passage and exponentiation.

NODE: prop:2.3#iy-signs
KIND: step
TITLE: eps(iy) and delta(iy) are real and non-positive (Jensen, Lemma 6.3)
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4140-L4145
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4140-L4145
CONTRACT_ID: D.prop.2.3.iy-signs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; E[X(1)-X(0)]=E[Y(1)-Y(0)]=0; X>=-1, Y>=-1 so E[e^{-yX}]<=e^y<infinity
SOURCE_QUANTIFIERS: y>0
SOURCE_CONCLUSION: eps(iy)=1-E[e^{-y(X(1)-X(0))}]<=1-e^{-yE[X(1)-X(0)]}=0 and delta(iy)=1-E[e^{-y(Y(1)-Y(0))}]<=0; hence zeta_p(iy)>=0 and zeta_r(iy) real
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3, eq:6.9, ext:standard-jensen, prop:1.7.iii, prop:4.2.iii
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3 | source/paper.txt#prop2.3-proof@L4140-L4145 | E[X(1)-X(0)]=E[Y(1)-Y(0)]=0
EDGE: eq:6.9 | source/paper.txt#prop2.3-proof@L4140-L4145 | eps(iy)=1-G(iy)=1-E[e^{-yX}], delta(iy)=1-E[e^{-yY}]
EDGE: ext:standard-jensen | source/paper.txt#prop2.3-proof@L4140-L4145 | Jensen's inequality for the convex function x -> e^{-yx}
EDGE: prop:1.7.iii | source/paper.txt#prop2.3-proof@L4140-L4145 | X>=-1 so the exponential moment is finite
EDGE: prop:4.2.iii | source/paper.txt#prop2.3-proof@L4140-L4145 | Y>=-1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 G10: the Jensen sign gives eps(iy)<=0; the text's 'last equality follows from Lemma 6.3'.

NODE: prop:2.3#eps-delta-asymptotics
KIND: step
TITLE: (6.30)-(6.31): eps(iy), delta(iy) asymptotics from zeta_p, zeta_r
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4146-L4155
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4146-L4155
CONTRACT_ID: D.prop.2.3.eps-delta-asymptotics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; (6.28), (6.29); eps(iy), delta(iy) real and non-positive; eps^2=zeta_p zeta_r, delta^2=zeta_p/zeta_r
SOURCE_QUANTIFIERS: y down to 0
SOURCE_CONCLUSION: eps(iy)=-sqrt(sigma_L/sigma_R) e^{c1/2} y^{(m-n)-theta/pi}(1+o(1)) (6.30) and delta(iy)=-sqrt(sigma_R/sigma_L) e^{c1/2} y^{(m-n)-theta/pi}(1+o(1)) (6.31)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#log-limits, prop:2.3#iy-signs, eq:6.9, eq:3.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#log-limits | source/paper.txt#prop2.3-proof@L4146-L4155 | (6.28), (6.29)
EDGE: prop:2.3#iy-signs | source/paper.txt#prop2.3-proof@L4140-L4150 | signs: the square roots are taken with the minus sign
EDGE: eq:6.9 | source/paper.txt#prop2.3-proof@L4136-L4140 | zeta_p(iy)=eps(iy)delta(iy), zeta_r(iy)=eps(iy)/delta(iy)
EDGE: eq:3.1 | source/paper.txt#prop2.3-proof@L4146-L4155 | square-root convention (3.1) for the roots in (6.30)-(6.31) (positive reals, so the positive root)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 G10: algebra eps^2=zeta_p zeta_r, delta^2=zeta_p/zeta_r with sign choice (6.28)-(6.31). Note the inventory heading item at L4193 is a garbled display fragment of (6.32), not a heading.

NODE: prop:2.3#exclude-alpha-lt-1
KIND: step
TITLE: Exponent alpha:=(m-n)-theta/pi<1 is impossible (Laplace transform of X(1)-X(0)+1<=1)
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4163-L4181
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4163-L4181
CONTRACT_ID: D.prop.2.3.exclude-alpha-lt-1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; alpha<1; eps(iy)=-c y^alpha+o(y^alpha), c>0; X(1)-X(0)+1>=0 a.s. (Prop 1.7)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[e^{-y(X(1)-X(0)+1)}]=e^{-y}Psi(y)=e^{-y}(1+c y^alpha+o(y^alpha))=1+c y^alpha-y+o(y^alpha)>1 for small y>0, contradicting E[e^{-yZ}]<=1 for Z=X(1)-X(0)+1>=0; so alpha>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#eps-delta-asymptotics, prop:1.7.iii, def:laplacePsi
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#eps-delta-asymptotics | source/paper.txt#prop2.3-proof@L4163-L4170 | (6.30): eps(iy)=-c y^alpha+o(y^alpha)
EDGE: prop:1.7.iii | source/paper.txt#prop2.3-proof@L4178-L4181 | X(1)-X(0)+1>=0 a.s.
EDGE: def:laplacePsi | source/paper.txt#prop2.3-proof@L4170-L4173 | Psi(y)=E[e^{-y(X(1)-X(0))}]=1-eps(iy)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Exclusion argument used by the paper route to determine m-n.

NODE: prop:2.3#exclude-alpha-gt-2
KIND: step
TITLE: Exponent alpha>2 is impossible (Fatou and non-degeneracy of X(1)-X(0))
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4182-L4196
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4182-L4196
CONTRACT_ID: D.prop.2.3.exclude-alpha-gt-2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; alpha>2; eps(iy)=-c y^alpha+o(y^alpha) (6.32); E[X(1)-X(0)]=0; F_y(u)=(e^{-yu}-1+yu)/y^2>=0, F_y(u)->u^2/2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (1/2)E[(X(1)-X(0))^2]<=liminf_{y down to 0}(E[e^{-y(X(1)-X(0))}]-1+yE[X(1)-X(0)])/y^2=liminf(-eps(iy))/y^2=0 so X(1)-X(0)=0 a.s., contradicting the non-trivial support of Prop 1.7(iv); so alpha<=2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#eps-delta-asymptotics, lem:6.3, prop:1.7.iv, ext:standard-fatou, def:laplacePsi
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#eps-delta-asymptotics | source/paper.txt#prop2.3-proof@L4182-L4192 | (6.32) from (6.30)
EDGE: lem:6.3 | source/paper.txt#prop2.3-proof@L4186-L4188 | E[X(1)-X(0)]=0
EDGE: prop:1.7.iv | source/paper.txt#prop2.3-proof@L4194-L4196 | support of X(1)-X(0) is not a singleton
EDGE: ext:standard-fatou | source/paper.txt#prop2.3-proof@L4188-L4194 | Fatou's lemma applied to F_y(X(1)-X(0))
EDGE: def:laplacePsi | source/paper.txt#prop2.3-proof@L4188-L4194 | E[e^{-yX}]=Psi(y)=1-eps(iy)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Includes the display at L4193 which the mechanical inventory mis-reads as a heading (inv:heading:L4193).

NODE: prop:2.3#nm-invariance
KIND: step
TITLE: m-n and T1 are independent of the choice of logarithms (n,m shift together)
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
CONTRACT_ID: D.prop.2.3.nm-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Leps->Leps+2 pi i k, Ldelta->Ldelta+2 pi i l
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: if Leps, Ldelta are replaced by Leps+2 pi i k, Ldelta+2 pi i l then n and m both increase by k+l, so m-n and T1 are unchanged (the shift 2 pi i(k+l) cancels against -i(m+n)pi)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5, eq:6.10, eq:6.20
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5 | source/paper.txt#prop2.3-proof@L4156-L4162 | n, m of Lemma 6.5 depend on the chosen logarithms
EDGE: eq:6.10 | source/paper.txt#prop2.3-proof@L4156-L4162 | choice of logarithms
EDGE: eq:6.20 | source/paper.txt#prop2.3-proof@L4156-L4162 | T1 is built from Lzeta_p, n, m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 P6. Not stated in the paper; needed only for the explicit route (so that 'm-n=2' computed on the explicit branch applies to the (n,m) of whatever logarithm the downstream T1 uses).

NODE: prop:2.3#m-minus-n#route-exclusion
KIND: route
TITLE: m-n=2 by the exponent bounds alpha in [1,2] (paper route)
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4196
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4196
CONTRACT_ID: D.prop.2.3.m-minus-n.route-exclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; alpha=(m-n)-theta/pi; theta in (pi/2,pi)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: alpha in [1,2] (alpha<1 and alpha>2 excluded) and theta/pi in (1/2,1) force the integer m-n to equal 2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#exclude-alpha-lt-1, prop:2.3#exclude-alpha-gt-2, rem:6.4
ROUTES: -
ROUTE_FOR: prop:2.3#m-minus-n
EDGE: prop:2.3#exclude-alpha-lt-1 | source/paper.txt#prop2.3-proof@L4163-L4181 | alpha>=1
EDGE: prop:2.3#exclude-alpha-gt-2 | source/paper.txt#prop2.3-proof@L4182-L4196 | alpha<=2
EDGE: rem:6.4 | source/paper.txt#prop2.3-proof@L4156-L4159 | theta=arccos(rho) in (pi/2,pi), so (m-n) in [1+theta/pi, 2+theta/pi] contains only the integer 2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route: the paper's 'only admissible exponent' argument.

NODE: prop:2.3#m-minus-n#route-explicit
KIND: route
TITLE: m-n=2 from the explicit branch (n=0, m=2) (AUTO-6)
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
CONTRACT_ID: D.prop.2.3.m-minus-n.route-explicit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; same as the paper route
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: on the explicit branch n=0, m=2; by invariance of m-n under change of logarithms, m-n=2 for the (n,m) used in T1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#nm-invariance, lem:A.8#epsilon-formula, lem:A.8#M-region, lem:A.3, lem:A.4, lem:6.5#arg-bookkeeping, rem:6.4
ROUTES: -
ROUTE_FOR: prop:2.3#m-minus-n
EDGE: prop:2.3#nm-invariance | source/paper.txt#prop2.3-proof@L4156-L4162 | m-n independent of the logarithm
EDGE: lem:A.8#epsilon-formula | source/paper.txt#prop2.3-proof@L4156-L4162 | eps/z^2=(sin(z/2)/(z/2))^2 M(e^{iz})
EDGE: lem:A.8#M-region | source/paper.txt#prop2.3-proof@L4156-L4162 | sector bound for the explicit branch
EDGE: lem:A.3 | source/paper.txt#prop2.3-proof@L4156-L4162 | non-vanishing on the real axis
EDGE: lem:A.4 | source/paper.txt#prop2.3-proof@L4156-L4162 | Re eps>=0 on the real axis
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#prop2.3-proof@L4156-L4162 | Arg eps+Arg delta=arg(zeta_p) on both sides of 0
EDGE: rem:6.4 | source/paper.txt#prop2.3-proof@L4156-L4162 | theta=theta_+
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 (S3 P6, section 2(c)): with the explicit branch the exclusion argument is not needed (it remains a valid independent confirmation). Modeled by top-level inputs.

NODE: prop:2.3#m-minus-n
KIND: step
TITLE: The integer m-n equals 2
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4196
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4196
CONTRACT_ID: D.prop.2.3.m-minus-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; n,m as in Lemma 6.5; theta=arg(lambda_+) in (pi/2,pi); alpha=(m-n)-theta/pi is the exponent in (6.30)-(6.31)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m-n=2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:6.4
ROUTES: prop:2.3#m-minus-n#route-exclusion, prop:2.3#m-minus-n#route-explicit
ROUTE_FOR: -
EDGE: rem:6.4 | source/paper.txt#prop2.3-proof@L4156-L4159 | theta=theta_+=arccos(rho)
EDGE: prop:2.3#m-minus-n#route-exclusion | source/paper.txt#prop2.3-proof@L4156-L4196 | alternative route: route-exclusion
EDGE: prop:2.3#m-minus-n#route-explicit | source/paper.txt#prop2.3-proof@L4156-L4196 | alternative route: route-explicit
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two routes: the paper's exponent exclusion, or the explicit branch (AUTO-6). The paper states 'we deduce m-n=2' before the exclusion argument (L4156-4160), proving it afterwards.

NODE: prop:2.3#theta-value
KIND: step
TITLE: (m-n)-theta/pi = 2-arccos(rho)/pi = 1+gamma^2/4 = d_S/2
STATEMENT_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
CONTRACT_ID: D.prop.2.3.theta-value
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; rho=-cos(gamma^2 pi/4), gamma in (0,sqrt 2); m-n=2; theta=arccos(rho)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (m-n)-theta/pi=2-(1/pi)arccos(-cos(gamma^2 pi/4))=2-(1-gamma^2/4)=1+gamma^2/4=d_S/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#m-minus-n, rem:6.4, eq:1.10#gamma-exists, def:rhoOfGamma, def:gammaOf, def:dS
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#m-minus-n | source/paper.txt#prop2.3-proof@L4156-L4162 | m-n=2
EDGE: rem:6.4 | source/paper.txt#prop2.3-proof@L4156-L4162 | theta=arccos(rho) in (pi/2,pi)
EDGE: eq:1.10#gamma-exists | source/paper.txt#prop2.3-proof@L4156-L4162 | rho=-cos(gamma^2 pi/4) with gamma in (0,sqrt 2)
EDGE: def:rhoOfGamma | source/paper.txt#prop2.3-proof@L4156-L4162 | rho(gamma)=-cos(gamma^2 pi/4)
EDGE: def:gammaOf | source/paper.txt#prop2.3-proof@L4156-L4162 | gamma=gamma(rho)
EDGE: def:dS | source/paper.txt#prop2.3-proof@L4156-L4162 | d_S=2+gamma^2/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: arccos(-cos x)=pi-x for x=gamma^2 pi/4 in (0,pi/2); elementary trigonometry kept as part of this step. The paper's '[1,2]' is as printed in the PDF.

NODE: prop:2.3#proof
KIND: claim
TITLE: Proof of Proposition 2.3 (assembly): c_s=sqrt(sigma_L/sigma_R)e^{c1/2}
STATEMENT_SOURCE: source/paper.txt#prop2.3@L1120-L1128
PROOF_SOURCE: source/paper.txt#prop2.3-proof@L4111-L4196
CONTRACT_ID: D.prop.2.3.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Psi(y)=G(iy), Phi(y)=H(iy) (2.5); d_S as in (1.13); sigma_L, sigma_R as in (1.7)
SOURCE_QUANTIFIERS: exists c_s>0
SOURCE_CONCLUSION: Psi(y)=1+c_s y^{d_S/2}+o(y^{d_S/2}) (2.6) and Phi(y)=1+(sigma_R/sigma_L)c_s y^{d_S/2}+o(y^{d_S/2}) (2.7) as y down to 0, with c_s:=sqrt(sigma_L/sigma_R)e^{c1/2}
CONSTANT_SCOPE: c_s depends only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.3#eps-delta-asymptotics, prop:2.3#theta-value, eq:6.9, def:dS, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.3#eps-delta-asymptotics | source/paper.txt#prop2.3-proof@L4146-L4155 | (6.30), (6.31): eps(iy), delta(iy) with exponent (m-n)-theta/pi
EDGE: prop:2.3#theta-value | source/paper.txt#prop2.3-proof@L4156-L4162 | exponent equals d_S/2
EDGE: eq:6.9 | source/paper.txt#prop2.3-proof@L4103-L4105 | Psi(y)=1-eps(iy), Phi(y)=1-delta(iy)
EDGE: def:dS | source/paper.txt#prop2.3-proof@L4156-L4162 | d_S
EDGE: eq:1.7 | source/paper.txt#prop2.3-proof@L4146-L4155 | sigma_L, sigma_R in c_s and in (2.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root prop:2.3 (owned by slice A; its DEPS already list prop:2.3#proof). Psi=1-eps(iy)=1+sqrt(sigma_L/sigma_R)e^{c1/2}y^{d_S/2}(1+o(1)), Phi=1-delta(iy)=1+sqrt(sigma_R/sigma_L)e^{c1/2}y^{d_S/2}(1+o(1)); positivity of c_s is immediate. The step 'Lemma 6.3 -> Jensen' enters through prop:2.3#iy-signs.

NODE: ext:bgt87-thm8.1.6
KIND: external
TITLE: BGT87 Theorem 8.1.6: Tauberian theorem for Laplace transforms with 1+nu expansion
STATEMENT_SOURCE: external:BGT87#thm8.1.6
PROOF_SOURCE: external:BGT87#proof
CONTRACT_ID: ext.bgt87-thm8.1.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X non-negative real random variable; nu in (0,1); constants mu1>0, C>0 with E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu}) as y down to 0
SOURCE_QUANTIFIERS: nu in (0,1); mu1>0, C>0
SOURCE_CONCLUSION: P(X>R)=(C nu/Gamma(1-nu)) R^{-nu-1}+o(R^{-nu-1}) as R->infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source citation of Lemma 6.11 (paper.txt:L4203). Statement transcribed from the paper's Lemma 6.11; S3 could not compare with the book (Q1). New ext ID.

NODE: lem:6.11#route-bgt87
KIND: route
TITLE: Lemma 6.11 via [BGT87, Theorem 8.1.6] (source route)
STATEMENT_SOURCE: source/paper.txt#lem6.11@L4203-L4214
PROOF_SOURCE: source/paper.txt#lem6.11@L4203-L4203
CONTRACT_ID: D.lem.6.11.route-bgt87
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a non-negative real-valued random variable; nu in (0,1); mu1>0, C>0; E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu}) as y down to 0
SOURCE_QUANTIFIERS: nu, mu1, C given; R -> infinity
SOURCE_CONCLUSION: P(X>R)=(C nu/Gamma(1-nu)) R^{-nu-1}+o(R^{-nu-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgt87-thm8.1.6
ROUTES: -
ROUTE_FOR: lem:6.11
EDGE: ext:bgt87-thm8.1.6 | source/paper.txt#lem6.11@L4203-L4203 | the cited Tauberian theorem gives the tail asymptotics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source route (the paper cites it and gives no proof).

NODE: lem:6.11#route-dlqg1
KIND: route
TITLE: Lemma 6.11 via the DLQG1 Laplace-Tauberian chain (integer-valued X, AUTO-3/AUTO-5)
STATEMENT_SOURCE: source/paper.txt#lem6.11@L4203-L4214
PROOF_SOURCE: external:DLQG1#laplace-tauberian-chain
CONTRACT_ID: D.lem.6.11.route-dlqg1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a non-negative integer-valued random variable (formalized in the generality used: X+1 with X=X(1)-X(0)); nu in (0,1); E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu})
SOURCE_QUANTIFIERS: as Lemma 6.11
SOURCE_CONCLUSION: P(X>R)=(C nu/Gamma(1-nu)) R^{-nu-1}+o(R^{-nu-1})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.11#step-one-plus-nu-glue
ROUTES: -
ROUTE_FOR: lem:6.11
EDGE: lem:6.11#step-one-plus-nu-glue | source/paper.txt#lem6.11@L4203-L4214 | glue from the 1+nu Laplace expansion to the tail asymptotic through the DLQG1 chain
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 / AUTO-5 (ERRATA): modeled by its top-level input only (canonical leaf ext:dlqg1-tauberian, defined in slice C). Caveat (S3 G11, Q1): Lemma 6.11 is the 1+nu expansion, not the below-one form of Lemma 5.9; the glue from the 1+nu Laplace expansion to the tail-sum Laplace transform (T_2(x)=integral_x^infty P(X>u)du, then Karamata and the monotone density theorem twice) is new work on the Lean side and is NOT a source step. DLQG1 real_tauberian_above_one is the characteristic-function version and is not the provider.

NODE: lem:6.11
KIND: lemma
TITLE: Tauberian theorem (above one): E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o implies P(X>R)~C nu/Gamma(1-nu) R^{-nu-1}
STATEMENT_SOURCE: source/paper.txt#lem6.11@L4203-L4214
PROOF_SOURCE: source/paper.txt#lem6.11-citation@L4203-L4203
CONTRACT_ID: D.lem.6.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a non-negative real-valued random variable; nu in (0,1); there exist constants mu1>0 and C>0 with E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu}) as y down to 0
SOURCE_QUANTIFIERS: nu in (0,1), mu1>0, C>0 given; R -> infinity (over integers in the application)
SOURCE_CONCLUSION: P(X>R)=(C nu/Gamma(1-nu)) R^{-nu-1}+o(R^{-nu-1}) as R -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:6.11#route-bgt87, lem:6.11#route-dlqg1
ROUTE_FOR: -
EDGE: lem:6.11#route-bgt87 | source/paper.txt#lem6.11@L4203-L4214 | alternative route: route-bgt87
EDGE: lem:6.11#route-dlqg1 | source/paper.txt#lem6.11@L4203-L4214 | alternative route: route-dlqg1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited classical result ([BGT87, Theorem 8.1.6]) with no proof in the paper; DEPS empty, any one route suffices. AUTO-5: applied only to integer X+1; graph node keeps the paper's statement. The exponent nu clashes with the step law nu (rename in Lean). S3: mu1 and the hypothesis C>0 are redundant (mu1=E[X] forced).

NODE: thm:1.9.vb#eq1.18
KIND: step
TITLE: Proof of (1.18): Lemma 6.11 applied to X(1)-X(0)+1 with (2.6); c_S=c_s (d_S/2-1)/Gamma(2-d_S/2)
STATEMENT_SOURCE: source/paper.txt#thm1.9-vb-1.18@L4216-L4221
PROOF_SOURCE: source/paper.txt#thm1.9-vb-1.18@L4216-L4221
CONTRACT_ID: D.thm.1.9.vb.eq1.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Prop 2.3 with constant c_s; X(1)-X(0)+1>=0 integer valued (Prop 1.7); nu:=d_S/2-1 in (0,1)
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: E[e^{-y(X+1)}]=e^{-y}Psi(y)=(1-y+O(y^2))Psi(y)=1-y+c_s y^{d_S/2}+o(y^{d_S/2}) (y^2=o(y^{d_S/2}) since d_S/2<2), so Lemma 6.11 gives P(X(1)-X(0)>k)=c_S k^{-d_S/2}+o(k^{-d_S/2}) with c_S=c_s(d_S/2-1)/Gamma(2-d_S/2)>0 (the relation of Remark 2.4), mu1=1, C=c_s
CONSTANT_SCOPE: c_S determined by c_s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.11, prop:2.3, def:dS, def:laplacePsi, prop:1.7.iii, eq:2.4#support-sdp
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.11 | source/paper.txt#thm1.9-vb-1.18@L4216-L4219 | Tauberian lemma applied to X+1 with nu=d_S/2-1, mu1=1, C=c_s
EDGE: prop:2.3 | source/paper.txt#thm1.9-vb-1.18@L4216-L4219 | the Laplace expansion (2.6) of Psi
EDGE: def:dS | source/paper.txt#thm1.9-vb-1.18@L4216-L4221 | d_S=2+gamma^2/2, so d_S/2 in (1,3/2) and nu in (0,1/2)
EDGE: def:laplacePsi | source/paper.txt#thm1.9-vb-1.18@L4216-L4219 | E[e^{-y(X+1)}]=e^{-y}Psi(y)
EDGE: prop:1.7.iii | source/paper.txt#thm1.9-vb-1.18@L4216-L4219 | X(1)-X(0)+1>=0, integer valued
EDGE: eq:2.4#support-sdp | source/paper.txt#thm1.9-vb-1.18@L4216-L4219 | support on Z>=-1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Records the relation of Remark 2.4 (Remark 2.4 is node rem:2.4, consumed by thm:1.9.vb#step1-notation). S3 P11: the shift R=k+1 (P(X>k)=P(X+1>k+1)) and y^2=o(y^alpha) are left implicit by the paper; the relation c_S=c_s(d_S/2-1)/Gamma(2-d_S/2) is as printed.

NODE: eq:6.33
KIND: claim
TITLE: Tail of Y(1)-Y(0): P(Y(1)-Y(0)>k)=(sigma_R/sigma_L) c_S k^{-d_S/2}+o(k^{-d_S/2})
STATEMENT_SOURCE: source/paper.txt#eq6.33@L4222-L4225
PROOF_SOURCE: source/paper.txt#eq6.33@L4222-L4225
CONTRACT_ID: D.eq.6.33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Prop 2.3; Y(1)-Y(0)+1>=0
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: P(Y(1)-Y(0)>k)=(sigma_R/sigma_L) c_S k^{-d_S/2}+o(k^{-d_S/2}) (6.33)
CONSTANT_SCOPE: same c_S as in (1.18)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.11, prop:2.3, def:laplacePhi, prop:4.2.iii, thm:1.9.vb#eq1.18
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.11 | source/paper.txt#eq6.33@L4222-L4224 | apply to Y(1)-Y(0)+1 with C=(sigma_R/sigma_L)c_s
EDGE: prop:2.3 | source/paper.txt#eq6.33@L4222-L4224 | the Laplace expansion (2.7) of Phi
EDGE: def:laplacePhi | source/paper.txt#eq6.33@L4222-L4224 | E[e^{-y(Y+1)}]=e^{-y}Phi(y)
EDGE: prop:4.2.iii | source/paper.txt#eq6.33@L4222-L4224 | Y(1)-Y(0)+1>=0
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#eq6.33@L4222-L4224 | same relation c_S=c_s(d_S/2-1)/Gamma(2-d_S/2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Exactly in the same way' (L4222): reuse of the (1.18) argument with the constant (sigma_R/sigma_L)c_s (S3 G11 pattern).

NODE: lem:6.12#reduction
KIND: step
TITLE: Trivial cases and large-parameter reduction (t^alpha/m large, theta t>=1)
STATEMENT_SOURCE: source/paper.txt#lem6.12-reduction@L4244-L4251
PROOF_SOURCE: source/paper.txt#lem6.12-reduction@L4244-L4251
CONTRACT_ID: D.lem.6.12.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1,2); (Z_l) i.i.d., E[Z_1]=0, Z_1>=-1, P(Z_1>t)<=C0 t^{-alpha} for t>=1; m in N, t>=1
SOURCE_QUANTIFIERS: constants c, C depend only on the law of Z_1
SOURCE_CONCLUSION: the case Z_1=0 a.s. is trivial; if t^alpha/m is bounded the claim follows by enlarging C, so assume t^alpha/m large (and, since m>=1, theta t>=1 for the fixed theta in (0,1/2))
CONSTANT_SCOPE: C depends only on (alpha, C0) (S3: not on the full law)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 P8(a): 'theta t>=1' uses m>=1 (t^alpha>=K m>=K). Reduction step; no dependencies (premises of the lemma are local).

NODE: lem:6.12#truncation
KIND: step
TITLE: Truncation and centering: (6.35)-(6.37)
STATEMENT_SOURCE: source/paper.txt#lem6.12-step1@L4252-L4273
PROOF_SOURCE: source/paper.txt#lem6.12-step1@L4252-L4273
CONTRACT_ID: D.lem.6.12.truncation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.12; theta in (0,1/2); W_l:=Z_l 1{Z_l<=theta t}, W^_l:=W_l-E[W_l]
SOURCE_QUANTIFIERS: theta chosen later
SOURCE_CONCLUSION: P(sum Z_l>t)<=m P(Z_1>theta t)+P(sum Z_l 1{Z_l<=theta t}>t) (6.35); m P(Z_1>theta t)<=C0 theta^{-alpha} m t^{-alpha} (6.36); E[W_l]=-E[Z_l 1{Z_l>theta t}]<=0 so P(sum Z_l 1{Z_l<=theta t}>t)<=P(sum W^_l>t) (6.37)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.12#reduction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.12#reduction | source/paper.txt#lem6.12-step1@L4247-L4251 | large-parameter regime
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The union bound in (6.35) and the elementary bound (6.36) are routine (below the step threshold); the truncation level theta t and the centering W^_l are the construction recorded here.

NODE: lem:6.12#truncated-variance
KIND: step
TITLE: E[W_l^2]<=C (theta t)^{2-alpha} and W^_l<=C theta t
STATEMENT_SOURCE: source/paper.txt#lem6.12-step1@L4274-L4283
PROOF_SOURCE: source/paper.txt#lem6.12-step1@L4274-L4283
CONTRACT_ID: D.lem.6.12.truncated-variance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.12; theta t>=1; Z_l>=-1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[W_l^2]<=1+2 integral_0^{theta t} s P(Z_l>s) ds<=1+2 integral_0^1 s ds+2 integral_1^{theta t} s P(Z_l>s) ds<=C(theta t)^{2-alpha} (uses alpha<2); W^_l<=C theta t because W_l<=theta t and E[W_l]>=-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.12#reduction, lem:6.12#truncation
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.12#reduction | source/paper.txt#lem6.12-step1@L4274-L4281 | theta t>=1
EDGE: lem:6.12#truncation | source/paper.txt#lem6.12-step1@L4259-L4273 | definition of W_l, W^_l
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Estimate (threshold: nontrivial estimate). S3 P8(c): E[W^_l^2]<=E[W_l^2].

NODE: lem:6.12#bennett-bound
KIND: step
TITLE: Bennett's inequality and choice of theta: P(sum W^_l>t)<=m t^{-alpha} (6.38)
STATEMENT_SOURCE: source/paper.txt#lem6.12-step1@L4283-L4335
PROOF_SOURCE: source/paper.txt#lem6.12-step1@L4283-L4335
CONTRACT_ID: D.lem.6.12.bennett-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.12; V:=sum E[W^_l^2]<=C m (theta t)^{2-alpha}; h(q)=(1+q)log(1+q)-q; q:=C theta t^2/V
SOURCE_QUANTIFIERS: theta chosen small, then the lower bound on t^alpha/m increased
SOURCE_CONCLUSION: P(sum W^_l>t)<=exp(-(V/(C theta t)^2) h(C theta t^2/V)); h(q)/q>=c log(1+q) for q>=1; for theta small and t^alpha/m large the exponent is at least log(t^alpha/m), so P(sum W^_l>t)<=(t^alpha/m)^{-1}=m t^{-alpha} (6.38); with (6.35)-(6.37): P(sum Z_l>t)<=C0 theta^{-alpha} m t^{-alpha}+m t^{-alpha}<=C m t^{-alpha}
CONSTANT_SCOPE: theta depends only on (alpha, C0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dl01-bennett, lem:6.12#truncated-variance, lem:6.12#truncation, lem:6.12#reduction
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dl01-bennett | source/paper.txt#lem6.12-step1@L4283-L4290 | Bennett's inequality [DL01, Exercise 2.2 in Section 2.6]
EDGE: lem:6.12#truncated-variance | source/paper.txt#lem6.12-step1@L4274-L4283 | variance bound V and the bound W^_l<=C theta t
EDGE: lem:6.12#truncation | source/paper.txt#lem6.12-step1@L4252-L4273 | reduction of the upper tail to the centered truncated sum (6.35)-(6.37)
EDGE: lem:6.12#reduction | source/paper.txt#lem6.12-step1@L4301-L4312 | "m sufficiently large" and "increasing the lower bound on t^alpha/m": the large-parameter regime
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 P8(b): Bennett is applied with the exact variance sum and then V is replaced by its upper bound (monotonicity of V h(bt/V)); unstated in the paper. S3 G12 notes DLQG1 heavyTail_maximal as an alternative Lean route for the whole lemma (not an adopted AUTO decision; no route node).

NODE: eq:6.39
KIND: claim
TITLE: Exponential moment bound E[e^{-lambda Z_1}]<=e^{C lambda^alpha} for lambda in (0,1] (6.39)
STATEMENT_SOURCE: source/paper.txt#eq6.39@L4336-L4378
PROOF_SOURCE: source/paper.txt#eq6.39@L4336-L4378
CONTRACT_ID: D.eq.6.39
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1,2); Z_1 as in Lemma 6.12 (E[Z_1]=0, Z_1>=-1, P(Z_1>s)<=C0 s^{-alpha} for s>=1)
SOURCE_QUANTIFIERS: lambda in (0,1]
SOURCE_CONCLUSION: E[e^{-lambda Z_1}]<=e^{C lambda^alpha}: E[e^{-lambda Z_1}]=1+E[e^{-lambda Z_1}-1+lambda Z_1]; the integrand is <=C lambda^2 on {-1<=Z_1<0} and <=C min(lambda^2 Z_1^2,lambda Z_1) on {Z_1>=0}; the latter has expectation <=lambda^2 E[Z_1^2 1{0<=Z_1<=1/lambda}]+lambda E[Z_1 1{Z_1>1/lambda}]<=C lambda^alpha (tail integrals, using 1<alpha<2)
CONSTANT_SCOPE: C depends only on (alpha, C0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Nontrivial estimate with two tail integrals (alpha<2 for the second-moment piece, alpha>1 for the first-moment piece; S3 section 1.3). Premises local to Lemma 6.12.

NODE: lem:6.12#lower-tail
KIND: step
TITLE: Lower tail P(sum Z_l<-t)<=C m t^{-alpha} by Markov and the choice of lambda
STATEMENT_SOURCE: source/paper.txt#lem6.12-step2@L4379-L4416
PROOF_SOURCE: source/paper.txt#lem6.12-step2@L4379-L4416
CONTRACT_ID: D.lem.6.12.lower-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.12; lambda:=min{1,(t/(2Cm))^{1/(alpha-1)}}
SOURCE_QUANTIFIERS: lambda chosen as above
SOURCE_CONCLUSION: P(sum Z_l<-t)=P(exp(-lambda sum Z_l)>e^{lambda t})<=exp(-lambda t+C m lambda^alpha)<=e^{-lambda t/2} (since C m lambda^alpha<=lambda t/2); then e^{-lambda t/2}<=C m t^{-alpha} (for lambda=1: e^{-t/2}<=C t^{-alpha}; otherwise lambda t/2=c(t^alpha/m)^{1/(alpha-1)} and e^{-c x^{1/(alpha-1)}}<=C x^{-1})
CONSTANT_SCOPE: C depends only on (alpha, C0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.39, lem:6.12#reduction
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.39 | source/paper.txt#lem6.12-step2@L4379-L4388 | exponential moment bound in Markov's inequality
EDGE: lem:6.12#reduction | source/paper.txt#lem6.12-step2@L4400-L4416 | reduction to large t^alpha/m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Markov's inequality is routine; the choice of lambda is a witness/parameter choice (threshold).

NODE: lem:6.12
KIND: lemma
TITLE: Maximal-type tail bound P(abs(sum_{l<=m} Z_l)>t)<=C m t^{-alpha}
STATEMENT_SOURCE: source/paper.txt#lem6.12@L4230-L4237
PROOF_SOURCE: source/paper.txt#lem6.12-proof@L4243-L4416
CONTRACT_ID: D.lem.6.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1,2); (Z_l)_{l>=1} i.i.d. with E[Z_1]=0, Z_1>=-1 a.s., P(Z_1>t)<=C0 t^{-alpha} for all t>=1
SOURCE_QUANTIFIERS: alpha, C0 fixed; exists C>0; for all m in N and all t>=1
SOURCE_CONCLUSION: P(abs(sum_{l=1}^m Z_l)>t)<=C m t^{-alpha} (6.34)
CONSTANT_SCOPE: C depends only on the law of Z_1 (in fact only on alpha and C0, S3)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.12#bennett-bound, lem:6.12#lower-tail
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.12#bennett-bound | source/paper.txt#lem6.12-proof@L4247-L4335 | upper tail (Step 1)
EDGE: lem:6.12#lower-tail | source/paper.txt#lem6.12-proof@L4336-L4416 | lower tail (Step 2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement uses abs(sum) so both tails are needed. Local Z_l, C0 are the lemma's own premises, not globally assumed; the application (Step 3 of (1.19)-(1.20)) discharges them. S3 Q5: recommended Infrastructure theorem, not a frozen anchor.

NODE: thm:1.9.vb#step1-notation
KIND: step
TITLE: Step 1: notation X_s, Y_r, T_b, S_a and tails of X_1, Y_1
STATEMENT_SOURCE: source/paper.txt#vb-step1@L4424-L4458
PROOF_SOURCE: source/paper.txt#vb-step1@L4424-L4458
CONTRACT_ID: D.thm.1.9.vb.step1-notation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; notation of Cor 4.8: X', Y' independent copies of X, Y; (1.18), (6.33)
SOURCE_QUANTIFIERS: a,b in N0; k -> infinity
SOURCE_CONCLUSION: X_s:=X'(s)-X'(s-1)+1, Y_r:=Y'(r)-Y'(r-1)+1 in Z>=0 a.s., i.i.d. within each family and independent across families; P(X_1>k)~c_S k^{-d_S/2}, P(Y_1>k)~(sigma_R/sigma_L)c_S k^{-d_S/2}; T_b:=sum_{s<=b}X_s, S_a:=sum_{r<=a}Y_r, T_0=S_0=0; A, B as in Cor 4.8 with P(E^k_ij)=nu(-i,j)/nu(1,-1)
CONSTANT_SCOPE: c_S as in Remark 2.4
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8, prop:4.5, def:EEvent, thm:1.9.vb#eq1.18, eq:6.33, prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:4.2.i, prop:4.2.ii, prop:4.2.iii, prop:4.2.v, rem:2.4
ROUTES: -
ROUTE_FOR: -
EDGE: cor:4.8 | source/paper.txt#vb-step1@L4424-L4425 | A, B, E^k_ij and the copies X', Y'
EDGE: prop:4.5 | source/paper.txt#vb-step1@L4451-L4458 | P(E^k_ij)=nu(-i,j)/nu(1,-1)
EDGE: def:EEvent | source/paper.txt#vb-step1@L4446-L4458 | E^k_ij as in (4.8)
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#vb-step1@L4426-L4434 | tail of X_1 and the relation c_S=c_s(...) of Remark 2.4
EDGE: eq:6.33 | source/paper.txt#vb-step1@L4426-L4434 | tail of Y_1
EDGE: prop:1.7.i | source/paper.txt#vb-step1@L4426-L4427 | independent increments of X'
EDGE: prop:1.7.ii | source/paper.txt#vb-step1@L4426-L4427 | identically distributed increments of X'
EDGE: prop:1.7.iii | source/paper.txt#vb-step1@L4426-L4427 | X_s in Z>=0
EDGE: prop:4.2.i | source/paper.txt#vb-step1@L4426-L4427 | independent increments of Y'
EDGE: prop:4.2.ii | source/paper.txt#vb-step1@L4426-L4427 | identically distributed increments of Y'
EDGE: prop:4.2.iii | source/paper.txt#vb-step1@L4426-L4427 | Y_r in Z>=0
EDGE: prop:4.2.v | source/paper.txt#vb-step1@L4426-L4427 | independence of Y' and X' restricted to [0,infinity)
EDGE: rem:2.4 | source/paper.txt#vb-step1@L4432-L4434 | c_S = c_s (d_S/2-1)/Gamma(2-d_S/2) "as in Remark 2.4"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Letters S, T are swapped relative to section 5.4 (S3 T3(c)): here T from X, S from Y. Independence of the two families (Prop 4.2(v)) is used in Steps 2-3.

NODE: thm:1.9.vb#step1-mixture
KIND: step
TITLE: Conditional-law representation: given (A,B)=(a,b), X(0)-X(-1) =d T_b-S_a+a-b
STATEMENT_SOURCE: source/paper.txt#vb-step1@L4437-L4458
PROOF_SOURCE: source/paper.txt#vb-step1@L4437-L4458
CONTRACT_ID: D.thm.1.9.vb.step1-mixture
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Cor 4.8: X(0)-X(-1) =d -Y'(A)+X'(B) conditionally on the E^k_ij and (A,B), with (Y',X') independent of them; Y'(a)=S_a-a, X'(b)=T_b-b
SOURCE_QUANTIFIERS: a,b in N0
SOURCE_CONCLUSION: X(0)-X(-1) =d T_B-S_A+A-B; conditional on {A=a,B=b}, X(0)-X(-1) =d T_b-S_a+a-b; equivalently P(X(0)-X(-1)>k)=sum_{a,b}P(A=a,B=b)P(T_b-S_a+a-b>k) (and the same for <-k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8, thm:1.9.vb#step1-notation, prop:4.5
ROUTES: -
ROUTE_FOR: -
EDGE: cor:4.8 | source/paper.txt#vb-step1@L4437-L4445 | -Y'(A)+X'(B) with (Y',X') independent of the events and (A,B)
EDGE: thm:1.9.vb#step1-notation | source/paper.txt#vb-step1@L4437-L4445 | definition of T_b, S_a in terms of X', Y'
EDGE: prop:4.5 | source/paper.txt#vb-step1@L4451-L4458 | law of the events, hence of (A,B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conditional-law claim (threshold). As in the LDP case (thm:1.9.va#step3-mixture, S2 P7): a=0 and b=0 have positive probability and are used; conditioning on null events must be avoided (use the mixture over the law of (A,B)).

NODE: eq:6.40
KIND: claim
TITLE: Tail asymptotics of T_m and S_m for fixed m in N0
STATEMENT_SOURCE: source/paper.txt#vb-step2@L4460-L4465
PROOF_SOURCE: source/paper.txt#vb-step2@L4460-L4465
CONTRACT_ID: D.eq.6.40
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; notation of Step 1
SOURCE_QUANTIFIERS: each fixed m in N0; k -> infinity
SOURCE_CONCLUSION: P(T_m>k)~m c_S k^{-d_S/2} and P(S_m>k)~m (sigma_R/sigma_L) c_S k^{-d_S/2} (6.40)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb#step1-notation, thm:1.9.va#step2-lower, thm:1.9.va#step2-upper
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#step1-notation | source/paper.txt#vb-step2@L4460-L4463 | i.i.d. X_s, Y_r with the regularly varying tails of Step 1
EDGE: thm:1.9.va#step2-lower | source/paper.txt#vb-step2@L4460-L4463 | template: P(S_a>k)>=1-(1-P_Y(k))^a ~ a P_Y(k) from max_r Y_r>k
EDGE: thm:1.9.va#step2-upper | source/paper.txt#vb-step2@L4460-L4463 | template: truncation upper bound a P_Y((1-eps)k)+C(a,2)P_Y(eps k/(a-1))^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'The proof is identical to the one below (5.42)' (L4461): an adapted proof with the listed changes: the summands X_s, Y_r are the non-negative Z>=0 variables of Step 1 with tail exponent d_S/2 in (1,2) (instead of d_L/2 in (0,1)) and constants c_S, (sigma_R/sigma_L)c_S; the argument (lower bound by one large summand, upper bound by union and the quadratic term O(k^{-d_S}) = o(k^{-d_S/2})) is unchanged. S3 P7.

NODE: thm:1.9.vb#step2-conditional
KIND: step
TITLE: Step 2: conditional tails given (A,B)=(a,b) with a deterministic shift a-b
STATEMENT_SOURCE: source/paper.txt#vb-step2@L4466-L4482
PROOF_SOURCE: source/paper.txt#vb-step2@L4466-L4482
CONTRACT_ID: D.thm.1.9.vb.step2-conditional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; a,b in N0 fixed; X(0)-X(-1) =d T_b-S_a+a-b conditionally; T_b, S_a independent, non-negative
SOURCE_QUANTIFIERS: each fixed (a,b); k -> infinity
SOURCE_CONCLUSION: P(X(0)-X(-1)>k | A=a,B=b) ~ b c_S k^{-d_S/2} and P(X(0)-X(-1)<-k | A=a,B=b) ~ a (sigma_R/sigma_L) c_S k^{-d_S/2}; the rate of convergence may depend on a and b
CONSTANT_SCOPE: rates depend on (a,b)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb#step1-mixture, eq:6.40, thm:1.9.va#step3-left, eq:5.45
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#step1-mixture | source/paper.txt#vb-step2@L4466-L4468 | conditional law T_b-S_a+a-b
EDGE: eq:6.40 | source/paper.txt#vb-step2@L4469-L4475 | tails of T_b and S_a for fixed b, a
EDGE: thm:1.9.va#step3-left | source/paper.txt#vb-step2@L4470-L4482 | template: the argument for (5.45), here with S, T roles swapped and a shift
EDGE: eq:5.45 | source/paper.txt#vb-step2@L4470-L4482 | template: upper bound by dropping the independent non-negative variable, lower bound P(T_b>(1+eps)k)P(S_a<=eps k)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Using the same proof used for (5.45)': adapted proof (S3 P7): roles of S and T are swapped relative to (5.45) and the deterministic shift a-b is absorbed because (k+-(a-b))^{-alpha}~k^{-alpha}; independence of T_b and S_a (Prop 4.2(v), used in Step 1) is needed for the lower bound.

NODE: thm:1.9.vb#step3-uniform-bound
KIND: step
TITLE: Step 3: uniform bound k^{d_S/2}P(X(0)-X(-1)>k | A,B)<=C(A+B) via Lemma 6.12
STATEMENT_SOURCE: source/paper.txt#vb-step3@L4485-L4525
PROOF_SOURCE: source/paper.txt#vb-step3@L4485-L4525
CONTRACT_ID: D.thm.1.9.vb.step3-uniform-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; alpha:=d_S/2 in (1,2); centered variables X_s-1=X'(s)-X'(s-1) and Y_r-1=Y'(r)-Y'(r-1) with mean 0 (Lemma 6.3) and >=-1; T~_b:=T_b-b, S~_a:=S_a-a; given (A,B)=(a,b): X(0)-X(-1) =d T~_b-S~_a
SOURCE_QUANTIFIERS: C independent of a, b; k>=2
SOURCE_CONCLUSION: applying Lemma 6.12 with t=k/2: P(X(0)-X(-1)>k | A=a,B=b)<=P(T~_b>k/2)+P(S~_a<-k/2)<=C(a+b)k^{-d_S/2} and P(X(0)-X(-1)<-k | A=a,B=b)<=P(T~_b<-k/2)+P(S~_a>k/2)<=C(a+b)k^{-d_S/2}; consequently k^{d_S/2}P(X(0)-X(-1)>k | A,B)<=C(A+B) and the same for <-k
CONSTANT_SCOPE: C independent of a and b (depends on the laws of X(1)-X(0), Y(1)-Y(0))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.12, lem:6.3, thm:1.9.vb#step1-notation, thm:1.9.vb#step1-mixture, thm:1.9.vb#eq1.18, eq:6.33, prop:1.7.iii, prop:4.2.iii, def:dS
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.12 | source/paper.txt#vb-step3@L4490-L4510 | (6.34) for the centered variables with alpha=d_S/2 in (1,2)
EDGE: lem:6.3 | source/paper.txt#vb-step3@L4494-L4496 | X_s-1, Y_r-1 have mean zero
EDGE: thm:1.9.vb#step1-mixture | source/paper.txt#vb-step3@L4497-L4504 | conditional law T~_b-S~_a given (A,B)
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#vb-step3@L4490-L4492 | tail bound P(Z>t)<=C0 t^{-alpha} for X(1)-X(0)
EDGE: eq:6.33 | source/paper.txt#vb-step3@L4490-L4492 | tail bound for Y(1)-Y(0)
EDGE: prop:1.7.iii | source/paper.txt#vb-step3@L4494-L4496 | bounded below by -1
EDGE: prop:4.2.iii | source/paper.txt#vb-step3@L4494-L4496 | bounded below by -1
EDGE: thm:1.9.vb#step1-notation | source/paper.txt#vb-step3@L4490-L4492 | X_s-1=X'(s)-X'(s-1), Y_r-1=Y'(r)-Y'(r-1): the i.i.d. variables to which Lemma 6.12 is applied
EDGE: def:dS | source/paper.txt#vb-step3@L4486-L4489 | alpha:=d_S/2 in (1,2) (hypothesis alpha in (1,2) of Lemma 6.12)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 P9/G13. Lemma 6.12 needs P(Z>t)<=C0 t^{-alpha} for all real t>=1; this follows from (1.18)/(6.33) at integers k and monotonicity, with C0 depending on the law (not stated by the paper). S3 T2: alpha=d_S/2 lies in (1,3/2) since gamma in (0,sqrt 2) (the transcript prints (1,2)). The union bound over the two terms is routine.

NODE: thm:1.9.vb#step3-dominated
KIND: step
TITLE: Dominated convergence for the mixture: (1.19)-(1.20) with (1.21)
STATEMENT_SOURCE: source/paper.txt#vb-step3@L4526-L4545
PROOF_SOURCE: source/paper.txt#vb-step3@L4526-L4545
CONTRACT_ID: D.thm.1.9.vb.step3-dominated
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; Step 2 pointwise limits; Step 3 bound C(A+B); E[A]=sigma_L^2/(2nu(1,-1)), E[B]=-rho sigma_L sigma_R/nu(1,-1) finite
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: k^{d_S/2}P(X(0)-X(-1)>k)=E[k^{d_S/2}P(X(0)-X(-1)>k | A,B)] -> c_S E[B]=c_S(-rho)sigma_L sigma_R/nu(1,-1)=:c_S^+ and k^{d_S/2}P(X(0)-X(-1)<-k) -> (sigma_R/sigma_L)c_S E[A]=c_S sigma_L sigma_R/(2nu(1,-1))=:c_S^- (1.19)-(1.21)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb#step2-conditional, thm:1.9.vb#step3-uniform-bound, thm:1.9.va#step4-moments-AB, thm:1.9.vb#step1-mixture, ext:standard-dominated-convergence
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#step2-conditional | source/paper.txt#vb-step3@L4526-L4540 | pointwise limits for each (a,b)
EDGE: thm:1.9.vb#step3-uniform-bound | source/paper.txt#vb-step3@L4518-L4525 | domination by C(A+B)
EDGE: thm:1.9.va#step4-moments-AB | source/paper.txt#vb-step3@L4526-L4532 | E[A], E[B] and integrability of A+B: the same direct computation as in section 5.4
EDGE: thm:1.9.vb#step1-mixture | source/paper.txt#vb-step3@L4532-L4545 | the unconditional probability is the mixture over the law of (A,B)
EDGE: ext:standard-dominated-convergence | source/paper.txt#vb-step3@L4532-L4545 | dominated convergence for the countable mixture
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper text writes E[k^{d_S/2}P(...|A,B)]; read as the mixture over the law of (A,B) (S2 P7 pattern). The values E[A], E[B] are those of the LDP case ('a direct computation'; the gap S2 G11 is recorded on thm:1.9.va#step4-moments-AB), reused from slice C. S3 numerics for the triangulation, uniform and Schnyder laws agree (c_S^+/c_S^- = -2 rho).

NODE: thm:1.9.vb#step4-centered
KIND: step
TITLE: Step 4: E[X(0)-X(-1)]=0 via -Y'(A)+X'(B), integrability and centered walks
STATEMENT_SOURCE: source/paper.txt#vb-step4@L4546-L4569
PROOF_SOURCE: source/paper.txt#vb-step4@L4546-L4569
CONTRACT_ID: D.thm.1.9.vb.step4-centered
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X(0)-X(-1) =d -Y'(A)+X'(B) (Cor 4.8); X', Y' random walks with centered integrable increments (Lemma 6.3); E[A+B]<infinity; (X',Y') independent of (A,B)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: -Y'(A)+X'(B) is integrable (increments integrable, E[A+B]<infinity); E[X(0)-X(-1)]=E[E[-Y'(A)+X'(B) | A,B]]=0 because E[X'(B) | A,B]=E[Y'(A) | A,B]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:4.8, lem:6.3, thm:1.9.va#step4-moments-AB, prop:1.7.i, prop:1.7.ii, prop:4.2.i, prop:4.2.ii
ROUTES: -
ROUTE_FOR: -
EDGE: cor:4.8 | source/paper.txt#vb-step4@L4549-L4556 | X(0)-X(-1) =d -Y'(A)+X'(B), (Y',X') independent of (A,B)
EDGE: lem:6.3 | source/paper.txt#vb-step4@L4551-L4553 | E[X(1)-X(0)]=E[Y(1)-Y(0)]=0, integrable increments
EDGE: thm:1.9.va#step4-moments-AB | source/paper.txt#vb-step4@L4554-L4558 | E[A+B]<infinity
EDGE: prop:1.7.i | source/paper.txt#vb-step4@L4562-L4566 | X' has independent increments
EDGE: prop:1.7.ii | source/paper.txt#vb-step4@L4562-L4566 | X' has identically distributed increments
EDGE: prop:4.2.i | source/paper.txt#vb-step4@L4562-L4566 | Y' has independent increments
EDGE: prop:4.2.ii | source/paper.txt#vb-step4@L4562-L4566 | Y' has identically distributed increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Wald-type computation for a random index independent of the walk (conditional-expectation claim). S3 G13b: size S.

NODE: thm:1.9.vb#proof
KIND: claim
TITLE: Proof of Theorem 1.9 (vb): (1.18)-(1.21) (assembly)
STATEMENT_SOURCE: source/paper.txt#thm1.9-vb@L493-L511
PROOF_SOURCE: source/paper.txt#vb-proof@L4216-L4545
CONTRACT_ID: D.thm.1.9.vb.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X the Busemann function of Prop 1.5; d_S as in (1.13); sigma_L, sigma_R, rho, nu as in (1.6)-(1.9)
SOURCE_QUANTIFIERS: exists c_S>0 (one constant for (1.18)-(1.20))
SOURCE_CONCLUSION: P(X(1)-X(0)>k)=c_S k^{-d_S/2}+o(.) (1.18), P(X(0)-X(-1)>k)=c_S^+ k^{-d_S/2}+o(.) (1.19), P(X(0)-X(-1)<-k)=c_S^- k^{-d_S/2}+o(.) (1.20) with c_S^+=c_S(-rho)sigma_L sigma_R/nu(1,-1), c_S^-=c_S sigma_L sigma_R/(2nu(1,-1)) (1.21)
CONSTANT_SCOPE: c_S depends only on Omega
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.9.vb#eq1.18, thm:1.9.vb#step3-dominated
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#vb-proof@L4216-L4221 | (1.18) with c_S=c_s(d_S/2-1)/Gamma(2-d_S/2)>0
EDGE: thm:1.9.vb#step3-dominated | source/paper.txt#vb-proof@L4526-L4545 | (1.19)-(1.20) with the constants (1.21)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root thm:1.9.vb (owned by slice A; its DEPS already list thm:1.9.vb#proof). The Tauberian step (Lemma 6.11) enters through thm:1.9.vb#eq1.18 and eq:6.33 (both routes on lem:6.11); Step 1 (notation), (6.40), Step 2 and Step 3 uniform bound feed thm:1.9.vb#step3-dominated through its DEPS (closure by the dominated step). The shared witness is c_S.

NODE: thm:1.9.vb_centered#proof
KIND: claim
TITLE: Proof of Theorem 1.9 (vb), last sentence: E[X(0)-X(-1)]=E[X(1)-X(0)]=0 (assembly)
STATEMENT_SOURCE: source/paper.txt#thm1.9-vb-centered@L513-L513
PROOF_SOURCE: source/paper.txt#vb-step4@L4546-L4569
CONTRACT_ID: D.thm.1.9.vb_centered.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; standing asm:weights; X the Busemann function of Prop 1.5
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X(0)-X(-1)]=E[X(1)-X(0)]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3, thm:1.9.vb#step4-centered
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3 | source/paper.txt#vb-step4@L4551-L4553 | E[X(1)-X(0)]=0 (Lemma 6.3)
EDGE: thm:1.9.vb#step4-centered | source/paper.txt#vb-step4@L4546-L4569 | E[X(0)-X(-1)]=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root thm:1.9.vb_centered (owned by slice A; its DEPS already list thm:1.9.vb_centered#proof). Step 4 of the proof of (1.19)-(1.20) is the proof (L4546-4569), the integrability of the Lean statement comes from the same steps.

NODE: ext:dur19-thm3.3.18
KIND: external
TITLE: Durrett [Dur19, Theorem 3.3.18]: expansion of a characteristic function with finite mean
STATEMENT_SOURCE: external:Dur19#thm3.3.18
PROOF_SOURCE: external:Dur19#proof
CONTRACT_ID: ext.dur19-thm3.3.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X real random variable with E abs(X)<infinity
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[e^{itX}]=1+itE[X]+o(t) as t->0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at paper.txt:L3642 (Lemma 6.3). New ext ID.

NODE: ext:dl01-bennett
KIND: external
TITLE: Bennett's inequality [DL01, Exercise 2.2 in Section 2.6]
STATEMENT_SOURCE: external:DL01#bennett-exercise2.2.2.6
PROOF_SOURCE: external:DL01#proof
CONTRACT_ID: ext.dl01-bennett
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: independent centered random variables Y_l with Y_l<=b, V>=sum E[Y_l^2]
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: P(sum Y_l>t)<=exp(-(V/b^2) h(bt/V)), h(q)=(1+q)log(1+q)-q
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at paper.txt:L4282 (Lemma 6.12). New ext ID.

NODE: ext:bgw26a-prop3.3
KIND: external
TITLE: [BGW26a, Proposition 3.3]: infinitely many cut vertices of the quadrant map
STATEMENT_SOURCE: external:BGW26a#prop3.3
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-prop3.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; the quadrant map under the relevant infinite-volume law
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a.s. the map has infinitely many cut vertices (vertices on both the left and right boundary through which every directed path passes)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at paper.txt:L3629-L3631 (Lemma 6.3). Statement as described by S3 P2 (busemann.txt:L1559: quadrant map has infinitely many cut vertices); its identification with beta_0^V and beta_0^R in M_{0,inf} is [BGW26a, Prop 4.1] (ext:bgw26a-prop4.1, slice A). New ext ID.

NODE: ext:standard-jensen
KIND: external
TITLE: Jensen's inequality
STATEMENT_SOURCE: external:standard#jensen
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-jensen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi convex, Z integrable with phi(Z) integrable (or bounded below)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[phi(Z)]>=phi(E[Z])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Invoked in the proof of Prop 2.3 (paper.txt:L4141). New ext ID.

NODE: ext:standard-fatou
KIND: external
TITLE: Fatou's lemma
STATEMENT_SOURCE: external:standard#fatou
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-fatou
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f_n>=0 measurable
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[liminf f_n]<=liminf E[f_n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Invoked in the proof of Prop 2.3 (paper.txt:L4191). New ext ID.

NODE: ext:standard-slln
KIND: external
TITLE: Strong law of large numbers (including random walks with infinite positive mean bounded below)
STATEMENT_SOURCE: external:standard#slln
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-slln
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: i.i.d. real variables bounded below
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: S_n/n -> E[X] a.s., with value +infinity if E[X]=+infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Invoked in the proof of Lemma 6.3 (paper.txt:L3634-L3636). Mathlib's strong law needs integrability; the infinite-mean case needs truncation (S3 G3). New ext ID.

NODE: ext:standard-cauchy-riemann
KIND: external
TITLE: Cauchy-Riemann equations for holomorphic functions
STATEMENT_SOURCE: external:standard#cauchy-riemann
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-cauchy-riemann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T=U+iV holomorphic on an open set
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: partial_x U=partial_y V, partial_y U=-partial_x V; hence abs(grad U)=abs(grad V)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Invoked in the proof of Lemma 6.10 (paper.txt:L4082). New ext ID.

NODE: lem:6.11#step-one-plus-nu-glue
KIND: step
TITLE: Glue from the 1+nu Laplace expansion to the tail asymptotic (T_2, Karamata, monotone density twice)
STATEMENT_SOURCE: source/paper.txt#lem6.11@L4203-L4214
PROOF_SOURCE: review/source-audit/S3.md#G11@L179-L179
CONTRACT_ID: D.lem_6_11_step_one_plus_nu_glue
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X non-negative integer-valued; nu in (0,1); E[e^{-yX}]=1-mu1 y+C y^{1+nu}+o(y^{1+nu})
SOURCE_QUANTIFIERS: C, mu1, nu given
SOURCE_CONCLUSION: from E e^{-yX} = 1 - mu1 y + C y^{1+nu} + o(y^{1+nu}): E X = mu1 and int_0^inf (1-e^{-yx}) P(X>x) dx = C y^nu + o(y^nu), i.e. the Laplace expansion of T_2(x) = int_x^inf P(X>u) du (non-increasing) in the form consumed by the DLQG1 Laplace-Tauberian chain; and from the chain's tail asymptotic for T_2 the monotone-density passage to P(X>R) = (C nu/Gamma(1-nu)) R^{-nu-1} + o(R^{-nu-1}) as R -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dlqg1-tauberian
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dlqg1-tauberian | review/source-audit/S3.md#G11@L179-L179 | the chain (Karamata and monotone density pieces) is applied to T_2 between the two halves of the glue
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-2/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G11/Q1: not a source step (paper cites a Tauberian theorem); needed by AUTO-3/AUTO-5. reviewer-global-3: the node now depends on the leaf, since its conclusion (the full tail asymptotic) cannot hold without the Tauberian input.

NODE: ext:bgw26a-lem2.18
KIND: external
TITLE: [BGW26a, Lemma 2.18]: law of the KMSW image of the walk conditioned on E(r)
STATEMENT_SOURCE: external:BGW26a#lem2.18
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem2.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z iid steps in I of law nu (1.6); Z(0)=(0,0); r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: for r >= 1, Z=(L,R) with iid steps of law nu from (0,0), tau_r = min{n>=1: R(n)=-r}, E(r)={L(n)>=0 for all n in [0,tau_r]}: conditionally on E(r) the KMSW image M(r) of Z restricted to [0,tau_r-1] has law P[M(r)=m|E(r)] = C_r^{-1} c^{s(m)} prod omega_{a,b}^{f_{a,b}(m)} for m in M_r, 0 otherwise, with c=(1+sum omega)^{-1} and C_r = P[E(r)] in (0,1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited by the paper as (7.3) of Lemma 7.1 ("exactly [BGW26a, Lemma 2.18]"; busemann.txt L1211-L1232). Statement and proof owned by the sealed dependency; paper (7.3) writes C-prime_r for the constant called C_r there. Used in slice E only; first cited here.

NODE: ext:bgw26a-lem4.3
KIND: external
TITLE: [BGW26a, Lemma 4.3]: stopping-time characterization of tau_k
STATEMENT_SOURCE: external:BGW26a#lem4.3
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z bi-infinite iid walk with steps in I; x_k the (live) boundary vertices of M_{0,inf}; tau_k as in (7.2)
SOURCE_QUANTIFIERS: k>=0
SOURCE_CONCLUSION: almost surely, for all k>=0: tau_{-k} = T_k (the k-th strict descending ladder epoch of L restricted to [0,inf)) and tau_k = inf{n>=0: R(n) = -k}; moreover lambda_{tau_k} = beta_0^R(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L2247-L2262. Counterpart of [BG25, (5.3)] (paper L4597-L4601). R is downward skip-free (steps >= -1), L is not.

NODE: ext:bgw26a-lem3.9
KIND: external
TITLE: [BGW26a, Lemma 3.9]: asymptotic linearity of the renewal function U
STATEMENT_SOURCE: external:BGW26a#lem3.9
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem3.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L has iid steps of zero mean and finite variance; (H,T) strict descending ladder process of L restricted to [0,inf)
SOURCE_QUANTIFIERS: x -> infinity
SOURCE_CONCLUSION: there is c_U = c_U(Omega) in (0,inf) with U(x)/x -> c_U as x -> inf, where U(x) = sum_{k>=0} P[H_k <= x] (c_U = 1/E[H_1])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L1768-L1791 (proof via Wiener-Hopf, finiteness of E[H_1] by [Fel71 XVIII.5 Thm 1], and the renewal theorem [Fel71 XI.1]).

NODE: ext:bgw26a-lem4.2
KIND: external
TITLE: [BGW26a, Lemma 4.2]: vertices of M_{0,inf} reachable from x_0
STATEMENT_SOURCE: external:BGW26a#lem4.2
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem4.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z bi-infinite iid walk; n in Z
SOURCE_QUANTIFIERS: n in Z
SOURCE_CONCLUSION: almost surely, for every vertex x of the submap M-hat_{n,inf} there is a directed path in M-hat_{n,inf} from the initial vertex lambda_n^- to x; for every vertex x of M_{n,inf} not on beta_n^L there is no directed path in M_{-inf,inf} from lambda_n^- to x unless x is in M-hat_{n,inf}; in particular M-hat_{0,inf} is the submap induced by the vertices reachable from x_0 by a directed path
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L2185-L2200 (statement as quoted by the paper at L4826-L4828: M-hat_{0,inf} is the submap induced by vertices reachable from x_0). The exact wording of the second half in busemann.txt is partially garbled in the transcript; the paper uses only the induced-submap description.

NODE: ext:bgw26a-rem2.12
KIND: external
TITLE: [BGW26a, Remark 2.12]: boundary vertices of M_{n,inf} may have no outgoing edge
STATEMENT_SOURCE: external:BGW26a#rem2.12
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-rem2.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: general weights Omega with steps (-x,y), x>=2 allowed
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: [BG25, Lemma 3.10] contains the additional claim that every boundary vertex has at least one outgoing edge; in the general setting this is false (Remark 2.4: a step (-x,y) with x - s >= 2 creates dead vertices on the lower-left missing chain), so (M_{n,inf},lambda_n) may contain vertices without outgoing edges; the substitute for [BG25, Lemma 3.10] is [BGW26a, Lemma 2.13]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L943-L946. Cited in the corrected Table 1 row (E-3: Lemma 2.13 and Remark 2.12). Used here to model the live-vertex indexing (S4 P5) and the qualifier in the Cor 1.13 bullets.

NODE: ext:bgw26a-sec3.1
KIND: external
TITLE: [BGW26a, Section 3.1]: the conditioned walk as a Doob h-transform by U
STATEMENT_SOURCE: external:BGW26a#sec3.1
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-sec3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L iid zero mean finite variance, U the renewal function (3.2) of the descending ladder heights; z=(x,y) in Z>=0 x Z
SOURCE_QUANTIFIERS: z in Z>=0 x Z, n >= 0
SOURCE_CONCLUSION: P-hat_z is the law of the Markov chain on Z>=0 x Z with transition p-hat((x1,y1),(x2,y2)) = U(x2)/U(x1) nu(x2-x1,y2-y1) ((3.3)); equivalently for each n the P-hat_z-law of Z-hat restricted to [0,n] is the P_z-law of Z restricted to [0,n] weighted by (U(L(n))/U(x)) 1{L(j)>=0 for all j in [0,n]} ((3.4)); (M-hat,lambda-hat_0) of Definition 3.1 is the quadrant map built from Z-hat under P-hat_(0,0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: busemann.txt L1405-L1470. The paper cites this section for the Radon-Nikodym derivatives U(L(tau_r)) 1{...} (L4891) and U(l)^{-1} U(L-prime(...)) 1{...} (L4932); (3.4) is stated there only for deterministic n, the passage to the stopping time tau_r is recorded as a SOURCE_GAP in the consuming node.

NODE: ext:chu01-thm8.4.7
KIND: external
TITLE: [Chu01, Theorem 8.4.7]: integrability of the overshoot at the first strict descending ladder time
STATEMENT_SOURCE: external:Chu01#thm8.4.7
PROOF_SOURCE: external:Chu01#proof
CONTRACT_ID: ext.chu01-thm8.4.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L iid steps, zero mean, finite variance
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for a random walk with iid steps of finite second moment and zero mean, the walk value at the first strict descending ladder epoch is integrable: E|L(sigma)| < infinity, sigma = min{n>=0: L(n)<0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 Q1: the theorem number could not be confirmed in Chung, A course in probability theory; the fact is equivalent to E[H_1]<infinity, i.e. [Fel71, XVIII.5 Thm 1] (ext:fel71-xviii.5-thm1), already used in [BGW26a, proof of Lemma 3.9]. Kept as the paper cites it.

NODE: ext:bd94-conditioning
KIND: external
TITLE: [BD94]: random walk conditioned to stay non-negative
STATEMENT_SOURCE: external:BD94#thm1
PROOF_SOURCE: external:BD94#proof
CONTRACT_ID: ext.bd94-conditioning
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: one-dimensional random walk L, zero mean, finite variance
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for a centered random walk with finite variance, conditioning on {L(j) >= 0 for j <= n} and letting n -> infinity gives the Doob h-transform by the renewal function of the descending ladder heights (law P-hat of the walk conditioned to stay non-negative for all time)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Bertoin and Doney 1994; cited at L4834 for the meaning of "Z obtained from Z restricted to [0,inf) by conditioning on L staying non-negative". [BGW26a, footnote 12] explains the extension to the two-dimensional walk.

NODE: ext:standard-optional-stopping
KIND: external
TITLE: Optional stopping theorem (bounded stopping time)
STATEMENT_SOURCE: external:standard#optional-stopping
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-optional-stopping
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_n an integrable martingale w.r.t. a filtration; T <= N bounded stopping time
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for a martingale (M_n) and a bounded stopping time T, E[M_T] = E[M_0]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-donsker
KIND: external
TITLE: Donsker invariance principle
STATEMENT_SOURCE: external:standard#donsker
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-donsker
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: iid centered steps with finite variance sigma^2>0
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for a random walk with iid centered steps of variance sigma^2 in (0,inf), (S_{floor(nt)}/n^{1/2})_{t in [0,1]} converges in law to sigma B as n -> infinity (uniform topology on [0,1] for the continuous linear interpolation; J1 for the step path, the limit being continuous)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L5165 as "Donsker invariance principle".

NODE: ext:standard-continuous-mapping-theorem
KIND: external
TITLE: Continuous mapping theorem
STATEMENT_SOURCE: external:standard#continuous-mapping
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-continuous-mapping-theorem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y_n => Y in a metric space; Phi continuous Y-almost surely
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: if Y_n converges in law to Y and a measurable map Phi is continuous at every point of a set of full Y-measure, then Phi(Y_n) converges in law to Phi(Y)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Distinct from ext:standard-skorokhod-continuous-mapping (Thm 1.6, slice A): here the plain continuous mapping theorem in the uniform topology.

NODE: ext:standard-stable-law-scaling-tail
KIND: external
TITLE: Strict stable laws: scaling of iid sums and tail bound
STATEMENT_SOURCE: external:standard#stable-scaling-tail
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-stable-law-scaling-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (0,1), Y_l iid positive strictly alpha-stable
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for iid positive alpha-stable variables Y_l with alpha in (0,1): sum_{l=1}^m Y_l has the law of m^{1/alpha} Y_0, and P[Y_0 > x] <= C x^{-alpha} for all x>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used by [BG25, Lemma 7.3] with alpha=d_L/2 in place of 2/3 (S4 G3).

NODE: ext:standard-portmanteau
KIND: external
TITLE: Portmanteau theorem
STATEMENT_SOURCE: external:standard#portmanteau
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-portmanteau
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y_n converges in law in a metric space
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: if Y_n => Y then liminf P[Y_n in G] >= P[Y in G] for every open set G
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: ext:standard-levy-regularity-spectrally-positive
KIND: external
TITLE: Regularity of 0 for spectrally positive stable Levy processes of unbounded variation
STATEMENT_SOURCE: external:standard#levy-regularity
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-levy-regularity-spectrally-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (1,2); Levy process with Levy measure supported on (0,inf)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: a strictly alpha-stable Levy process with only positive jumps and alpha in (1,2) (unbounded variation) is such that 0 is regular for (-inf,0): almost surely it takes negative values immediately, i.e. it stays positive on no interval [0,t], t>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Counterpart of the sentence "such a process has probability zero to stay positive during any positive-length interval" in [BG25, proof of Lemma 7.6] (alpha = 4/3 there). S4 G7: the Lean proof needs this path property of the limit or a discrete substitute (see cor:1.13#route-skipfree).

NODE: ext:standard-union-bound
KIND: external
TITLE: Union bound (finite subadditivity of probability)
STATEMENT_SOURCE: external:Boole#result
PROOF_SOURCE: external:Boole#proof
CONTRACT_ID: ext.standard-union-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events on one probability space
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: P[A_1 cup ... cup A_k] <= sum_i P[A_i]; hence if each event A_i^c has probability >= 1 - delta_i then the intersection has probability >= 1 - sum delta_i
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standard probability.

NODE: eq:7.1
KIND: display
TITLE: Strict descending ladder process (H,T) of L restricted to [0,inf) (7.1)
STATEMENT_SOURCE: source/paper.txt#eq-7.1@L4580-L4592
PROOF_SOURCE: -
CONTRACT_ID: E.eq_7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L the first coordinate of the iid walk Z of (1.6); zero mean and finite variance by (1.7), (1.8)
SOURCE_QUANTIFIERS: k>=0
SOURCE_CONCLUSION: T_0 = 0, H_k = -L(T_k), T_{k+1} = min{j > T_k : L(j) < -H_k}; the T_k are almost surely all finite; H_1 (resp. T_1) is the first strict descending ladder height (resp. epoch)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.7, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.7 | source/paper.txt#eq-7.1@L4589-L4590 | zero mean and finite variance make every T_k almost surely finite
EDGE: eq:1.8 | source/paper.txt#eq-7.1@L4589-L4590 | moment condition quoted for the finiteness of the ladder epochs
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention of [BGW26a, (3.1)]. A.s. finiteness of the T_k (L4589-L4590) is asserted in a parenthesis (recurrence of a centered non-degenerate walk) and folded into this node.

NODE: eq:7.2
KIND: display
TITLE: Time tau_k at which x_k is the initial vertex of the active edge (7.2)
STATEMENT_SOURCE: source/paper.txt#eq-7.2@L4591-L4596
PROOF_SOURCE: -
CONTRACT_ID: E.eq_7_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in Z; x_k the boundary vertices of M_{0,inf} enumerated west to east with an outgoing edge; lambda_n the active edges of the KMSW exploration of M_{0,inf}
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: tau_k := min{n in Z>=0 : x_k is the initial vertex of lambda_n}; tau_k < infinity for every k in Z (x_k has an outgoing edge)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.4#xk, def:1.4#kmsw-explored
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.4#xk | source/paper.txt#eq-7.2@L4591-L4593 | x_k are the live boundary vertices of M_{0,inf}
EDGE: def:1.4#kmsw-explored | source/paper.txt#eq-7.2@L4593-L4594 | lambda_n is the active edge visited at time n of the KMSW exploration of M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Counterpart of [BG25, (5.2)], used in its place for all of Section 7. S4 P5: tau_k < infinity for all k in Z only because x_k enumerates the boundary vertices WITH an outgoing edge (def:1.4#xk).

NODE: sec7#tau-ladder
KIND: application
TITLE: tau_{-k} = T_k and tau_k = min{n >= 0 : R(n) = -k} via [BGW26a, Lemma 4.3]
STATEMENT_SOURCE: source/paper.txt#sec7-tau-ladder@L4597-L4601
PROOF_SOURCE: source/paper.txt#sec7-tau-ladder@L4597-L4601
CONTRACT_ID: E.sec7_tau_ladder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 0; Z the bi-infinite iid walk; (7.1), (7.2)
SOURCE_QUANTIFIERS: k >= 0
SOURCE_CONCLUSION: almost surely tau_{-k} = T_k (time of the k-th strict descending ladder epoch of L restricted to [0,inf)) and tau_k = min{n >= 0 : R(n) = -k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.1, eq:7.2, ext:bgw26a-lem4.3
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.1 | source/paper.txt#sec7-tau-ladder@L4599-L4600 | T_k of (7.1)
EDGE: eq:7.2 | source/paper.txt#sec7-tau-ladder@L4597-L4599 | tau_k of (7.2)
EDGE: ext:bgw26a-lem4.3 | source/paper.txt#sec7-tau-ladder@L4598-L4600 | the characterization is exactly [BGW26a, Lemma 4.3]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Replaces [BG25, (5.3)]. R is downward skip-free (steps >= -1), L is not; the BG25 proofs treat both coordinates as lazy walks, so every later use of the hitting-time form for L must use the ladder-epoch form instead.

NODE: sec7#tau-iid
KIND: step
TITLE: tau_{-k} - tau_{-k+1} (k>=1) and tau_k - tau_{k-1} (k>=1) are two i.i.d. sequences
STATEMENT_SOURCE: source/paper.txt#sec7-tau-iid@L4602-L4604
PROOF_SOURCE: source/paper.txt#sec7-tau-iid@L4602-L4604
CONTRACT_ID: E.sec7_tau_iid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_k as in (7.2), characterization sec7#tau-ladder
SOURCE_QUANTIFIERS: k >= 1
SOURCE_CONCLUSION: the increments tau_{-k}-tau_{-k+1}, k>=1 are iid (strong Markov property of Z at the ladder epochs); the increments tau_k - tau_{k-1}, k>=1 are iid (R downward skip-free, strong Markov at the hitting times of -k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-ladder, ext:standard-strong-markov, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-ladder | source/paper.txt#sec7-tau-iid@L4599-L4604 | identifies the increments with ladder epoch increments
EDGE: ext:standard-strong-markov | source/paper.txt#sec7-tau-iid@L4603-L4604 | independence of successive excursions
EDGE: eq:1.6 | source/paper.txt#sec7-tau-iid@L4602-L4604 | the walk has iid steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted ("Indeed, ... are two sequences of i.i.d. random variables") without proof; S4 section 1.1: strong Markov at ladder epochs, no gap beyond the identification.

NODE: sec7#tau-tail
KIND: step
TITLE: Tail asymptotics P(tau_{-1} > x) ~ C_L x^{-1/2} and P(tau_1 > x) ~ C_R x^{-1/2}
STATEMENT_SOURCE: source/paper.txt#sec7-tau-tail@L4604-L4606
PROOF_SOURCE: source/paper.txt#sec7-tau-tail@L4604-L4606
CONTRACT_ID: E.sec7_tau_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L and R centered with finite variance; sec7#tau-ladder
SOURCE_QUANTIFIERS: x -> infinity
SOURCE_CONCLUSION: there exist C_L, C_R in (0,inf) with P(tau_{-1}>x) ~ C_L x^{-1/2} and P(tau_1>x) ~ C_R x^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-ladder, ext:fel71-xii.7-thm1a, ext:fel71-xviii.5-thm1, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-ladder | source/paper.txt#sec7-tau-tail@L4604-L4605 | tau_{-1} = T_1 and tau_1 = hitting time of -1 by R
EDGE: ext:fel71-xii.7-thm1a | source/paper.txt#sec7-tau-tail@L4605-L4606 | [Fel71, XII.7 Thm 1a]: regular variation of the first ladder epoch tail
EDGE: ext:fel71-xviii.5-thm1 | source/paper.txt#sec7-tau-tail@L4605-L4606 | [Fel71, XVIII.5 Thm 1] (printed "Thereom", T2): checks the hypothesis for centered finite-variance walks
EDGE: eq:1.7 | source/paper.txt#sec7-tau-tail@L4604-L4605 | centered with finite variance
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited "see e.g." in the paper; the same Feller references are used in section 5 (ext:fel71-*). Only the consequence P(tau_{-m} > n) <= C m n^{-1/2} and tightness of tau_{+-r}/r^2 are used later (S4 G8).

NODE: sec7#tau-order-n2
KIND: step
TITLE: tau_{-n} and tau_n are of order n^2 (tightness of tau_{+-n}/n^2, uniformly in n)
STATEMENT_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4604
PROOF_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4604
CONTRACT_ID: E.sec7_tau_order_n2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sec7#tau-iid, sec7#tau-tail
SOURCE_QUANTIFIERS: n >= 1; A -> infinity
SOURCE_CONCLUSION: for each eta > 0 there are 0 < a < b < infinity with P[a n^2 <= tau_{-n} <= b n^2] >= 1-eta and P[a n^2 <= tau_n <= b n^2] >= 1-eta for all n (upper tightness is what Lemmas 7.2-7.13 use: P[tau_r > A^{d/2} r^2] -> 0 as A -> infinity uniformly in r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-iid, sec7#tau-tail
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-iid | source/paper.txt#sec7-tau-estimates@L4602-L4604 | tau_n is a sum of n iid summands
EDGE: sec7#tau-tail | source/paper.txt#sec7-tau-estimates@L4602-L4606 | summands have tail ~ x^{-1/2}, so the sums scale like n^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G8/P6. The paper states "all the estimates of tau_k used in [BG25] still hold here. In particular tau_{-n}, tau_n are of order n^2"; the uniformity in n and A needed by Lemmas 7.2-7.13 (including the sum-of-iid-stable-domain convergence and small n) is not proved.

NODE: sec7#tau-uniform-tail
KIND: step
TITLE: P(tau_{-m} > n) <= C m n^{-1/2} uniformly in m and n (analog of [BG25, (7.8)])
STATEMENT_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4606
PROOF_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4606
CONTRACT_ID: E.sec7_tau_uniform_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L not downward skip-free; tau_{-m} the m-th strict descending ladder epoch
SOURCE_QUANTIFIERS: m, n >= 1; regime m = A^{-d_L/2+eps} n^{1/2}, i.e. n >> m^2
SOURCE_CONCLUSION: there is C with P[tau_{-m} > n] <= C m n^{-1/2} for all m, n >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-iid, sec7#tau-tail
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-iid | source/paper.txt#sec7-tau-estimates@L4602-L4604 | tau_{-m} is a sum of m iid ladder epochs
EDGE: sec7#tau-tail | source/paper.txt#sec7-tau-estimates@L4604-L4606 | each ladder epoch has tail <= C x^{-1/2}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G8. In [BG25, (7.8)] this is "standard estimates for random walk" of a lazy walk hitting time; here L is a general walk and tau_{-m} is a ladder epoch, so the estimate needs a truncation (Fuk-Nagaev type) argument in the regime n >> m^2. The paper only asserts that all estimates "still hold".

NODE: sec7#tau-lower-tail
KIND: step
TITLE: Lower-tail estimate P(tau_r <= A^{-1/2} r^2) -> 0 as A -> infinity, uniformly in r (Kolmogorov)
STATEMENT_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4604
PROOF_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4604
CONTRACT_ID: E.sec7_tau_lower_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R centered with finite variance sigma_R^2; tau_r = min{n: R(n) = -r}
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: for every eta > 0 there is A with P[tau_r <= A^{-1/2} r^2] <= eta for all r, and for large enough c: P[tau_{ceil(r/2)} <= r^2/C] <= eta for C large (elementary estimate of [BG25, proofs of Lemmas 7.11, 7.12] for the lazy walk R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-ladder, ext:standard-doob-maximal-inequality, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-ladder | source/paper.txt#sec7-tau-estimates@L4599-L4601 | tau_r is the hitting time of -r by R
EDGE: ext:standard-doob-maximal-inequality | source/paper.txt#sec7-tau-estimates@L4602-L4604 | P[min_{j<=eps r^2} R(j) <= -r] <= sigma_R^2 eps via Kolmogorov/Doob
EDGE: eq:1.7 | source/paper.txt#sec7-tau-estimates@L4602-L4604 | zero mean and finite variance sigma_R^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G8 (elementary, S size). [BG25] uses the lazy-walk estimate; the paper only asserts that the estimates hold.

NODE: sec7#tau-estimates
KIND: claim
TITLE: All estimates of tau_k used in [BG25] still hold (aggregate)
STATEMENT_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4606
PROOF_SOURCE: source/paper.txt#sec7-tau-estimates@L4602-L4606
CONTRACT_ID: E.sec7_tau_estimates
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_k as in (7.2); sec7#tau-ladder
SOURCE_QUANTIFIERS: n large
SOURCE_CONCLUSION: tau_{-n}, tau_n are of order n^2; the increments are iid; P(tau_{-1}>x) ~ C_L x^{-1/2}, P(tau_1>x) ~ C_R x^{-1/2}; the BG25 estimates (7.8), (7.22) and the lazy-walk bounds used in Lemmas 7.10-7.13 hold
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-iid, sec7#tau-tail, sec7#tau-order-n2, sec7#tau-uniform-tail, sec7#tau-lower-tail
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-iid | source/paper.txt#sec7-tau-estimates@L4602-L4604 | iid increments
EDGE: sec7#tau-tail | source/paper.txt#sec7-tau-estimates@L4604-L4606 | tail asymptotics
EDGE: sec7#tau-order-n2 | source/paper.txt#sec7-tau-estimates@L4602-L4604 | order n^2
EDGE: sec7#tau-uniform-tail | source/paper.txt#sec7-tau-estimates@L4602-L4606 | uniform ladder tail bound
EDGE: sec7#tau-lower-tail | source/paper.txt#sec7-tau-estimates@L4602-L4606 | lower tail
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Aggregate for the blanket claim "all the estimates ... still hold here" (L4602); the individual estimates are the nodes listed in DEPS and are consumed directly by the BG25 lemma nodes.

NODE: sec7#exponent-bookkeeping
KIND: step
TITLE: Exponent bookkeeping: 3/4 -> 1/d_L, 3/8 -> 1/d_S, 2/3 -> d_L/2, 4/3 -> d_S/2
STATEMENT_SOURCE: source/paper.txt#sec7-exponents@L4576-L4579
PROOF_SOURCE: source/paper.txt#sec7-exponents@L4576-L4579
CONTRACT_ID: E.sec7_exponent_bookkeeping
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_L, d_S as in (1.13)
SOURCE_QUANTIFIERS: A > 1
SOURCE_CONCLUSION: replacing the exponents of [BG25] as indicated, A^{1/2} (A^{d/2} r^2)^{1/d} = A r^{2/d} exactly (d in {d_L,d_S}), so Cor 1.12/1.13 applied with A^{1/2} and n = floor(A^{d/2} r^2) give the bounds A r^{2/d} of Lemmas 7.5, 7.8 (and the analogs for 7.6, 7.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:dL, def:dS
ROUTES: -
ROUTE_FOR: -
EDGE: def:dL | source/paper.txt#sec7-exponents@L4576-L4577 | 1/d_L replaces 3/4
EDGE: def:dS | source/paper.txt#sec7-exponents@L4576-L4577 | 1/d_S replaces 3/8
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 1.6 checked this bookkeeping (for the LDP and SDP exponents, powers of A and the A^{1/2} rescaling). No gap. The paper states the substitution globally ("Throughout, ...").

NODE: sec7#live-index
KIND: step
TITLE: Live-vertex indexing: boundary counts sigma and index identities refer to the x_k with outgoing edges
STATEMENT_SOURCE: source/paper.txt#sec7-live-index@L4576-L4579
PROOF_SOURCE: source/paper.txt#sec7-live-index@L4576-L4579
CONTRACT_ID: E.sec7_live_index
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x_k, k in Z, enumerate only boundary vertices of M_{0,inf} that have an outgoing edge; [BG25]'s sigma_0^{L,R}, sigma_n^{L,R} count boundary EDGES/vertices of M_{0,n}
SOURCE_QUANTIFIERS: k in Z; n >= 1
SOURCE_CONCLUSION: redefine sigma_0^L = #{k>=0: tau_{-k} <= n}-type counts of LIVE boundary vertices (still <= 2 max_{j<=n}|Z(j)| + 1 by [BGW26a, Lemma 2.7(1)]) and phrase the index identities (7.14), (7.27) as identities between live-vertex enumerations (no dead vertices on the right side since R is skip-free)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.4#xk, ext:bgw26a-lem2.7.1, ext:bgw26a-lem4.3, ext:bgw26a-rem2.12
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.4#xk | source/paper.txt#sec7-live-index@L4591-L4596 | x_k enumerates the live boundary vertices
EDGE: ext:bgw26a-lem2.7.1 | source/paper.txt#sec7-live-index@L4576-L4579 | boundary lengths <= 2 max/Z/ + 1
EDGE: ext:bgw26a-lem4.3 | source/paper.txt#sec7-live-index@L4597-L4601 | tau_{-k}, tau_k characterize the live vertices
EDGE: ext:bgw26a-rem2.12 | source/paper.txt#sec7-live-index@L4576-L4579 | dead vertices exist on the lower-left missing chain
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P5, Q3, E-3. The paper says "the proofs are very similar" and lists only the exponent change, the walk law, and (7.1)-(7.2); it does not mention that [BG25]'s index bookkeeping assumed every boundary vertex has an outgoing edge. This hidden modification is shared by every "same as [BG25]" step that counts boundary vertices (bg25:lem7.1, bg25:lem7.4, bg25:lem7.6, bg25:lem7.8).

NODE: eq:7.5
KIND: display
TITLE: Renewal function U(x) = sum_{k>=0} P(H_k <= x) (7.5)
STATEMENT_SOURCE: source/paper.txt#eq-7.5@L4720-L4727
PROOF_SOURCE: -
CONTRACT_ID: E.eq_7_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x in R>=0; H_k the strict descending ladder heights (7.1)
SOURCE_QUANTIFIERS: x in R>=0; U(x)=0 for x<0
SOURCE_CONCLUSION: U(x) := sum_{k>=0} P(H_k <= x), U(0)=1, U(x)=0 for x<0; in the triangulation case U(x) = floor(x)+1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.1 | source/paper.txt#eq-7.5@L4720-L4722 | H_k of (7.1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Same as [BGW26a, (3.2)]. U(x) = U(floor x) because H_k is integer valued; the formula for triangulations ([BG25, (4.1)]) is not used (inventory citation excluded).

NODE: eq:7.6
KIND: display
TITLE: U(x)/x -> c_U in (0,inf) (7.6)
STATEMENT_SOURCE: source/paper.txt#eq-7.6@L4729-L4734
PROOF_SOURCE: -
CONTRACT_ID: E.eq_7_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega standing; (7.5)
SOURCE_QUANTIFIERS: x -> infinity
SOURCE_CONCLUSION: there is c_U = c_U(Omega) > 0 with U(x)/x -> c_U as x -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem3.9, eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem3.9 | source/paper.txt#eq-7.6@L4729-L4731 | the paper obtains (7.6) from [BGW26a, Lemma 3.9]
EDGE: eq:7.5 | source/paper.txt#eq-7.6@L4729-L4731 | U
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P1: the explicit sandwich (x+1)/mu <= U(x) <= x+1, mu = E[H_1], would make (7.6) unnecessary asymptotically (it holds for all x); not the paper route, recorded only here.

NODE: eq:7.8
KIND: claim
TITLE: M = sup_l (l+1)/U(l) + sup_l U(l)/(l+1) < infinity (7.8)
STATEMENT_SOURCE: source/paper.txt#eq-7.8@L4799-L4803
PROOF_SOURCE: source/paper.txt#eq-7.8@L4799-L4803
CONTRACT_ID: E.eq_7_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (7.5), (7.6); l ranges over Z>=1
SOURCE_QUANTIFIERS: l in Z>=1
SOURCE_CONCLUSION: M := sup_{l>=1} (l+1)/U(l) + sup_{l>=1} U(l)/(l+1) < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.6, eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.6 | source/paper.txt#eq-7.8@L4799-L4801 | asymptotic linearity of U gives boundedness of both ratios for large l
EDGE: eq:7.5 | source/paper.txt#eq-7.8@L4799-L4803 | U(l) >= U(0) = 1 > 0 so each ratio is finite for every l
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stated in the proof of Cor 1.11 ("The asymptotic linearity of U implies"); also what Def 7.2 well-definedness uses ("U(l)/(l+1) is uniformly bounded", L4760-L4764). Small l are handled by monotonicity of U and U(0)=1, unstated.

NODE: lem:7.1.integrable
KIND: theorem
TITLE: Lemma 7.1, claim (7.4): E[L(tau)+1 | E] < infinity
STATEMENT_SOURCE: source/paper.txt#lem-7.1@L4646-L4666
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4676-L4715
CONTRACT_ID: paper.lemma_7_1_integrable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; Z=(L,R) random walk from (0,0) with iid increments in I of law nu (1.6); tau = smallest n in Z>=1 with R(n) = -r; E = {L(n) >= 0 for all n in [0,tau]}
SOURCE_QUANTIFIERS: r in Z>=1 fixed
SOURCE_CONCLUSION: E[L(tau) + 1 | E] < infinity (L(tau) >= 0 on E, so the integrand is non-negative)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/lemma_7_1_integrable.lean
FROZEN_DECL: BipolarUniversality.lemma_7_1_integrable
FROZEN_ANCHOR_ID: thm.lemma_7_1_integrable.v1
FROZEN_ABI_SHA256: e115dd507b2e2160ea13ba35385a8bbca44fa5c0879e487652362033153d113c
DEPS: lem:7.1#as-finite, lem:7.1#martingale-stopping, lem:7.1#overshoot-integrable, lem:7.1#fatou, lem:7.1#on-E-bound, lem:7.1#conditional
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1#as-finite | source/paper.txt#lem-7.1-proof@L4681-L4682 | sigma and tau are almost surely finite
EDGE: lem:7.1#martingale-stopping | source/paper.txt#lem-7.1-proof@L4682-L4690 | E L(n and tau and sigma) = 0
EDGE: lem:7.1#overshoot-integrable | source/paper.txt#lem-7.1-proof@L4693-L4697 | E abs(L(sigma)) < infinity
EDGE: lem:7.1#fatou | source/paper.txt#lem-7.1-proof@L4700-L4706 | E[L(tau and sigma) - L(sigma)] <= -E L(sigma) < infinity
EDGE: lem:7.1#on-E-bound | source/paper.txt#lem-7.1-proof@L4708-L4712 | L(tau) 1_E <= L(tau and sigma) - L(sigma)
EDGE: lem:7.1#conditional | source/paper.txt#lem-7.1-proof@L4715-L4715 | dividing by P(E) > 0 gives (7.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Claim (7.3) is NOT part of this anchor: it is ext:bgw26a-lem2.18 and is re-used (see lem:7.1). Frozen statement conditions the walk law on E; tau, E are the frozen tauR, eventR. The proof (L4676-L4715) follows [BG25, Lemma 3.12] only in strategy (inventory citation excluded).

NODE: lem:7.1
KIND: lemma
TITLE: Lemma 7.1: KMSW encoding of Boltzmann maps with right boundary length r ((7.3) and (7.4))
STATEMENT_SOURCE: source/paper.txt#lem-7.1@L4646-L4666
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4676-L4715
CONTRACT_ID: E.lem_7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; M_r as in Def 1.10; Z=(L,R) from (0,0) iid steps of law nu; tau, E as above; M-prime(r) = KMSW image of Z restricted to [0,tau-1]
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: conditionally on E, P[M-prime(r) = m | E] = (C-prime_r)^{-1} c^{s(m)} prod omega_{a,b}^{f_{a,b}(m)} for m in M_r, 0 otherwise, with C-prime_r = P(E) in (0,1) (7.3); and E[L(tau)+1 | E] < infinity (7.4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.18, lem:7.1.integrable
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.18 | source/paper.txt#lem-7.1-proof@L4676-L4676 | first claim (7.3) is exactly [BGW26a, Lemma 2.18]
EDGE: lem:7.1.integrable | source/paper.txt#lem-7.1-proof@L4677-L4715 | second claim (7.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Non-frozen aggregate of the two claims of Lemma 7.1; consumed by def:1.10.wd#proof. (7.3) is an external leaf.

NODE: lem:7.1#as-finite
KIND: step
TITLE: sigma = min{n >= 0 : L(n) < 0} and tau are almost surely finite; E = {sigma > tau}
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4679-L4682
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4679-L4682
CONTRACT_ID: E.lem_7_1_as_finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L, R have iid increments with zero mean and finite variance
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: sigma < infinity and tau < infinity almost surely; E = {sigma > tau}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.7, eq:1.8
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.7 | source/paper.txt#lem-7.1-proof@L4681-L4682 | zero mean and finite variance of both coordinates
EDGE: eq:1.8 | source/paper.txt#lem-7.1-proof@L4681-L4682 | finite moments of the marginals
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted in one sentence (recurrence of centered non-degenerate walks; R skip-free so tau is a hitting time). E = {sigma > tau} is by definition (L(0)=0 >= 0).

NODE: lem:7.1#martingale-stopping
KIND: step
TITLE: L(n and tau and sigma) is a martingale; E L(n and tau and sigma) = E L(0) = 0 by optional stopping at the bounded time n and tau and sigma
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4682-L4690
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4682-L4690
CONTRACT_ID: E.lem_7_1_martingale_stopping
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: filtration generated by Z restricted to [0,n]; L has centered integrable iid steps
SOURCE_QUANTIFIERS: n in Z>=1
SOURCE_CONCLUSION: M_n := L(n and tau and sigma) is a martingale and E[M_n] = 0 for all n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.7#centered, lem:7.1#as-finite, ext:standard-optional-stopping
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.7#centered | source/paper.txt#lem-7.1-proof@L4684-L4684 | E[L]=0 makes L a martingale
EDGE: lem:7.1#as-finite | source/paper.txt#lem-7.1-proof@L4682-L4684 | stopping times
EDGE: ext:standard-optional-stopping | source/paper.txt#lem-7.1-proof@L4686-L4689 | optional stopping at the bounded stopping time n and tau and sigma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:7.1#overshoot-integrable
KIND: step
TITLE: E abs(L(sigma)) < infinity (integrable overshoot at the first strict descending ladder time)
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4693-L4697
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4693-L4697
CONTRACT_ID: E.lem_7_1_overshoot_integrable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: increments of L have finite second moment and zero mean
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: E abs(L(sigma)) < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:chu01-thm8.4.7, eq:1.8, lem:7.1#as-finite
ROUTES: -
ROUTE_FOR: -
EDGE: ext:chu01-thm8.4.7 | source/paper.txt#lem-7.1-proof@L4693-L4696 | cited as [Chu01, Theorem 8.4.7]
EDGE: eq:1.8 | source/paper.txt#lem-7.1-proof@L4693-L4694 | finite second moment of the increments of L
EDGE: lem:7.1#as-finite | source/paper.txt#lem-7.1-proof@L4693-L4696 | sigma finite
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 Q1: citation [Chu01, Thm 8.4.7] unverifiable; equivalent to E[H_1]<infinity ([Fel71 XVIII.5 Thm 1], [BGW26a, proof of Lemma 3.9]; Lean API renewalMean). Modeled with the paper citation as dependency.

NODE: lem:7.1#fatou
KIND: step
TITLE: Fatou: E[L(tau and sigma) - L(sigma)] <= liminf E[L(n and tau and sigma) - L(sigma)] = -E L(sigma) < infinity
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4700-L4706
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4700-L4706
CONTRACT_ID: E.lem_7_1_fatou
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L(n and tau and sigma) - L(sigma) >= 0 (before sigma the walk is non-negative, L(sigma) < 0)
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: E[L(tau and sigma) - L(sigma)] <= -E[L(sigma)] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.1#martingale-stopping, lem:7.1#overshoot-integrable, lem:7.1#as-finite, ext:standard-fatou
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1#martingale-stopping | source/paper.txt#lem-7.1-proof@L4702-L4706 | E L(n and tau and sigma)=0 so the liminf equals -E L(sigma)
EDGE: lem:7.1#overshoot-integrable | source/paper.txt#lem-7.1-proof@L4704-L4706 | -E L(sigma) is finite
EDGE: ext:standard-fatou | source/paper.txt#lem-7.1-proof@L4702-L4704 | Fatou lemma applied to the non-negative variables
EDGE: lem:7.1#as-finite | source/paper.txt#lem-7.1-proof@L4700-L4704 | tau and sigma are a.s. finite, so L(n and tau and sigma) is eventually L(tau and sigma)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The non-negativity L(n and tau and sigma) - L(sigma) >= 0 is justified inline ("Indeed, before time sigma ...").

NODE: lem:7.1#on-E-bound
KIND: step
TITLE: L(tau) 1_E <= L(tau and sigma) - L(sigma), hence E[L(tau) 1_E] < infinity
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4708-L4712
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4708-L4712
CONTRACT_ID: E.lem_7_1_on_E_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E = {tau < sigma}; on E^c, tau and sigma = sigma
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: E[L(tau) 1_E] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.1#fatou
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1#fatou | source/paper.txt#lem-7.1-proof@L4708-L4712 | bound E[L(tau and sigma) - L(sigma)] < infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: On E, L(tau) <= L(tau) - L(sigma) because L(sigma) < 0; on E^c both sides vanish (tau and sigma = sigma). Paper writes E = {tau < sigma} (L4708) vs {sigma > tau} (L4681): the same event.

NODE: lem:7.1#conditional
KIND: step
TITLE: Since P(E) > 0, E[L(tau) | E] < infinity, i.e. (7.4)
STATEMENT_SOURCE: source/paper.txt#lem-7.1-proof@L4715-L4715
PROOF_SOURCE: source/paper.txt#lem-7.1-proof@L4715-L4715
CONTRACT_ID: E.lem_7_1_conditional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P(E) > 0
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: E[L(tau) + 1 | E] = (E[L(tau) 1_E] + P(E))/P(E) < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.1#on-E-bound, ext:bgw26a-lem2.18
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1#on-E-bound | source/paper.txt#lem-7.1-proof@L4711-L4715 | E[L(tau) 1_E] < infinity
EDGE: ext:bgw26a-lem2.18 | source/paper.txt#lem-7.1-proof@L4715-L4715 | "Since P(E) > 0" (the fact P(E) = C-prime_r in (0,1) is part of (7.3), stated at L4665)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: P(E) > 0 is part of (7.3) (C-prime_r = P(E) in (0,1)); the paper says "Since P(E) > 0" without citing it.

NODE: def:1.10.wd#boundary-length
KIND: application
TITLE: On {M-prime(r) = m}, L(tau) = ell(m) (KMSW boundary-length formula)
STATEMENT_SOURCE: source/paper.txt#lem-7.1@L4671-L4673
PROOF_SOURCE: source/paper.txt#lem-7.1@L4671-L4673
CONTRACT_ID: E.def_1_10_wd_boundary_length
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M-prime(r) = KMSW image of Z restricted to [0,tau-1]; L >= 0 on E; last step (1,-1) at time tau
SOURCE_QUANTIFIERS: m in M_r
SOURCE_CONCLUSION: on E intersect {M-prime(r) = m}: L(tau) = ell(m), the number of left boundary edges of m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.7.1, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.7.1 | source/paper.txt#lem-7.1@L4671-L4672 | left boundary length = L(b) - min L + 1 for the map at time b = tau - 1
EDGE: def:3.3 | source/paper.txt#lem-7.1@L4671-L4672 | KMSW procedure of Definition 3.3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper: "we have L(tau) = ell(m) by the KMSW procedure in Definition 3.3 (see e.g. [BGW26a, Lemma 2.7(1)])". S4 section 1.3: ell(m) = L(tau-1) - min_{[0,tau-1]} L + 1 = L(tau-1) + 1 = L(tau) since L >= 0 on E, L(0)=0 and the last step is (1,-1); the +1 in Lemma 2.7(1) is what makes this work. No gap.

NODE: def:1.10.wd#total-mass
KIND: step
TITLE: C~_r = sum_m (ell(m)+1) c^{s(m)} prod omega^{f(m)} = C-prime_r E[L(tau)+1 | E] < infinity (comparison of (7.3) and (1.22))
STATEMENT_SOURCE: source/paper.txt#lem-7.1@L4667-L4673
PROOF_SOURCE: source/paper.txt#lem-7.1@L4667-L4673
CONTRACT_ID: E.def_1_10_wd_total_mass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; (7.3), (7.4), (1.22)
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: sum_{m in M_r} (ell(m)+1) c^{s(m)} prod_{a,b} omega_{a,b}^{f_{a,b}(m)} = C-prime_r E[L(tau)+1 | E] < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.1, def:1.10.wd#boundary-length, def:leftTiltedMass, def:leftTiltedTotal, def:MRight
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1 | source/paper.txt#lem-7.1@L4667-L4673 | (7.3) gives the conditional weights and (7.4) the finite mean
EDGE: def:1.10.wd#boundary-length | source/paper.txt#lem-7.1@L4668-L4671 | weighting by ell(M-prime(r)) + 1 = L(tau) + 1
EDGE: def:leftTiltedMass | source/paper.txt#lem-7.1@L4672-L4673 | (1.22) summand
EDGE: def:leftTiltedTotal | source/paper.txt#lem-7.1@L4672-L4673 | normalizing constant C~_r of (1.22)
EDGE: def:MRight | source/paper.txt#lem-7.1@L4647-L4647 | M_r the state space
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper: "The well-definedness therefore follows by comparing (7.3) and (1.22), together with (7.4)." The sum over M_r of the (7.3) weights equals P(E) E[ . | E] since the weights of (7.3) are exactly C-prime_r times the conditional law.

NODE: def:1.10.wd#positivity
KIND: step
TITLE: C~_r > 0 (footnotes 9 and 24: some map in M_r has positive weight)
STATEMENT_SOURCE: source/paper.txt#lem-7.1@L4665-L4666
PROOF_SOURCE: source/paper.txt#lem-7.1@L4665-L4666
CONTRACT_ID: E.def_1_10_wd_positivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: C~_r >= C-prime_r > 0, where C-prime_r = P(E) in (0,1) by (7.3) and C~_r = C-prime_r E[L(tau)+1 | E] with L(tau) + 1 >= 1 on E
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.18, def:1.10.wd#total-mass
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.18 | source/paper.txt#lem-7.1@L4665-L4665 | C-prime_r = P(E) > 0
EDGE: def:1.10.wd#total-mass | source/paper.txt#lem-7.1@L4672-L4673 | C~_r = C-prime_r E[L(tau)+1 / E] >= C-prime_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P2. The paper treats positivity as an implicit assumption (footnotes 9, 24: "we are implicitly assuming that prod omega^f > 0 for at least one m in M_r"); here it is read off (7.3), C-prime_r = P(E) > 0, and L(tau) >= 0 on E. The frozen def_1_10_wellDefined carries the conclusion 0 < C~_r < infinity without hypothesis.

NODE: def:1.10.wd#proof
KIND: claim
TITLE: Proof of the well-definedness of Definition 1.10 (assembly): 0 < C~_r < infinity
STATEMENT_SOURCE: source/paper.txt#def-1.10-wd@L4640-L4641
PROOF_SOURCE: source/paper.txt#lem-7.1@L4640-L4673
CONTRACT_ID: E.def_1_10_wd_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; Omega standing
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: 0 < C~_r < infinity, where C~_r is the unnormalized total mass of (1.22)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.1, def:1.10.wd#boundary-length, def:1.10.wd#total-mass, def:1.10.wd#positivity
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.1 | source/paper.txt#lem-7.1@L4672-L4673 | (7.3) and (7.4)
EDGE: def:1.10.wd#boundary-length | source/paper.txt#lem-7.1@L4671-L4672 | L(tau) = ell(m)
EDGE: def:1.10.wd#total-mass | source/paper.txt#lem-7.1@L4672-L4673 | finiteness of C~_r
EDGE: def:1.10.wd#positivity | source/paper.txt#lem-7.1@L4665-L4666 | positivity of C~_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root def:1.10.wd (owned by slice A; its DEPS should list this node).

NODE: def:1.10.prob#normalize
KIND: step
TITLE: (1.22) sums to 1 over M_r after dividing by C~_r (a probability measure on the countable set M_r)
STATEMENT_SOURCE: source/paper.txt#def-1.10-prob@L4640-L4641
PROOF_SOURCE: source/paper.txt#def-1.10-prob@L4640-L4641
CONTRACT_ID: E.def_1_10_prob_normalize
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < C~_r < infinity
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: sum_{m in M_r} C~_r^{-1} (ell(m)+1) c^{s(m)} prod omega^{f(m)} = 1, so P[M~(r) = m] defines a probability measure on M_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:leftTiltedLaw, def:leftTiltedTotal, def:MRight
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftTiltedLaw | source/paper.txt#def-1.10-prob@L4640-L4641 | the law (1.22)
EDGE: def:leftTiltedTotal | source/paper.txt#def-1.10-prob@L4640-L4641 | C~_r is the total mass
EDGE: def:MRight | source/paper.txt#def-1.10-prob@L4640-L4641 | M_r countable (isomorphism classes of finite maps)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not stated in the paper as a separate claim ("well-defined in the sense that C~_r is finite"); the frozen def_1_10_prob (AUTO companion) states IsProbabilityMeasure; it is the normalization once 0 < C~_r < infinity.

NODE: def:1.10.prob#proof
KIND: claim
TITLE: Proof that Definition 1.10 defines a probability law (assembly)
STATEMENT_SOURCE: source/paper.txt#def-1.10-prob@L4640-L4641
PROOF_SOURCE: source/paper.txt#lem-7.1@L4640-L4673
CONTRACT_ID: E.def_1_10_prob_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: the law (1.22) is a probability measure on M_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.10.wd#proof, def:1.10.prob#normalize
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.10.wd#proof | source/paper.txt#lem-7.1@L4672-L4673 | 0 < C~_r < infinity
EDGE: def:1.10.prob#normalize | source/paper.txt#def-1.10-prob@L4640-L4641 | normalization
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root def:1.10.prob (slice A).

NODE: def:uJump
KIND: definition
TITLE: uJump: the increment U(j) - U(j-1) of the renewal function
STATEMENT_SOURCE: source/paper.txt#eq-7.5@L4722-L4728
PROOF_SOURCE: -
CONTRACT_ID: paper.uJump
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: j in Z>=0; U as in (7.5); U(-1) := 0
SOURCE_QUANTIFIERS: j in Z>=0
SOURCE_CONCLUSION: uJump(j) = U(j) - U(j-1) for j >= 1 and uJump(0) = U(0) = 1
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/uJump.lean
FROZEN_DECL: BipolarUniversality.uJump
FROZEN_ANCHOR_ID: def.uJump.v1
FROZEN_ABI_SHA256: 82de7697f140267b23d630c397243a0cfb076198615f0948cba672263977865d
DEPS: eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.5 | source/paper.txt#eq-7.5@L4722-L4727 | U(x) = sum_k P(H_k <= x), U(x) = 0 for x < 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (the frozen file uses the sealed Weights.U; statement range L4722-L4728 of the anchor table covers (7.5)).

NODE: def:MRightMarked
KIND: definition
TITLE: Pairs (m, z): m in M_r and z a marked vertex on the left boundary of m
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4739-L4746
PROOF_SOURCE: -
CONTRACT_ID: paper.MRightMarked
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: MRightMarked(r) = set of pairs (m,z), m in M_r, z a vertex on the left boundary of m, recorded as (m, j) with j in [0, ell(m)] the distance from z to the sink along the left boundary
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/MRightMarked.lean
FROZEN_DECL: BipolarUniversality.MRightMarked
FROZEN_ANCHOR_ID: def.MRightMarked.v1
FROZEN_ABI_SHA256: d92cc0a6334dc819de317be1207b2e5a98339c463ee9df2f8b5333b4e4e20d0e
DEPS: def:MRight, def:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:MRight | source/paper.txt#def-7.2@L4741-L4742 | m in M_r
EDGE: def:3.2 | source/paper.txt#def-7.2@L4742-L4744 | left boundary of a bipolar map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The identification of z with its distance j (trivial automorphisms of rooted bipolar maps, S4 Q5) is recorded in def:7.2#pair-space.

NODE: def:uTiltedMass
KIND: definition
TITLE: uTiltedMass: the unnormalized weight (U(j)-U(j-1)) c^{s(m)} prod omega^{f(m)} of (7.7)
STATEMENT_SOURCE: source/paper.txt#eq-7.7@L4745-L4752
PROOF_SOURCE: -
CONTRACT_ID: paper.uTiltedMass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: pair (m,z) with z at distance j from the sink; c = (1 + sum omega)^{-1}
SOURCE_QUANTIFIERS: pairs (m,z)
SOURCE_CONCLUSION: (U(j) - U(j-1)) c^{s(m)} prod_{a,b>=1} omega_{a,b}^{f_{a,b}(m)}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/uTiltedMass.lean
FROZEN_DECL: BipolarUniversality.uTiltedMass
FROZEN_ANCHOR_ID: def.uTiltedMass.v1
FROZEN_ABI_SHA256: 82f6dcf0a93f7f161e564ecdb7b10595d1afa5d9dc4a1643cb052cbafd8e6e37
DEPS: def:uJump, def:MRightMarked, eq:1.6, def:1.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:uJump | source/paper.txt#eq-7.7@L4747-L4748 | factor U(j) - U(j-1)
EDGE: def:MRightMarked | source/paper.txt#eq-7.7@L4745-L4746 | pairs (m,z)
EDGE: eq:1.6 | source/paper.txt#eq-7.7@L4753-L4755 | c = (1 + sum omega)^{-1} < infinity
EDGE: def:1.3 | source/paper.txt#eq-7.7@L4747-L4749 | face counts f_{a,b}(m) and weights omega_{a,b}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor; (7.7) numerator.

NODE: def:uTiltedTotal
KIND: definition
TITLE: uTiltedTotal: the normalizing constant C_r of (7.7)
STATEMENT_SOURCE: source/paper.txt#eq-7.7@L4752-L4757
PROOF_SOURCE: -
CONTRACT_ID: paper.uTiltedTotal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: C_r = sum over pairs (m,z) in MRightMarked(r) of the unnormalized masses (the total mass; 0 < C_r < infinity is def:7.2.wd)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/uTiltedTotal.lean
FROZEN_DECL: BipolarUniversality.uTiltedTotal
FROZEN_ANCHOR_ID: def.uTiltedTotal.v1
FROZEN_ABI_SHA256: 514771845fdbdbac8e1912447f6d4a0a53ed753c8c2be0349bd28bf72f5e946e
DEPS: def:uTiltedMass
ROUTES: -
ROUTE_FOR: -
EDGE: def:uTiltedMass | source/paper.txt#eq-7.7@L4752-L4757 | summand
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor.

NODE: def:uTiltedLaw
KIND: definition
TITLE: uTiltedLaw: the U-left-tilted marked map law (7.7) of Definition 7.2
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4739-L4757
PROOF_SOURCE: -
CONTRACT_ID: paper.uTiltedLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; 0 < C_r < infinity
SOURCE_QUANTIFIERS: pairs (m,z)
SOURCE_CONCLUSION: P[(M(r), z(r)) = (m,z)] = C_r^{-1} (U(j)-U(j-1)) c^{s(m)} prod omega^{f(m)}, j the distance from z to the sink along the left boundary
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/uTiltedLaw.lean
FROZEN_DECL: BipolarUniversality.uTiltedLaw
FROZEN_ANCHOR_ID: def.uTiltedLaw.v1
FROZEN_ABI_SHA256: 42adb2413a2e73454177f9912c5e7d2ec769cb703b1bf1e4f04739fa48ac7e62
DEPS: def:uTiltedMass, def:uTiltedTotal, def:MRightMarked, def:uJump
ROUTES: -
ROUTE_FOR: -
EDGE: def:uTiltedMass | source/paper.txt#eq-7.7@L4745-L4752 | numerator of (7.7)
EDGE: def:uTiltedTotal | source/paper.txt#eq-7.7@L4752-L4757 | denominator C_r
EDGE: def:MRightMarked | source/paper.txt#def-7.2@L4739-L4742 | sample space
EDGE: def:uJump | source/paper.txt#eq-7.7@L4747-L4748 | weight of the marked vertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor; well-definedness and probability: def:7.2.wd, def:7.2.prob.

NODE: def:7.2#marginal-mass
KIND: step
TITLE: Marginal mass of m in Definition 7.2: sum_{j=0}^{ell(m)} (U(j) - U(j-1)) = U(ell(m))
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4758-L4762
PROOF_SOURCE: source/paper.txt#def-7.2@L4758-L4762
CONTRACT_ID: E.def_7_2_marginal_mass
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_r; left boundary of m has ell(m)+1 vertices, one per j in [0,ell(m)]
SOURCE_QUANTIFIERS: m in M_r
SOURCE_CONCLUSION: sum over marked vertices z of the (7.7) weight equals U(ell(m)) c^{s(m)} prod omega^{f(m)} (telescoping with U(-1) = 0): Definition 7.2 weights m by U(ell(m)) instead of ell(m)+1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:uTiltedMass, def:MRightMarked, eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:uTiltedMass | source/paper.txt#def-7.2@L4758-L4760 | mass of the pair (m,z)
EDGE: def:MRightMarked | source/paper.txt#def-7.2@L4758-L4760 | one marked vertex per j in [0,ell(m)]
EDGE: eq:7.5 | source/paper.txt#def-7.2@L4758-L4760 | U(-1) = 0, U(0) = 1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stated in the paper as "consider the marginal law of M(r) ... we are simply weighting by U(ell(m)) instead of by ell(m)+1" (L4758-L4762); the telescoping is implicit.

NODE: def:7.2#finite
KIND: step
TITLE: C_r < infinity: U(ell)/(ell+1) is bounded, so C_r <= (sup_l U(l)/(l+1)) C~_r < infinity
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4758-L4764
PROOF_SOURCE: source/paper.txt#def-7.2@L4758-L4764
CONTRACT_ID: E.def_7_2_finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sup_l U(l)/(l+1) < infinity (7.8); C~_r < infinity
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: C_r = sum_m U(ell(m)) c^{s(m)} prod omega^{f(m)} <= (sup_{l>=1} U(l)/(l+1)) C~_r < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.8, def:7.2#marginal-mass, def:1.10.wd#proof, def:leftTiltedTotal
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.8 | source/paper.txt#def-7.2@L4760-L4763 | boundedness of U(l)/(l+1)
EDGE: def:7.2#marginal-mass | source/paper.txt#def-7.2@L4758-L4760 | C_r is the total mass of the weights U(ell(m)) c^s prod omega^f
EDGE: def:1.10.wd#proof | source/paper.txt#def-7.2@L4763-L4764 | well-definedness of Definition 1.10: C~_r < infinity
EDGE: def:leftTiltedTotal | source/paper.txt#def-7.2@L4759-L4762 | compared weights (ell+1) vs U(ell)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "As a result, the well-definedness of Definition 7.2 follows from the well-definedness of Definition 1.10." Footnote 24 (positivity) is separate: def:7.2#positive.

NODE: def:7.2#positive
KIND: step
TITLE: C_r > 0 (footnote 24: some map in M_r has positive weight)
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4805-L4809
PROOF_SOURCE: source/paper.txt#def-7.2@L4805-L4809
CONTRACT_ID: E.def_7_2_positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: C_r > 0: the weights U(ell(m)) c^{s(m)} prod omega^{f(m)} are positive for some m (U(ell) >= U(0) = 1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:7.2#marginal-mass, def:1.10.wd#proof, eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:7.2#marginal-mass | source/paper.txt#def-7.2@L4754-L4755 | C_r = total of weights U(ell(m)) c^s prod omega^f
EDGE: def:1.10.wd#proof | source/paper.txt#def-7.2@L4805-L4809 | some map of M_r has positive (1.22)-weight, equivalently C~_r > 0
EDGE: eq:7.5 | source/paper.txt#def-7.2@L4754-L4755 | U(l) >= U(0) = 1 > 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P2. Footnote 24 ("Again, we are implicitly assuming that the weights are such that prod omega^f > 0 for at least one m in M_r") treats positivity as an assumption; it follows from def:1.10.wd#positivity and U >= 1. S4 P3 (not needed): in fact C_r = 1 (Lemma 7.4).

NODE: def:7.2#pair-space
KIND: step
TITLE: Marked pairs (m,z) are isomorphism classes; z is determined by its distance j in [0,ell(m)] along the left boundary
STATEMENT_SOURCE: source/paper.txt#def-7.2@L4739-L4746
PROOF_SOURCE: source/paper.txt#def-7.2@L4739-L4746
CONTRACT_ID: E.def_7_2_pair_space
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a bipolar-oriented planar map; z a vertex of the left boundary
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the sample space of Definition 7.2 is the set of pairs (m,j), m in M_r, j in [0,ell(m)] (rooted bipolar maps have trivial automorphism group, so pairs up to isomorphism are exactly these)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MRightMarked, def:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:MRightMarked | source/paper.txt#def-7.2@L4741-L4746 | recorded as (m,j)
EDGE: def:3.2 | source/paper.txt#def-7.2@L4742-L4744 | left boundary is a directed path with ell(m) edges, ell(m)+1 vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 Q5 (formal note, not a gap): (7.7) is a weight per pair; the pair space is the set of isomorphism classes since automorphisms are trivial.

NODE: def:7.2.wd
KIND: theorem
TITLE: Definition 7.2 is well defined: 0 < C_r < infinity
STATEMENT_SOURCE: source/paper.txt#def-7.2-wd@L4752-L4764
PROOF_SOURCE: source/paper.txt#def-7.2-wd@L4758-L4764
CONTRACT_ID: paper.def_7_2_wellDefined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; Omega standing
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: 0 < C_r < infinity, C_r the total unnormalized mass of (7.7)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/def_7_2_wellDefined.lean
FROZEN_DECL: BipolarUniversality.def_7_2_wellDefined
FROZEN_ANCHOR_ID: thm.def_7_2_wellDefined.v1
FROZEN_ABI_SHA256: 5d09a36d94c60fd7ed42589bc14ee3551450376ea5bfd655fb518ed167a65f82
DEPS: def:uTiltedTotal, def:7.2#finite, def:7.2#positive
ROUTES: -
ROUTE_FOR: -
EDGE: def:uTiltedTotal | source/paper.txt#def-7.2-wd@L4752-L4757 | C_r
EDGE: def:7.2#finite | source/paper.txt#def-7.2-wd@L4758-L4764 | finiteness
EDGE: def:7.2#positive | source/paper.txt#def-7.2-wd@L4805-L4809 | positivity (footnote 24)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement and proof in the same slice, so no #proof assembly node).

NODE: def:7.2.prob
KIND: theorem
TITLE: Definition 7.2 defines a probability law on the marked pairs
STATEMENT_SOURCE: source/paper.txt#def-7.2-prob@L4739-L4764
PROOF_SOURCE: source/paper.txt#def-7.2-prob@L4739-L4764
CONTRACT_ID: paper.def_7_2_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; Omega standing
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: (7.7) is a probability measure on MRightMarked(r)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/def_7_2_prob.lean
FROZEN_DECL: BipolarUniversality.def_7_2_prob
FROZEN_ANCHOR_ID: thm.def_7_2_prob.v1
FROZEN_ABI_SHA256: 7609322b6f3067a70996d11918373af10daf35ee6166ccd574ebfd95ab6852da
DEPS: def:7.2.wd, def:uTiltedLaw, def:7.2#pair-space
ROUTES: -
ROUTE_FOR: -
EDGE: def:7.2.wd | source/paper.txt#def-7.2-prob@L4752-L4764 | 0 < C_r < infinity so the normalization is legitimate
EDGE: def:uTiltedLaw | source/paper.txt#def-7.2-prob@L4739-L4757 | the law (7.7)
EDGE: def:7.2#pair-space | source/paper.txt#def-7.2-prob@L4739-L4746 | pair space is countable and (7.7) is a weight per pair
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO companion, R4 P3). Not stated as a claim in the paper: it is the normalization by C_r.

NODE: cor:1.11#RN-bound
KIND: step
TITLE: C_r/C~_r <= M and dP~/dP <= M^2 on M_r (comparison of (1.22) and (7.7))
STATEMENT_SOURCE: source/paper.txt#cor-1.11-proof@L4813-L4815
PROOF_SOURCE: source/paper.txt#cor-1.11-proof@L4813-L4815
CONTRACT_ID: E.cor_1_11_RN_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P~ = law of Def 1.10 (a law on M_r), P = marginal on M_r of the law of Def 7.2; M as in (7.8)
SOURCE_QUANTIFIERS: m in M_r
SOURCE_CONCLUSION: C_r/C~_r <= M and dP~/dP (m) = (C_r/C~_r) (ell(m)+1)/U(ell(m)) <= M^2 for every m in M_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.8, def:leftTiltedMass, def:leftTiltedTotal, def:uTiltedMass, def:uTiltedTotal, def:7.2#marginal-mass, def:1.10.wd#proof, def:7.2.wd
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.8 | source/paper.txt#cor-1.11-proof@L4799-L4803 | M < infinity bounds both ratios
EDGE: def:leftTiltedMass | source/paper.txt#cor-1.11-proof@L4813-L4814 | (1.22) weight (ell+1) c^s prod omega^f
EDGE: def:leftTiltedTotal | source/paper.txt#cor-1.11-proof@L4813-L4814 | C~_r
EDGE: def:uTiltedMass | source/paper.txt#cor-1.11-proof@L4813-L4814 | (7.7) weight
EDGE: def:uTiltedTotal | source/paper.txt#cor-1.11-proof@L4813-L4814 | C_r
EDGE: def:7.2#marginal-mass | source/paper.txt#cor-1.11-proof@L4813-L4814 | marginal weight U(ell(m)) c^s prod omega^f of Definition 7.2
EDGE: def:1.10.wd#proof | source/paper.txt#cor-1.11-proof@L4813-L4814 | C~_r finite and positive
EDGE: def:7.2.wd | source/paper.txt#cor-1.11-proof@L4813-L4814 | C_r finite and positive
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 1.4: C_r/C~_r is a weighted average of U(l)/(l+1) <= M and dP~/dP = (C_r/C~_r)(l+1)/U(l) <= M * M. P and P~ are laws of the MAP only (marginals; T6). No gap.

NODE: cor:1.11#marginal-transfer
KIND: step
TITLE: Events of Cor 1.11 and Cor 7.3 depend only on the map m (isomorphism class), not on the marked vertex z
STATEMENT_SOURCE: source/paper.txt#cor-1.11-proof@L4813-L4817
PROOF_SOURCE: source/paper.txt#cor-1.11-proof@L4813-L4817
CONTRACT_ID: E.cor_1_11_marginal_transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events about LDP/SDP between source and sink and about right boundary vertices of M(r)
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: the three events of Cor 7.3 are functions of the unmarked map m only (bullet 3, quantified over every representative, is isomorphism invariant, AUTO-12), so their probabilities under the law of Def 7.2 are probabilities under its marginal P on M_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:uTiltedLaw, def:leftTiltedLaw, def:MRightMarked
ROUTES: -
ROUTE_FOR: -
EDGE: def:uTiltedLaw | source/paper.txt#cor-1.11-proof@L4813-L4814 | law of Definition 7.2 and its map marginal
EDGE: def:leftTiltedLaw | source/paper.txt#cor-1.11-proof@L4813-L4814 | law of Definition 1.10 is on maps only
EDGE: def:MRightMarked | source/paper.txt#cor-1.11-proof@L4813-L4814 | marked vertex z plays no role
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 T6: P~ and P are marginals on maps ("the events in Cor 7.3 do not involve z"); not made explicit in the paper.

NODE: cor:1.11#delta-rescale
KIND: step
TITLE: Cor 1.11 follows from Cor 7.3 with C~(delta) = C(delta/M^2)
STATEMENT_SOURCE: source/paper.txt#cor-1.11-proof@L4815-L4817
PROOF_SOURCE: source/paper.txt#cor-1.11-proof@L4815-L4817
CONTRACT_ID: E.cor_1_11_delta_rescale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta in (0,1); M >= 1 from (7.8); dP~/dP <= M^2
SOURCE_QUANTIFIERS: delta in (0,1)
SOURCE_CONCLUSION: if P(A^c) <= delta/M^2 then P~(A^c) <= M^2 P(A^c) <= delta; hence C~(delta) := C(delta/M^2) (with delta/M^2 in (0,1)) works for the left-tilted law
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.11#RN-bound, cor:7.3, eq:7.8, cor:1.11#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.11#RN-bound | source/paper.txt#cor-1.11-proof@L4814-L4815 | dP~/dP <= M^2
EDGE: cor:7.3 | source/paper.txt#cor-1.11-proof@L4815-L4817 | bounds for the U-tilted law with probability 1 - delta/M^2
EDGE: eq:7.8 | source/paper.txt#cor-1.11-proof@L4815-L4817 | M
EDGE: cor:1.11#marginal-transfer | source/paper.txt#cor-1.11-proof@L4813-L4817 | events depend on the map only
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 1.4: delta/M^2 in (0,1) since M >= 1 + something positive (U(l) <= l+1). One C for the three bullets (AUTO-12) is inherited from Cor 7.3.

NODE: cor:1.11#proof
KIND: claim
TITLE: Proof of Corollary 1.11 assuming Corollary 7.3 (assembly)
STATEMENT_SOURCE: source/paper.txt#cor-1.11-proof@L4799-L4817
PROOF_SOURCE: source/paper.txt#cor-1.11-proof@L4799-L4817
CONTRACT_ID: E.cor_1_11_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in Z>=1; delta in (0,1); d_L, d_S as in (1.13)
SOURCE_QUANTIFIERS: delta in (0,1); exists C~(delta) > 1; for each r
SOURCE_CONCLUSION: with probability at least 1 - delta under the law of Definition 1.10: (a) C~^{-1} r^{2/d_L} <= LDP(Source,Sink) <= C~ r^{2/d_L}; (b) SDP(Source,Sink) <= C~ r^{2/d_S}; (c) some y on the right boundary with SDP(Source,y) >= C~^{-1} r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:7.3, cor:1.11#RN-bound, cor:1.11#delta-rescale, cor:1.11#marginal-transfer, eq:7.8
ROUTES: -
ROUTE_FOR: -
EDGE: cor:7.3 | source/paper.txt#cor-1.11-proof@L4815-L4817 | Corollary 7.3 for the U-tilted law
EDGE: cor:1.11#RN-bound | source/paper.txt#cor-1.11-proof@L4813-L4815 | dP~/dP <= M^2
EDGE: cor:1.11#delta-rescale | source/paper.txt#cor-1.11-proof@L4815-L4817 | C~(delta) = C(delta/M^2)
EDGE: cor:1.11#marginal-transfer | source/paper.txt#cor-1.11-proof@L4813-L4817 | events depend only on the map
EDGE: eq:7.8 | source/paper.txt#cor-1.11-proof@L4799-L4803 | M < infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root cor:1.11 (slice A); statement in slice A. Section 7 opening L4570-L4608 and the proof of Cor 7.3 (L4819-L5017) feed it through cor:7.3.

NODE: cor:7.3#transfer-law
KIND: application
TITLE: (M^(r), x_0, x_r) has the law of (M(r), Source(r), Sink(r)); events transfer through Lemma 7.4
STATEMENT_SOURCE: source/paper.txt#cor-7.3-proof@L5016-L5017
PROOF_SOURCE: source/paper.txt#cor-7.3-proof@L5016-L5017
CONTRACT_ID: E.cor_7_3_transfer_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 7.4: the law of (M^(r), z^(r)) is the law (7.7); x_0, x_r source and sink of M^(r)
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: for any event about the pair (map, source, sink, right boundary) the probability for (M^(r),x_0,x_r) equals that for (M(r),Source(r),Sink(r)), in particular LDP and SDP between source and sink and bullet 3 are transferred
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.4, def:uTiltedLaw, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.4 | source/paper.txt#cor-7.3-proof@L5016-L5017 | M^(r) has the same law as the map M(r)
EDGE: def:uTiltedLaw | source/paper.txt#cor-7.3-proof@L5016-L5017 | the law of M(r)
EDGE: sec7#hat-source-sink | source/paper.txt#cor-7.3-proof@L5016-L5017 | x_0, x_r are the source and the sink of M^(r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper: "Recall from Lemma 7.4 that the map M^(r) has the same law as the map M(r)". Events are invariant under isomorphism of the map (S4 section 1.6).

NODE: cor:7.3#union-bound
KIND: step
TITLE: Union bound over the four events of Lemmas 7.5-7.8 with C(delta) = max of the A_i(delta/4) (one C for all bullets)
STATEMENT_SOURCE: source/paper.txt#cor-7.3-proof@L5016-L5017
PROOF_SOURCE: source/paper.txt#cor-7.3-proof@L5016-L5017
CONTRACT_ID: E.cor_7_3_union_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemmas 7.5-7.8: for every eps > 0 there is A with probability >= 1 - eps uniformly in r
SOURCE_QUANTIFIERS: delta in (0,1); r in Z>=1
SOURCE_CONCLUSION: for each delta there is C = C(delta) > 1 with, for all r, probability >= 1 - delta that LDP(x_0,x_r) in [C^{-1} r^{2/d_L}, C r^{2/d_L}], SDP(x_0,x_r) <= C r^{2/d_S} and some y on the right boundary has SDP(x_0,y) >= C^{-1} r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.5, lem:7.6, lem:7.7, lem:7.8, cor:7.3#transfer-law
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.5 | source/paper.txt#cor-7.3-proof@L5016-L5017 | LDP upper bound
EDGE: lem:7.6 | source/paper.txt#cor-7.3-proof@L5016-L5017 | LDP lower bound
EDGE: lem:7.7 | source/paper.txt#cor-7.3-proof@L5016-L5017 | SDP lower bound at a right boundary vertex
EDGE: lem:7.8 | source/paper.txt#cor-7.3-proof@L5016-L5017 | SDP upper bound
EDGE: cor:7.3#transfer-law | source/paper.txt#cor-7.3-proof@L5016-L5017 | transfer from M^(r) to M(r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper: "The corollary therefore follows from Lemmas 7.5-7.8." AUTO-9 / S4 Q2: "with probability tending to 1 as A -> infinity, uniformly in r" read as forall eps exists A forall r; AUTO-12: one C per delta for all bullets (the four events combine by a union bound with delta/4 each; constants adjust since A^{+-1}r^{2/d} <= C r^{2/d}).

NODE: cor:7.3
KIND: theorem
TITLE: Corollary 7.3: directed distances in the U-left-tilted marked map M(r)
STATEMENT_SOURCE: source/paper.txt#cor-7.3@L4783-L4797
PROOF_SOURCE: source/paper.txt#cor-7.3-proof@L5016-L5017
CONTRACT_ID: paper.cor_7_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_L, d_S as in (1.13); r in Z>=1; (M(r), z(r)) as in Definition 7.2 (U-left-tilted Omega-weighted map with right boundary length r and a marked left boundary vertex); Source(r), Sink(r) its source and sink; delta in (0,1)
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta) > 1 (one C for the three bullets); for each r in Z>=1; with probability at least 1 - delta
SOURCE_CONCLUSION: (a) C^{-1} r^{2/d_L} <= LDP_{M(r)}(Source(r),Sink(r)) <= C r^{2/d_L}; (b) SDP_{M(r)}(Source(r),Sink(r)) <= C r^{2/d_S}; (c) there is a vertex y on the right boundary of M(r) with SDP_{M(r)}(Source(r),y) >= C^{-1} r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/cor_7_3.lean
FROZEN_DECL: BipolarUniversality.cor_7_3
FROZEN_ANCHOR_ID: thm.cor_7_3.v1
FROZEN_ABI_SHA256: 52785e5053579a4b555756941f1be66c8a79b5d5d78a09ea585287ef2882d094
DEPS: cor:7.3#union-bound, cor:7.3#transfer-law, def:uTiltedLaw, def:MRightMarked, def:IsRightBdyVtx, def:dL, def:dS, def:gammaOf
ROUTES: -
ROUTE_FOR: -
EDGE: cor:7.3#union-bound | source/paper.txt#cor-7.3-proof@L5016-L5017 | combination of Lemmas 7.5-7.8
EDGE: cor:7.3#transfer-law | source/paper.txt#cor-7.3-proof@L5016-L5017 | law of M^(r) is that of M(r)
EDGE: def:uTiltedLaw | source/paper.txt#cor-7.3@L4783-L4789 | the law of (M(r), z(r))
EDGE: def:MRightMarked | source/paper.txt#cor-7.3@L4783-L4789 | sample space of marked maps
EDGE: def:IsRightBdyVtx | source/paper.txt#cor-7.3@L4795-L4797 | right boundary vertex y
EDGE: def:dL | source/paper.txt#cor-7.3@L4791-L4793 | d_L
EDGE: def:dS | source/paper.txt#cor-7.3@L4793-L4797 | d_S
EDGE: def:gammaOf | source/paper.txt#cor-7.3@L4783-L4784 | d_L, d_S as functions of gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (AUTO-12 joint statement; bullet (c) quantified over every representative of the isomorphism class). Statement and proof are in this slice, so no #proof assembly node.

NODE: sec7#hat-submap
KIND: application
TITLE: M^_{0,inf}: the submap of M_{0,inf} to the right of beta_0^V, equal to the submap induced by the vertices reachable from x_0
STATEMENT_SOURCE: source/paper.txt#sec7-hat-submap@L4824-L4829
PROOF_SOURCE: source/paper.txt#sec7-hat-submap@L4824-L4829
CONTRACT_ID: E.sec7_hat_submap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,inf}; beta_0^V the infinite directed boundary path of M_{0,inf} introduced in section 4 (S4 T7)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: M^_{0,inf} = submap whose vertex and edge sets are the restrictions of V(M_{0,inf}), E(M_{0,inf}) to the right of beta_0^V (including the vertices and edges on beta_0^V) = submap induced by the vertices of M_{0,inf} reachable from x_0 by a directed path; every "UIQBOT" of [BG25, Section 7.3] is this map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.4, def:1.1#paths, ext:bgw26a-lem4.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.4 | source/paper.txt#sec7-hat-submap@L4824-L4827 | M_{0,inf}
EDGE: def:1.1#paths | source/paper.txt#sec7-hat-submap@L4826-L4827 | beta_0^V and the boundary paths
EDGE: ext:bgw26a-lem4.2 | source/paper.txt#sec7-hat-submap@L4827-L4828 | reachability description of M^_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 T7: "beta_0^V" is the section 4 notation for the infinite leftmost path; the statement of Lemma 7.4 and the text after (7.8) mean the same infinite boundary path of M^_{0,infty}.

NODE: sec7#hat-walk
KIND: application
TITLE: M^_{0,inf} is encoded by Z^ = Z restricted to [0,inf) conditioned on L staying non-negative (infinite KMSW procedure)
STATEMENT_SOURCE: source/paper.txt#sec7-hat-walk@L4830-L4836
PROOF_SOURCE: source/paper.txt#sec7-hat-walk@L4830-L4836
CONTRACT_ID: E.sec7_hat_walk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^ = (L^,R^): Z>=0 -> Z^2, one-sided walk obtained from Z restricted to [0,inf) by conditioning the first coordinate to stay non-negative in the sense of [BD94]
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: M^_{0,inf} is the infinite map obtained from Z^ by the infinite KMSW procedure of Remark 3.4; Z^ has law P-hat_(0,0) (Doob h-transform by U, (3.3)-(3.4) of [BGW26a])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#hat-submap, rem:3.4, ext:bd94-conditioning, ext:bgw26a-sec3.1, ext:bgw26a-prop4.1
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#hat-submap | source/paper.txt#sec7-hat-walk@L4830-L4831 | the map encoded
EDGE: rem:3.4 | source/paper.txt#sec7-hat-walk@L4831-L4832 | infinite KMSW procedure
EDGE: ext:bd94-conditioning | source/paper.txt#sec7-hat-walk@L4832-L4834 | conditioning in the sense of [BD94]
EDGE: ext:bgw26a-sec3.1 | source/paper.txt#sec7-hat-walk@L4834-L4835 | definition of Z^ (Section 3.1)
EDGE: ext:bgw26a-prop4.1 | source/paper.txt#sec7-hat-walk@L4835-L4836 | M^_{0,inf} has the law of the quadrant map encoded by Z^
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement cites [BGW26a, Proposition 4.1] for the property "M^_{0,inf} is encoded by Z^"; no further proof in the paper.

NODE: sec7#coupling-hat
KIND: application
TITLE: Coupling of Z^ and Z via S_m = the m-th time lambda_n lies in M^_{0,inf} ((7.9), (7.10))
STATEMENT_SOURCE: source/paper.txt#eq-7.9@L4837-L4852
PROOF_SOURCE: source/paper.txt#eq-7.9@L4837-L4852
CONTRACT_ID: E.sec7_coupling_hat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_m smallest number with m = #{1 <= n <= S_m : lambda_n in M^_{0,inf}}; Z^(0) = (0,0)
SOURCE_QUANTIFIERS: m in Z>=1
SOURCE_CONCLUSION: Z^(m) - Z^(m-1) = Z(S_m) - Z(S_m - 1) for all m >= 1 defines a walk with the law of Z^, the KMSW encoding walk of M^_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#hat-walk, ext:bgw26a-lem4.13, ext:bgw26a-prop4.1
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#hat-walk | source/paper.txt#eq-7.9@L4837-L4838 | Z^ and its law
EDGE: ext:bgw26a-lem4.13 | source/paper.txt#eq-7.9@L4837-L4838 | [BGW26a, Lemma 4.13]: the coupling
EDGE: ext:bgw26a-prop4.1 | source/paper.txt#eq-7.9@L4837-L4838 | law of Z^ via the quadrant map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P7. (7.9)-(7.10) are [BGW26a, Lemma 4.13] in different words: the times n with lambda_n in M^_{0,inf} are the union over k of [N_k^R, N_k^L - 1] (items 1 and 3 of Lemma 4.13); the translation to S_m is not written.

NODE: eq:7.11
KIND: display
TITLE: tau^_r^R = min{n >= 0 : R^(n) = -r} (7.11)
STATEMENT_SOURCE: source/paper.txt#eq-7.11@L4858-L4862
PROOF_SOURCE: -
CONTRACT_ID: E.eq_7_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; R^ second coordinate of Z^
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: tau^_r^R := min{n in Z>=0 : R^(n) = -r}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#hat-walk
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#hat-walk | source/paper.txt#eq-7.11@L4858-L4862 | R^ is the second coordinate of Z^
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Printed with hats/tildes dropped by the transcript (S4 T5).

NODE: lem:7.4#bipolar-no-missing
KIND: application
TITLE: M^(r) is a bipolar-oriented map with no missing edges
STATEMENT_SOURCE: source/paper.txt#lem-7.4@L4870-L4873
PROOF_SOURCE: source/paper.txt#lem-7.4@L4870-L4873
CONTRACT_ID: E.lem_7_4_bipolar_no_missing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^(r) = KMSW image of Z^ restricted to [0,tau^_r^R - 1]
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: M^(r) in M_r almost surely, i.e. it is bipolar-oriented with no missing edges (its marginal law is supported on M_r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.9#marginal-law
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.9#marginal-law | source/paper.txt#lem-7.4@L4870-L4872 | the marginal law of M^(r) is supported on M_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "In particular" claim of Lemma 7.4, a consequence of the marginal law.

NODE: lem:7.4
KIND: lemma
TITLE: Lemma 7.4 (analog of [BG25, Lemma 7.9]): M^(r) with marked vertex z^(r) has the law (7.7); edge count
STATEMENT_SOURCE: source/paper.txt#lem-7.4@L4858-L4877
PROOF_SOURCE: source/paper.txt#lem-7.4-proof@L4881-L4904
CONTRACT_ID: E.lem_7_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; tau^_r^R as in (7.11); M^(r) = submap of M^_{0,inf} obtained by applying the KMSW procedure to Z^ restricted to [0,tau^_r^R - 1]; z^(r) = last (in directed order) vertex on the left boundary of M^(r) which also lies on the left boundary of M_{0,inf}
SOURCE_QUANTIFIERS: r >= 1; with probability tending to one as A -> infinity, uniformly in r (read: for every eps there is A, for all r)
SOURCE_CONCLUSION: the law of (M^(r), z^(r)) is the law (7.7) of (M(r), z(r)); in particular M^(r) is bipolar-oriented with no missing edges; and A^{-1} r^2 <= #E(M^(r)) <= A r^2 (7.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.9, lem:7.4#bipolar-no-missing, sec7#hat-submap, sec7#hat-walk, sec7#coupling-hat, eq:7.11, def:uTiltedLaw, def:MRightMarked
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.9 | source/paper.txt#lem-7.4-proof@L4881-L4904 | adapted proof of [BG25, Lemma 7.9] with the two modifications
EDGE: lem:7.4#bipolar-no-missing | source/paper.txt#lem-7.4@L4870-L4873 | second claim
EDGE: sec7#hat-submap | source/paper.txt#lem-7.4@L4864-L4868 | M^_{0,inf}
EDGE: sec7#hat-walk | source/paper.txt#lem-7.4@L4864-L4866 | Z^
EDGE: sec7#coupling-hat | source/paper.txt#lem-7.4-proof@L4881-L4892 | coupling of Z^ and Z used in the Radon-Nikodym comparison
EDGE: eq:7.11 | source/paper.txt#lem-7.4@L4858-L4862 | tau^_r^R
EDGE: def:uTiltedLaw | source/paper.txt#lem-7.4@L4870-L4871 | target law (7.7)
EDGE: def:MRightMarked | source/paper.txt#lem-7.4@L4868-L4870 | marked pair
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Graph node, not an anchor (AUTO-12). S4 section 1.5: the three claims are correct; the edge-count claim (7.12) is not consumed by Cor 7.3 (Lemmas 7.5-7.8 use tau_r directly) but is needed by the excluded remark L594-L599 and is a numbered statement. z^(r) read with the post-hit convention (S4 section 8(c)). S4 P3: as a by-product C_r = 1.

NODE: bg25:lem7.9
KIND: lemma
TITLE: [BG25, Lemma 7.9] adapted: law of (M^(r), z^(r)) and size of M^(r)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9@L5684-L5733
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5735-L5828
CONTRACT_ID: E.bg25_lem7_9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; tau^_r^R, M^(r), z^(r) as in Lemma 7.4 with the general renewal function U
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: the law of (M^(r), z^(r)) is the U-tilted law (7.7) (marginal of M^(r): weight U(ell(m)) c^s prod omega^f; conditional law of z^(r): distance j from the sink with probability (U(j)-U(j-1))/U(ell)); M^(r) has no missing edges; A^{-1}r^2 <= #E(M^(r)) <= A r^2 w.h.p. uniformly in r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.9#marginal-RN, bg25:lem7.9#marginal-law, bg25:lem7.9#persistent-min, bg25:lem7.9#cond-law-z, bg25:lem7.9#sizes
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9@L5684-L5688 | rows Def 4.1, Lemma 4.10, Lemma 4.11, Prop 5.1, Lemma 5.13, Lemma 3.11 supply the BGW26a/Lemma 7.1 counterparts
EDGE: bg25:lem7.9#marginal-RN | source/paper.txt#lem-7.4-proof@L4883-L4892 | first modification: RN derivative U(L(tau_r)) 1{...}
EDGE: bg25:lem7.9#marginal-law | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5735-L5760 | marginal law of M^(r)
EDGE: bg25:lem7.9#persistent-min | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5769 | (7.36): l^_r = min{L^(j): j >= tau^_r^R}
EDGE: bg25:lem7.9#cond-law-z | source/paper.txt#lem-7.4-proof@L4893-L4904 | second modification: conditional law of z^(r)
EDGE: bg25:lem7.9#sizes | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5815-L5828 | (7.35): A^{-1} r^2 <= tau^_r^R <= A r^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted proof, "the same as [BG25, Lemma 7.9], except for the following modifications" (L4881): (1) RN derivative U(L(tau_r)) 1{L(j) >= 0} instead of (L(tau_r)+1) 1{...}; (2) [BG25, Lemma 4.10] replaced by [BGW26a, Lemma 3.10] giving the final quantity 1 - U(L^(tau^) - s - 1)/U(L^(tau^)). BG25 locators: statement L5684-L5733, proof L5735-L5828.

NODE: bg25:lem7.9#marginal-RN
KIND: step
TITLE: MODIFIED: law of Z^ restricted to [0,tau^_r^R] = law of Z restricted to [0,tau_r] weighted by U(L(tau_r)) 1{L(j) >= 0 for all j in [0,tau_r]}
STATEMENT_SOURCE: source/paper.txt#lem-7.4-proof@L4883-L4892
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5735-L5745
CONTRACT_ID: E.bg25_lem7_9_marginal_RN
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_r = smallest n with R(n) = -r for the unconditioned walk Z; Z^ = Z conditioned on L >= 0
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: for every bounded functional F, E[F(Z^|[0,tau^_r^R])] = E[F(Z|[0,tau_r]) U(L(tau_r)) 1{L(j) >= 0, j in [0,tau_r]}]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-sec3.1, sec7#hat-walk, ext:standard-strong-markov
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-sec3.1 | source/paper.txt#lem-7.4-proof@L4891-L4892 | (3.3)-(3.4): P-hat is the h-transform by U
EDGE: sec7#hat-walk | source/paper.txt#lem-7.4-proof@L4883-L4885 | definition of Z^
EDGE: ext:standard-strong-markov | source/paper.txt#lem-7.4-proof@L4883-L4892 | passage from deterministic times to the stopping time tau_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G11(a). [BG25] uses (L(tau_r)+1) 1{...} (its Lemma 3.11 / (4.1)); here the paper replaces it by U(L(tau_r)) 1{...} citing [BGW26a, Section 3.1], where the h-transform identity (3.4) is stated for DETERMINISTIC n; the stopped version at the stopping time tau_r of the joint walk needs P-hat(tau^ < infinity) = 1 and is not written.

NODE: bg25:lem7.9#marginal-law
KIND: step
TITLE: Marginal law of M^(r): P[M^(r) = m] = C^{-1} U(ell(m)) c^{s(m)} prod omega^{f(m)}, supported on M_r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5735-L5760
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5735-L5760
CONTRACT_ID: E.bg25_lem7_9_marginal_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: RN derivative of bg25:lem7.9#marginal-RN; the conditional law (7.3) of M-prime(r) given E
SOURCE_QUANTIFIERS: m in M_r
SOURCE_CONCLUSION: M^(r) has marginal law proportional to U(ell(m)) c^{s(m)} prod omega^{f(m)} on M_r, i.e. the map-marginal of (7.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.9#marginal-RN, ext:bgw26a-lem2.18, def:1.10.wd#boundary-length, def:7.2#marginal-mass
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.9#marginal-RN | source/paper.txt#lem-7.4-proof@L4883-L4892 | density U(L(tau_r)) 1_E
EDGE: ext:bgw26a-lem2.18 | source/paper.txt#lem-7.4-proof@L4883-L4892 | (7.3): law of the KMSW image of Z restricted to [0,tau_r - 1] on E (replaces [BG25, Lemma 3.11])
EDGE: def:1.10.wd#boundary-length | source/paper.txt#lem-7.4-proof@L4883-L4892 | L(tau_r) = ell(m) so the weight is U(ell(m))
EDGE: def:7.2#marginal-mass | source/paper.txt#lem-7.4-proof@L4883-L4892 | target marginal weight U(ell(m)) c^s prod omega^f
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Aligns with the marginal law of M(r) in (7.7) (paper L4891-L4892). S4 P3: summing over m gives P-hat(tau^ < infinity) = 1, hence C_r = 1.

NODE: bg25:lem7.9#persistent-min
KIND: step
TITLE: (7.36): the index of the last left-boundary vertex of M^(r) that stays in M^_{0,inf} is l^_r = min{L^(j) : j >= tau^_r^R}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5769
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5769
CONTRACT_ID: E.bg25_lem7_9_persistent_min
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^(r) with L^(tau^_r^R)+1 vertices on its left boundary, indexed from 0; Assertion (i) of [BG25, Lemma 3.6] applied from time tau^_r^R
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: z^(r) is the l^_r-th vertex along the left boundary of M^(r) with l^_r = min{L^(j) : j >= tau^_r^R} (post-hit convention)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, ext:bgw26a-lem2.7, ext:bgw26a-lem2.8, ext:bgw26a-lem4.3, sec7#hat-walk
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5766 | row Lemma 3.6 (incomplete: S4 P4)
EDGE: ext:bgw26a-lem2.7 | source/paper.txt#lem-7.4-proof@L4881-L4882 | [BGW26a, Lemma 2.7(2)-(4)]: time characterizations of boundary edges (the counterpart of [BG25, Lemma 3.6(i)])
EDGE: ext:bgw26a-lem2.8 | source/paper.txt#lem-7.4-proof@L4881-L4882 | [BGW26a, Lemma 2.8]: lambda_s^- = lambda_t^- iff L(s) = L(t) = min
EDGE: ext:bgw26a-lem4.3 | source/paper.txt#lem-7.4-proof@L4881-L4882 | time at which a boundary vertex is the initial vertex of lambda_n
EDGE: sec7#hat-walk | source/paper.txt#lem-7.4-proof@L4881-L4882 | Z^ encodes M^_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P4/G11(c). Table 1 lists only [BGW26a, Lemma 2.7(1)] for [BG25, Lemma 3.6]; Assertion (i) (and its skip-up variant for L, which can jump down by x >= 2) needs Lemma 2.7(2)-(4) and Lemma 2.8. Not discussed in the paper ("the proof is the same").

NODE: bg25:lem7.9#cond-law-z
KIND: step
TITLE: MODIFIED: conditional law of z^(r) given M^(r): P[l^_r <= s | Z^|[0,tau^]] = 1 - U(L^(tau^) - s - 1)/U(L^(tau^)), hence distance j from the sink has probability (U(j)-U(j-1))/U(ell)
STATEMENT_SOURCE: source/paper.txt#lem-7.4-proof@L4893-L4904
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5812
CONTRACT_ID: E.bg25_lem7_9_cond_law_z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: strong Markov property at tau^_r^R: the future is a walk from (L^(tau^),-r) conditioned to stay non-negative; s in [0, L^(tau^) - 1] (and the same formula for s = L^(tau^))
SOURCE_QUANTIFIERS: s in [0, L^(tau^)]
SOURCE_CONCLUSION: P[l^_r <= s | Z^|[0,tau^_r^R]] = 1 - U(L^(tau^) - s - 1)/U(L^(tau^)), so given M^(r) with ell = L^(tau^) the distance j of z^(r) from the sink satisfies P[j] = (U(j) - U(j-1))/U(ell)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.9#persistent-min, ext:bgw26a-lem3.10, ext:standard-strong-markov, ext:bgw26a-sec3.1, bg25:lem7.9#marginal-law
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.9#persistent-min | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5760-L5780 | l^_r = min of the future walk after tau^
EDGE: ext:bgw26a-lem3.10 | source/paper.txt#lem-7.4-proof@L4893-L4893 | [BGW26a, Lemma 3.10] replaces [BG25, Lemma 4.10]: P-hat[L^(j) >= x - s forall j] = U(s)/U(x)
EDGE: ext:standard-strong-markov | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5778-L5782 | strong Markov at tau^_r^R
EDGE: ext:bgw26a-sec3.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5778-L5782 | the conditioned walk started at (L^(tau^),-r)
EDGE: bg25:lem7.9#marginal-law | source/paper.txt#lem-7.4-proof@L4893-L4904 | ell(m) = L^(tau^_r^R)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Modification 2 (L4893-L4904). [BG25] obtains the uniform law (L^(tau^) - s)/(L^(tau^) + 1). S4 section 1.5: the identification of "1 - U(L^ - s - 1)/U(L^)" with (7.7) (probability (U(j)-U(j-1))/U(ell) of distance j from the sink) was checked algebraically using [BGW26a, Lemma 3.10] with s-prime = x - s - 1.

NODE: bg25:lem7.9#sizes
KIND: step
TITLE: (7.35)/(7.12): A^{-1} r^2 <= tau^_r^R <= A r^2 with probability tending to 1 uniformly in r, hence A^{-1}r^2 <= #E(M^(r)) <= A r^2
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5815-L5828
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5815-L5828
CONTRACT_ID: E.bg25_lem7_9_sizes
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^ rescaled converges to correlated Brownian motion conditioned to stay in the upper half-plane (Lemma 4.11 analog); #E(M^(r)) = number of non-missing edges produced by the steps of Z^ restricted to [0,tau^_r^R - 1]
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: for every eps there is A with P[A^{-1} r^2 <= tau^_r^R <= A r^2] >= 1 - eps for all r >= 1; the edge count of M^(r) is comparable to tau^_r^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem3.11, eq:7.11
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem3.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5815-L5822 | [BGW26a, Lemma 3.11]: scaling limit of the conditioned walk (replaces [BG25, Lemma 4.11])
EDGE: eq:7.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5822-L5828 | tau^_r^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G11(e). Uniformity in r (scaling for large r, small r separately) and the hitting-time tightness for the limit (A, rho A + sqrt(1-rho^2) B), which drifts to -infinity since rho < 0, are not written; the passage tau^_r^R <-> #E(M^(r)) (the map has tau^_r^R non-missing edges) is only "hence".

NODE: sec7#hat-source-sink
KIND: application
TITLE: x_0 and x_r are the source and sink of M^(r); tau^_r^R is the first m for which the initial vertex of lambda^_m is x_r
STATEMENT_SOURCE: source/paper.txt#lem-7.4@L4906-L4908
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.9-proof@L5830-L5838
CONTRACT_ID: E.sec7_hat_source_sink
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r) as in Lemma 7.4; right boundary vertices of M^_{0,inf} from the source are those of M_{0,inf} from the initial vertex of lambda_0
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: the source of M^(r) is x_0, its sink is x_r (the vertices x_k of Theorem 1.4/Prop 1.5 on the right boundary of M^_{0,inf}); tau^_r^R is the smallest m with the initial vertex of lambda^_m equal to x_r in M^(r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#hat-submap, sec7#hat-walk, eq:7.11, ext:bgw26a-lem2.7, ext:bgw26a-lem4.3, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#hat-submap | source/paper.txt#lem-7.4@L4906-L4908 | right boundary of M^_{0,inf} is that of M_{0,inf}
EDGE: sec7#hat-walk | source/paper.txt#lem-7.4@L4906-L4908 | Z^ encodes M^_{0,inf}
EDGE: eq:7.11 | source/paper.txt#lem-7.4@L4906-L4908 | tau^_r^R
EDGE: ext:bgw26a-lem2.7 | source/paper.txt#lem-7.4@L4906-L4908 | [BGW26a, Lemma 2.7(2)-(4)] (counterpart of [BG25, Lemma 3.6(ii)])
EDGE: ext:bgw26a-lem4.3 | source/paper.txt#lem-7.4@L4906-L4908 | initial vertex of lambda_n is x_k first at time tau_k
EDGE: app:B#table1 | source/paper.txt#lem-7.4@L4906-L4908 | row Lemma 3.6 (incomplete: S4 P4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P4/G12. Paper: "As in [BG25, Section 7.3], ... we use x_0 and x_r to denote the source and sink of M^(r)". The identification uses Assertion (ii) of [BG25, Lemma 3.6], whose counterpart is [BGW26a, Lemma 2.7(2)-(4)] (Table 1 lists only 2.7(1)).

NODE: bg25:eq7.37
KIND: claim
TITLE: (7.37): tau_r = S^_{tau^_r^R} (the time at which x_r becomes an initial vertex in Z equals the S-time of tau^_r^R)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5830-L5840
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5830-L5840
CONTRACT_ID: E.bg25_eq7_37
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S^_m as in (7.9); tau_r as in (7.2); x_r the sink of M^(r)
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: tau_r = S_{tau^_r^R} for every r >= 1, hence M^(r) is contained in M_{0,tau_r}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#coupling-hat, sec7#hat-source-sink, eq:7.2, sec7#tau-ladder
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#coupling-hat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5838-L5840 | coupling (7.9)-(7.10)
EDGE: sec7#hat-source-sink | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5830-L5838 | x_r is the sink of M^(r) and tau^_r^R is the first time its initial vertex is x_r
EDGE: eq:7.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5838-L5840 | tau_r of (7.2)
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#eq7.37@L5838-L5840 | tau_r = min{n: R(n) = -r}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G12. The initial vertex of lambda_n is x_r first at n = tau_r and lambda_{tau_r} is an edge of M^_{0,inf} (reachable from x_0); so tau_r = S_m with m minimal such that lambda^_m starts at x_r, i.e. m = tau^_r^R. Stated in [BG25] in two sentences; the paper inherits it ("same as").

NODE: bg25:lem7.10#tau-upper
KIND: step
TITLE: With probability tending to 1 as A -> infinity, uniformly in r: tau_r <= A^{d/2} r^2 (d in {d_L,d_S})
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5855
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5855
CONTRACT_ID: E.bg25_lem7_10_tau_upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R downward skip-free with iid steps, centered, finite variance; tau_r = min{n: R(n) = -r} (sec7#tau-ladder)
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: for every eta>0 there is A with P[tau_r <= A^{d/2} r^2] >= 1 - eta for all r (BG25: R lazy random walk, tau_r <= A^{2/3} r^2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-order-n2, sec7#tau-ladder
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-order-n2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5855 | upper tightness of tau_r/r^2
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5853 | tau_r is the hitting time of -r by R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Replaces "R is a lazy random walk" by the general downward-skip-free walk; the exponent A^{d/2} (instead of A^{2/3}) only needs tightness. Used with d = d_L (Lemma 7.5) and d = d_S (Lemma 7.8, (7.54)).

NODE: bg25:lem7.10#inclusion
KIND: step
TITLE: (7.39): if tau_r <= n then M^(r) is contained in M_{0,n}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5860
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5860
CONTRACT_ID: E.bg25_lem7_10_inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_r = S_{tau^_r^R} ((7.37)); M_{0,n} = KMSW image of Z restricted to [0,n]
SOURCE_QUANTIFIERS: r >= 1; n >= 0
SOURCE_CONCLUSION: on {tau_r <= n}, M^(r) is a submap of M_{0,n} (the edges of M^(r) are among lambda_1..lambda_{tau_r})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq7.37, sec7#hat-submap, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq7.37 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5855-L5858 | tau_r = S_{tau^_r^R}
EDGE: sec7#hat-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5855-L5858 | M^_{0,inf} subset M_{0,inf}
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5855-L5860 | M_{0,n} is the submap explored up to time n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Generic in n, so it serves (7.39) with n = floor(A^{2/3} r^2) and (7.54) with n = floor(A^{4/3} r^2) of [BG25]. S4 G12.

NODE: bg25:lem7.10#apply-cor1.12
KIND: application
TITLE: Apply Cor 1.12 (with A^{1/2} in place of A, n = floor(A^{d_L/2} r^2)): every directed path in M_{0,n} has length <= A r^{2/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5856-L5865
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5856-L5865
CONTRACT_ID: E.bg25_lem7_10_apply_cor1_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Cor 1.12 upper bound for sup LDP in M_{0,n}; M^(r) subset M_{0,n} on {tau_r <= n}
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: w.h.p. uniformly in r, LDP_{M^(r)}(x_0,x_r) <= sup_{x,y} LDP_{M_{0,n}}(x,y) <= A r^{2/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.12, bg25:lem7.10#inclusion, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5856-L5862 | upper bound of Cor 1.12 for the cell M_{0,n}
EDGE: bg25:lem7.10#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5855-L5860 | M^(r) subset M_{0,n}
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5856-L5862 | A^{1/2} (A^{d_L/2} r^2)^{1/d_L} = A r^{2/d_L}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumes the root cor:1.12 (a theorem of slice A); LDP in the submap M^(r) is at most the LDP of the ambient finite map.

NODE: bg25:lem7.10
KIND: lemma
TITLE: [BG25, Lemma 7.10] adapted: LDP upper bound LDP_{M^(r)}(x_0,x_r) <= A r^{2/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5844-L5849
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10-proof@L5851-L5865
CONTRACT_ID: E.bg25_lem7_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0, x_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in r, LDP_{M^(r)}(x_0,x_r) <= A r^{2/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.10#tau-upper, bg25:lem7.10#inclusion, bg25:lem7.10#apply-cor1.12
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5860 | rows Thm 1.12 <-> Cor 1.12 and Lemma 5.13 <-> [BGW26a, Lemma 4.13]
EDGE: bg25:lem7.10#tau-upper | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5851-L5855 | tau_r <= A^{d_L/2} r^2
EDGE: bg25:lem7.10#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5855-L5860 | M^(r) subset M_{0,n}
EDGE: bg25:lem7.10#apply-cor1.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.10@L5856-L5865 | Cor 1.12 upper bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "The proof is the same as [BG25, Lemma 7.10]" (L4916): exponent changes only (3/2 -> 2/d_L etc., the powers of A: A^{2/3} -> A^{d_L/2}).

NODE: lem:7.5
KIND: lemma
TITLE: Lemma 7.5 (analog of [BG25, Lemma 7.10]): LDP_{M^(r)}(x_0,x_r) <= A r^{2/d_L}
STATEMENT_SOURCE: source/paper.txt#lem-7.5@L4910-L4914
PROOF_SOURCE: source/paper.txt#lem-7.5-proof@L4916-L4916
CONTRACT_ID: E.lem_7_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0, x_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; w.p. tending to 1 as A -> infinity uniformly in r (forall eps exists A forall r)
SOURCE_CONCLUSION: LDP_{M^(r)}(x_0, x_r) <= A r^{2/d_L} (7.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.10, lem:7.4, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.10 | source/paper.txt#lem-7.5-proof@L4916-L4916 | the proof is the same as [BG25, Lemma 7.10]
EDGE: lem:7.4 | source/paper.txt#lem-7.5@L4910-L4912 | the objects M^(r), z^(r)
EDGE: sec7#hat-source-sink | source/paper.txt#lem-7.5@L4910-L4912 | x_0, x_r are the source and sink
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Graph node (AUTO-12). AUTO-9: probability statement read as forall eps exists A forall r.

NODE: bg25:lem7.11#reduction
KIND: step
TITLE: Step 1: G_r, G^_r; if G^_r occurs then M^(r) contains a directed path of length >= A^{-1} r^{2/d_L}, hence (7.40); reduction to large r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5913
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5913
CONTRACT_ID: E.bg25_lem7_11_reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N = floor(r^2/C), t = tau^_{floor(r/2)}^R, T = tau^_r^R; G_r = {tau_{ceil(r/2)} > N and a directed path of length >= A^{-1} r^{2/d_L} in M_{0,N}}; G^_r the same event for the walk (7.41)
SOURCE_QUANTIFIERS: r in Z>=1; C > 1
SOURCE_CONCLUSION: on G^_r, T - t > N so the map built from (7.41) is a submap of M^(r) which then contains a directed path of length >= A^{-1}r^{2/d_L}; since the longest directed path of a bipolar map joins source and sink, LDP_{M^(r)}(x_0,x_r) >= A^{-1} r^{2/d_L}; LDP >= 1 always, so finitely many small r are handled by increasing A
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, lem:7.4, eq:7.11, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5897-L5912 | KMSW maps depend only on increments; the map of the shifted segment is a submap when t + N <= T - 1
EDGE: lem:7.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5895-L5906 | definition of M^(r)
EDGE: eq:7.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5894 | t and T are values of tau^_r^R
EDGE: sec7#hat-source-sink | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5906-L5912 | x_0, x_r source and sink of M^(r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G13 / P11. The reduction contains: submap inclusion for the shifted walk segment (KMSW prefix property); "the longest directed path in a bipolar-oriented map is between the source and the sink", which is asserted and proved in neither paper; and the small-r trick (LDP >= 1 since x_0 != x_r).

NODE: bg25:lem7.11#G-prob
KIND: step
TITLE: (7.42): there are C = C(eps) > 1 and A = A(eps) > 1 with P[G_r] >= 1 - eps for all r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5900
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5900
CONTRACT_ID: E.bg25_lem7_11_G_prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Cor 1.12 lower bound for M_{0,floor(r^2/C)}; lower-tail estimate for tau_{ceil(r/2)} > N
SOURCE_QUANTIFIERS: r in Z>=1
SOURCE_CONCLUSION: P[G_r] >= 1 - eps for every r in Z>=1 (BG25: elementary estimate for the lazy walk R followed by Theorem 1.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.12, sec7#tau-lower-tail, sec7#tau-ladder, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5895-L5900 | lower bound: M_{0,N} contains a directed path of length >= A^{-1} N^{1/d_L}
EDGE: sec7#tau-lower-tail | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5895-L5898 | tau_{ceil(r/2)} > r^2/C with high probability for C large
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5895-L5898 | tau_{ceil(r/2)} is a hitting time of R
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5895-L5900 | exponents N^{1/d_L} = (r^2/C)^{1/d_L}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumes the root cor:1.12 (lower bound) with n = floor(r^2/C); the elementary estimate for tau is sec7#tau-lower-tail (S4 G8).

NODE: bg25:lem7.11#RN-law
KIND: step
TITLE: MODIFIED Step 2: conditional law of the walk (7.41) given Z^|[0,t] on {L^(t) = l} is the law of Z|[0,floor(r^2/C)] weighted by U(l)^{-1} U(l + L(N)) 1_{F_{l,r}}, F_{l,r} = {L(j) >= -l, j <= r^2/C}
STATEMENT_SOURCE: source/paper.txt#lem-7.6-proof@L4926-L4932
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5914-L5957
CONTRACT_ID: E.bg25_lem7_11_RN_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: strong Markov at t = tau^_{floor(r/2)}^R: the future of Z^ is a walk from (l,-floor(r/2)) conditioned to stay non-negative (h-transform by U); shift by -(l,-floor(r/2))
SOURCE_QUANTIFIERS: l in Z>=0; N = floor(r^2/C)
SOURCE_CONCLUSION: the conditional law of the walk (7.41) given Z^|[0,t] on {L^(t) = l} equals the law of Z restricted to [0,N] weighted by U(l)^{-1} U(l + L(N)) 1_{F_{l,r}} (BG25: (l+1)^{-1}(l+L(N)+1) 1_{F_{l,r}})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-sec3.1, ext:standard-strong-markov, eq:7.11, sec7#hat-walk
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-sec3.1 | source/paper.txt#lem-7.6-proof@L4926-L4932 | RN derivative U(L-prime(N)) / U(l) with indicator, from [BGW26a, Section 3.1]
EDGE: ext:standard-strong-markov | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5914-L5920 | strong Markov at t = tau^_{floor(r/2)}^R
EDGE: eq:7.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5914-L5920 | t
EDGE: sec7#hat-walk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5914-L5920 | the conditioned walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Modification 1 of Lemma 7.6 (L4926-L4932): RN derivative U(l)^{-1} U(L-prime([r^2/C])) 1{L-prime(j) >= 0 forall j in [0,r^2/C]} instead of (l+1)^{-1}(L-prime+1) 1{...}.

NODE: bg25:lem7.11#CS-estimate
KIND: step
TITLE: MODIFIED Step 3: P[G^_r^c | Z^|[0,t]] <= (1 + C-prime r^2/(l+1)^2)^{1/2} eps^{1/2} on {L^(t) = l}, using the linearity of U
STATEMENT_SOURCE: source/paper.txt#lem-7.6-proof@L4933-L4935
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5958-L5995
CONTRACT_ID: E.bg25_lem7_11_CS_estimate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: RN derivative of bg25:lem7.11#RN-law; P[G_r^c] <= eps (7.42); Cauchy-Schwarz; E[(l + L(N) + 1)^2] <= (l+1)^2 + sigma_L^2 r^2/C
SOURCE_QUANTIFIERS: on {L^(t) = l}
SOURCE_CONCLUSION: P[G^_r^c | Z^|[0,t]] = U(l)^{-1} E[U(l + L(N)) 1_{F_{l,r}} 1_{G_r^c}] <= U(l)^{-1} E[U(l+L(N))^2 1_{F_{l,r}}]^{1/2} P[G_r^c]^{1/2} <= (1 + c r^2/(l+1)^2)^{1/2} eps^{1/2} (analog of (7.45)-(7.47))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.11#RN-law, bg25:lem7.11#G-prob, eq:7.6, eq:7.8, eq:1.7
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.11#RN-law | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5958-L5970 | (7.45): conditional probability as an expectation under the unconditioned law
EDGE: bg25:lem7.11#G-prob | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5977-L5990 | (7.42): P[G_r^c] <= eps
EDGE: eq:7.6 | source/paper.txt#lem-7.6-proof@L4933-L4935 | asymptotic linearity of U "needed numerous times"
EDGE: eq:7.8 | source/paper.txt#lem-7.6-proof@L4933-L4935 | sandwich (l+1)/M <= U(l) <= M(l+1) replaces U(l) = l+1
EDGE: eq:1.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5977-L5990 | E[(l+L(N))^2] = l^2 + N sigma_L^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P1/G5/G13. The paper: "the idea of all the estimates is the same, but the asymptotic linearity of U(x) in (7.6) is needed numerous times ... We do not repeat these arguments for the sake of brevity." The U-part reduces to the explicit sandwich (x+1)/mu <= U(x) <= x+1 (analog of (7.47)-(7.49)); the variance bound E[(l+L(N)+1)^2] <= (l+1)^2 + 2r^2 is for the lazy walk, in general (l+1)^2 + sigma_L^2 r^2/C.

NODE: bg25:lem7.11#Lhat-lower
KIND: step
TITLE: (7.48): there is c_delta > 0 with P[L^(tau^_{floor(r/2)}^R) >= c_delta r] >= 1 - delta/2 for all large r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5995-L6002
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5995-L6002
CONTRACT_ID: E.bg25_lem7_11_Lhat_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^ rescaled converges to Brownian motion conditioned to stay in the upper half-plane
SOURCE_QUANTIFIERS: r large depending on delta
SOURCE_CONCLUSION: P[L^(tau^_{floor(r/2)}^R) >= c_delta r] >= 1 - delta/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem3.11, eq:7.11
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem3.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5995-L5999 | [BGW26a, Lemma 3.11] (Lemma 4.11 analog): convergence to conditioned Brownian motion
EDGE: eq:7.11 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5995-L5999 | tau^_{floor(r/2)}^R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 G11(e)-type uniformity (large r depending on delta). Statement identical to BG25 (7.48).

NODE: bg25:lem7.11#conclude
KIND: step
TITLE: (7.49): P[G^_r^c] <= (1 + 2r^2/(c_delta r + 1)^2)^{1/2} eps^{1/2} + delta/2 <= delta for eps small; hence P[G^_r] >= 1 - delta for large r; small r by increasing A
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6003-L6016
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6003-L6016
CONTRACT_ID: E.bg25_lem7_11_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eps <= delta^2/[4(1 + 2/c_delta^2)] (general: with the modified constant)
SOURCE_QUANTIFIERS: r large; delta in (0,1)
SOURCE_CONCLUSION: P[G^_r] >= 1 - delta for every sufficiently large r, which gives (7.43) and then Lemma 7.6 for all r after enlarging A
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.11#CS-estimate, bg25:lem7.11#Lhat-lower, bg25:lem7.11#reduction
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.11#CS-estimate | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6003-L6010 | conditional bound (7.47)
EDGE: bg25:lem7.11#Lhat-lower | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6003-L6010 | (7.48)
EDGE: bg25:lem7.11#reduction | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6011-L6016 | (7.43) suffices; small r by increasing A
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (eps small depending on delta). No gap beyond bg25:lem7.11#CS-estimate.

NODE: bg25:lem7.11
KIND: lemma
TITLE: [BG25, Lemma 7.11] adapted: LDP lower bound LDP_{M^(r)}(x_0,x_r) >= A^{-1} r^{2/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5867-L5870
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11-proof@L5872-L6016
CONTRACT_ID: E.bg25_lem7_11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; delta in (0,1); M^(r), x_0, x_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in r, LDP_{M^(r)}(x_0,x_r) >= A^{-1} r^{2/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.11#reduction, bg25:lem7.11#G-prob, bg25:lem7.11#RN-law, bg25:lem7.11#CS-estimate, bg25:lem7.11#Lhat-lower, bg25:lem7.11#conclude
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5872-L5890 | rows Lemma 4.11 <-> [BGW26a, Lemma 3.11], Def 4.1, Thm 1.12 <-> Cor 1.12
EDGE: bg25:lem7.11#reduction | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5913 | Step 1
EDGE: bg25:lem7.11#G-prob | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5890-L5900 | (7.42)
EDGE: bg25:lem7.11#RN-law | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5914-L5957 | Step 2 (modified)
EDGE: bg25:lem7.11#CS-estimate | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5958-L5995 | Step 3 (modified)
EDGE: bg25:lem7.11#Lhat-lower | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L5995-L6002 | (7.48)
EDGE: bg25:lem7.11#conclude | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.11@L6003-L6016 | choice of eps, small r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted proof "the same as [BG25, Lemma 7.11], except for the following modifications due to our general renewal function U" (L4924): modification 1 = bg25:lem7.11#RN-law; modification 2 = bg25:lem7.11#CS-estimate (SOURCE_GAP, not written in the paper). T4: the paper cites "Step 2" for the Radon-Nikodym/Cauchy-Schwarz control which is Step 3 of BG25 v2 (Step 2 derives the conditional law (7.44)); both are touched by the U-modification.

NODE: lem:7.6
KIND: lemma
TITLE: Lemma 7.6 (analog of [BG25, Lemma 7.11]): LDP_{M^(r)}(x_0,x_r) >= A^{-1} r^{2/d_L}
STATEMENT_SOURCE: source/paper.txt#lem-7.6@L4918-L4922
PROOF_SOURCE: source/paper.txt#lem-7.6-proof@L4924-L4935
CONTRACT_ID: E.lem_7_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0, x_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; forall eps exists A forall r
SOURCE_CONCLUSION: LDP_{M^(r)}(x_0, x_r) >= A^{-1} r^{2/d_L} (7.14)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.11, lem:7.4, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.11 | source/paper.txt#lem-7.6-proof@L4924-L4935 | the proof is the same as [BG25, Lemma 7.11] except the two U-modifications
EDGE: lem:7.4 | source/paper.txt#lem-7.6@L4918-L4920 | objects M^(r), z^(r)
EDGE: sec7#hat-source-sink | source/paper.txt#lem-7.6@L4918-L4920 | x_0, x_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Graph node (AUTO-12). Contains the largest unproved part of the section: the U-versions of the Radon-Nikodym estimates (S4 G13).

NODE: bg25:lem7.12#tau-lower
KIND: step
TITLE: tau_r > A^{-1/2} r^2 with probability tending to 1 as A -> infinity, uniformly in r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6029
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6029
CONTRACT_ID: E.bg25_lem7_12_tau_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R downward skip-free centered with finite variance; the non-strict bound with A/2 implies the strict one
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: for every eta there is A with P[tau_r > A^{-1/2} r^2] >= 1 - eta for all r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-lower-tail, sec7#tau-ladder
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-lower-tail | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6029 | lower-tail estimate for the hitting time
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6027 | tau_r is the hitting time of -r by R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 G8/G14. [BG25]: R is a lazy random walk.

NODE: bg25:lem7.12#inclusion
KIND: step
TITLE: (7.51): if tau_r > A^{-1/2} r^2 then M_{0,floor(A^{-1/2} r^2)} intersected with M^_{0,inf} is contained in M^(r)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034
CONTRACT_ID: E.bg25_lem7_12_inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_r = S_{tau^_r^R} ((7.37)); n = floor(A^{-1/2} r^2) < tau_r
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: M_{0,n} intersect M^_{0,inf} subset M^(r) when n < tau_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:eq7.37, sec7#hat-submap, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:eq7.37 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034 | tau_r = S_{tau^_r^R}
EDGE: sec7#hat-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034 | M^_{0,inf}
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034 | M_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 G14 (M size). Stated in one line in [BG25].

NODE: bg25:lem7.12#right-boundary
KIND: step
TITLE: The lower-right boundary of M_{0,n} is a subset of the right boundary of M_{0,inf} = right boundary of M^_{0,inf}; under (7.51) it is a subset of the right boundary of M^(r)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040
CONTRACT_ID: E.bg25_lem7_12_right_boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n = floor(A^{-1/2} r^2); (7.51)
SOURCE_QUANTIFIERS: r >= 1
SOURCE_CONCLUSION: if (7.51) holds, the right boundary of M_{0,n} is contained in the right boundary of M^(r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.12#inclusion, sec7#hat-submap, def:3.3#cell-M0n, ext:bgw26a-lem2.13
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.12#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040 | (7.51)
EDGE: sec7#hat-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040 | right boundary of M^_{0,inf} = right boundary of M_{0,inf}
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040 | lower-right boundary of M_{0,n}
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040 | the lower-right boundary increases to the right boundary of M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem7.12#apply-lem7.6
KIND: application
TITLE: By the proof of Lemma 7.6 (with A^{1/2} in place of A), (7.23): some y on the right boundary of M_{0,n} has SDP_{M_{0,inf}}(x_0,y) >= A^{-1} r^{2/d_S}; SDP in M^(r) is at least SDP in M_{0,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6046
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6046
CONTRACT_ID: E.bg25_lem7_12_apply_lem7_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (7.23) of bg25:lem7.6 for n = floor(A^{-1/2} r^2); M^(r) subset M^_{0,inf} subset M_{0,inf}
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: w.h.p. uniformly in r there is y on the right boundary of M^(r) with SDP_{M^(r)}(x_0,y) >= SDP_{M_{0,inf}}(x_0,y) >= A^{-1} r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.6#inf-bound, bg25:lem7.12#right-boundary, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.6#inf-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6044 | (7.23): SDP_{M_{0,inf}}(x_0,x_r) lower bound inside the proof of Lemma 7.6
EDGE: bg25:lem7.12#right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6046 | y lies on the right boundary of M^(r)
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6044 | A^{1/2} in place of A and n = floor(A^{-1/2} r^2) give A^{-1} r^{2/d_S}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses an intermediate claim (7.23) of the proof of [BG25, Lemma 7.6], not the statement of Lemma 7.6 (which is about SDP in M_{0,n}).

NODE: bg25:lem7.12
KIND: lemma
TITLE: [BG25, Lemma 7.12] adapted: SDP lower bound at a right boundary vertex
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6018-L6023
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12-proof@L6025-L6046
CONTRACT_ID: E.bg25_lem7_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0 as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in r, there is a vertex y on the right boundary of M^(r) with SDP_{M^(r)}(x_0,y) >= A^{-1} r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.12#tau-lower, bg25:lem7.12#inclusion, bg25:lem7.12#right-boundary, bg25:lem7.12#apply-lem7.6
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6046 | rows Thm 1.13 <-> Cor 1.13, Thm 1.6
EDGE: bg25:lem7.12#tau-lower | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6025-L6029 | tau_r > A^{-1/2} r^2
EDGE: bg25:lem7.12#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6029-L6034 | (7.51)
EDGE: bg25:lem7.12#right-boundary | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6035-L6040 | right boundary inclusion
EDGE: bg25:lem7.12#apply-lem7.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.12@L6041-L6046 | SDP lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "The proof is the same as [BG25, Lemma 7.12]" (L4944), exponent change only.

NODE: lem:7.7
KIND: lemma
TITLE: Lemma 7.7 (analog of [BG25, Lemma 7.12]): SDP lower bound at a right boundary vertex of M^(r)
STATEMENT_SOURCE: source/paper.txt#lem-7.7@L4937-L4942
PROOF_SOURCE: source/paper.txt#lem-7.7-proof@L4944-L4944
CONTRACT_ID: E.lem_7_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0 as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; forall eps exists A forall r
SOURCE_CONCLUSION: there is a vertex y on the right boundary of M^(r) with SDP_{M^(r)}(x_0,y) >= A^{-1} r^{2/d_S} (7.15)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.12, lem:7.4, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.12 | source/paper.txt#lem-7.7-proof@L4944-L4944 | the proof is the same as [BG25, Lemma 7.12]
EDGE: lem:7.4 | source/paper.txt#lem-7.7@L4937-L4939 | objects M^(r)
EDGE: sec7#hat-source-sink | source/paper.txt#lem-7.7@L4937-L4939 | x_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Graph node (AUTO-12).

NODE: bg25:lem7.13#step1-reachable
KIND: step
TITLE: The path P from x_0 (a directed path in M_{0,inf} started at x_0) is contained in M^_{0,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6066-L6068
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6066-L6068
CONTRACT_ID: E.bg25_lem7_13_step1_reachable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P directed path in M_{0,inf} from x_0; M^_{0,inf} = submap induced by the vertices reachable from x_0
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: every vertex and edge of P belongs to M^_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#hat-submap, ext:bgw26a-lem4.2
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#hat-submap | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6066-L6068 | M^_{0,inf} is the submap induced by vertices reachable from x_0
EDGE: ext:bgw26a-lem4.2 | source/paper.txt#lem-7.8-proof@L4954-L4957 | reachability: [BGW26a, Lemma 4.2]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: [BG25] cites "the definition of M^_{0,inf} (third paragraph of Section 5.1)"; the paper replaces it by [BGW26a, Lemma 4.2] (L4827-L4828).

NODE: bg25:lem7.13#step1-cor1.13-bullet1
KIND: application
TITLE: Step 1 (7.53)-(7.54): apply bullet 1 of Cor 1.13 (A^{1/2}, n = floor(A^{d_S/2} r^2)) to get a directed path P from x_0 to the upper boundary of M_{0,n} of length <= A r^{2/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6068
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6068
CONTRACT_ID: E.bg25_lem7_13_step1_cor1_13_bullet1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^(r) subset M_{0,n} for n = floor(A^{d_S/2} r^2) w.h.p. (7.54); x_0 is the initial vertex of lambda_0, hence live
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: w.h.p. uniformly in r there is a directed path P in M_{0,n} from x_0 to the upper boundary of M_{0,n} with length <= A r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.13, bg25:lem7.10#tau-upper, bg25:lem7.10#inclusion, sec7#exponent-bookkeeping, def:HasOutEdge
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6068 | first bullet of Cor 1.13: from the live lower boundary vertex x_0 to the upper boundary
EDGE: bg25:lem7.10#tau-upper | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6062 | tau_r <= A^{d_S/2} r^2 with d = d_S
EDGE: bg25:lem7.10#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6062 | (7.54): M^(r) subset M_{0,n}
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6062-L6068 | A^{1/2} in place of A and n = floor(A^{d_S/2} r^2) give A r^{2/d_S}
EDGE: def:HasOutEdge | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6062-L6068 | x_0 has an outgoing non-missing edge (the qualifier in bullet 1 of Cor 1.13)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumes the root cor:1.13 (bullet 1). In the paper the first bullet carries the qualifier "with an outgoing non-missing edge" (Remark 2.12); x_0 qualifies since it is the initial vertex of lambda_0.

NODE: bg25:lem7.13#step1-planar-crossing
KIND: step
TITLE: Step 1 conclusion (7.53): with probability tending to 1 there is y in J_r with SDP_{M^(r)}(x_0,y) <= A r^{2/d_S} (the path P must intersect J_r by planarity)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6080
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L4954-L4957
CONTRACT_ID: E.bg25_lem7_13_step1_planar_crossing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: I_r (resp. J_r) the vertices and edges along the left boundary of M^(r) between x_0 and z^(r) (resp. z^(r) and x_r); P from x_0 to the upper boundary of M_{0,n}; M^(r) subset M_{0,n}; J_r is a directed path in M^_{0,inf} from the left boundary of M^_{0,inf} to x_r
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: on the good event, there is y on the left boundary of M^(r) between z^(r) and x_r (y in J_r) with SDP_{M^(r)}(x_0,y) <= A r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step1-cor1.13-bullet1, bg25:lem7.13#step1-reachable, lem:7.4, sec7#hat-source-sink, bg25:lem7.10#inclusion
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step1-cor1.13-bullet1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6062-L6068 | the path P of length <= A r^{2/d_S}
EDGE: bg25:lem7.13#step1-reachable | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6066-L6068 | P is contained in M^_{0,inf}
EDGE: lem:7.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6070-L6078 | definition of z^(r) and J_r as the last left-boundary vertex of M^(r) on the left boundary of M_{0,inf}
EDGE: sec7#hat-source-sink | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6054-L6056 | x_0, x_r source and sink of M^(r)
EDGE: bg25:lem7.10#inclusion | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6075-L6078 | (7.54): M^(r) subset M_{0,n} is used in "by planarity and (7.54), the path P must intersect J_r"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G15 (planar separation lemma, the hardest part of Section 7): "by planarity and (7.54), the path P must intersect J_r" is asserted; it requires that J_r separates x_0 from the upper boundary of M_{0,n} inside M^_{0,inf} and that P leaves M^(r) only through the upper boundary. Paper: "[BG25, Step 1 of proof of Lemma 7.13] is the same" (L4954).

NODE: bg25:lem7.13#step2-decoration
KIND: definition
TITLE: MODIFIED Step 2: the second decoration zprime^(r) of M^(r) with the reflected law: given M^(r), the distance from zprime^(r) to the source x_0 is j with probability (U(j)-U(j-1))/U(ell)
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L4963-L4975
PROOF_SOURCE: -
CONTRACT_ID: E.bg25_lem7_13_step2_decoration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^(r) with ell = ell(M^(r)); law of (M^(r), zprime^(r)) as (7.7) with U(j)-U(j-1) replaced by U(ell(m)-j) - U(ell(m)-j-1)
SOURCE_QUANTIFIERS: 0 <= j <= ell(M^(r))
SOURCE_CONCLUSION: conditionally on M^(r), P[dist(x_0,zprime^(r)) = j] = (U(j) - U(j-1))/U(ell) for 0 <= j <= ell, equivalently the law of (M^(r), zprime^(r)) is (7.7) with weight U(ell-j) - U(ell-j-1) in place of U(j)-U(j-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.4, def:uJump, eq:7.5
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.4 | source/paper.txt#lem-7.8-proof@L4963-L4968 | law (7.7) of (M^(r), z^(r))
EDGE: def:uJump | source/paper.txt#lem-7.8-proof@L4963-L4968 | U(j) - U(j-1)
EDGE: eq:7.5 | source/paper.txt#lem-7.8-proof@L4968-L4975 | U with U(-1) = 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: [BG25] has no such decoration: in the triangulation case z^ is uniform and symmetric under reversal. T3: the paper writes "with conditional probability U(j) - U(j-1)" without the denominator U(ell); the coupling paragraph uses the normalized values.

NODE: bg25:lem7.13#step2-reversal-law
KIND: application
TITLE: Reversing all edge orientations of (M^(r), zprime^(r)) and applying an orientation-reversing homeomorphism gives a pair with the law of (M^(r), z^(r))
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L4976-L4992
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L4976-L4992
CONTRACT_ID: E.bg25_lem7_13_step2_reversal_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (7.7); reversal composed with reflection preserves face types (a,b), left boundary to left boundary, source <-> sink, I_r <-> J_r; weight U(ell) c^s prod omega^f unchanged
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the image of (M^(r), zprime^(r)) under reversal + orientation-reversing homeomorphism has the law of (M^(r), z^(r)); it swaps source and sink and swaps I_r with J_r
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step2-decoration, lem:7.4, def:uTiltedLaw, asm:weights
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step2-decoration | source/paper.txt#lem-7.8-proof@L4976-L4981 | the law of zprime^(r) is the reflected conditional law
EDGE: lem:7.4 | source/paper.txt#lem-7.8-proof@L4976-L4982 | (M^(r), z^(r)) has law (7.7)
EDGE: def:uTiltedLaw | source/paper.txt#lem-7.8-proof@L4976-L4982 | weights depend only on face types and U(ell) - U(ell-j-1), invariant
EDGE: asm:weights | source/paper.txt#lem-7.8-proof@L4976-L4982 | weights omega_{a,b} (types preserved by reversal + reflection, so no dual weights are needed here)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P10 ("correct but unstated"): edge reversal = rotation by pi swaps (a,b), the reflection swaps back; do not confuse with the Cor 1.13 operation (reversal without reflection, dual weights, S4 section 4 "Reversal").

NODE: bg25:lem7.13#step2-y-prime
KIND: step
TITLE: Applying Step 1 to the image of (M^(r), zprime^(r)): with probability tending to 1 there is yprime on the left boundary between x_0 and zprime^(r) with SDP_{M^(r)}(yprime,x_r) <= A r^{2/d_S}
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L4982-L4990
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L4982-L4990
CONTRACT_ID: E.bg25_lem7_13_step2_y_prime
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: event E_1(m,z) of Step 1 is a function of the pair (m,z) only; the law of the image is the law of (M^(r), z^(r))
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: w.h.p. uniformly in r there is yprime on the left boundary of M^(r) between x_0 and zprime^(r) with SDP_{M^(r)}(yprime,x_r) <= A r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step1-planar-crossing, bg25:lem7.13#step2-reversal-law
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step1-planar-crossing | source/paper.txt#lem-7.8-proof@L4982-L4986 | Step 1 for the pair (M^(r), z^(r))
EDGE: bg25:lem7.13#step2-reversal-law | source/paper.txt#lem-7.8-proof@L4976-L4986 | the image pair has the law of (M^(r), z^(r))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P10: Step 1's conclusion is an event about the abstract pair (m,z), with probability >= 1 - eps for every pair with the law (7.7).

NODE: bg25:lem7.13#step2-subadditivity
KIND: step
TITLE: Renewal window inequality: U(ell) - U(ell - i - 1) <= U(i) for all i in [0,ell] intersect Z (both sides are expected numbers of ladder heights in windows of i+1 integers)
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L5000-L5003
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L5000-L5003
CONTRACT_ID: E.bg25_lem7_13_step2_subadditivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L takes steps in Z, so H_k are integers; U(i) = expected number of H_k in [0,i], U(ell) - U(ell-i-1) = expected number in [ell-i,ell]; H_k - H_{k-1} iid
SOURCE_QUANTIFIERS: ell in Z>=1; i in [0,ell] cap Z
SOURCE_CONCLUSION: U(ell) - U(ell-i-1) <= U(i)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.5, eq:7.1, ext:standard-strong-markov
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.5 | source/paper.txt#lem-7.8-proof@L5000-L5002 | U(x) = expected number of ladder heights <= x
EDGE: eq:7.1 | source/paper.txt#lem-7.8-proof@L5002-L5003 | ladder heights H_k with iid increments
EDGE: ext:standard-strong-markov | source/paper.txt#lem-7.8-proof@L5002-L5003 | strong Markov at the first ladder height in the window
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P9: standard sub-additivity of renewal functions (strong Markov at the first renewal in the window); the paper's justification ("Because H_k - H_{k-1} are iid") is terse; checked exactly for ell <= 60.

NODE: bg25:lem7.13#step2-coupling
KIND: step
TITLE: Monotone coupling of (M^(r), z^(r)) and (M^(r), zprime^(r)) with the same map and dist(x_0, z^(r)) >= dist(x_0, zprime^(r))
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L4993-L5007
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L4993-L5007
CONTRACT_ID: E.bg25_lem7_13_step2_coupling
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditionally on ell(M^(r)) = ell: P[dist(x_0,z^(r)) <= i] = 1 - U(ell-i-1)/U(ell) and P[dist(x_0,zprime^(r)) <= i] = U(i)/U(ell) for i in [0,ell]
SOURCE_QUANTIFIERS: ell in Z>=1
SOURCE_CONCLUSION: there is a coupling with a.s. equal maps in which dist(x_0, z^(r)) >= dist(x_0, zprime^(r)) (the CDF of the first is dominated by the CDF of the second)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step2-subadditivity, bg25:lem7.13#step2-decoration, lem:7.4
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step2-subadditivity | source/paper.txt#lem-7.8-proof@L5003-L5007 | 1 - U(ell-i-1)/U(ell) <= U(i)/U(ell)
EDGE: bg25:lem7.13#step2-decoration | source/paper.txt#lem-7.8-proof@L4993-L4999 | law of zprime^(r) given the map
EDGE: lem:7.4 | source/paper.txt#lem-7.8-proof@L5003-L5006 | conditional law of z^(r) given the map: distance (U(j)-U(j-1))/U(ell) from the sink
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Quantile (Skorokhod-type) coupling of two discrete laws on [0,ell] from the CDF comparison; the paper states the claim and its justification in one paragraph. S4 P9.

NODE: bg25:lem7.13#step2-ordering
KIND: step
TITLE: Under the coupling, when y and yprime both exist, x_0, yprime, zprime^(r), z^(r), y, x_r are ordered along the left boundary of M^(r)
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L5008-L5010
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L5008-L5010
CONTRACT_ID: E.bg25_lem7_13_step2_ordering
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: y in J_r (between z^(r) and x_r); yprime between x_0 and zprime^(r); dist(x_0,zprime^(r)) <= dist(x_0,z^(r))
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the six vertices x_0, yprime, zprime^(r), z^(r), y, x_r are ordered along the left boundary of M^(r) (a directed path from x_0 to x_r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step1-planar-crossing, bg25:lem7.13#step2-y-prime, bg25:lem7.13#step2-coupling
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step1-planar-crossing | source/paper.txt#lem-7.8-proof@L5008-L5010 | y lies between z^(r) and x_r
EDGE: bg25:lem7.13#step2-y-prime | source/paper.txt#lem-7.8-proof@L5008-L5010 | yprime lies between x_0 and zprime^(r)
EDGE: bg25:lem7.13#step2-coupling | source/paper.txt#lem-7.8-proof@L5008-L5010 | zprime^(r) is not further from x_0 than z^(r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Order bookkeeping; the paper states it in one sentence.

NODE: bg25:lem7.13#step2-planarity-meet
KIND: step
TITLE: By planarity any two directed paths in M^(r) from x_0 to y and from yprime to x_r have a vertex in common
STATEMENT_SOURCE: source/paper.txt#lem-7.8-proof@L5010-L5014
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L5010-L5014
CONTRACT_ID: E.bg25_lem7_13_step2_planarity_meet
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ordering x_0, yprime, zprime^, z^, y, x_r along the left boundary of M^(r) (a planar bipolar map with no missing edges)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: every directed path from x_0 to y and every directed path from yprime to x_r in M^(r) share a vertex
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step2-ordering, lem:7.4#bipolar-no-missing
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step2-ordering | source/paper.txt#lem-7.8-proof@L5008-L5011 | the ordering of the endpoints along the outer face
EDGE: lem:7.4#bipolar-no-missing | source/paper.txt#lem-7.8-proof@L5010-L5014 | M^(r) is a planar bipolar-oriented map without missing edges, so interlacing endpoints on its boundary force a common vertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G15. "It then follows from planarity" asserts a planar separation lemma (two paths whose endpoints interlace on the outer boundary cross at a vertex); not in the Busemann dependency except through coalescence in the quadrant; DLQG1 BoltzmannSDPUpperCut* (about 1,500 lines).

NODE: bg25:lem7.13#final-concat
KIND: step
TITLE: (7.56): concatenating segments at the common vertex gives SDP_{M^(r)}(x_0,x_r) <= 2 A r^{2/d_S}; replace A by A/2
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6094-L6104
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L5013-L5014
CONTRACT_ID: E.bg25_lem7_13_final_concat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: paths of length <= A r^{2/d_S} from x_0 to y and from yprime to x_r; common vertex v
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: SDP_{M^(r)}(x_0,x_r) <= SDP(x_0,v) + SDP(v,x_r) <= 2 A r^{2/d_S}, then apply with A/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13#step2-planarity-meet, bg25:lem7.13#step1-planar-crossing, bg25:lem7.13#step2-y-prime
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13#step2-planarity-meet | source/paper.txt#lem-7.8-proof@L5010-L5014 | common vertex v of the two paths
EDGE: bg25:lem7.13#step1-planar-crossing | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6094-L6100 | path x_0 -> y of length <= A r^{2/d_S}
EDGE: bg25:lem7.13#step2-y-prime | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6094-L6100 | path yprime -> x_r of length <= A r^{2/d_S}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "The remaining proof then follows in the same way as the last paragraph of [BG25, Proof of Lemma 7.13]" (L5013-L5014).

NODE: bg25:lem7.13
KIND: lemma
TITLE: [BG25, Lemma 7.13] adapted: SDP upper bound SDP_{M^(r)}(x_0,x_r) <= A r^{2/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6048-L6052
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13-proof@L6054-L6104
CONTRACT_ID: E.bg25_lem7_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0, x_r, z^(r), I_r, J_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in r, SDP_{M^(r)}(x_0,x_r) <= A r^{2/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.13#step1-cor1.13-bullet1, bg25:lem7.13#step1-planar-crossing, bg25:lem7.13#step2-decoration, bg25:lem7.13#step2-reversal-law, bg25:lem7.13#step2-y-prime, bg25:lem7.13#step2-coupling, bg25:lem7.13#step2-ordering, bg25:lem7.13#step2-planarity-meet, bg25:lem7.13#final-concat, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6054-L6104 | rows Thm 1.13 <-> Cor 1.13, Prop 5.1, Lemma 5.13
EDGE: bg25:lem7.13#step1-cor1.13-bullet1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6068 | Step 1 input
EDGE: bg25:lem7.13#step1-planar-crossing | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6080 | Step 1 (7.53)
EDGE: bg25:lem7.13#step2-decoration | source/paper.txt#lem-7.8-proof@L4963-L4975 | Step 2 modified: second decoration zprime^(r)
EDGE: bg25:lem7.13#step2-reversal-law | source/paper.txt#lem-7.8-proof@L4976-L4992 | Step 2: symmetry (reversal + reflection)
EDGE: bg25:lem7.13#step2-y-prime | source/paper.txt#lem-7.8-proof@L4982-L4990 | Step 2: yprime
EDGE: bg25:lem7.13#step2-coupling | source/paper.txt#lem-7.8-proof@L4993-L5007 | coupling
EDGE: bg25:lem7.13#step2-ordering | source/paper.txt#lem-7.8-proof@L5008-L5010 | ordering
EDGE: bg25:lem7.13#step2-planarity-meet | source/paper.txt#lem-7.8-proof@L5010-L5014 | planarity
EDGE: bg25:lem7.13#final-concat | source/paper.txt#lem-7.8-proof@L5013-L5014 | last paragraph
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.13@L6057-L6068 | A r^{2/d_S} bookkeeping
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted proof: Step 1 "is the same" (L4954); Step 2 "needs to be modified as follows" (L4963): in [BG25] Step 2 argues that (M^(r), z^(r)) has the same law as its reversal because z^ is uniform; here the second decoration z^'(r) and the monotone coupling replace the symmetry. BG25 locators: statement L6048-L6052, proof L6054-L6104.

NODE: lem:7.8
KIND: lemma
TITLE: Lemma 7.8 (analog of [BG25, Lemma 7.13]): SDP_{M^(r)}(x_0,x_r) <= A r^{2/d_S}
STATEMENT_SOURCE: source/paper.txt#lem-7.8@L4946-L4950
PROOF_SOURCE: source/paper.txt#lem-7.8-proof@L4952-L5014
CONTRACT_ID: E.lem_7_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r >= 1; M^(r), x_0, x_r as in Lemma 7.4
SOURCE_QUANTIFIERS: r >= 1; forall eps exists A forall r
SOURCE_CONCLUSION: SDP_{M^(r)}(x_0, x_r) <= A r^{2/d_S} (7.16)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.13, lem:7.4, sec7#hat-source-sink
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.13 | source/paper.txt#lem-7.8-proof@L4952-L5014 | the proof is the same as [BG25, Lemma 7.13] except for modified Step 2
EDGE: lem:7.4 | source/paper.txt#lem-7.8@L4946-L4948 | objects M^(r), z^(r) with law (7.7)
EDGE: sec7#hat-source-sink | source/paper.txt#lem-7.8@L4946-L4948 | x_0, x_r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Graph node (AUTO-12). Contains S4 G15 (planar separation) and P9/P10 modifications.

NODE: sec7#boundary-length-bound
KIND: step
TITLE: Boundary lengths of M_{0,n}: sigma_0^{L,R}, sigma_n^{L,R} <= 2 max_{j<=n} abs(Z(j)) + 1 (BG25 (3.1))
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5386
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5386
CONTRACT_ID: E.sec7_boundary_length_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sigma counts (live) boundary vertices of the KMSW cell M_{0,n} (live indexing, sec7#live-index); abs = Euclidean norm
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: each of sigma_0^R, sigma_n^R, sigma_0^L, sigma_n^L is at most 2 max_{j in [0,n]} abs(Z(j)) + 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.7.1, sec7#live-index, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.7.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5380-L5386 | boundary lengths L(a) - min L etc. of [BGW26a, Lemma 2.7(1)] (counterpart of [BG25, (3.1)])
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5380-L5386 | sigma redefined as live-vertex counts
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5380-L5386 | row Lemma 3.6 <-> [BGW26a, Lemma 2.7(1)]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P5: bound unchanged but for live-vertex counts (still <= 2 max|Z| + 1).

NODE: sec7#sigma-concentration
KIND: step
TITLE: MODIFIED (7.12): P[max{sigma_0^R,sigma_n^R,sigma_0^L,sigma_n^L} <= A^eps n^{1/2}] >= 1 - C A^{-2 eps}, by Doob/Kolmogorov instead of Hoeffding
STATEMENT_SOURCE: source/paper.txt#cor-1.12-proof@L4611-L4615
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5395-L5410
CONTRACT_ID: E.sec7_sigma_concentration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z has iid steps with finite variance (no bounded increments); eps > 0 arbitrary
SOURCE_QUANTIFIERS: n >= 1; A > 1; eps > 0 (consumers restrict eps to (0, d_L/2) in bg25:lem7.4 and to (0, d_S/2) in bg25:lem7.8)
SOURCE_CONCLUSION: P[max sigma <= A^eps n^{1/2}] >= 1 - C A^{-2 eps} uniformly in n for some constant C > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#boundary-length-bound, ext:standard-doob-maximal-inequality, eq:1.7, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#boundary-length-bound | source/paper.txt#cor-1.12-proof@L4611-L4615 | sigma <= 2 max abs Z + 1
EDGE: ext:standard-doob-maximal-inequality | source/paper.txt#cor-1.12-proof@L4613-L4615 | P[max_{j<=n} abs(Z(j)) > A^eps n^{1/2}/2] <= 4 (sigma_L^2 + sigma_R^2) A^{-2 eps}
EDGE: eq:1.7 | source/paper.txt#cor-1.12-proof@L4613-L4615 | finite variance of the iid steps
EDGE: eq:1.6 | source/paper.txt#cor-1.12-proof@L4613-L4615 | iid step law nu
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper states this modification inside the proof of Cor 1.12 (L4611-L4615): Hoeffding is no longer available ((7.12) of [BG25]) but finite variance gives CA^{-2 eps}. S4 section 1.2 checked it (Kolmogorov/Doob for each coordinate; final error O(A^{-d_L/2+eps}) + C A^{-2 eps} -> 0 for eps in (0,d_L/2); BG25 needed eps < 2/3 only for the rate). Used by the LDP and SDP upper bounds alike (the SDP proof applies "exactly as in (7.13)").

NODE: sec7#boundary-prefix
KIND: step
TITLE: Boundary prefix identities: beta_0^{R}(k + sigma_0^R) = beta_n^R(k + sigma_n^R) and the L analog; x_{k+sigma_0^R} = x^n_{k+sigma_n^R}, x_{-k-sigma_0^L} = x^n_{-k-sigma_n^L} (live indexing)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5425
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5425
CONTRACT_ID: E.sec7_boundary_prefix
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: beta_0^R, beta_n^R the directed boundary paths of M_{0,inf}, M_{n,inf} to the right of lambda_0, lambda_n; first sigma_0^R edges of beta_0^R traverse the lower-right boundary LR of M_{0,n}, first sigma_n^R edges of beta_n^R traverse lambda_n then the image of the upper-right boundary UR; {x^n_k} the live boundary vertices of M_{n,inf}
SOURCE_QUANTIFIERS: k >= 1 (resp. k >= 0 for the vertex identities)
SOURCE_CONCLUSION: beta_0^R(k + sigma_0^R) = beta_n^R(k + sigma_n^R) for all k >= 1; likewise for L; hence x_{k+sigma_0^R} = x^n_{k+sigma_n^R} and x_{-k-sigma_0^L} = x^n_{-k-sigma_n^L} for k >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.13, ext:bgw26a-lem2.7.1, def:3.3#cell-M0n, def:1.4#xk, sec7#live-index, ext:bgw26a-lem4.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5400 | M_{n,inf} and M_{0,inf} boundaries after the exploration time n
EDGE: ext:bgw26a-lem2.7.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5400 | boundary lengths of M_{0,n}
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5400 | M_{0,n}
EDGE: def:1.4#xk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5425 | x_k enumerates the live boundary vertices
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5425 | index identities between live-vertex enumerations
EDGE: ext:bgw26a-lem4.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5425 | tau_k characterization of live boundary vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P5/E-3. [BG25] defines sigma_0^R = abs(LR), sigma_n^R = 1 + abs(UR), sigma_0^L as EDGE counts and asserts (7.11), (7.14), (7.25), (7.27); with dead vertices on the lower-left missing chain the left-hand index identities are statements about x-indices (live vertices), not edge counts. The paper does not mention this; the right side has no dead vertices (R skip-free).

NODE: sec7#Mn-stationarity
KIND: step
TITLE: M_{n,inf} has the law of M_{0,inf}, hence the Busemann function X_n of M_{n,inf} has the law of X
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385
CONTRACT_ID: E.sec7_Mn_stationarity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{n,inf} = submap of M_{-inf,inf} obtained by KMSW from (Z(.+n) - Z(n)) restricted to [0,inf); X_n defined as X with M_{n,inf} in place of M_{0,inf}
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: M_{n,inf} has the same law as M_{0,inf} and X_n has the same law as X
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:1.6, def:1.4#kmsw-explored, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:1.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385 | the walk has iid steps so the shifted walk has the same law
EDGE: def:1.4#kmsw-explored | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385 | M_{n,inf} is the KMSW image of the shifted walk
EDGE: prop:1.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385 | X_n is the Busemann function of M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 G5: the dependency states stationarity only at the level of the maps (Prop 4.1-type statements) and Thm 1.6/1.7 for the shifted walk; the passage X_n =d X needs the shift-invariance of the walk law (shiftSeq).

NODE: sec7#busemann-common-w
KIND: step
TITLE: A common target w with Busemann identities X(l) = XDP_{M_{0,inf}}(x_l,w) - XDP_{M_{0,inf}}(x_0,w) and X_n(l) = XDP_{M_{n,inf}}(x^n_l,w) - XDP_{M_{n,inf}}(x^n_0,w) for all l in the finite boundary ranges
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5432
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5432
CONTRACT_ID: E.sec7_busemann_common_w
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: finitely many boundary vertices x_l, l in [-sigma_0^L, sigma_0^R], x^n_l, l in [-sigma_n^L, sigma_n^R]; w far along coalescing geodesics
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: there is a vertex w (in M_{n,inf} and M_{0,inf} simultaneously) for which (7.15) (LDP) resp. (7.28) (SDP) hold
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, ext:bgw26a-lem4.4, sec7#boundary-prefix, sec7#Mn-stationarity
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5420-L5430 | definition (1.12) of the Busemann function: identities hold for all large w_j
EDGE: ext:bgw26a-lem4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5420-L5430 | coalescence of leftmost geodesics in each map gives a common far target
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5425 | the finite index ranges are those of the boundary prefixes
EDGE: sec7#Mn-stationarity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5428-L5432 | X_n is the Busemann function of M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G5. [BG25] writes "applied, e.g., to a sequence of points {w_j} on the right boundary of M_{0,inf}, we can find w"; for M_{n,inf} the same w must work: needs coalescence in both maps and the Busemann definition in M_{n,inf} along the n-shifted boundary. For SDP the paper (BG25 Step 3) chooses w on a chosen geodesic suffix instead (bg25:lem7.8#step3-w).

NODE: sec7#path-stays
KIND: step
TITLE: (7.16)/(7.29): every directed path in M_{0,inf} from x^n_{sigma_n^R} stays in M_{n,inf}, hence XDP_{M_{n,inf}}(x^n_{sigma_n^R}, w) = XDP_{M_{0,inf}}(x_{sigma_0^R}, w)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5432-L5445
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5432-L5445
CONTRACT_ID: E.sec7_path_stays
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x^n_{sigma_n^R} = x_{sigma_0^R} ((7.14)); the portion of the boundary of M_{n,inf} to the right of x^n_{sigma_n^R} is also part of the boundary of M_{0,inf}; orientation of M_{-inf,inf} is acyclic
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: a directed path in M_{0,inf} started from x^n_{sigma_n^R} cannot hit the boundary of M_{n,inf} to the west of it (that would create a directed cycle) nor cross to the east; so it stays in M_{n,inf} and LDP/SDP from x^n_{sigma_n^R} to w agree in the two maps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#boundary-prefix, ext:bgw26a-lem2.13, def:1.1#paths, def:1.4
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5432-L5442 | x^n_{sigma_n^R} = x_{sigma_0^R} and boundary portions agree to the right
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5432-L5442 | M_{n,inf} is the submap weakly left of beta_n^L + lambda_n + beta_n^R
EDGE: def:1.1#paths | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5434-L5440 | beta_0^L + lambda_0 + beta_0^R is a directed simple path; acyclicity of the orientation
EDGE: def:1.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5434-L5442 | M_{0,inf} and its boundary
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G5 (L size). XDP-independent statement: the planar/topological argument of [BG25, (7.16)] ("planarity of the boundary") is asserted in two sentences; used for both LDP (7.16) and SDP (7.29).

NODE: bg25:lem7.1#geodesics
KIND: step
TITLE: Leftmost LDP geodesics P_{x_{-l}}, P_{x_{-k}} from x_{-l}, x_{-k} to infinity exist in M_{0,inf} and coalesce
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252
CONTRACT_ID: E.bg25_lem7_1_geodesics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function with XDP = LDP; l < k in N; x_{-l}, x_{-k} live boundary vertices
SOURCE_QUANTIFIERS: l < k
SOURCE_CONCLUSION: the leftmost LDP geodesics P_{x_{-l}}, P_{x_{-k}} exist and merge: there is w after which they coincide
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem4.4, def:1.4#xk, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | Lemma 5.4 of [BG25] <-> leftmost case of [BGW26a, Lemma 4.4]
EDGE: def:1.4#xk | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | x_{-l}, x_{-k} are live (have outgoing edges)
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | row Lemma 5.4 <-> leftmost case of Lemma 4.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem7.1#exit-vertex
KIND: step
TITLE: Exit vertex z: T smallest time with P_{x_{-l}}(T+1) not in M_{0,tau_{-k}}; z initial vertex of P(T+1); P|[0,T] is a directed path in M_{0,tau_{-k}} from x_{-l} to z of length LDP(x_{-l},z)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252
CONTRACT_ID: E.bg25_lem7_1_exit_vertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,tau_{-k}} finite submap of M_{0,inf}; P_{x_{-l}} an infinite directed path
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: T < infinity, z is a vertex of M_{0,tau_{-k}}, and P|[0,T] is a directed path in M_{0,tau_{-k}} from x_{-l} to z of length T = LDP(x_{-l},z) (sub-paths of geodesics are geodesics)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.1#geodesics, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.1#geodesics | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | the geodesic P_{x_{-l}}
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | M_{0,tau_{-k}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G1 (M-L). The geometry of "the segment ... is a directed path ... z is the initial vertex of the first geodesic edge leaving M_{0,tau_{-k}}" is "an elementary geometric argument" with no proof; it must be derived from the Busemann/KMSW API (DLQG1 LongPath* is 1,615 lines).

NODE: bg25:lem7.1#w-choice
KIND: step
TITLE: (7.1): choice of w with LDP(x_{-l},w) - LDP(x_{-k},w) = X(-l) - X(-k) beyond the coalescence point
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5253-L5256
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5253-L5256
CONTRACT_ID: E.bg25_lem7_1_w_choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: definition of the Busemann function; w beyond the vertex where the two geodesics coincide
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: there is a vertex w on both geodesics after they merge with LDP(x_{-l},w) - LDP(x_{-k},w) = X(-l) - X(-k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.1#geodesics, prop:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.1#geodesics | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5253-L5256 | the two geodesics merge at some w
EDGE: prop:1.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5253-L5256 | definition (1.12) of the Busemann function X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem7.1#boundary-segment
KIND: step
TITLE: (7.2): x_{-k} and z lie on the right boundary of M_{tau_{-k},inf}; the boundary segment between them is a directed path in M_{0,inf}; hence LDP(z,w) <= LDP(x_{-k},w)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259
CONTRACT_ID: E.bg25_lem7_1_boundary_segment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{tau_{-k},inf} the submap explored after time tau_{-k}; lambda_{tau_{-k}} starts at x_{-k}; z the exit vertex
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the segment of the right boundary of M_{tau_{-k},inf} from x_{-k} to z is a directed path in M_{0,inf}, so LDP(x_{-k},w) >= LDP(z,w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.1#exit-vertex, ext:bgw26a-lem2.13, sec7#tau-ladder, sec7#live-index
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.1#exit-vertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259 | z is the exit vertex
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259 | M_{tau_{-k},inf} is the submap weakly to the left of its boundary paths; z on its boundary
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259 | tau_{-k} = T_k so lambda_{tau_{-k}} starts at x_{-k}
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259 | x_{-k} is a live vertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G1: "The vertices x_{-k} and z each lie on the right boundary of M_{tau_{-k},inf}" is asserted; it needs that the geodesic P leaves M_{0,tau_{-k}} through the right boundary of M_{tau_{-k},inf} (planarity of the cut) and that the boundary segment is part of M_{0,inf}.

NODE: bg25:lem7.1#arith
KIND: step
TITLE: (7.3)-(7.4): LDP(x_{-l},z) = LDP(x_{-l},w) - LDP(z,w) >= X(-l) - X(-k); the length of the directed path in M_{0,tau_{-k}} is at least max{X(-l)-X(-k), 0}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5266
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5266
CONTRACT_ID: E.bg25_lem7_1_arith
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z and w both on the geodesic P_{x_{-l}} (additivity of geodesic lengths)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: LDP(x_{-l},z) >= X(-l) - X(-k), and the path P|[0,T] has length >= max{X(-l)-X(-k), 0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.1#w-choice, bg25:lem7.1#boundary-segment, bg25:lem7.1#exit-vertex
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.1#w-choice | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5264 | (7.1)
EDGE: bg25:lem7.1#boundary-segment | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5264 | (7.2)
EDGE: bg25:lem7.1#exit-vertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5266 | P/[0,T] has length LDP(x_{-l},z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary algebra from (7.1)-(7.3).

NODE: bg25:lem7.1
KIND: lemma
TITLE: [BG25, Lemma 7.1] adapted: directed path in M_{0,tau_{-k}} of length >= max{X(-l) - X(-k), 0}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5222-L5240
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1-proof@L5246-L5266
CONTRACT_ID: E.bg25_lem7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l, k in N with l < k; X the Busemann function of Prop 1.5 with XDP = LDP; tau_{-k} as in (7.2)
SOURCE_QUANTIFIERS: l < k
SOURCE_CONCLUSION: M_{0,tau_{-k}} contains a directed path of length at least max{X(-l) - X(-k), 0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.1#geodesics, bg25:lem7.1#exit-vertex, bg25:lem7.1#w-choice, bg25:lem7.1#boundary-segment, bg25:lem7.1#arith
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5222-L5246 | row Thm 1.4 <-> Prop 1.5; Lemma 5.4 <-> Lemma 4.4
EDGE: bg25:lem7.1#geodesics | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | geodesics
EDGE: bg25:lem7.1#exit-vertex | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5246-L5252 | exit vertex
EDGE: bg25:lem7.1#w-choice | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5253-L5256 | (7.1)
EDGE: bg25:lem7.1#boundary-segment | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5257-L5259 | (7.2)
EDGE: bg25:lem7.1#arith | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.1@L5260-L5266 | (7.3)-(7.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Deterministic lemma (TS-free). Adapted with no listed change; the paper's Cor 1.12 proof says it is the same ("the same as the proof of [BG25, Theorem 1.12]"). Live indexing (sec7#live-index) is the only hidden change.

NODE: bg25:lem7.2#small-n
KIND: step
TITLE: n <= A^{d_L}: A^{-1} n^{1/d_L} <= 1, so the root edge lambda_0 gives a directed path of length >= 1 with probability one
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5278-L5282
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5278-L5282
CONTRACT_ID: E.bg25_lem7_2_small_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N, A > 1
SOURCE_QUANTIFIERS: n <= A^{d_L}
SOURCE_CONCLUSION: M_{0,n} contains lambda_0, a directed path of length one >= A^{-1} n^{1/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5278-L5282 | lambda_0 in M_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: BG25: n <= A^{4/3}; exponent 3/4 -> 1/d_L.

NODE: bg25:lem7.2#iid-tail
KIND: step
TITLE: Increments X(-k+1) - X(-k), k >= 1, are iid and P[X(-k+1)-X(-k) >= A^{-1} n^{1/d_L}] >= c_1 A^{d_L/2} n^{-1/2} for all k >= 1
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5284-L5292
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5284-L5292
CONTRACT_ID: E.bg25_lem7_2_iid_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LDP case; Prop 1.7(i),(ii) (independence and stationarity of the increments for k <= 0); Thm 1.9 (1.15): P(X(0)-X(-1) > t) = c_L^+ t^{-d_L/2} + o(t^{-d_L/2}), c_L^+ > 0
SOURCE_QUANTIFIERS: k >= 1; A > 1; n > A^{d_L}
SOURCE_CONCLUSION: there is c_1 > 0 (depending only on Omega) with P[X(-k+1) - X(-k) >= A^{-1} n^{1/d_L}] >= c_1 A^{d_L/2} n^{-1/2} for all k >= 1, n > A^{d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, thm:1.9.va, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5284-L5286 | independence of the increments (BG25 Thm 1.7 <-> Prop 1.7)
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5284-L5286 | identical distribution for k <= 0
EDGE: thm:1.9.va | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5286-L5292 | tail (1.15) with c_L^+ > 0 (BG25 Thm 1.8 <-> Thm 1.9)
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5284-L5292 | rows Thm 1.7 <-> Prop 1.7, Thm 1.8 <-> Thm 1.9
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G2. BG25 (7.6) is for all k >= 1 and uses the explicit Thm 1.8; (1.15) gives an asymptotic statement; the bound "for all thresholds t >= 1 (not only large)" needs positivity of the tail at every finite level (monotone; threshold t = A^{-1} n^{1/d_L} > 1 only requires large t when n is large, small thresholds need a separate positivity argument).

NODE: bg25:lem7.2#product
KIND: step
TITLE: (7.7): P[max{X(-k+1)-X(-k): k in [2, A^{-d_L/2+eps} n^{1/2}+1]} >= A^{-1} n^{1/d_L}] >= 1 - (1 - c_1 A^{d_L/2} n^{-1/2})^{floor(A^{-d_L/2+eps} n^{1/2})} >= 1 - c_2 e^{-c_3 A^eps}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5293-L5300
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5293-L5300
CONTRACT_ID: E.bg25_lem7_2_product
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: independence of the increments; (7.6) analog
SOURCE_QUANTIFIERS: eps in (0, d_L/2); n > A^{d_L}
SOURCE_CONCLUSION: the displayed lower bound, with c_2, c_3 > 0 depending only on eps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.2#iid-tail
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.2#iid-tail | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5293-L5297 | independent trials each with probability >= c_1 A^{d_L/2} n^{-1/2}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary: (1-x)^m <= e^{-mx}.

NODE: bg25:lem7.2#tau-hit
KIND: step
TITLE: (7.8): P[tau_{-(floor(A^{-d_L/2+eps} n^{1/2}) + 1)} <= n] >= 1 - c_4 A^{-d_L/2+eps}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5300-L5308
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5300-L5308
CONTRACT_ID: E.bg25_lem7_2_tau_hit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_{-k} = T_k the k-th strict descending ladder epoch of L (sec7#tau-ladder); L not skip-free
SOURCE_QUANTIFIERS: eps in (0,d_L/2); n > A^{d_L}
SOURCE_CONCLUSION: P[tau_{-m-1} <= n] >= 1 - c_4 A^{-d_L/2+eps} with m = floor(A^{-d_L/2+eps} n^{1/2}), n^{-1/2} <= A^{-d_L/2} absorbing the extra level
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-uniform-tail, sec7#tau-ladder
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-uniform-tail | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5300-L5308 | P[tau_{-m} > n] <= C m n^{-1/2}
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5300-L5305 | tau_{-k} is the k-th ladder epoch of L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G8. [BG25]: L lazy walk, "standard estimates"; here the ladder-epoch tail with uniformity in m, n.

NODE: bg25:lem7.2#combine
KIND: step
TITLE: By Lemma 7.1 and (7.7)-(7.8): M_{0,n} contains a directed path of length >= A^{-1} n^{1/d_L} with probability >= 1 - O(A^{-d_L/2+eps}); eps arbitrary
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5309-L5316
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5309-L5316
CONTRACT_ID: E.bg25_lem7_2_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 7.1 with l = k-1: X(-l)-X(-k) = X(-k+1) - X(-k) >= A^{-1} n^{1/d_L}; M_{0,tau_{-m-1}} subset M_{0,n} when tau_{-m-1} <= n
SOURCE_QUANTIFIERS: n > A^{d_L}
SOURCE_CONCLUSION: P[M_{0,n} contains a directed path of length >= A^{-1} n^{1/d_L}] >= 1 - O(A^{-d_L/2+eps})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.1, bg25:lem7.2#product, bg25:lem7.2#tau-hit, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5309-L5313 | path in M_{0,tau_{-k}} of length >= X(-k+1)-X(-k)
EDGE: bg25:lem7.2#product | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5309-L5313 | (7.7)
EDGE: bg25:lem7.2#tau-hit | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5309-L5313 | (7.8)
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5313-L5316 | M_{0,j} subset M_{0,n} for j <= n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9: the o(1) rate is not needed (Cor 1.12 is qualitative): for each eps there is A.

NODE: bg25:lem7.2
KIND: lemma
TITLE: [BG25, Lemma 7.2] adapted: LDP lower bound in the cell M_{0,n}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5270-L5276
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2-proof@L5278-L5316
CONTRACT_ID: E.bg25_lem7_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N, A > 1; d_L exponent
SOURCE_QUANTIFIERS: n >= 1; A -> infinity
SOURCE_CONCLUSION: P[M_{0,n} contains a directed path of length >= A^{-1} n^{1/d_L}] >= 1 - A^{-d_L/2+o(1)} (qualitatively: for every eps there is A with probability >= 1 - eps for all n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.2#small-n, bg25:lem7.2#combine, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5278-L5316 | rows Thm 1.7, Thm 1.8, Lemma 5.4 etc.
EDGE: bg25:lem7.2#small-n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5278-L5282 | n <= A^{d_L}
EDGE: bg25:lem7.2#combine | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5283-L5316 | n > A^{d_L}
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.2@L5270-L5276 | 3/4 -> 1/d_L, 2/3 -> d_L/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted: exponents; step law (1.6) in place of the lazy walk; tau characterization (sec7#tau-ladder); the tail of the Busemann increments from Thm 1.9 (1.15) rather than BG25 Thm 1.8 (S4 section 2.1, items 3 and 5).

NODE: bg25:lem7.3#stable-domination
KIND: step
TITLE: Increments X(l) - X(l-1) are independent and abs(X(l) - X(l-1)) is stochastically dominated by a positive d_L/2-stable variable plus a constant C >= 1 (uniform in l); couple X with iid stable Y_l
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5334
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5334
CONTRACT_ID: E.bg25_lem7_3_stable_domination
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LDP case; Prop 1.7(i),(ii); Thm 1.9 tails (1.14)-(1.17): P(abs(X(l)-X(l-1)) > t) <= C t^{-d_L/2} for all t
SOURCE_QUANTIFIERS: l in Z
SOURCE_CONCLUSION: there are C >= 1 and a coupling with iid positive d_L/2-stable Y_l such that abs(X(l)-X(l-1)) <= C + Y_l for all l
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.7.i, prop:1.7.ii, thm:1.9.va, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5328 | independence of the increments
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5330 | stationarity gives constants uniform in l
EDGE: thm:1.9.va | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5328 | tails (1.14)-(1.16): increments have tails of order t^{-d_L/2}
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5328 | rows Thm 1.7 <-> Prop 1.7, Thm 1.8 <-> Thm 1.9
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G3. For d_L/2 in (0,1) positive-stable domination of a variable with tail <= C t^{-d_L/2} is standard; the alternative route (Thm 1.6 and tightness of k^{-2/d_L} max abs X, as in the BG25 SDP analog Lemma 7.7) is not the BG25 route.

NODE: bg25:lem7.3
KIND: lemma
TITLE: [BG25, Lemma 7.3] adapted: P[max_{l in [-k,k]} abs(X(l)) <= A k^{2/d_L}] >= 1 - O(A^{-d_L/2}), uniformly in k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5319-L5324
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3-proof@L5325-L5340
CONTRACT_ID: E.bg25_lem7_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k in N, A > 1; LDP Busemann function X
SOURCE_QUANTIFIERS: k >= 1; A > 1
SOURCE_CONCLUSION: P[max_{l in [-k,k] cap Z} abs(X(l)) <= A k^{2/d_L}] >= 1 - O(A^{-d_L/2}) with the implicit constant uniform in k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.3#stable-domination, ext:standard-stable-law-scaling-tail, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5340 | rows Thm 1.7, Thm 1.8
EDGE: bg25:lem7.3#stable-domination | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5325-L5334 | domination by stable variables
EDGE: ext:standard-stable-law-scaling-tail | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5334-L5340 | sum of iid stable variables has the law of (2k)^{2/d_L} Y_0 and the stable tail bound
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.3@L5319-L5324 | 3/2 -> 2/d_L, 2/3 -> d_L/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted: exponent 3/2 -> 2/d_L; 2k C <= 2C k^{2/d_L} since 2/d_L > 1. Qualitatively AUTO-9.

NODE: bg25:lem7.4#X-bounds
KIND: step
TITLE: (7.13): with probability >= 1 - O(A^{-d_L/2+eps}) all abs(X(l)), l in [-sigma_0^L, sigma_0^R], and abs(X_n(l)), l in [-sigma_n^L, sigma_n^R], are <= A n^{1/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5414
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5414
CONTRACT_ID: E.bg25_lem7_4_X_bounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 7.3 with k = A^eps n^{1/2} applied to X and to X_n (X_n =d X); (7.12) analog
SOURCE_QUANTIFIERS: n >= 1; eps in (0,d_L/2)
SOURCE_CONCLUSION: on an event of probability >= 1 - O(A^{-d_L/2+eps}) - C A^{-2eps}: max over the boundary index ranges of abs(X(l)) and abs(X_n(l)) is <= A n^{1/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.3, sec7#sigma-concentration, sec7#Mn-stationarity
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5413 | maximum bound for k = A^eps n^{1/2}: (A^eps n^{1/2})^{2/d_L} A <= A n^{1/d_L}
EDGE: sec7#sigma-concentration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5404-L5410 | sigma <= A^eps n^{1/2}
EDGE: sec7#Mn-stationarity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5413 | X_n =d X so Lemma 7.3 applies to X_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem7.4#diff-bound
KIND: step
TITLE: (7.17): LDP_{M_{n,inf}}(x^n_0,w) - LDP_{M_{0,inf}}(x_0,w) equals X_n(sigma_n^R) - X(sigma_0^R) (up to the vanishing bracket (7.16)) and is bounded by 2 A n^{1/d_L} in absolute value
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5457
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5457
CONTRACT_ID: E.bg25_lem7_4_diff_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Busemann identities (7.15); (7.16); event (7.13)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: abs(LDP_{M_{n,inf}}(x^n_0,w) - LDP_{M_{0,inf}}(x_0,w)) <= abs(X_n(sigma_n^R)) + abs(X(sigma_0^R)) <= 2 A n^{1/d_L}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#busemann-common-w, sec7#path-stays, bg25:lem7.4#X-bounds, sec7#boundary-prefix
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#busemann-common-w | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5452 | Busemann identities (7.15) with the common w
EDGE: sec7#path-stays | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5452 | (7.16) makes the bracket vanish
EDGE: bg25:lem7.4#X-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5454-L5457 | (7.13): abs X, abs X_n <= A n^{1/d_L}
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5452 | indices sigma_0^R, sigma_n^R lie in the finite ranges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P8 (inherited BG25 sign/direction slip, harmless): from (7.15), LDP_n(x^n_0,w) - LDP(x_0,w) = [LDP_n(x^n_{sigma_n^R},w) - LDP(x_{sigma_0^R},w)] - X_n(sigma_n^R) + X(sigma_0^R) with bracket 0; v2 prints "+ X_n(sigma_n^R) - X(sigma_0^R)" and bounds the other difference; both are bounded by abs(X(sigma_0^R)) + abs(X_n(sigma_n^R)) <= 2An^{1/d_L}. A formalization must state an equality or use absolute values.

NODE: bg25:lem7.4#step3-join
KIND: step
TITLE: Step 3: if x,y in V(M_{0,n}) are joined by a directed path in M_{0,n}, some live boundary vertex x_l, l in [-sigma_0^L, sigma_0^R], is joined to x by a directed path in M_{0,n}, and y is joined to some x^n_k, k in [-sigma_n^L, sigma_n^R]
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466
CONTRACT_ID: E.bg25_lem7_4_step3_join
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x a vertex of lambda_j for some j in [0,n]; the upper-left boundary of M_{0,j} is a directed path ending at the terminal vertex of lambda_j and consisting of edges of M_{0,j}; dually for y
SOURCE_QUANTIFIERS: x, y in V(M_{0,n})
SOURCE_CONCLUSION: there are l in [-sigma_0^L, sigma_0^R] and k in [-sigma_n^L, sigma_n^R] with directed paths x_l -> x and y -> x^n_k in M_{0,n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.7, ext:bgw26a-lem2.13, sec7#live-index, def:3.3#cell-M0n, def:3.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | [BGW26a, Lemma 2.7(2)-(4)]: monotonicity and source/sink property of the boundaries of M_{a,b}
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | boundary of M_{0,n} inside the boundary of M_{0,inf}, of M_{n,inf} for the upper side
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | x_l, x^n_k are live vertices
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | the cell and its exploration
EDGE: def:3.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | upper-left boundary is a directed path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G6 (M, uses P5). "It is enough to consider a segment of the upper-left boundary of M_{0,j}" is asserted for x on a LIVE boundary segment; vertices of M_{0,n} touching only missing edges and the live indexing must be handled.

NODE: bg25:lem7.4#step3-conclude
KIND: step
TITLE: Step 3 conclusion: LDP_{M_{0,n}}(x,y) <= LDP_{M_{0,inf}}(x_l,w) - LDP_{M_{n,inf}}(x^n_k,w) = [LDP(x_0,w) - LDP_n(x^n_0,w)] + X(l) - X_n(k) <= 4 A n^{1/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5466-L5477
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5466-L5477
CONTRACT_ID: E.bg25_lem7_4_step3_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: concatenation x_l -> x -> y -> x^n_k -> w (the last piece in M_{n,inf} subset M_{0,inf}); (7.15), (7.13), (7.17)
SOURCE_QUANTIFIERS: n >= 1
SOURCE_CONCLUSION: LDP_{M_{0,n}}(x,y) <= 4 A n^{1/d_L} for all x,y joined by a directed path, on the good event; hence the supremum bound (7.10), after absorbing 4 into A
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.4#step3-join, bg25:lem7.4#diff-bound, bg25:lem7.4#X-bounds, sec7#busemann-common-w
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.4#step3-join | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5470 | boundary vertices x_l and x^n_k
EDGE: bg25:lem7.4#diff-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5470-L5477 | (7.17)
EDGE: bg25:lem7.4#X-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5470-L5477 | (7.13)
EDGE: sec7#busemann-common-w | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5466-L5474 | Busemann identities
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9: error O(A^{-d_L/2+eps}) + C A^{-2eps}; qualitatively for every eps there is A.

NODE: bg25:lem7.4
KIND: lemma
TITLE: [BG25, Lemma 7.4] adapted: LDP upper bound sup_{x,y} LDP_{M_{0,n}}(x,y) <= A n^{1/d_L}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4@L5342-L5350
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5477
CONTRACT_ID: E.bg25_lem7_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N, A > 1; LDP_{M_{0,n}}(x,y) = -infinity if there is no directed path
SOURCE_QUANTIFIERS: n >= 1; A -> infinity
SOURCE_CONCLUSION: P[max{LDP_{M_{0,n}}(x,y) : x,y in V(M_{0,n})} <= A n^{1/d_L}] >= 1 - A^{-d_L/2+o(1)} (qualitatively: for every eps there is A with probability >= 1 - eps for all n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, sec7#boundary-length-bound, sec7#boundary-prefix, sec7#sigma-concentration, sec7#Mn-stationarity, sec7#busemann-common-w, sec7#path-stays, bg25:lem7.4#X-bounds, bg25:lem7.4#diff-bound, bg25:lem7.4#step3-join, bg25:lem7.4#step3-conclude, bg25:lem7.3, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5477 | rows Lemma 3.6, Prop 3.9, Lemma 3.10, Lemma 5.4, Thm 1.4
EDGE: sec7#boundary-length-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5380-L5386 | sigma bounds
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5386-L5425 | (7.11), (7.14)
EDGE: sec7#sigma-concentration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5395-L5410 | (7.12) modified
EDGE: sec7#Mn-stationarity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5374-L5385 | X_n =d X
EDGE: sec7#busemann-common-w | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5415-L5432 | (7.15)
EDGE: sec7#path-stays | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5432-L5445 | (7.16)
EDGE: bg25:lem7.4#X-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5414 | (7.13)
EDGE: bg25:lem7.4#diff-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5446-L5457 | (7.17)
EDGE: bg25:lem7.4#step3-join | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5458-L5466 | Step 3
EDGE: bg25:lem7.4#step3-conclude | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5466-L5477 | Step 3 conclusion
EDGE: bg25:lem7.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4-proof@L5410-L5413 | Lemma 7.3 for X and X_n
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.4@L5342-L5350 | 3/4 -> 1/d_L, 2/3 -> d_L/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted with the paper-listed change: Hoeffding replaced by finite-variance Doob/Kolmogorov bound C A^{-2eps} (sec7#sigma-concentration); hidden change: live indexing (S4 P5). Qualitative (AUTO-9).

NODE: bg25:thm1.12
KIND: claim
TITLE: [BG25, Theorem 1.12] adapted: combine Lemmas 7.2 and 7.4
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.12-proof@L5478-L5478
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.12-proof@L5478-L5478
CONTRACT_ID: E.bg25_thm1_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemmas 7.2 and 7.4 with exponents d_L
SOURCE_QUANTIFIERS: n >= 1; delta in (0,1)
SOURCE_CONCLUSION: for every delta there is C with P[C^{-1} n^{1/d_L} <= sup LDP_{M_{0,n}} <= C n^{1/d_L}] >= 1 - delta for all n >= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.2, bg25:lem7.4, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.12-proof@L5478-L5478 | lower bound
EDGE: bg25:lem7.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.12-proof@L5478-L5478 | upper bound
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.12-proof@L5478-L5478 | row Thm 1.12 <-> Cor 1.12
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Proof of Theorem 1.12. Combine Lemmas 7.2 and 7.4." The lower bound is on the existence of a directed path of length >= A^{-1} n^{1/d_L}, i.e. sup >= it; the sup includes x = y (LDP(x,x) = 0).

NODE: cor:1.12#proof
KIND: claim
TITLE: Proof of Corollary 1.12 (assembly): as the proof of [BG25, Theorem 1.12] with the error C A^{-2 eps}
STATEMENT_SOURCE: source/paper.txt#cor-1.12@L4611-L4615
PROOF_SOURCE: source/paper.txt#cor-1.12-proof@L4611-L4615
CONTRACT_ID: E.cor_1_12_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_L as in (1.13); step law (1.6); delta in (0,1)
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta); for each n >= 1
SOURCE_CONCLUSION: P[C^{-1} n^{1/d_L} <= sup{LDP_{M_{0,n}}(x,y): x,y in V(M_{0,n})} <= C n^{1/d_L}] >= 1 - delta (1.23)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:thm1.12, sec7#sigma-concentration, sec7#tau-estimates
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:thm1.12 | source/paper.txt#cor-1.12-proof@L4611-L4612 | "The proof is the same as the proof of [BG25, Theorem 1.12] in [BG25, Section 7.1]"
EDGE: sec7#sigma-concentration | source/paper.txt#cor-1.12-proof@L4612-L4615 | the one modification: error bounded by C A^{-2 eps} by finite variance
EDGE: sec7#tau-estimates | source/paper.txt#cor-1.12-proof@L4611-L4612 | the BG25 proof uses the estimates of tau_k, which (L4602-L4606) still hold
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root cor:1.12 (slice A); statement in slice A. Section 7 opening (exponents, (7.1), (7.2), Lemma 4.3 characterization, tau estimates) feeds it through the nodes in DEPS.

NODE: ext:standard-skipfree-first-passage
KIND: external
TITLE: Kemperman hitting-time theorem for downward skip-free random walks
STATEMENT_SOURCE: external:Kem-Kemperman-hitting-time#result
PROOF_SOURCE: external:Kem-Kemperman-hitting-time#proof
CONTRACT_ID: ext.standard-skipfree-first-passage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S a random walk with iid Z-valued steps >= -1; T_m the first passage time to -m, m >= 1
SOURCE_QUANTIFIERS: delta > 0
SOURCE_CONCLUSION: P(T_m = n) = (m/n) P(S_n = -m) for all m, n >= 1; T_m is a sum of m iid copies of T_1 (strong Markov)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Classical (Kemperman hitting-time theorem; Feller Vol. II XII). Used only in cor:1.13#skipfree-first-passage. The tightness/scaling consequence for the walk X is not part of this leaf.

NODE: ext:standard-slutsky
KIND: external
TITLE: Slutsky lemma
STATEMENT_SOURCE: external:Slutsky#result
PROOF_SOURCE: external:Slutsky#proof
CONTRACT_ID: ext.standard-slutsky
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: real random variables on one probability space (or one deterministic perturbation)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: if X_n converges in distribution to X and Y_n converges in probability (or in distribution) to a constant c, then X_n + Y_n converges in distribution to X + c; in particular a deterministic perturbation of size o(1) does not change the limit law
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standard probability. Used for the n^{-1/2} shift in Proposition 1.14.

NODE: bg25:lem7.5#w-choice
KIND: step
TITLE: (7.19): there is w in M_{0,inf} (depending on l, k) with X(k) - X(l) = SDP(x_k,w) - SDP(x_l,w)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5490-L5494
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5490-L5494
CONTRACT_ID: E.bg25_lem7_5_w_choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function of Prop 1.5 with XDP = SDP; x_l, x_k live boundary vertices, l < k in Z>=0
SOURCE_QUANTIFIERS: l < k
SOURCE_CONCLUSION: there is w with X(k) - X(l) = SDP_{M_{0,inf}}(x_k,w) - SDP_{M_{0,inf}}(x_l,w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.5, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5490-L5494 | definition (1.12) of the Busemann function (BG25 Thm 1.4 <-> Prop 1.5)
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5490-L5494 | row Thm 1.4 <-> Prop 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: bg25:lem7.5#concat
KIND: step
TITLE: (7.20): SDP(x_l,w) <= SDP(x_k,w) + SDP(x_l,x_k); a directed path from x_l to x_k exists (a segment of the right boundary of M_{0,inf})
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5495-L5500
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5495-L5500
CONTRACT_ID: E.bg25_lem7_5_concat
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x_l, x_k on the right boundary of M_{0,inf}; the right boundary is a directed path
SOURCE_QUANTIFIERS: l < k in Z>=0
SOURCE_CONCLUSION: SDP(x_l,w) <= SDP(x_k,w) + SDP(x_l,x_k) with SDP(x_l,x_k) finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.13, def:1.1#paths, sec7#live-index
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5497-L5500 | the right boundary of M_{0,inf} is a directed path; boundary structure
EDGE: def:1.1#paths | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5497-L5500 | concatenation of directed paths
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5497-L5500 | indices of live boundary vertices x_l, x_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G12 (S): the boundary segment is a directed path of M_{0,inf} (right boundary has no dead vertices; skip-free R).

NODE: bg25:lem7.5
KIND: lemma
TITLE: [BG25, Lemma 7.5] adapted: SDP_{M_{0,inf}}(x_l,x_k) >= X(l) - X(k) for l < k in Z>=0
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5486-L5489
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5-proof@L5490-L5501
CONTRACT_ID: E.bg25_lem7_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; l, k in Z>=0, l < k
SOURCE_QUANTIFIERS: almost surely, for each l < k
SOURCE_CONCLUSION: SDP_{M_{0,inf}}(x_l,x_k) >= X(l) - X(k) (7.18)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.5#w-choice, bg25:lem7.5#concat, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.5#w-choice | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5490-L5494 | (7.19)
EDGE: bg25:lem7.5#concat | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5495-L5501 | (7.20)
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.5@L5486-L5501 | row Thm 1.4 <-> Prop 1.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: TS-free; adapted with no listed change. Corresponds to the paper statement "[BG25, Lemma 7.5]" of the proof of Cor 1.13.

NODE: cor:1.13#levy-regular
KIND: step
TITLE: Regularity of the limit: the d_S/2-stable Levy process X restricted to [0,inf) with only upward jumps and unbounded variation has probability zero to stay positive during any positive-length interval
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5516
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5516
CONTRACT_ID: E.cor_1_13_levy_regular
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Thm 1.6 (SDP): X|[0,inf) is a d_S/2-stable Levy process with only upward jumps, d_S/2 in (1,2); d_S/2 > 1 gives unbounded variation
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the limit process attains negative values immediately: P[exists r in [0,1]: X(r) <= -a] -> 1 as a -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6.sdp, ext:standard-levy-regularity-spectrally-positive
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6.sdp | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5513 | scaling limit of the Busemann function (BG25 Thm 1.6 <-> Thm 1.6 SDP)
EDGE: ext:standard-levy-regularity-spectrally-positive | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5513-L5516 | 0 is regular for (-inf,0) for a spectrally positive stable process of unbounded variation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G7. BG25: "such a process has probability zero to stay positive during any positive-length time interval", stated for the 4/3 case; in Lean this needs Levy fluctuation theory (not in Mathlib) or the skip-free discrete route.

NODE: cor:1.13#route-paper
KIND: route
TITLE: Cor 1.13 bullet 3 (7.21): paper route via the scaling limit of X and Levy regularity
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
CONTRACT_ID: E.cor_1_13_route_paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta > 0; X the SDP Busemann function
SOURCE_QUANTIFIERS: delta in (0,1); exists A = A(delta), k_* = k_*(delta) with all k >= k_*
SOURCE_CONCLUSION: P[exists r in [0,k] cap Z: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2 for all k >= k_* (7.21)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.13#levy-regular, thm:1.6.sdp, ext:standard-portmanteau, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: bg25:lem7.6#regularity
EDGE: cor:1.13#levy-regular | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5516 | the limit process has negative values immediately
EDGE: thm:1.6.sdp | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5513 | k^{-2/d_S} X(floor(k.)) converges in law
EDGE: ext:standard-portmanteau | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5516-L5518 | liminf of the probability of the open event is at least the limit probability
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | 3/4 -> 2/d_S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Paper route (BG25, Lemma 7.6, first paragraph). Weak convergence plus portmanteau on an open set gives the bound for large k.

NODE: cor:1.13#route-skipfree
KIND: route
TITLE: Cor 1.13 bullet 3 (7.21): skip-free first-passage route (re-route beside the paper route, ERRATA AUTO-16, S4 G7)
STATEMENT_SOURCE: review/source-audit/S4.md#2.2-item2@L159-L159
PROOF_SOURCE: review/source-audit/S4.md#2.2-item2@L159-L159
CONTRACT_ID: E.cor_1_13_route_skipfree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta > 0; X the SDP Busemann function; by Prop 1.7(iii) X(k)-X(k-1) >= -1 for k >= 1 (downward skip-free); by Prop 1.7(i),(ii) the increments for k >= 1 are iid; by Thm 1.9(vb) (1.18) the upward tail is regularly varying of index d_S/2 in (1,2) and the increments are centered
SOURCE_QUANTIFIERS: delta in (0,1); exists A = A(delta), k_*
SOURCE_CONCLUSION: P[exists r in [0,k] cap Z: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2 for all k >= k_* (7.21), from the first-passage time of the skip-free centered walk X|[0,inf)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.13#skipfree-first-passage, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: bg25:lem7.6#regularity
EDGE: prop:1.7.iii | review/source-audit/S4.md#2.2-item2@L159-L159 | X(k)-X(k-1) >= -1 for k >= 1 (SDP): downward skip-free
EDGE: prop:1.7.i | review/source-audit/S4.md#2.2-item2@L159-L159 | independence of the increments
EDGE: prop:1.7.ii | review/source-audit/S4.md#2.2-item2@L159-L159 | identical distribution of the increments on k >= 1
EDGE: thm:1.9.vb | review/source-audit/S4.md#2.2-item2@L159-L159 | tail (1.18) of the upward jump, index d_S/2
EDGE: thm:1.9.vb_centered | review/source-audit/S4.md#2.2-item2@L159-L159 | centered increments
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | 3/4 -> 2/d_S in the statement (7.21) that the route proves
EDGE: cor:1.13#skipfree-first-passage | review/source-audit/S4.md#2.2-item2@L159-L159 | first-passage bound for the skip-free centered walk X restricted to [0,inf) gives (7.21)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Re-route beside the paper route (EXTRACTION_SPEC section 3), keeping the statement (7.21); adopted discrete substitute for the continuum Levy regularity, see S4 section 2.2 item 2 and G7 (recorded as ERRATA AUTO-16). Modelled by its inputs Prop 1.7(i)-(iii) and Thm 1.9(vb) and the SOURCE_GAP step cor:1.13#skipfree-first-passage. Inputs i, ii and centering are the standing facts about X restricted to [0,inf).

NODE: bg25:lem7.6#regularity
KIND: step
TITLE: (7.21): for each delta there are A and k_* with P[exists r in [0,k]: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2 for k >= k_*
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
CONTRACT_ID: E.bg25_lem7_6_regularity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; delta > 0
SOURCE_QUANTIFIERS: delta in (0,1); exists A, k_*; all k >= k_*
SOURCE_CONCLUSION: P[exists r in [0,k] cap Z: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: cor:1.13#route-paper, cor:1.13#route-skipfree
ROUTE_FOR: -
EDGE: cor:1.13#route-paper | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | paper route: scaling limit and Levy regularity
EDGE: cor:1.13#route-skipfree | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | AUTO-16 skip-free route (S4 G7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Owner of the two alternative routes; one suffices. SOURCE_GAP: S4 G7, G13.

NODE: bg25:lem7.6#tau-ceil
KIND: step
TITLE: (7.22): P[tau_{ceil(A^{-1/2} n^{1/2})} <= n] >= 1 - delta/2 for n large
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5519-L5531
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5519-L5531
CONTRACT_ID: E.bg25_lem7_6_tau_ceil
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_k = min{j >= 0: R(j) = -k} for k >= 1 (sec7#tau-ladder, [BGW26a, Lemma 4.3]); R downward skip-free with P(tau_1 > x) ~ C_R x^{-1/2}
SOURCE_QUANTIFIERS: delta in (0,1); exists A, n_0
SOURCE_CONCLUSION: P[tau_{ceil(A^{-1/2} n^{1/2})} <= n] >= 1 - delta/2 for n >= n_0, A large
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec7#tau-order-n2, sec7#tau-ladder
ROUTES: -
ROUTE_FOR: -
EDGE: sec7#tau-order-n2 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5519-L5531 | tau_k/k^2 is tight: tau_m <= A^{-1} n w.h.p. for m = ceil(A^{-1/2} n^{1/2}) after enlarging A
EDGE: sec7#tau-ladder | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5519-L5524 | tau_k is the first hitting time of -k by R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G8. BG25: lazy walk R, "standard estimates for random walks"; here general skip-free R with the regular-variation tail.

NODE: bg25:lem7.6#on-LR
KIND: step
TITLE: If tau_{ceil(A^{-1/2} n^{1/2})} <= n then x_1,...,x_{ceil(A^{-1/2} n^{1/2})} lie on the lower-right boundary of M_{0,n}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534
CONTRACT_ID: E.bg25_lem7_6_on_LR
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau_k <= n; [BGW26a, Lemma 4.3]: lambda_{tau_k} = beta_0^R(k)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the vertices x_1, ..., x_m (m = ceil(A^{-1/2} n^{1/2})) are vertices of the lower-right boundary of M_{0,n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem4.3, ext:bgw26a-lem2.7.1, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem4.3 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534 | lambda_{tau_k} = beta_0^R(k) and tau_k characterization
EDGE: ext:bgw26a-lem2.7.1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534 | lower-right boundary of M_{0,n} and its length
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534 | LR boundary of M_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 section 2.2 item 4 (S).

NODE: bg25:lem7.6#combine
KIND: step
TITLE: With probability >= 1 - delta there is r with x_r on LR of M_{0,n} and X(r) <= -A^{-1} n^{1/d_S}; by Lemma 7.5, SDP_{M_{0,inf}}(x_0,x_r) >= A^{-1} n^{1/d_S} (7.23)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5538
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5538
CONTRACT_ID: E.bg25_lem7_6_combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: events of (7.21) with k = ceil(A^{-1/2} n^{1/2}) and (7.22); Lemma 7.5 with (0,r)
SOURCE_QUANTIFIERS: delta in (0,1); n large
SOURCE_CONCLUSION: with probability >= 1 - delta: exists r in N with x_r on the lower-right boundary of M_{0,n} and SDP_{M_{0,inf}}(x_0,x_r) >= A^{-1} n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.6#regularity, bg25:lem7.6#tau-ceil, bg25:lem7.6#on-LR, bg25:lem7.5, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.6#regularity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5535 | (7.21)
EDGE: bg25:lem7.6#tau-ceil | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5535 | (7.22)
EDGE: bg25:lem7.6#on-LR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5535 | x_r on LR
EDGE: bg25:lem7.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5535-L5538 | Lemma 7.5 with (0,r) in place of (l,k)
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5538 | (A^{-1/2} n^{1/2})^{2/d_S} A^{-1/2} -> A^{-1} n^{1/d_S}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The exponent is 2/d_S * 1/2 = 1/d_S. A^{-1/2} k^{2/d_S} with k = A^{-1/2} n^{1/2} equals A^{-1/2 - 1/d_S} n^{1/d_S}; bounded below by A^{-1} n^{1/d_S} after enlarging A (since d_S >= 2).

NODE: bg25:lem7.6#inf-bound
KIND: step
TITLE: (7.23): SDP_{M_{0,inf}}(x_0,x_r) >= A^{-1} n^{1/d_S} for such r
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5536-L5540
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5536-L5540
CONTRACT_ID: E.bg25_lem7_6_inf_bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bg25:lem7.6#combine
SOURCE_QUANTIFIERS: n >= n_0(delta)
SOURCE_CONCLUSION: SDP_{M_{0,inf}}(x_0,x_r) >= A^{-1} n^{1/d_S} on the event above
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.6#combine
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.6#combine | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5536-L5540 | combination of (7.21), (7.22) and Lemma 7.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Exposed as a separate node because bg25:lem7.12#apply-lem7.6 consumes (7.23) directly.

NODE: bg25:lem7.6#M0n-ge
KIND: step
TITLE: SDP_{M_{0,n}}(x_0,x_r) >= SDP_{M_{0,inf}}(x_0,x_r) since M_{0,n} subset M_{0,inf}; small n and all n by enlarging A (SDP_{M_{0,n}}(x_0,x_1) >= 1)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5546
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5546
CONTRACT_ID: E.bg25_lem7_6_M0n_ge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_{0,n} subset M_{0,inf} (submap); lambda_0 = (x_0,x_1) in M_{0,n} for all n
SOURCE_QUANTIFIERS: n in N
SOURCE_CONCLUSION: for each delta there is A with SDP_{M_{0,n}}(x_0,y) >= A^{-1} n^{1/d_S} for some y on LR, with probability >= 1 - delta, for all n in N
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.6#inf-bound, def:3.3#cell-M0n, ext:bgw26a-lem2.13
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.6#inf-bound | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5541 | (7.23)
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5546 | M_{0,n} subset M_{0,inf}; lambda_0 in M_{0,n}
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5541 | submap relation between the finite and infinite maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: A directed path in M_{0,n} is a directed path in M_{0,inf}, so SDP_{M_{0,n}} >= SDP_{M_{0,inf}} (both vertices in M_{0,n}).

NODE: bg25:lem7.6
KIND: lemma
TITLE: [BG25, Lemma 7.6] adapted: SDP lower bound in M_{0,n} to a vertex of the lower-right boundary
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6@L5503-L5509
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5546
CONTRACT_ID: E.bg25_lem7_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta > 0; the lower-right boundary LR of M_{0,n} (Def 3.3); M_{0,n} contains all its LR edges
SOURCE_QUANTIFIERS: for each delta there is A(delta) > 1 with all n in N
SOURCE_CONCLUSION: with probability >= 1 - delta there is a vertex y on LR of M_{0,n} with SDP_{M_{0,n}}(x_0,y) >= A^{-1} n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:B#table1, bg25:lem7.6#regularity, bg25:lem7.6#tau-ceil, bg25:lem7.6#on-LR, bg25:lem7.6#combine, bg25:lem7.6#M0n-ge
ROUTES: -
ROUTE_FOR: -
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5546 | rows Thm 1.4, Thm 1.6
EDGE: bg25:lem7.6#regularity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | (7.21)
EDGE: bg25:lem7.6#tau-ceil | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5519-L5531 | (7.22)
EDGE: bg25:lem7.6#on-LR | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5531-L5534 | x_i on LR
EDGE: bg25:lem7.6#combine | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5532-L5538 | (7.23)
EDGE: bg25:lem7.6#M0n-ge | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5538-L5546 | M_{0,n} subset M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adapted: exponents 3/8 -> 1/d_S; the regularity input has two routes (owner bg25:lem7.6#regularity); tau via skip-free R (G8).

NODE: bg25:lem7.7
KIND: lemma
TITLE: [BG25, Lemma 7.7] adapted: max_{l in [-k,k]} abs(X(l)) <= A k^{2/d_S} with probability tending to 1 as A -> infinity, uniformly in k
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7@L5547-L5550
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7-proof@L5551-L5553
CONTRACT_ID: E.bg25_lem7_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP = SDP; k in N
SOURCE_QUANTIFIERS: k >= 1; A -> infinity
SOURCE_CONCLUSION: sup_{k >= 1} P[max_{l in [-k,k] cap Z} abs(X(l)) > A k^{2/d_S}] -> 0 as A -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6.sdp, ext:standard-continuous-mapping-theorem, ext:standard-portmanteau, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6.sdp | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7-proof@L5551-L5553 | k^{-2/d_S} X(floor(k.)) converges in law to a Levy-type process
EDGE: ext:standard-continuous-mapping-theorem | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7-proof@L5551-L5553 | the sup of abs on [-1,1] is continuous on the limit path space
EDGE: ext:standard-portmanteau | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7-proof@L5551-L5553 | tail of the sup of the (a.s. finite) limit for large k; finitely many small k are handled by a.s. finiteness
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.7@L5547-L5550 | 3/4 -> 2/d_S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G3/G14. "Immediate from convergence in law" gives the claim for k >= k_0(A) only; uniformity over all k needs the finitely many small k separately (each term is a.s. finite).

NODE: bg25:lem7.8#step1-bounds
KIND: step
TITLE: Step 1, (7.25)-(7.26): beta_0^R(k+sigma_0^R) = beta_n^R(k+sigma_n^R), the L analog, and max over boundary index ranges of abs X, abs X_n <= A n^{1/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5569-L5588
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5569-L5588
CONTRACT_ID: E.bg25_lem7_8_step1_bounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sigma_0^{L,R}, sigma_n^{L,R} as in sec7#boundary-length-bound; Lemma 7.7 applied with k = A^eps n^{1/2} exactly as in (7.13)
SOURCE_QUANTIFIERS: n in N; eps in (0,d_S/2); A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in n: max{max_{l in [-sigma_0^L,sigma_0^R]} abs X(l), max_{l in [-sigma_n^L,sigma_n^R]} abs X_n(l)} <= A n^{1/d_S} (7.26)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.7, sec7#sigma-concentration, sec7#boundary-prefix, sec7#Mn-stationarity
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.7 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5585-L5588 | maximal bound for X and X_n
EDGE: sec7#sigma-concentration | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5585-L5588 | sigma <= A^eps n^{1/2} as in (7.12)
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5569-L5584 | (7.25) and the L analog
EDGE: sec7#Mn-stationarity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5565-L5568 | X_n =d X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Applied exactly as in the proof of (7.13) from Lemma 7.4".

NODE: bg25:lem7.8#step2-diff
KIND: step
TITLE: Step 2, (7.27)-(7.30): index identities (live indexing), Busemann identities (7.28) for a common target w, (7.29), and SDP_{M_{n,inf}}(x^n_0,w) - SDP_{M_{0,inf}}(x_0,w) <= 2 A n^{1/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5589-L5621
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5589-L5621
CONTRACT_ID: E.bg25_lem7_8_step2_diff
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: event (7.26); w a common target for which (7.28) holds (chosen in Step 3)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: SDP_{M_{n,inf}}(x^n_0,w) - SDP_{M_{0,inf}}(x_0,w) <= X_n(sigma_n^R) - X(sigma_0^R) <= 2 A n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8#step1-bounds, sec7#boundary-prefix, sec7#path-stays, bg25:lem7.8#step3-w
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8#step1-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5589-L5594 | (7.26)
EDGE: sec7#boundary-prefix | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5594-L5598 | (7.27) via (7.11) and its L analog
EDGE: sec7#path-stays | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5605-L5608 | (7.29): "by the same argument leading to (7.16)"
EDGE: bg25:lem7.8#step3-w | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5599-L5604 | the target w of (7.28)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P5/P8 (live indexing; inherited sign slip, harmless as in bg25:lem7.4#diff-bound).

NODE: bg25:lem7.8#step3-geodesic
KIND: step
TITLE: Step 3: leftmost SDP geodesic P_x from a live lower-boundary vertex x to infinity in M_{0,inf}; exit time T and exit vertex z on the upper boundary of M_{0,n}; the suffix from z is a leftmost SDP geodesic of M_{n,inf} and stays in M_{n,inf}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5632
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5632
CONTRACT_ID: E.bg25_lem7_8_step3_geodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: x a vertex on the lower boundary of M_{0,n} with an outgoing non-missing edge (R: live); Lemma 5.4 gives existence of the leftmost SDP geodesic; M_{n,inf} has no incoming edges at its left boundary vertices (missing left boundary) and cannot be left through the rightmost right boundary
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: T finite, z on the upper boundary of M_{0,n}, P_x(T+1) is an edge of M_{n,inf}, and the suffix of P_x from z is a leftmost SDP geodesic in M_{n,inf} inside M_{n,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem4.4, ext:bgw26a-lem2.13, ext:bgw26a-rem2.12, def:3.3#cell-M0n, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5624 | existence and coalescence of leftmost SDP geodesics (BG25 Lemma 5.4)
EDGE: ext:bgw26a-lem2.13 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5624-L5630 | M_{n,inf} as the submap to the left of its boundary; first edge after exit belongs to M_{n,inf}
EDGE: ext:bgw26a-rem2.12 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5624-L5630 | left-boundary vertices of M_{n,inf} have no incoming edges; boundary vertices may be dead (corrected Table 1 row E-3)
EDGE: def:3.3#cell-M0n | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5624 | upper boundary of M_{0,n}
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5624-L5630 | row Lemma 3.10 <-> Lemma 2.13 and Remark 2.12 (E-3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G9/G15 (L): exit/seam planar geometry; S4 section 2.2: R only for live x, hence the qualifier "with an outgoing non-missing edge" in the bullets of Cor 1.13. Corrected Table 1 row (E-3): Lemma 3.10 -> Lemma 2.13 + Remark 2.12.

NODE: bg25:lem7.8#step3-w
KIND: step
TITLE: Choice of w on the suffix beyond z so that both identities (7.28) hold (coalescence in each map, Thm 1.4)
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5628-L5633
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5628-L5633
CONTRACT_ID: E.bg25_lem7_8_step3_w
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: suffix of P_x from z is a leftmost SDP geodesic in M_{n,inf}; finitely many boundary vertices x_l, x^n_k in (7.28)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: there is w on the suffix beyond z with X(l) = SDP_{M_{0,inf}}(x_l,w) - SDP_{M_{0,inf}}(x_0,w) for l in [-sigma_0^L,sigma_0^R] and X_n(l) = SDP_{M_{n,inf}}(x^n_l,w) - SDP_{M_{n,inf}}(x^n_0,w) for l in [-sigma_n^L,sigma_n^R]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8#step3-geodesic, ext:bgw26a-lem4.4, prop:1.5, sec7#Mn-stationarity
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8#step3-geodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5632 | the suffix is a leftmost geodesic in M_{n,inf}
EDGE: ext:bgw26a-lem4.4 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5628-L5631 | coalescence applied in each of M_{0,inf} and M_{n,inf}
EDGE: prop:1.5 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5628-L5632 | Thm 1.4 <-> Prop 1.5: Busemann identity for all sufficiently far targets
EDGE: sec7#Mn-stationarity | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5628-L5632 | X_n is the Busemann function of M_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G5/G9. Replaces the common-w choice sec7#busemann-common-w used in the LDP case (BG25 Step 3 chooses w on the geodesic suffix).

NODE: bg25:lem7.8#step3-conclude
KIND: step
TITLE: Step 3 conclusion, (7.31)-(7.32): SDP_{M_{0,n}}(x,z) = SDP_{M_{0,inf}}(x,w) - SDP_{M_{n,inf}}(z,w) = X(l) - X_n(k) + [SDP(x_0,w) - SDP_n(x^n_0,w)] <= 4 A n^{1/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5631-L5648
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5631-L5648
CONTRACT_ID: E.bg25_lem7_8_step3_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: geodesic segments from x to z in M_{0,n} and from z to w in M_{n,inf}; x = x_l, z = x^n_k; (7.26), (7.28), (7.30)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: SDP_{M_{0,n}}(x,z) <= 4 A n^{1/d_S}; absorbing 4 into A: each live lower-boundary vertex is joined to the upper boundary by a directed path of length <= A n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8#step3-geodesic, bg25:lem7.8#step3-w, bg25:lem7.8#step2-diff, bg25:lem7.8#step1-bounds, bg25:lem7.4#step3-join, sec7#live-index
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8#step3-geodesic | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5631-L5636 | x -> z in M_{0,n}, z -> w in M_{n,inf}
EDGE: bg25:lem7.8#step3-w | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5631-L5640 | (7.28) holds for this w
EDGE: bg25:lem7.8#step2-diff | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5640-L5645 | (7.30)
EDGE: bg25:lem7.8#step1-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5640-L5645 | (7.26)
EDGE: bg25:lem7.4#step3-join | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5638-L5640 | x = x_l, z = x^n_k for some boundary indices (BG25: analog of Step 3 of Lemma 7.4 for SDP)
EDGE: sec7#live-index | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5638-L5640 | x_l, x^n_k are live vertices
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9: error o(1) + C A^{-2eps} (qualitative): for each delta there is A.

NODE: bg25:lem7.8#bullet1
KIND: step
TITLE: First bullet of Lemma 7.8: with probability tending to 1 as A -> infinity, uniformly in n, every vertex on the lower boundary of M_{0,n} (with an outgoing non-missing edge) is joined to the upper boundary by a directed path of length <= A n^{1/d_S}
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8@L5554-L5562
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5650
CONTRACT_ID: E.bg25_lem7_8_bullet1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: weights Omega satisfying (1.3)-(1.5) (any such, since reversal will apply it to the dual weights); n in N
SOURCE_QUANTIFIERS: n >= 1; A -> infinity
SOURCE_CONCLUSION: sup_n P[exists live lower-boundary vertex x with no y on the upper boundary at SDP distance <= A n^{1/d_S}] -> 0 as A -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8#step1-bounds, bg25:lem7.8#step2-diff, bg25:lem7.8#step3-conclude, asm:weights, sec7#exponent-bookkeeping
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8#step1-bounds | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5569-L5588 | Step 1
EDGE: bg25:lem7.8#step2-diff | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5589-L5621 | Step 2
EDGE: bg25:lem7.8#step3-conclude | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5622-L5648 | Step 3
EDGE: asm:weights | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8@L5554-L5562 | the statement is for an arbitrary weight system Omega, used again for the dual weights
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8@L5554-L5562 | 3/8 -> 1/d_S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement-level node: bullet 1 (lower -> upper) for ALL admissible weights; the second bullet is obtained from it by reversal (cor:1.13#reversal).

NODE: cor:1.13#reversed-encoding
KIND: step
TITLE: The edge-reversed map M~_{0,n} is encoded via KMSW by (R(n-.) - R(n), L(n-.) - L(n)) on [0,n] (by Definition 3.3 and an induction)
STATEMENT_SOURCE: source/paper.txt#cor-1.13-proof@L4619-L4624
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4619-L4624
CONTRACT_ID: E.cor_1_13_reversed_encoding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M~_{0,n} obtained from M_{0,n} by reversing the orientations of its edges; M_{0,n} encoded by Z|[0,n] via the KMSW procedure
SOURCE_QUANTIFIERS: n in Z>=1
SOURCE_CONCLUSION: M~_{0,n} is the KMSW map of the walk (R(n-.)-R(n), L(n-.)-L(n)) restricted to [0,n]; this walk starts from (0,0) and has n iid steps (time reversal of iid steps)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3, def:3.3#cell-M0n, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3 | source/paper.txt#cor-1.13-proof@L4619-L4624 | KMSW procedure; induction on the step number
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.13-proof@L4619-L4624 | M_{0,n} is the KMSW map of Z/[0,n]
EDGE: eq:1.6 | source/paper.txt#cor-1.13-proof@L4624-L4627 | iid steps so the time-reversed increments are iid
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G10 (M): "it follows from Definition 3.3 and an induction" is the finite-map reversal lemma. Verified numerically by S4 (including missing-edge flags and the root correspondence lambda~_0 <-> lambda_n reversed).

NODE: cor:1.13#dual-law
KIND: step
TITLE: Dual step law: the reversed walk has iid steps of law nu~(-x,y) = nu(-y,x) = c omega_{x+1,y+1} for x,y >= 0 and c at x = y = -1, c = (1 + sum_{a,b>=1} omega_{a,b})^{-1} < infinity
STATEMENT_SOURCE: source/paper.txt#cor-1.13-proof@L4624-L4630
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4624-L4630
CONTRACT_ID: E.cor_1_13_dual_law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu as in (1.6); steps of the reversed walk are (R(n-j) - R(n-j+1)) etc., i.e. swap and negate the coordinates
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: the reversed walk has iid steps with law nu~(-x,y) = nu(-y,x) = c omega_{x+1,y+1} (x,y >= 0) or c (x = y = -1), with c = (1 + sum_{a,b>=1} omega_{a,b})^{-1} as in (1.6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.13#reversed-encoding, eq:1.6
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.13#reversed-encoding | source/paper.txt#cor-1.13-proof@L4624-L4627 | the reversed encoding walk
EDGE: eq:1.6 | source/paper.txt#cor-1.13-proof@L4627-L4632 | definition of nu and of c = (1 + sum omega)^{-1} (the same c as in (1.6))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The transcript prints the exponent -1 of c = (1 + sum omega_{a,b})^{-1} on a separate line (L4630-L4631) so it reads "c = 1 + sum omega^{-1}"; the PDF and (1.6), (1.25) have the bracket to the power -1. E-4 is about conjugate bars and is not involved here. The dual law is nu~(x,y) of (1.6) with the weights omega~_{a,b} = omega_{b,a}.

NODE: cor:1.13#dual-weights
KIND: step
TITLE: The dual weight system (omega~_{a,b}) = (omega_{b,a}) satisfies (1.3)-(1.5) and has the same universal parameters gamma and rho (hence the same d_L, d_S)
STATEMENT_SOURCE: source/paper.txt#cor-1.13-proof@L4630-L4634
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4630-L4634
CONTRACT_ID: E.cor_1_13_dual_weights
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega as in Def 1.1 ((1.3)-(1.5)); sigma_L, sigma_R swapped, Cov(R,L) = Cov(L,R) so rho is unchanged
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: Omega~ satisfies (1.3)-(1.5) and gamma(Omega~) = gamma(Omega), rho(Omega~) = rho(Omega)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights, eq:1.7, eq:1.9, eq:1.10#gamma-exists, cor:1.13#dual-law
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights | source/paper.txt#cor-1.13-proof@L4630-L4634 | (1.3)-(1.5) for the dual weights; (1.4) by exchanging the two sums
EDGE: eq:1.7 | source/paper.txt#cor-1.13-proof@L4630-L4634 | sigma_L, sigma_R exchange
EDGE: eq:1.9 | source/paper.txt#cor-1.13-proof@L4630-L4634 | rho unchanged
EDGE: eq:1.10#gamma-exists | source/paper.txt#cor-1.13-proof@L4630-L4634 | gamma unchanged
EDGE: cor:1.13#dual-law | source/paper.txt#cor-1.13-proof@L4624-L4630 | the dual step law is the law (1.6) of the dual weights
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G10: the Lean statement needs Weights.dual and that Cor 1.13 bullet 1 holds for all admissible Omega (free once stated for all weights, hence bg25:lem7.8#bullet1 is stated for arbitrary Omega).

NODE: cor:1.13#boundary-swap
KIND: step
TITLE: Edge reversal exchanges the lower and upper boundaries and turns "outgoing non-missing edge" into "incoming non-missing edge": bullet 2 for M_{0,n} is bullet 1 for M~_{0,n}
STATEMENT_SOURCE: source/paper.txt#cor-1.13-proof@L4630-L4637
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4630-L4637
CONTRACT_ID: E.cor_1_13_boundary_swap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M~_{0,n} edge-reversed; Def 3.2 boundaries
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: a vertex y on the upper boundary of M_{0,n} with an incoming non-missing edge is a vertex on the lower boundary of M~_{0,n} with an outgoing non-missing edge, and SDP_{M_{0,n}}(x,y) = SDP_{M~_{0,n}}(y,x)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.2, cor:1.13#reversed-encoding, def:3.3#cell-M0n
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.2 | source/paper.txt#cor-1.13-proof@L4630-L4637 | boundaries of an oriented map with missing edges
EDGE: cor:1.13#reversed-encoding | source/paper.txt#cor-1.13-proof@L4624-L4627 | M~ is the KMSW map of the reversed walk
EDGE: def:3.3#cell-M0n | source/paper.txt#cor-1.13-proof@L4630-L4637 | lower/upper boundary of M_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 Q3. The root correspondence lambda~_0 <-> lambda_n reversed keeps the lower/upper roles consistent.

NODE: cor:1.13#reversal
KIND: claim
TITLE: Reversal argument (the modified last paragraph of the proof of [BG25, Lemma 7.8]): the second bullet for M_{0,n} follows from the first bullet for the dual weights
STATEMENT_SOURCE: source/paper.txt#cor-1.13-proof@L4617-L4637
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4619-L4637
CONTRACT_ID: E.cor_1_13_reversal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega admissible; dual weights Omega~; M~_{0,n} edge-reversed
SOURCE_QUANTIFIERS: n in N
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in n, every vertex y on the upper boundary of M_{0,n} (with an incoming non-missing edge) has a vertex x on the lower boundary with SDP_{M_{0,n}}(x,y) <= A n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:1.13#reversed-encoding, cor:1.13#dual-law, cor:1.13#dual-weights, cor:1.13#boundary-swap, bg25:lem7.8#bullet1
ROUTES: -
ROUTE_FOR: -
EDGE: cor:1.13#reversed-encoding | source/paper.txt#cor-1.13-proof@L4619-L4624 | M~ is KMSW of the reversed walk
EDGE: cor:1.13#dual-law | source/paper.txt#cor-1.13-proof@L4624-L4630 | law of the reversed walk
EDGE: cor:1.13#dual-weights | source/paper.txt#cor-1.13-proof@L4630-L4634 | results for M_{0,n} hold verbatim for M~_{0,n}
EDGE: cor:1.13#boundary-swap | source/paper.txt#cor-1.13-proof@L4634-L4637 | bullet 2 for M is bullet 1 for M~
EDGE: bg25:lem7.8#bullet1 | source/paper.txt#cor-1.13-proof@L4634-L4637 | bullet 1 applied to the dual weights
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The only modification of the Cor 1.13 proof listed by the paper (L4617-L4637).

NODE: bg25:lem7.8
KIND: lemma
TITLE: [BG25, Lemma 7.8] adapted: SDP upper bounds across the cell in both directions
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8@L5554-L5562
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5654
CONTRACT_ID: E.bg25_lem7_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N; both bullets (lower -> upper, upper -> lower)
SOURCE_QUANTIFIERS: n >= 1; A -> infinity
SOURCE_CONCLUSION: with probability tending to 1 as A -> infinity, uniformly in n: (1) every live x on the lower boundary has y on the upper boundary with SDP <= A n^{1/d_S}; (2) every y on the upper boundary (incoming non-missing edge) has x on the lower boundary with SDP <= A n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8#bullet1, cor:1.13#reversal, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8#bullet1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5648 | first bullet
EDGE: cor:1.13#reversal | source/paper.txt#cor-1.13-proof@L4617-L4637 | second bullet by reversal (paper modification)
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5648 | rows Thm 1.4, Lemma 3.10, Lemma 5.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Qualifiers "outgoing/incoming non-missing edge" follow Cor 1.13 (live vertices, S4 P5/E-3).

NODE: bg25:thm1.13
KIND: claim
TITLE: [BG25, Theorem 1.13] adapted: combine Lemmas 7.8 and 7.6
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.13-proof@L5653-L5653
PROOF_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.13-proof@L5653-L5653
CONTRACT_ID: E.bg25_thm1_13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemmas 7.6 and 7.8 with exponents d_S
SOURCE_QUANTIFIERS: delta in (0,1); n in N
SOURCE_CONCLUSION: for each delta there is C with, probability >= 1 - delta: both upper bounds of Lemma 7.8 and the lower bound of Lemma 7.6 hold with constant C
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:lem7.8, bg25:lem7.6, app:B#table1
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:lem7.8 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.13-proof@L5653-L5653 | upper bounds
EDGE: bg25:lem7.6 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.13-proof@L5653-L5653 | lower bound
EDGE: app:B#table1 | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#thm1.13-proof@L5653-L5653 | row Thm 1.13 <-> Cor 1.13
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Proof of Theorem 1.13. Combine Lemma 7.8 and Lemma 7.6."

NODE: cor:1.13#joint-constant
KIND: step
TITLE: One constant C = C(delta) for the three bullets: split delta into three parts (union bound) and take the maximum of the three constants
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L4617-L4618
PROOF_SOURCE: source/paper.txt#cor-1.13@L4617-L4618
CONTRACT_ID: E.cor_1_13_joint_constant
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: bullets (a), (b) from Lemma 7.8 (with delta/3 each) and (c) from Lemma 7.6 (with delta/3)
SOURCE_QUANTIFIERS: delta in (0,1)
SOURCE_CONCLUSION: there is C = C(delta) > 1 such that for each n, with probability >= 1 - delta, bullets (a), (b), (c) hold simultaneously with that single C (including C^{-1} A-type constants)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:thm1.13, ext:standard-union-bound
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:thm1.13 | source/paper.txt#cor-1.13@L4617-L4618 | the three one-sided estimates
EDGE: ext:standard-union-bound | source/paper.txt#cor-1.13@L4617-L4618 | delta/3 + delta/3 + delta/3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-12: the frozen cor:1.13 states a single C for all three bullets (joint statement), so the three BG25 estimates must be combined by a union bound, which [BG25] leaves implicit.

NODE: cor:1.13#proof
KIND: claim
TITLE: Proof of Corollary 1.13 (assembly): as the proof of [BG25, Theorem 1.13] with the reversal paragraph replaced
STATEMENT_SOURCE: source/paper.txt#cor-1.13@L4617-L4637
PROOF_SOURCE: source/paper.txt#cor-1.13-proof@L4617-L4637
CONTRACT_ID: E.cor_1_13_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d_S as in (1.13); step law (1.6); delta in (0,1)
SOURCE_QUANTIFIERS: delta in (0,1); exists C = C(delta); for each n >= 1
SOURCE_CONCLUSION: with probability at least 1 - delta, bullets (a), (b), (c) of Cor 1.13 hold with C n^{1/d_S}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: bg25:thm1.13, cor:1.13#reversal, cor:1.13#joint-constant, sec7#tau-estimates
ROUTES: -
ROUTE_FOR: -
EDGE: bg25:thm1.13 | source/paper.txt#cor-1.13-proof@L4617-L4618 | "The proof is the same as the proof of [BG25, Theorem 1.13]"
EDGE: cor:1.13#reversal | source/paper.txt#cor-1.13-proof@L4618-L4637 | the modified last paragraph
EDGE: cor:1.13#joint-constant | source/paper.txt#cor-1.13-proof@L4617-L4618 | one C for the three bullets
EDGE: sec7#tau-estimates | source/paper.txt#cor-1.13-proof@L4617-L4618 | the BG25 proof uses the estimates of tau_k, which (L4602-L4606) still hold
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root cor:1.13 (slice A). The skip-free alternative for the regularity input is the route pair under bg25:lem7.6#regularity.

NODE: def:8.1#M-ab
KIND: definition
TITLE: Section 8: M^0_{a,b} (a < b integers) = KMSW map of the walk segment Z^0|[a,b]; M^0_{0,n} the cell; L^0 = -R^0
STATEMENT_SOURCE: source/paper.txt#sec8@L5020-L5033
PROOF_SOURCE: -
CONTRACT_ID: E.def_8_1_M_ab
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^0 = (L^0,R^0): Z -> Z^2 a random walk with iid increments of law (1.25) (centered, L^0 = -R^0); H = {h >= 1: omega_{h,h}^0 > 0}
SOURCE_QUANTIFIERS: a < b in Z; n in Z>=0
SOURCE_CONCLUSION: M^0_{a,b} := KMSW(Z^0|[a,b]); M^0_{0,n}; the infinite map M^0_{-inf,inf} has only (h,h)-faces with h in H
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:weights0, def:3.3#cell-M0n-diag, def:3.3, eq:1.25#walk-structure, rem:3.4
ROUTES: -
ROUTE_FOR: -
EDGE: asm:weights0 | source/paper.txt#sec8@L5020-L5033 | Omega^0 and the law (1.25) of the increments
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#sec8@L5020-L5033 | M^0_{0,n} by the KMSW procedure
EDGE: def:3.3 | source/paper.txt#sec8@L5020-L5033 | KMSW procedure applied to a walk segment [a,b]
EDGE: eq:1.25#walk-structure | source/paper.txt#sec8@L5020-L5025 | L^0 = -R^0
EDGE: rem:3.4 | source/paper.txt#sec8@L5025-L5027 | the infinite map M^0_{-inf,inf} produced by the KMSW procedure applied to Z^0 (Remark 3.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition anchor (non-frozen): the paper introduces M^0_{a,b} in the proof of Lemma 8.1 (L5043-L5047); the walk and the (h,h)-face property of M^0_{-inf,inf} are stated before Lemma 8.1 as "simple to see" (S4 section 3: G-8.2).

NODE: sec8#hh-faces
KIND: step
TITLE: M^0_{-inf,inf} has only (h,h)-faces with h in H (each step of Z^0 is (1,-1), (0,0) or (-h,h))
STATEMENT_SOURCE: source/paper.txt#sec8@L5025-L5033
PROOF_SOURCE: source/paper.txt#sec8@L5025-L5033
CONTRACT_ID: E.sec8_hh_faces
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: steps of Z^0 are (1,-1) (east, an edge), (0,0) (face of type (1,1)) and (-h,h) (face of type (h+1,h+1)); the infinite map is the KMSW image
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: every non-external face of M^0_{-inf,inf} has type (h,h) with h in H
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:8.1#M-ab, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:8.1#M-ab | source/paper.txt#sec8@L5025-L5033 | the map and the walk
EDGE: def:3.3 | source/paper.txt#sec8@L5025-L5033 | a step (-x,y) creates a face of type (x+1,y+1); x = y here
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted in one sentence ("it is simple to see"); a face step (-h,h) of Z^0 creates an (h+1,h+1)-face in the KMSW procedure (Def 3.3). Not used in the proofs of Lemmas 8.1 and 8.2 except through the graded-height argument.

NODE: lem:8.1#finite-induction
KIND: step
TITLE: Lemma 8.1 for finite maps: almost surely for every n, any two directed paths in M^0_{0,n} with the same endpoints have the same length (inductive argument on n)
STATEMENT_SOURCE: source/paper.txt#lem-8.1-proof@L5039-L5044
PROOF_SOURCE: source/paper.txt#lem-8.1-proof@L5039-L5044
CONTRACT_ID: E.lem_8_1_finite_induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: steps of Z^0 only of type (1,-1), (0,0), (-h,h) (all faces are (h,h)); the KMSW exploration state (UL, UR, LL, LR boundaries)
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: for each n, in M^0_{0,n}, any two directed paths from x to y have the same length
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:8.1#M-ab, sec8#hh-faces, def:3.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.1-proof@L5039-L5044 | the maps M^0_{0,n}
EDGE: sec8#hh-faces | source/paper.txt#lem-8.1-proof@L5039-L5044 | (h,h)-faces only
EDGE: def:3.3 | source/paper.txt#lem-8.1-proof@L5039-L5044 | KMSW exploration; induction on n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G16 (M, 300-600 lines in Lean): "One can easily prove the claim ... using an inductive argument on n" is not given. Proof plan: the completed map M-bar_{0,n} (missing edges made non-missing) is graded: there is a height ht on vertices with ht(head e) = ht(tail e) + 1 for every edge e; induct on n through east and face steps; M^0_{0,n} is then a sub-quiver of a graded map. Counterexample for gamma != 0 exists (so the (h,h) hypothesis is needed). Exhaustively checked by S4 for short words.

NODE: lem:8.1#stationarity
KIND: step
TITLE: By stationarity of the increments of Z^0, M^0_{a,b} has the same law as M^0_{0,b-a}; hence almost surely any two directed paths in M^0_{a,b} with the same endpoints have the same length (all a < b)
STATEMENT_SOURCE: source/paper.txt#lem-8.1-proof@L5046-L5052
PROOF_SOURCE: source/paper.txt#lem-8.1-proof@L5046-L5052
CONTRACT_ID: E.lem_8_1_stationarity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^0 has iid increments; countably many pairs (a,b)
SOURCE_QUANTIFIERS: a < b in Z
SOURCE_CONCLUSION: almost surely, simultaneously for all a < b, any two directed paths in M^0_{a,b} with the same endpoints have equal length
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.1#finite-induction, def:8.1#M-ab, def:DiagWeights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.1#finite-induction | source/paper.txt#lem-8.1-proof@L5046-L5052 | the claim for M^0_{0,n}
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.1-proof@L5046-L5050 | M^0_{a,b}
EDGE: def:DiagWeights.lawZ | source/paper.txt#lem-8.1-proof@L5046-L5052 | shift invariance of the law of the increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G-8.2 / G17 (S-M): needs (i) a.s. over the countable family (a,b), (ii) shift invariance (shiftSeq) for the NEW step law nu^0 (a separate Weights-like structure without (1.5)).

NODE: lem:8.1#limit
KIND: step
TITLE: Passage to M^0_{-inf,inf}: sending b -> infinity then a -> -infinity (Remark 3.4); two directed paths use finitely many edges, each non-missing in M^0_{a,b} for |a|,b large
STATEMENT_SOURCE: source/paper.txt#lem-8.1-proof@L5052-L5056
PROOF_SOURCE: source/paper.txt#lem-8.1-proof@L5052-L5056
CONTRACT_ID: E.lem_8_1_limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^0_{-inf,inf} is the monotone union of M^0_{a,b} (Remark 3.4); distinct vertices of M^0_{a,b} stay distinct in M^0_{-inf,inf}
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: in M^0_{-inf,inf}, any two directed paths from x to y have the same length (almost surely)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.1#stationarity, rem:3.4, def:8.1#M-ab
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.1#stationarity | source/paper.txt#lem-8.1-proof@L5052-L5056 | finite pieces
EDGE: rem:3.4 | source/paper.txt#lem-8.1-proof@L5055-L5056 | "(recall Remark 3.4)": M^0_{-inf,inf} is the monotone union of the M^0_{a,b}
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.1-proof@L5052-L5056 | the maps M^0_{a,b} and M^0_{-inf,inf} for the Omega^0 walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G17: the sub-map (not just homomorphism) property and distinctness of vertices; the paper cites only Remark 3.4. [BGW26a, Lemma 2.13] and def:1.1#infinite-map concern the Omega walk (gamma > 0) and are not cited here; do not use them for the Omega^0 map.

NODE: lem:8.1
KIND: theorem
TITLE: Lemma 8.1: almost surely any two directed paths between two vertices of M^0_{-inf,inf} have the same length
STATEMENT_SOURCE: source/paper.txt#lem-8.1@L5034-L5037
PROOF_SOURCE: source/paper.txt#lem-8.1-proof@L5039-L5056
CONTRACT_ID: paper.lemma_8_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^0 iid centered steps of law nu^0; M^0_{-inf,inf} the (h,h)-face map from the KMSW procedure
SOURCE_QUANTIFIERS: almost surely; for all vertices x, y; all paths p, q: x -> y
SOURCE_CONCLUSION: for all vertices x,y and directed paths p, q from x to y: p.length = q.length (almost surely)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/lemma_8_1.lean
FROZEN_DECL: BipolarUniversality.lemma_8_1
FROZEN_ANCHOR_ID: thm.lemma_8_1.v1
FROZEN_ABI_SHA256: 5b11f01ccb1478d12eeeeb76f4bb91baeb9fd2dedab3776698fbe9169d4414fe
DEPS: lem:8.1#limit, def:8.1#M-ab, def:DiagWeights.lawZ
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.1#limit | source/paper.txt#lem-8.1-proof@L5052-L5056 | conclusion for the infinite map
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.1@L5034-L5037 | the objects
EDGE: def:DiagWeights.lawZ | source/paper.txt#lem-8.1@L5034-L5037 | the law of Z^0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement over `Vtx xi` with `Quiver.Path` lengths, almost surely with respect to lawZ). Source gaps live in the steps (G16, G17).

NODE: lem:8.2#reduce-LDP
KIND: step
TITLE: By Lemma 8.1 only the LDP statement is needed: diam_S = diam_L = max over connected pairs (SDP = LDP when a path exists)
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5070-L5072
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5070-L5072
CONTRACT_ID: E.lem_8_2_reduce_LDP
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 8.1 on M^0_{0,n} (restricted from the infinite map); LDP(x,x) = 0
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: diam_S(M^0_{0,n}) = diam_L(M^0_{0,n}); both are >= 0 and finite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.1, def:diamL, def:diamS
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.1 | source/paper.txt#lem-8.2-proof@L5070-L5072 | paths between the same endpoints have equal length
EDGE: def:diamL | source/paper.txt#lem-8.2-proof@L5070-L5072 | diam_L is the sup of LDP over all pairs
EDGE: def:diamS | source/paper.txt#lem-8.2-proof@L5070-L5072 | diam_S is the sup of SDP over connected pairs
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 P13 (S): correct; needs the convention LDP(x,x) = 0 (S4 Q4). The finite map M^0_{0,n} is a submap of the infinite map; stationarity not needed.

NODE: lem:8.2#base-case
KIND: step
TITLE: Base case n = 0: M^0_{0,0} is the single edge lambda_0, D_0 = 0, diam = 1 = 1 + D_0
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5072-L5077
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5072-L5077
CONTRACT_ID: E.lem_8_2_base_case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M^0_{0,0} consists only of lambda_0
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: diam_L(M^0_{0,0}) = 1 = 1 + D_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#cell-M0n-diag, def:drawupMax
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#lem-8.2-proof@L5072-L5077 | M^0_{0,0} = {lambda_0}
EDGE: def:drawupMax | source/paper.txt#lem-8.2-proof@L5072-L5077 | D_0 = 0 (empty differences: L^0(0) - L^0(0))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The paper says M^0_{0,0} is the single edge lambda_0 and D_0 = 0; the diameter of a one-edge map is 1 = 1 + D_0 (E-1 +1 convention).

NODE: lem:8.2#recursion-reduction
KIND: step
TITLE: Reduction to the recursion (8.2): diam_L(M^0_{0,n+1}) = max{diam_L(M^0_{0,n}), max_{x in V(M^0_{0,n+1})} LDP(x,y)} with y the terminal vertex of lambda_{n+1}
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5085-L5100
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5085-L5100
CONTRACT_ID: E.lem_8_2_recursion_reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: at time n+1, M^0_{0,n+1} has exactly one more non-missing edge lambda_{n+1}; every new path ends at y
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: diam_L(M^0_{0,n+1}) = max{diam_L(M^0_{0,n}), max_x LDP(x,y)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#cell-M0n-diag, ext:bgw26a-lem2.7, def:diamL
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#lem-8.2-proof@L5085-L5090 | one more non-missing edge at time n+1
EDGE: ext:bgw26a-lem2.7 | source/paper.txt#lem-8.2-proof@L5085-L5100 | upper-right boundary vertices are sinks of the non-missing map (y has no outgoing non-missing edge)
EDGE: def:diamL | source/paper.txt#lem-8.2-proof@L5090-L5100 | definition of diam_L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P14 (S): "only one more non-missing edge" is correct (a missing edge is promoted); the reduction also uses that y has no outgoing non-missing edge in M^0_{0,n+1} (so all new paths end at y) and that V(M^0_{0,n+1}) contains V(M^0_{0,n}); both true but unstated.

NODE: lem:8.2#UL-length
KIND: step
TITLE: The upper-left boundary of M^0_{0,n+1} is a directed path of length 1 + L^0(n+1) - min_{u in [0,n+1]} L^0(u) (E-1: the +1)
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5105-L5112
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5105-L5112
CONTRACT_ID: E.lem_8_2_UL_length
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Def 3.2 (upper-left boundary is a directed path); [BGW26a, Lemma 2.7(1)]: its length is L(n+1) - min L + 1
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: the upper-left boundary of M^0_{0,n+1} is a directed path of length 1 + L^0(n+1) - min_{u in [0,n+1]} L^0(u)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bgw26a-lem2.7.1, def:3.2, def:3.3#cell-M0n-diag
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bgw26a-lem2.7.1 | source/paper.txt#lem-8.2-proof@L5105-L5112 | length of the upper-left boundary of M_{0,n+1}
EDGE: def:3.2 | source/paper.txt#lem-8.2-proof@L5105-L5112 | the upper-left boundary is a directed path in the map
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#lem-8.2-proof@L5105-L5112 | KMSW procedure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA E-1: the paper writes "exactly L^0(n+1) - min L^0(u)"; the correct length (consistent with (8.1) = 1 + D_n) carries a +1; (8.2) as printed is false at the first step (diam_L(M_1) = 2, right side max{1,1} = 1). Repair: 1 + L^0(n+1) - min in (8.2), in the displayed identity max_x LDP(x,y) = ..., and in the boundary length. Read the proof as corrected.

NODE: lem:8.2#completion
KIND: step
TITLE: The completed map M-bar_{0,n+1} (missing edges made non-missing) is a bipolar-oriented map with source s; there is a directed path from s to every vertex; it embeds as a submap/image in M^0_{-inf,inf}
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5116-L5124
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5116-L5124
CONTRACT_ID: E.lem_8_2_completion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: orientation of the missing edges is the south-west to north-east orientation of Def 3.3; M-bar has exactly one source and one sink
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: M-bar_{0,n+1} has a unique source s (the initial vertex of the upper-left boundary), every vertex is reachable from s, and a directed path of M-bar maps to a directed path of M^0_{-inf,inf} of the same length
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#cell-M0n-diag, rem:3.4, def:8.1#M-ab
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#cell-M0n-diag | source/paper.txt#lem-8.2-proof@L5116-L5124 | missing edges and their drawn orientation
EDGE: rem:3.4 | source/paper.txt#lem-8.2-proof@L5116-L5124 | M^0_{-inf,inf} as the monotone union of finite maps
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.2-proof@L5116-L5124 | the Omega^0 maps M^0_{0,n+1} and M^0_{-inf,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 P12/G17: the paper asserts "the completed map is a submap of M^0_{-inf,inf}"; missing edges are unoriented in Def 3.1 so an orientation is needed; the completed map is a homomorphic image (the sink is an ordinary vertex of the infinite map); bipolarity is not stated. The paper cites neither [BGW26a, Lemma 2.13] nor def:1.1#infinite-map here.

NODE: lem:8.2#no-longer-path
KIND: step
TITLE: No directed path P in M^0_{0,n+1} ending at y is longer than the upper-left boundary: |P| <= LDP_{M^0_{-inf,inf}}(s,y) = length of the upper-left boundary (Lemma 8.1)
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5116-L5132
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5116-L5132
CONTRACT_ID: E.lem_8_2_no_longer_path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P a directed path in M^0_{0,n+1} ending at y from x; s the source of M-bar; the upper-left boundary is a directed path in M^0_{-inf,inf} from s to y
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: for every directed path P ending at y: |P| <= length of the upper-left boundary of M^0_{0,n+1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.2#completion, lem:8.2#UL-length, lem:8.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.2#completion | source/paper.txt#lem-8.2-proof@L5116-L5124 | directed path s -> x concatenated with P gives a path s -> y in M^0_{-inf,inf}
EDGE: lem:8.2#UL-length | source/paper.txt#lem-8.2-proof@L5124-L5130 | the boundary is a directed path from s to y
EDGE: lem:8.1 | source/paper.txt#lem-8.2-proof@L5126-L5132 | LDP_{M^0_{-inf,inf}}(s,y) equals the length of the boundary by uniqueness of lengths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:8.2#recursion
KIND: step
TITLE: The recursion (8.2): diam_L(M^0_{0,n+1}) = max{diam_L(M^0_{0,n}), 1 + L^0(n+1) - min_{u in [0,n+1]} L^0(u)}, and hence diam_L(M^0_{0,n}) = 1 + D_n
STATEMENT_SOURCE: source/paper.txt#lem-8.2-proof@L5083-L5132
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5083-L5132
CONTRACT_ID: E.lem_8_2_recursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_n = max_t (L^0(t) - min_{u<=t} L^0(u)) satisfies D_{n+1} = max{D_n, L^0(n+1) - min_{u <= n+1} L^0(u)}
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: diam_L(M^0_{0,n}) = 1 + D_n for all n in Z>=0, by induction from the base case and the recursion
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.2#base-case, lem:8.2#recursion-reduction, lem:8.2#UL-length, lem:8.2#no-longer-path, def:drawupMax
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.2#base-case | source/paper.txt#lem-8.2-proof@L5072-L5077 | initial case
EDGE: lem:8.2#recursion-reduction | source/paper.txt#lem-8.2-proof@L5085-L5100 | diam_L recursion in terms of max_x LDP(x,y)
EDGE: lem:8.2#UL-length | source/paper.txt#lem-8.2-proof@L5105-L5112 | max_x LDP(x,y) >= boundary length
EDGE: lem:8.2#no-longer-path | source/paper.txt#lem-8.2-proof@L5116-L5132 | max_x LDP(x,y) <= boundary length
EDGE: def:drawupMax | source/paper.txt#lem-8.2@L5058-L5066 | D_n and its recursion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E-1 applies (the +1). Together: max_x LDP(x,y) = L^0(n+1) - min L^0 + 1 and (8.2) with the +1.

NODE: lem:8.2
KIND: theorem
TITLE: Lemma 8.2: almost surely diam_L(M^0_{0,n}) = diam_S(M^0_{0,n}) = 1 + D_n for all n in Z>=0
STATEMENT_SOURCE: source/paper.txt#lem-8.2@L5058-L5066
PROOF_SOURCE: source/paper.txt#lem-8.2-proof@L5070-L5132
CONTRACT_ID: paper.lemma_8_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z^0 iid centered steps of law nu^0; D_n = max_{t in [0,n]} (L^0(t) - min_{u in [0,t]} L^0(u))
SOURCE_QUANTIFIERS: almost surely; for all n in Z>=0
SOURCE_CONCLUSION: diam_L(M^0_{0,n}) = diam_S(M^0_{0,n}) = 1 + D_n (8.1)
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Anchors/lemma_8_2.lean
FROZEN_DECL: BipolarUniversality.lemma_8_2
FROZEN_ANCHOR_ID: thm.lemma_8_2.v1
FROZEN_ABI_SHA256: 65702031170a29ca1e342eddf64d3f72b064834cf1647b5a80671c16b33cabc7
DEPS: lem:8.2#reduce-LDP, lem:8.2#recursion, def:drawupMax, def:diamL, def:diamS
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.2#reduce-LDP | source/paper.txt#lem-8.2-proof@L5070-L5072 | diam_S = diam_L by Lemma 8.1
EDGE: lem:8.2#recursion | source/paper.txt#lem-8.2-proof@L5072-L5132 | diam_L = 1 + D_n
EDGE: def:drawupMax | source/paper.txt#lem-8.2@L5058-L5066 | D_n
EDGE: def:diamL | source/paper.txt#lem-8.2@L5058-L5066 | diam_L
EDGE: def:diamS | source/paper.txt#lem-8.2@L5058-L5066 | diam_S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. ERRATA E-1 concerns only the proof (the +1 in (8.2) and in the boundary length); the statement (8.1) = 1 + D_n is correct as printed. The frozen statement uses `.toNat` which is exact since 1 + D_n >= 1.

NODE: def:drawupMax
KIND: definition
TITLE: Lemma 8.2, D_n: the discrete maximal drawup D_n = max_{t in [0,n]} (L^0(t) - min_{u in [0,t]} L^0(u))
STATEMENT_SOURCE: source/paper.txt#lem-8.2@L5058-L5062
PROOF_SOURCE: -
CONTRACT_ID: paper.drawupMax
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L^0 the first coordinate of Z^0 (Z^0(0) = 0)
SOURCE_QUANTIFIERS: n in Z>=0
SOURCE_CONCLUSION: D_n := max_{t in [0,n] cap Z} (L^0(t) - min_{u in [0,t] cap Z} L^0(u))
CONSTANT_SCOPE: none
FROZEN_FILE: BipolarUniversality/Frozen/Defs/drawupMax.lean
FROZEN_DECL: BipolarUniversality.drawupMax
FROZEN_ANCHOR_ID: def.drawupMax.v1
FROZEN_ABI_SHA256: cfc8ed05ff60eb9bdf782b7a24837ae0b79dd3cd0467a3216b74c89ddc48db52
DEPS: def:8.1#M-ab, eq:1.25#walk-structure
ROUTES: -
ROUTE_FOR: -
EDGE: def:8.1#M-ab | source/paper.txt#lem-8.2@L5058-L5062 | L^0 is the first coordinate of Z^0
EDGE: eq:1.25#walk-structure | source/paper.txt#lem-8.2@L5058-L5062 | Z^0 is a centered walk with L^0 = -R^0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor. Shift invariant (S4 T9: D_n is the same if L^0 is replaced by L^0 - L^0(0)). E-2 concerns the functional in the proof of Prop 1.14, not this definition.

NODE: prop:1.14#donsker
KIND: step
TITLE: Donsker: (L^0(floor(nt))/n^{1/2})_{t in [0,1]} converges in distribution to sigma_{L^0} B_t (uniform topology)
STATEMENT_SOURCE: source/paper.txt#prop-1.14-proof@L5165-L5172
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5165-L5172
CONTRACT_ID: E.prop_1_14_donsker
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L^0 has iid centered steps with finite variance sigma_{L^0}^2 > 0 (Q6); started from L^0(0) = 0 (T9: D_n is shift invariant)
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: the rescaled step path converges in distribution to sigma_{L^0} B in D[0,1] (or C[0,1] after linear interpolation)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-donsker, def:DiagWeights.sigmaL, eq:1.25#walk-structure
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-donsker | source/paper.txt#prop-1.14-proof@L5165-L5172 | Donsker invariance principle
EDGE: def:DiagWeights.sigmaL | source/paper.txt#prop-1.14-proof@L5165-L5172 | sigma_{L^0} > 0 and finite
EDGE: eq:1.25#walk-structure | source/paper.txt#prop-1.14-proof@L5165-L5172 | Z^0 centered walk with iid increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 T9 (Z^0 indexed by Z; normalize L^0(0) = 0 using translation invariance of D_n) and Q6 (sigma_{L^0}^2 > 0 because (1.4) forces some omega^0_{a,a} > 0 with a >= 2). A step path is not continuous: the uniform topology on D[0,1] is used, with continuous limit, so no J_1 subtlety.

NODE: prop:1.14#functional
KIND: step
TITLE: The maximal-drawup functional Phi(f) = sup_{t in [0,1]} (f(t) - inf_{s in [0,t]} f(s)) is 2-Lipschitz for the sup norm, hence continuous; and D_n/n^{1/2} = Phi applied to the step path (E-2)
STATEMENT_SOURCE: source/paper.txt#prop-1.14-proof@L5172-L5186
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5172-L5186
CONTRACT_ID: E.prop_1_14_functional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in D[0,1] with the uniform norm; Phi(f) as above; step path t -> L^0(floor(nt))/n^{1/2}
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: abs(Phi(f) - Phi(g)) <= 2 sup abs(f - g); and max_{t in [0,n] cap Z}(L^0(t) - min_{u in [0,t] cap Z} L^0(u)) = n^{1/2} Phi(step path)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:maxDrawup, def:drawupMax, ext:standard-continuous-mapping-theorem
ROUTES: -
ROUTE_FOR: -
EDGE: def:maxDrawup | source/paper.txt#prop-1.14-proof@L5172-L5186 | the functional f -> sup_t (f(t) - inf_{s <= t} f(s))
EDGE: def:drawupMax | source/paper.txt#prop-1.14-proof@L5186-L5190 | D_n
EDGE: ext:standard-continuous-mapping-theorem | source/paper.txt#prop-1.14-proof@L5172-L5186 | continuity of Phi (Lipschitz) lets the continuous mapping theorem apply
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ERRATA E-2 (S4 F2, unique repair): the paper prints f -> sup_t (f(t) - inf_{s in [0,1]} f(s)) (the RANGE of f) and the limit sigma_{L^0} sup_t (B_t - inf_{s in [0,1]} B_s); but D_n is the maximal DRAWUP with inf over [0,t] (as in (1.26)); the printed convergence is false (E[range] = 1.596 > E[max drawup] = 1.253). Read Phi(f) = sup_t (f(t) - inf_{s <= t} f(s)). The infimum of the step path over [0,t] equals the minimum over integer times u <= floor(nt).

NODE: prop:1.14#cmt
KIND: step
TITLE: Continuous mapping: n^{-1/2} D_n converges in distribution to sigma_{L^0} sup_{t in [0,1]} (B_t - inf_{s in [0,t]} B_s)
STATEMENT_SOURCE: source/paper.txt#prop-1.14-proof@L5186-L5192
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5186-L5192
CONTRACT_ID: E.prop_1_14_cmt
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Donsker (prop:1.14#donsker); Phi continuous (prop:1.14#functional)
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: n^{-1/2} D_n converges in distribution to sigma_{L^0} Phi(B)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.14#donsker, prop:1.14#functional, ext:standard-continuous-mapping-theorem
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.14#donsker | source/paper.txt#prop-1.14-proof@L5186-L5190 | the convergence of the rescaled path
EDGE: prop:1.14#functional | source/paper.txt#prop-1.14-proof@L5186-L5190 | continuity of Phi and the identification of the left side
EDGE: ext:standard-continuous-mapping-theorem | source/paper.txt#prop-1.14-proof@L5186-L5192 | continuous mapping theorem
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:1.14#conclude
KIND: step
TITLE: The claim (1.26): by Lemma 8.2 diam_L(M^0_{0,n})/n^{1/2} = diam_S(M^0_{0,n})/n^{1/2} = n^{-1/2}(1 + D_n); the shift n^{-1/2} -> 0 does not change the limit (Slutsky)
STATEMENT_SOURCE: source/paper.txt#prop-1.14-proof@L5192-L5193
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5192-L5193
CONTRACT_ID: E.prop_1_14_conclude
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 8.2 identity (almost sure, for all n); limit of D_n/n^{1/2}
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: diam_L(M^0_{0,n})/n^{1/2} = diam_S(M^0_{0,n})/n^{1/2} converges in distribution to sigma_{L^0} sup_{t in [0,1]} (B_t - inf_{s in [0,t]} B_s)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:8.2, prop:1.14#cmt, ext:standard-slutsky, def:diamL, def:diamS
ROUTES: -
ROUTE_FOR: -
EDGE: lem:8.2 | source/paper.txt#prop-1.14-proof@L5192-L5193 | "The claim in (1.26) then follows from Lemma 8.2"
EDGE: prop:1.14#cmt | source/paper.txt#prop-1.14-proof@L5186-L5192 | limit of D_n/n^{1/2}
EDGE: ext:standard-slutsky | source/paper.txt#prop-1.14-proof@L5192-L5193 | adding the deterministic n^{-1/2} (from the +1 of E-1) does not change the limit law
EDGE: def:diamL | source/paper.txt#prop-1.14-proof@L5192-L5193 | diam_L
EDGE: def:diamS | source/paper.txt#prop-1.14-proof@L5192-L5193 | diam_S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The +1 (E-1) is what makes the shift term n^{-1/2} explicit; the paper ignores it. Convergence in distribution of the pair (diam_L/n^{1/2}, diam_S/n^{1/2}) is trivial since they are equal almost surely.

NODE: prop:1.14#proof
KIND: claim
TITLE: Proof of Proposition 1.14 (assembly): Donsker, the maximal-drawup functional, continuous mapping, Lemma 8.2
STATEMENT_SOURCE: source/paper.txt#prop-1.14@L5165-L5193
PROOF_SOURCE: source/paper.txt#prop-1.14-proof@L5165-L5193
CONTRACT_ID: E.prop_1_14_proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Omega^0 as in Section 1.5; Z^0 iid centered steps (1.25); B standard Brownian motion; sigma_{L^0} > 0 from (1.25)
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: diam_L(M^0_{0,n})/n^{1/2} = diam_S(M^0_{0,n})/n^{1/2} converges in distribution to sigma_{L^0} sup_{t in [0,1]} (B_t - inf_{s in [0,t]} B_s) (1.26)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:1.14#conclude, prop:1.14#donsker, prop:1.14#functional, prop:1.14#cmt, lem:8.2
ROUTES: -
ROUTE_FOR: -
EDGE: prop:1.14#conclude | source/paper.txt#prop-1.14-proof@L5192-L5193 | conclusion by Lemma 8.2
EDGE: prop:1.14#donsker | source/paper.txt#prop-1.14-proof@L5165-L5172 | Donsker
EDGE: prop:1.14#functional | source/paper.txt#prop-1.14-proof@L5172-L5186 | functional
EDGE: prop:1.14#cmt | source/paper.txt#prop-1.14-proof@L5186-L5192 | continuous mapping
EDGE: lem:8.2 | source/paper.txt#prop-1.14-proof@L5192-L5193 | exact formula
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen root prop:1.14 (slice A). Remark 8.3 (causal maps) is not used: EXCLUDED, ruling R2. E-2 corrects the functional (maximal drawup, not range).

NODE: cor:1.13#skipfree-first-passage
KIND: step
TITLE: First passage of the downward skip-free centered walk X|[0,inf) to -a k^{2/d_S} happens before time k with probability >= 1 - delta/2, for k >= k_*
STATEMENT_SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
PROOF_SOURCE: review/source-audit/S4.md#2.2-item2@L159-L159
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
DEPS: ext:standard-skipfree-first-passage, ext:standard-stable-domain-scale, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-skipfree-first-passage | review/source-audit/S4.md#2.2-item2@L159-L159 | hitting-time theorem P(T_m = n) = (m/n) P(S_n = -m)
EDGE: prop:1.7.iii | review/source-audit/S4.md#2.2-item2@L159-L159 | downward skip-free increments
EDGE: prop:1.7.i | review/source-audit/S4.md#2.2-item2@L159-L159 | independent increments
EDGE: prop:1.7.ii | review/source-audit/S4.md#2.2-item2@L159-L159 | identically distributed increments for k >= 1
EDGE: thm:1.9.vb | review/source-audit/S4.md#2.2-item2@L159-L159 | regularly varying upward tail of index d_S/2
EDGE: thm:1.9.vb_centered | review/source-audit/S4.md#2.2-item2@L159-L159 | centered increments
EDGE: ext:standard-stable-domain-scale | review/source-audit/S4.md#2.2-item2@L159-L159 | scale passage for the walk X on [0,inf)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 G7 (discrete substitute). Neither paper gives this derivation; passing from the hitting-time identity to the d_S/2-stable scale (order m^{d_S/2} for T_m) needs a local limit theorem or FCLT for the walk, and the oscillation of a centered walk.

NODE: ext:standard-stable-domain-scale
KIND: external
TITLE: Stable-domain scale estimate: for iid centered integer increments with regularly varying upper tail of index alpha in (1,2), P(min_{n<=k} S_n <= -a k^{1/alpha}) -> 1 as a -> 0 uniformly, k -> infinity (Gnedenko-Kolmogorov / Skorokhod FCLT; Feller XVII.5)
STATEMENT_SOURCE: external:Feller1971#XVII.5
PROOF_SOURCE: -
CONTRACT_ID: E.ext_standard_stable_domain_scale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: iid centered integer increments with regularly varying upper tail of index alpha in (1,2) (domain of attraction of a spectrally positive alpha-stable law)
SOURCE_QUANTIFIERS: for all delta > 0 exists a > 0 and k_0 such that for all k >= k_0
SOURCE_CONCLUSION: P(min_{n<=k} S_n <= -a k^{1/alpha}) >= 1 - delta
CONSTANT_SCOPE: a, k_0 depend on delta and the law
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global-1/sonnet
REVIEWER: reviewer-global-3/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-1 (fix F4), completed by the orchestrator: standard consequence of the stable functional limit theorem (Gnedenko-Kolmogorov; Skorokhod).

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **675**
* Frozen anchors: **97**
* Versioned statement contracts: **675**
* Total edges: **2012**
* Root-closure nodes: **675**
* Dependency leaves in root closure: **99**
* Assumption boundary leaves: **2**
* External boundary leaves: **66**
* Alternative routes: **23**
* Topology review queue: **19**
* Explicit source gaps: **121**
* Coverage items: **780**; excluded: **176**

### Roots

* `thm:1.6.ldp` [REVIEWED; frozen] — contract `paper.thm_1_6_ldp@1`
* `thm:1.6.sdp` [REVIEWED; frozen] — contract `paper.thm_1_6_sdp@1`
* `prop:1.5` [REVIEWED; frozen] — contract `paper.prop_1_5@1`
* `prop:1.7.i` [REVIEWED; frozen] — contract `paper.prop_1_7_i@1`
* `prop:1.7.ii` [REVIEWED; frozen] — contract `paper.prop_1_7_ii@1`
* `prop:1.7.iii` [REVIEWED; frozen] — contract `paper.prop_1_7_iii@1`
* `prop:1.7.iv` [REVIEWED; frozen] — contract `paper.prop_1_7_iv@1`
* `thm:1.9.va` [REVIEWED; frozen] — contract `paper.thm_1_9_va@1`
* `thm:1.9.vb` [REVIEWED; frozen] — contract `paper.thm_1_9_vb@1`
* `thm:1.9.vb_centered` [REVIEWED; frozen] — contract `paper.thm_1_9_vb_centered@1`
* `def:1.10.wd` [REVIEWED; frozen] — contract `paper.def_1_10_wellDefined@1`
* `def:1.10.prob` [REVIEWED; frozen] — contract `paper.def_1_10_prob@1`
* `cor:1.11` [REVIEWED; frozen] — contract `paper.cor_1_11@1`
* `cor:1.12` [REVIEWED; frozen] — contract `paper.cor_1_12@1`
* `cor:1.13` [REVIEWED; frozen] — contract `paper.cor_1_13@1`
* `prop:1.14` [REVIEWED; frozen] — contract `paper.prop_1_14@1`
* `ex:1.4.triangulation` [REVIEWED; frozen] — contract `paper.example_triangulation@1`
* `ex:1.4.baxter` [REVIEWED; frozen] — contract `paper.example_baxter@1`
* `ex:1.4.kangulation` [REVIEWED; frozen] — contract `paper.example_kangulation@1`
* `ex:1.4.schnyder` [REVIEWED; frozen] — contract `paper.example_schnyder@1`
* `ex:1.4.strong_baxter` [REVIEWED; frozen] — contract `paper.example_strong_baxter@1`
* `ex:1.4.poset_edges` [REVIEWED; frozen] — contract `paper.example_poset_edges@1`
* `ex:1.4.poset_vertices` [REVIEWED; frozen] — contract `paper.example_poset_vertices@1`
* `prop:2.1` [REVIEWED; frozen] — contract `paper.prop_2_1@1`
* `prop:2.3` [REVIEWED; frozen] — contract `paper.prop_2_3@1`
* `lem:3.5` [REVIEWED; frozen] — contract `paper.lemma_3_5@1`
* `prop:4.2.exists_y` [REVIEWED; frozen] — contract `paper.prop_4_2_exists_y@1`
* `prop:4.2.exists_z` [REVIEWED; frozen] — contract `paper.prop_4_2_exists_z@1`
* `prop:4.2.i` [REVIEWED; frozen] — contract `paper.prop_4_2_i@1`
* `prop:4.2.ii` [REVIEWED; frozen] — contract `paper.prop_4_2_ii@1`
* `prop:4.2.iii` [REVIEWED; frozen] — contract `paper.prop_4_2_iii@1`
* `prop:4.2.iv` [REVIEWED; frozen] — contract `paper.prop_4_2_iv@1`
* `prop:4.2.v` [REVIEWED; frozen] — contract `paper.prop_4_2_v@1`
* `prop:4.2.law_z` [REVIEWED; frozen] — contract `paper.prop_4_2_law_z@1`
* `prop:4.3.ldp` [REVIEWED; frozen] — contract `paper.prop_4_3_ldp@1`
* `prop:4.3.sdp` [REVIEWED; frozen] — contract `paper.prop_4_3_sdp@1`
* `prop:4.5` [REVIEWED; frozen] — contract `paper.prop_4_5@1`
* `prop:4.6` [REVIEWED; frozen] — contract `paper.prop_4_6@1`
* `prop:4.7` [PROPOSED; frozen] — contract `paper.prop_4_7@1`
* `cor:4.8` [REVIEWED; frozen] — contract `paper.cor_4_8@1`
* `prop:5.7.a` [REVIEWED; frozen] — contract `paper.prop_5_7_extension@1`
* `prop:5.7.b` [REVIEWED; frozen] — contract `paper.prop_5_7_gradient@1`
* `lem:7.1.integrable` [REVIEWED; frozen] — contract `paper.lemma_7_1_integrable@1`
* `def:7.2.wd` [REVIEWED; frozen] — contract `paper.def_7_2_wellDefined@1`
* `def:7.2.prob` [REVIEWED; frozen] — contract `paper.def_7_2_prob@1`
* `cor:7.3` [REVIEWED; frozen] — contract `paper.cor_7_3@1`
* `lem:8.1` [REVIEWED; frozen] — contract `paper.lemma_8_1@1`
* `lem:8.2` [REVIEWED; frozen] — contract `paper.lemma_8_2@1`

### Topology review queue

* `cor:1.13#route-skipfree` [PROPOSED] — Cor 1.13 bullet 3 (7.21): skip-free first-passage route (re-route beside the paper route, ERRATA AUTO-16, S4 G7)
* `cor:1.13#skipfree-first-passage` [PROPOSED] — First passage of the downward skip-free centered walk X|[0,inf) to -a k^{2/d_S} happens before time k with probability >= 1 - delta/2, for k >= k_*
* `def:4.1` [PROPOSED] — Busemann function of an infinite acyclically oriented map along a vertex collection {u_k}_{k in K}
* `lem:3.5#j-bijection` [PROPOSED] — J-restriction of the KMSW bijection
* `lem:3.5#j-law` [PROPOSED] — Law of the KMSW image of the J-conditioned walk
* `lem:5.9#route-dlqg1` [PROPOSED] — Lemma 5.9 via the DLQG1 Laplace-Tauberian chain (integer Z>=1)
* `lem:5.9#step-laplace-to-pgf-adapter` [PROPOSED] — Adapter from the Laplace expansion of an integer law to the pgf-defect form (substitution r=e^{-y}, 1-r = 1-e^{-y} ~ y)
* `lem:6.11#route-dlqg1` [PROPOSED] — Lemma 6.11 via the DLQG1 Laplace-Tauberian chain (integer-valued X, AUTO-3/AUTO-5)
* `lem:6.11#step-one-plus-nu-glue` [PROPOSED] — Glue from the 1+nu Laplace expansion to the tail asymptotic (T_2, Karamata, monotone density twice)
* `prop:4.3#route-x-case-bridge` [PROPOSED] — Route X bridge: Busemann functions of M_{1,inf} have the laws of M_{0,inf}; case split on the first step
* `prop:4.3#route-x-combine` [PROPOSED] — Route X assembly of the functional equation (4.5)
* `prop:4.3.ldp#route-x` [PROPOSED] — Proposition 4.3 (LDP), AUTO-10 re-route (Route X), modelled by its top-level inputs
* `prop:4.3.sdp#route-x` [PROPOSED] — Proposition 4.3 (SDP), AUTO-10 re-route (Route X), modelled by its top-level inputs
* `prop:4.6#route-x` [PROPOSED] — Proposition 4.6, AUTO-10 re-route (Route X, entry-vertex formula), modelled by its top-level inputs
* `prop:4.6#route-x-entry-formula` [PROPOSED] — Route X entry formula: A = opt over s of [c_s + X'(j+1+s) - X'(j+1)] with c_s measurable with respect to the walk up to tau
* `prop:4.6#route-x-law-of-A` [PROPOSED] — Route X law of A: Y(J) is a function of the hat-map and 1_E an event of the dual hat-map, so A given E has the law of Y(0) - Y(i+1-k)
* `prop:4.6#route-x-locality` [PROPOSED] — Route X locality: x'_0 = x_{-1}, x'_{j+1} = y_J and the z-path are determined by the walk up to tau; every path from x_{-1} stays in M_{tau,inf}
* `prop:4.7` [PROPOSED] — Proposition 4.7 ([BGW26a, Prop 3.7 and Lemma 4.5]): independence of the two sides of the leftmost XDP geodesic from x_k
* `thm:1.9.va#eq1.14` [PROPOSED] — Proof of (1.14): Lemma 5.9 applied to -(X(1)-X(0)) with (2.2); c_L = c_ell/Gamma(1-d_L/2)

### Dependency leaves in root closure

* `asm:weights` [REVIEWED] — Standing weights Omega with (1.1) and (1.3)-(1.5)
* `asm:weights0` [REVIEWED] — Standing weights Omega^0 of Section 1.5 (gamma = 0)
* `def:1.1` [REVIEWED] — Directed planar map; acyclic and bipolar orientation
* `def:1.3` [REVIEWED] — Random Omega-weighted bipolar-oriented planar map M_n of size n (with eqs (1.1), (1.2))
* `def:3.1` [REVIEWED] — Planar map with missing edges; directed planar map with missing edges
* `def:5.3.1` [REVIEWED] — Half-disc domains D^o and D^+ with r_0 in (0,1)
* `def:FacesIn` [REVIEWED] — Maps all of whose non-external faces have types from a step subset J
* `def:LevyPartitionLaw` [REVIEWED] — Law of a Levy process with prescribed characteristic exponent
* `def:MRight` [REVIEWED] — M_r: finite bipolar-oriented planar maps with r right boundary edges
* `def:busemannScalingPath` [REVIEWED] — Rescaled Busemann path {k^{-2/d} X(floor(kt))}_{t in R}
* `def:dL` [REVIEWED] — LDP exponent d_L(gamma) = 2 - gamma^2/2 (1.13)
* `def:dS` [REVIEWED] — SDP exponent d_S(gamma) = 2 + gamma^2/2 (1.13)
* `def:halfDiskOpen` [REVIEWED] — Open half-disc D^o of Proposition 5.7
* `def:halfDiskPunctured` [REVIEWED] — Punctured closed half-disc D^+ of Proposition 5.7
* `def:maxDrawup` [REVIEWED] — Maximal drawup functional f -> sup_{t in [0,1]} (f(t) - inf_{s in [0,t]} f(s))
* `def:rhoOfGamma` [REVIEWED] — rho as a function of gamma: rho(gamma) = -cos(gamma^2 pi/4) (1.10)
* `def:stableExponent` [REVIEWED] — Characteristic exponent of a strictly alpha-stable Levy process with scale c and skewness beta
* `def:weightRepJ` [REVIEWED] — Weight prod_{(x,y) in J minus {(1,-1)}} (omega_{y+1,-x+1})^{f_{y+1,-x+1}(m)} of (3.5)
* `eq:3.1` [REVIEWED] — Convention: square root C -> closed upper half-plane (3.1), H^+ and closed H
* `eq:3.2` [REVIEWED] — Convention: argument arg C minus {0} -> (-pi,pi] (3.2)
* `eq:3.4` [REVIEWED] — Step set I = {(1,-1)} union {(-x,y): x,y in Z_{>=0}} (3.4)
* `eq:6.39` [REVIEWED] — Exponential moment bound E[e^{-lambda Z_1}]<=e^{C lambda^alpha} for lambda in (0,1] (6.39)
* `eq:A.1` [REVIEWED] — Definition of Q and eps for a Z-valued law with an exponential moment of the negative part
* `ex:1.4.baxter#weights` [REVIEWED] — The uniform bipolar-oriented maps (Baxter permutations) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.kangulation#weights` [REVIEWED] — The bipolar-oriented k-angulations (k >= 3) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.poset_edges#q` [REVIEWED] — Existence and uniqueness of the parameter q for the plane bipolar posets counted by edges family
* `ex:1.4.poset_vertices#weights` [REVIEWED] — The plane bipolar posets counted by vertices and plane permutations weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.schnyder#weights` [REVIEWED] — The Schnyder-wood decorated maps (1.24) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.strong_baxter#q` [REVIEWED] — Existence and uniqueness of the parameter q for the strong Baxter permutations family
* `ex:1.4.triangulation#weights` [REVIEWED] — The uniform bipolar-oriented triangulations weights satisfy (1.1) and (1.3)-(1.5)
* `ext:abr01-thm2.4-cor2.5` [REVIEWED] — ABR01 Theorem 2.4 and Corollary 2.5: interior derivative estimates for harmonic functions
* `ext:abr01-thm9.17` [REVIEWED] — ABR01 Theorem 9.17: Laurent-type expansion of harmonic functions on an annulus
* `ext:bd94-conditioning` [REVIEWED] — [BD94]: random walk conditioned to stay non-negative
* `ext:bgt87-cor8.1.7` [REVIEWED] — BGT87 Corollary 8.1.7: Tauberian theorem for Laplace transforms
* `ext:bgt87-thm8.1.6` [REVIEWED] — BGT87 Theorem 8.1.6: Tauberian theorem for Laplace transforms with 1+nu expansion
* `ext:bgw26a-cor2.6` [REVIEWED] — [BGW26a, Corollary 2.6]: law of the KMSW image of the conditioned walk (J = I case of Lemma 3.5, part 2)
* `ext:bgw26a-def3.1` [REVIEWED] — [BGW26a, Definition 3.1]: the quadrant map (M-hat, lambda-hat_0)
* `ext:bgw26a-lem2.13` [REVIEWED] — [BGW26a, Lemma 2.13]: M_{n,inf} is the submap explored by KMSW after time n
* `ext:bgw26a-lem2.14` [REVIEWED] — BGW26a Lemma 2.14: reflection symmetry of the infinite weighted map
* `ext:bgw26a-lem2.15` [REVIEWED] — BGW26a Lemma 2.15: coalescence of leftmost/rightmost directed paths
* `ext:bgw26a-lem2.18` [REVIEWED] — [BGW26a, Lemma 2.18]: law of the KMSW image of the walk conditioned on E(r)
* `ext:bgw26a-lem2.7` [REVIEWED] — BGW26a Lemma 2.7: KMSW boundary-length formulas
* `ext:bgw26a-lem2.7.1` [REVIEWED] — [BGW26a, Lemma 2.7(1)]: boundary lengths of KMSW maps from a walk
* `ext:bgw26a-lem2.8` [REVIEWED] — BGW26a Lemma 2.8: active edges sharing an endpoint
* `ext:bgw26a-lem3.10` [REVIEWED] — [BGW26a, Lemma 3.10] ([CC08, Lemma 4.1])
* `ext:bgw26a-lem3.11` [REVIEWED] — [BGW26a, Lemma 3.11]: scaling limit of the conditioned walk
* `ext:bgw26a-lem3.9` [REVIEWED] — [BGW26a, Lemma 3.9]: asymptotic linearity of the renewal function U
* `ext:bgw26a-lem4.13` [REVIEWED] — [BGW26a, Lemma 4.13]: law of the conditioned walk
* `ext:bgw26a-lem4.2` [REVIEWED] — [BGW26a, Lemma 4.2]: vertices of M_{0,inf} reachable from x_0
* `ext:bgw26a-lem4.3` [REVIEWED] — [BGW26a, Lemma 4.3]: stopping-time characterization of tau_k
* `ext:bgw26a-lem4.4` [REVIEWED] — [BGW26a, Lemma 4.4] ([BG25, Lemma 5.4]): coalescing q-most XDP geodesics
* `ext:bgw26a-lem4.5` [REVIEWED] — [BGW26a, Lemma 4.5] ([BG25, Lemma 5.5]): independence of the two sides of the q-most XDP geodesic from x_k in M_{0,inf}
* `ext:bgw26a-prop1.8` [REVIEWED] — [BGW26a, Proposition 1.8]: the Busemann function Y along the leftmost directed path beta_0^V (and Y_{-1} along beta_{-1}^V) exists and has properties (i)-(v)
* `ext:bgw26a-prop2.11` [REVIEWED] — [BGW26a, Proposition 2.11]: local limit and KMSW encoding by an iid walk
* `ext:bgw26a-prop3.3` [REVIEWED] — [BGW26a, Proposition 3.3]: infinitely many cut vertices of the quadrant map
* `ext:bgw26a-prop3.7` [REVIEWED] — [BGW26a, Proposition 3.7]: independence of the two sides of the leftmost XDP geodesic in the quadrant map
* `ext:bgw26a-prop4.1` [REVIEWED] — [BGW26a, Proposition 4.1]: M_{n,inf} and the quadrant map
* `ext:bgw26a-rem2.12` [REVIEWED] — [BGW26a, Remark 2.12]: boundary vertices of M_{n,inf} may have no outgoing edge
* `ext:bgw26a-sec3.1` [REVIEWED] — [BGW26a, Section 3.1]: the conditioned walk as a Doob h-transform by U
* `ext:bgw26a-thm1.6` [REVIEWED] — [BGW26a, Theorem 1.6]: existence (and uniqueness) of the Busemann function X along {x_k}
* `ext:bgw26a-thm1.7` [REVIEWED] — [BGW26a, Theorem 1.7]: properties (i)-(iv) of the Busemann function X
* `ext:bgw26a-thm2.5` [REVIEWED] — [BGW26a, Theorem 2.5]: KMSW bijection (J = I case of Lemma 3.5, part 1)
* `ext:chu01-thm8.4.7` [REVIEWED] — [Chu01, Theorem 8.4.7]: integrability of the overshoot at the first strict descending ladder time
* `ext:dl01-bennett` [REVIEWED] — Bennett's inequality [DL01, Exercise 2.2 in Section 2.6]
* `ext:dlqg1-tauberian` [REVIEWED] — DLQG1 Laplace-Tauberian chain (AUTO-3 route for Lemma 5.9 / 6.11)
* `ext:dur19-thm3.3.18` [REVIEWED] — Durrett [Dur19, Theorem 3.3.18]: expansion of a characteristic function with finite mean
* `ext:fel71-example-c-p447` [REVIEWED] — Feller vol. II, Example (c) page 447: Tauberian result for Laplace transforms
* `ext:fel71-xii.7-thm1a` [REVIEWED] — Feller vol. II, XII.7 Theorem 1a: first ladder epoch tail
* `ext:fel71-xviii.5-thm1` [REVIEWED] — Feller vol. II, XVIII.5 Theorem 1: domain-of-attraction criterion
* `ext:kmsw19-sec1.2` [REVIEWED] — [KMSW19, Section 1.2]: cyclic structure of edges at a vertex of a bipolar-oriented map
* `ext:kmsw19-thm2` [REVIEWED] — [KMSW19, Theorem 2]: the KMSW bijection
* `ext:sch14-prop1.21` [REVIEWED] — Schlag Prop. 1.21: holomorphic logarithm of a non-vanishing holomorphic function on a disc
* `ext:standard-cauchy-riemann` [REVIEWED] — Cauchy-Riemann equations for holomorphic functions
* `ext:standard-continuous-mapping-theorem` [REVIEWED] — Continuous mapping theorem
* `ext:standard-dominated-convergence` [REVIEWED] — Dominated convergence theorem
* `ext:standard-donsker` [REVIEWED] — Donsker invariance principle
* `ext:standard-doob-maximal-inequality` [REVIEWED] — Doob's maximal inequality (L^2 / Kolmogorov form)
* `ext:standard-fatou` [REVIEWED] — Fatou's lemma
* `ext:standard-jensen` [REVIEWED] — Jensen's inequality
* `ext:standard-levy-regularity-spectrally-positive` [REVIEWED] — Regularity of 0 for spectrally positive stable Levy processes of unbounded variation
* `ext:standard-minimum-principle-harmonic` [REVIEWED] — Minimum principle for harmonic functions
* `ext:standard-optional-stopping` [REVIEWED] — Optional stopping theorem (bounded stopping time)
* `ext:standard-poisson-halfplane` [REVIEWED] — Poisson integral on the upper half-plane for bounded continuous data
* `ext:standard-portmanteau` [REVIEWED] — Portmanteau theorem
* `ext:standard-schwarz-reflection-harmonic` [REVIEWED] — Schwarz reflection principle for harmonic functions
* `ext:standard-skipfree-first-passage` [REVIEWED] — Kemperman hitting-time theorem for downward skip-free random walks
* `ext:standard-skorokhod-continuous-mapping` [REVIEWED] — Continuous mapping theorem (Skorokhod-type topology)
* `ext:standard-slln` [REVIEWED] — Strong law of large numbers (including random walks with infinite positive mean bounded below)
* `ext:standard-slutsky` [REVIEWED] — Slutsky lemma
* `ext:standard-stable-domain-scale` [REVIEWED] — Stable-domain scale estimate: for iid centered integer increments with regularly varying upper tail of index alpha in (1,2), P(min_{n<=k} S_n <= -a k^{1/alpha}) -> 1 as a -> 0 uniformly, k -> infinity (Gnedenko-Kolmogorov / Skorokhod FCLT; Feller XVII.5)
* `ext:standard-stable-law-scaling-tail` [REVIEWED] — Strict stable laws: scaling of iid sums and tail bound
* `ext:standard-strong-markov` [REVIEWED] — Strong Markov property of a random walk (at a stopping time)
* `ext:standard-taylor-integral-remainder` [REVIEWED] — Taylor formula with integral remainder
* `ext:standard-union-bound` [REVIEWED] — Union bound (finite subadditivity of probability)
* `ext:standard-weierstrass-holomorphic-limits` [REVIEWED] — Weierstrass theorem on locally uniform limits of holomorphic functions
* `ext:whi02-thm4.5.1-4.5.3` [REVIEWED] — [Whi02, Theorems 4.5.1-4.5.3]: heavy-tailed functional central limit theorem
* `lem:5.9#step-laplace-to-pgf-adapter` [PROPOSED] — Adapter from the Laplace expansion of an integer law to the pgf-defect form (substitution r=e^{-y}, 1-r = 1-e^{-y} ~ y)
* `lem:6.12#reduction` [REVIEWED] — Trivial cases and large-parameter reduction (t^alpha/m large, theta t>=1)
* `lem:A.6#sin-bound` [REVIEWED] — sin(kt) <= k sin(t) on (0,pi) for integers k>=1

### Assumption boundary leaves

* `asm:weights` [REVIEWED] — Standing weights Omega with (1.1) and (1.3)-(1.5)
* `asm:weights0` [REVIEWED] — Standing weights Omega^0 of Section 1.5 (gamma = 0)

### External boundary leaves

* `ext:abr01-thm2.4-cor2.5` [REVIEWED] — ABR01 Theorem 2.4 and Corollary 2.5: interior derivative estimates for harmonic functions
* `ext:abr01-thm9.17` [REVIEWED] — ABR01 Theorem 9.17: Laurent-type expansion of harmonic functions on an annulus
* `ext:bd94-conditioning` [REVIEWED] — [BD94]: random walk conditioned to stay non-negative
* `ext:bgt87-cor8.1.7` [REVIEWED] — BGT87 Corollary 8.1.7: Tauberian theorem for Laplace transforms
* `ext:bgt87-thm8.1.6` [REVIEWED] — BGT87 Theorem 8.1.6: Tauberian theorem for Laplace transforms with 1+nu expansion
* `ext:bgw26a-cor2.6` [REVIEWED] — [BGW26a, Corollary 2.6]: law of the KMSW image of the conditioned walk (J = I case of Lemma 3.5, part 2)
* `ext:bgw26a-def3.1` [REVIEWED] — [BGW26a, Definition 3.1]: the quadrant map (M-hat, lambda-hat_0)
* `ext:bgw26a-lem2.13` [REVIEWED] — [BGW26a, Lemma 2.13]: M_{n,inf} is the submap explored by KMSW after time n
* `ext:bgw26a-lem2.14` [REVIEWED] — BGW26a Lemma 2.14: reflection symmetry of the infinite weighted map
* `ext:bgw26a-lem2.15` [REVIEWED] — BGW26a Lemma 2.15: coalescence of leftmost/rightmost directed paths
* `ext:bgw26a-lem2.18` [REVIEWED] — [BGW26a, Lemma 2.18]: law of the KMSW image of the walk conditioned on E(r)
* `ext:bgw26a-lem2.7` [REVIEWED] — BGW26a Lemma 2.7: KMSW boundary-length formulas
* `ext:bgw26a-lem2.7.1` [REVIEWED] — [BGW26a, Lemma 2.7(1)]: boundary lengths of KMSW maps from a walk
* `ext:bgw26a-lem2.8` [REVIEWED] — BGW26a Lemma 2.8: active edges sharing an endpoint
* `ext:bgw26a-lem3.10` [REVIEWED] — [BGW26a, Lemma 3.10] ([CC08, Lemma 4.1])
* `ext:bgw26a-lem3.11` [REVIEWED] — [BGW26a, Lemma 3.11]: scaling limit of the conditioned walk
* `ext:bgw26a-lem3.9` [REVIEWED] — [BGW26a, Lemma 3.9]: asymptotic linearity of the renewal function U
* `ext:bgw26a-lem4.13` [REVIEWED] — [BGW26a, Lemma 4.13]: law of the conditioned walk
* `ext:bgw26a-lem4.2` [REVIEWED] — [BGW26a, Lemma 4.2]: vertices of M_{0,inf} reachable from x_0
* `ext:bgw26a-lem4.3` [REVIEWED] — [BGW26a, Lemma 4.3]: stopping-time characterization of tau_k
* `ext:bgw26a-lem4.4` [REVIEWED] — [BGW26a, Lemma 4.4] ([BG25, Lemma 5.4]): coalescing q-most XDP geodesics
* `ext:bgw26a-lem4.5` [REVIEWED] — [BGW26a, Lemma 4.5] ([BG25, Lemma 5.5]): independence of the two sides of the q-most XDP geodesic from x_k in M_{0,inf}
* `ext:bgw26a-prop1.8` [REVIEWED] — [BGW26a, Proposition 1.8]: the Busemann function Y along the leftmost directed path beta_0^V (and Y_{-1} along beta_{-1}^V) exists and has properties (i)-(v)
* `ext:bgw26a-prop2.11` [REVIEWED] — [BGW26a, Proposition 2.11]: local limit and KMSW encoding by an iid walk
* `ext:bgw26a-prop3.3` [REVIEWED] — [BGW26a, Proposition 3.3]: infinitely many cut vertices of the quadrant map
* `ext:bgw26a-prop3.7` [REVIEWED] — [BGW26a, Proposition 3.7]: independence of the two sides of the leftmost XDP geodesic in the quadrant map
* `ext:bgw26a-prop4.1` [REVIEWED] — [BGW26a, Proposition 4.1]: M_{n,inf} and the quadrant map
* `ext:bgw26a-rem2.12` [REVIEWED] — [BGW26a, Remark 2.12]: boundary vertices of M_{n,inf} may have no outgoing edge
* `ext:bgw26a-sec3.1` [REVIEWED] — [BGW26a, Section 3.1]: the conditioned walk as a Doob h-transform by U
* `ext:bgw26a-thm1.6` [REVIEWED] — [BGW26a, Theorem 1.6]: existence (and uniqueness) of the Busemann function X along {x_k}
* `ext:bgw26a-thm1.7` [REVIEWED] — [BGW26a, Theorem 1.7]: properties (i)-(iv) of the Busemann function X
* `ext:bgw26a-thm2.5` [REVIEWED] — [BGW26a, Theorem 2.5]: KMSW bijection (J = I case of Lemma 3.5, part 1)
* `ext:chu01-thm8.4.7` [REVIEWED] — [Chu01, Theorem 8.4.7]: integrability of the overshoot at the first strict descending ladder time
* `ext:dl01-bennett` [REVIEWED] — Bennett's inequality [DL01, Exercise 2.2 in Section 2.6]
* `ext:dlqg1-tauberian` [REVIEWED] — DLQG1 Laplace-Tauberian chain (AUTO-3 route for Lemma 5.9 / 6.11)
* `ext:dur19-thm3.3.18` [REVIEWED] — Durrett [Dur19, Theorem 3.3.18]: expansion of a characteristic function with finite mean
* `ext:fel71-example-c-p447` [REVIEWED] — Feller vol. II, Example (c) page 447: Tauberian result for Laplace transforms
* `ext:fel71-xii.7-thm1a` [REVIEWED] — Feller vol. II, XII.7 Theorem 1a: first ladder epoch tail
* `ext:fel71-xviii.5-thm1` [REVIEWED] — Feller vol. II, XVIII.5 Theorem 1: domain-of-attraction criterion
* `ext:kmsw19-sec1.2` [REVIEWED] — [KMSW19, Section 1.2]: cyclic structure of edges at a vertex of a bipolar-oriented map
* `ext:kmsw19-thm2` [REVIEWED] — [KMSW19, Theorem 2]: the KMSW bijection
* `ext:sch14-prop1.21` [REVIEWED] — Schlag Prop. 1.21: holomorphic logarithm of a non-vanishing holomorphic function on a disc
* `ext:standard-cauchy-riemann` [REVIEWED] — Cauchy-Riemann equations for holomorphic functions
* `ext:standard-continuous-mapping-theorem` [REVIEWED] — Continuous mapping theorem
* `ext:standard-dominated-convergence` [REVIEWED] — Dominated convergence theorem
* `ext:standard-donsker` [REVIEWED] — Donsker invariance principle
* `ext:standard-doob-maximal-inequality` [REVIEWED] — Doob's maximal inequality (L^2 / Kolmogorov form)
* `ext:standard-fatou` [REVIEWED] — Fatou's lemma
* `ext:standard-jensen` [REVIEWED] — Jensen's inequality
* `ext:standard-levy-regularity-spectrally-positive` [REVIEWED] — Regularity of 0 for spectrally positive stable Levy processes of unbounded variation
* `ext:standard-minimum-principle-harmonic` [REVIEWED] — Minimum principle for harmonic functions
* `ext:standard-optional-stopping` [REVIEWED] — Optional stopping theorem (bounded stopping time)
* `ext:standard-poisson-halfplane` [REVIEWED] — Poisson integral on the upper half-plane for bounded continuous data
* `ext:standard-portmanteau` [REVIEWED] — Portmanteau theorem
* `ext:standard-schwarz-reflection-harmonic` [REVIEWED] — Schwarz reflection principle for harmonic functions
* `ext:standard-skipfree-first-passage` [REVIEWED] — Kemperman hitting-time theorem for downward skip-free random walks
* `ext:standard-skorokhod-continuous-mapping` [REVIEWED] — Continuous mapping theorem (Skorokhod-type topology)
* `ext:standard-slln` [REVIEWED] — Strong law of large numbers (including random walks with infinite positive mean bounded below)
* `ext:standard-slutsky` [REVIEWED] — Slutsky lemma
* `ext:standard-stable-domain-scale` [REVIEWED] — Stable-domain scale estimate: for iid centered integer increments with regularly varying upper tail of index alpha in (1,2), P(min_{n<=k} S_n <= -a k^{1/alpha}) -> 1 as a -> 0 uniformly, k -> infinity (Gnedenko-Kolmogorov / Skorokhod FCLT; Feller XVII.5)
* `ext:standard-stable-law-scaling-tail` [REVIEWED] — Strict stable laws: scaling of iid sums and tail bound
* `ext:standard-strong-markov` [REVIEWED] — Strong Markov property of a random walk (at a stopping time)
* `ext:standard-taylor-integral-remainder` [REVIEWED] — Taylor formula with integral remainder
* `ext:standard-union-bound` [REVIEWED] — Union bound (finite subadditivity of probability)
* `ext:standard-weierstrass-holomorphic-limits` [REVIEWED] — Weierstrass theorem on locally uniform limits of holomorphic functions
* `ext:whi02-thm4.5.1-4.5.3` [REVIEWED] — [Whi02, Theorems 4.5.1-4.5.3]: heavy-tailed functional central limit theorem

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `bg25:eq7.37` [REVIEWED] — (7.37): tau_r = S^_{tau^_r^R} (the time at which x_r becomes an initial vertex in Z equals the S-time of tau^_r^R)
* `bg25:lem7.1#boundary-segment` [REVIEWED] — (7.2): x_{-k} and z lie on the right boundary of M_{tau_{-k},inf}; the boundary segment between them is a directed path in M_{0,inf}; hence LDP(z,w) <= LDP(x_{-k},w)
* `bg25:lem7.1#exit-vertex` [REVIEWED] — Exit vertex z: T smallest time with P_{x_{-l}}(T+1) not in M_{0,tau_{-k}}; z initial vertex of P(T+1); P|[0,T] is a directed path in M_{0,tau_{-k}} from x_{-l} to z of length LDP(x_{-l},z)
* `bg25:lem7.11#CS-estimate` [REVIEWED] — MODIFIED Step 3: P[G^_r^c | Z^|[0,t]] <= (1 + C-prime r^2/(l+1)^2)^{1/2} eps^{1/2} on {L^(t) = l}, using the linearity of U
* `bg25:lem7.11#reduction` [REVIEWED] — Step 1: G_r, G^_r; if G^_r occurs then M^(r) contains a directed path of length >= A^{-1} r^{2/d_L}, hence (7.40); reduction to large r
* `bg25:lem7.13#step1-planar-crossing` [REVIEWED] — Step 1 conclusion (7.53): with probability tending to 1 there is y in J_r with SDP_{M^(r)}(x_0,y) <= A r^{2/d_S} (the path P must intersect J_r by planarity)
* `bg25:lem7.13#step2-planarity-meet` [REVIEWED] — By planarity any two directed paths in M^(r) from x_0 to y and from yprime to x_r have a vertex in common
* `bg25:lem7.13#step2-reversal-law` [REVIEWED] — Reversing all edge orientations of (M^(r), zprime^(r)) and applying an orientation-reversing homeomorphism gives a pair with the law of (M^(r), z^(r))
* `bg25:lem7.2#iid-tail` [REVIEWED] — Increments X(-k+1) - X(-k), k >= 1, are iid and P[X(-k+1)-X(-k) >= A^{-1} n^{1/d_L}] >= c_1 A^{d_L/2} n^{-1/2} for all k >= 1
* `bg25:lem7.2#tau-hit` [REVIEWED] — (7.8): P[tau_{-(floor(A^{-d_L/2+eps} n^{1/2}) + 1)} <= n] >= 1 - c_4 A^{-d_L/2+eps}
* `bg25:lem7.3#stable-domination` [REVIEWED] — Increments X(l) - X(l-1) are independent and abs(X(l) - X(l-1)) is stochastically dominated by a positive d_L/2-stable variable plus a constant C >= 1 (uniform in l); couple X with iid stable Y_l
* `bg25:lem7.4#step3-join` [REVIEWED] — Step 3: if x,y in V(M_{0,n}) are joined by a directed path in M_{0,n}, some live boundary vertex x_l, l in [-sigma_0^L, sigma_0^R], is joined to x by a directed path in M_{0,n}, and y is joined to some x^n_k, k in [-sigma_n^L, sigma_n^R]
* `bg25:lem7.5#concat` [REVIEWED] — (7.20): SDP(x_l,w) <= SDP(x_k,w) + SDP(x_l,x_k); a directed path from x_l to x_k exists (a segment of the right boundary of M_{0,inf})
* `bg25:lem7.6#regularity` [REVIEWED] — (7.21): for each delta there are A and k_* with P[exists r in [0,k]: X(r) <= -A^{-1/2} k^{2/d_S}] >= 1 - delta/2 for k >= k_*
* `bg25:lem7.6#tau-ceil` [REVIEWED] — (7.22): P[tau_{ceil(A^{-1/2} n^{1/2})} <= n] >= 1 - delta/2 for n large
* `bg25:lem7.7` [REVIEWED] — [BG25, Lemma 7.7] adapted: max_{l in [-k,k]} abs(X(l)) <= A k^{2/d_S} with probability tending to 1 as A -> infinity, uniformly in k
* `bg25:lem7.8#step3-geodesic` [REVIEWED] — Step 3: leftmost SDP geodesic P_x from a live lower-boundary vertex x to infinity in M_{0,inf}; exit time T and exit vertex z on the upper boundary of M_{0,n}; the suffix from z is a leftmost SDP geodesic of M_{n,inf} and stays in M_{n,inf}
* `bg25:lem7.8#step3-w` [REVIEWED] — Choice of w on the suffix beyond z so that both identities (7.28) hold (coalescence in each map, Thm 1.4)
* `bg25:lem7.9#marginal-RN` [REVIEWED] — MODIFIED: law of Z^ restricted to [0,tau^_r^R] = law of Z restricted to [0,tau_r] weighted by U(L(tau_r)) 1{L(j) >= 0 for all j in [0,tau_r]}
* `bg25:lem7.9#persistent-min` [REVIEWED] — (7.36): the index of the last left-boundary vertex of M^(r) that stays in M^_{0,inf} is l^_r = min{L^(j) : j >= tau^_r^R}
* `bg25:lem7.9#sizes` [REVIEWED] — (7.35)/(7.12): A^{-1} r^2 <= tau^_r^R <= A r^2 with probability tending to 1 uniformly in r, hence A^{-1}r^2 <= #E(M^(r)) <= A r^2
* `cor:1.13#dual-weights` [REVIEWED] — The dual weight system (omega~_{a,b}) = (omega_{b,a}) satisfies (1.3)-(1.5) and has the same universal parameters gamma and rho (hence the same d_L, d_S)
* `cor:1.13#levy-regular` [REVIEWED] — Regularity of the limit: the d_S/2-stable Levy process X restricted to [0,inf) with only upward jumps and unbounded variation has probability zero to stay positive during any positive-length interval
* `cor:1.13#reversed-encoding` [REVIEWED] — The edge-reversed map M~_{0,n} is encoded via KMSW by (R(n-.) - R(n), L(n-.) - L(n)) on [0,n] (by Definition 3.3 and an induction)
* `cor:1.13#skipfree-first-passage` [PROPOSED] — First passage of the downward skip-free centered walk X|[0,inf) to -a k^{2/d_S} happens before time k with probability >= 1 - delta/2, for k >= k_*
* `def:1.10.wd#positivity` [REVIEWED] — C~_r > 0 (footnotes 9 and 24: some map in M_r has positive weight)
* `def:4.1#X-busemann-along` [REVIEWED] — X is the Busemann function along {x_k} and X restricted to Z>=0 along the vertices of lambda_0 and beta_0^R
* `def:7.2#positive` [REVIEWED] — C_r > 0 (footnote 24: some map in M_r has positive weight)
* `eq:1.10#gamma-exists` [REVIEWED] — Existence and uniqueness of gamma in (0,sqrt 2) with rho = -cos(gamma^2 pi/4)
* `eq:1.25#walk-structure` [REVIEWED] — Z^0 is a pair of centered random walks with L^0 = -R^0 and sigma_{L^0} > 0
* `eq:1.7#sigma-pos` [REVIEWED] — 0 < sigma_L, sigma_R < infinity
* `eq:1.9#rho-range` [REVIEWED] — Cov(L,R) = rho sigma_L sigma_R with rho in (-1,0) (uses (1.5))
* `eq:4.10` [REVIEWED] — Measurability (4.10): (M_I,M_II) in sigma(Z|[0,tau]) and (M_III,M_IV,M_V) in sigma(shifted walk, J)
* `eq:4.18` [REVIEWED] — On E-tilde^0_ij and first step (1,-1): X(1)-Y(1) = X^1(0)-X^1(-1)-Y^1_{-1}(1), split into three Busemann increments (4.18)
* `eq:4.21` [REVIEWED] — Case 2 (first step (0,j)): P(X(1)-Y(1)=k given first step (0,j)) = P(X^1(j+1)-Y^1(1)=k) (4.21)
* `eq:4.22` [REVIEWED] — Case 3 (first step (-i,j), i>=1): x_1 = y_1, so X(1)-Y(1) = 0 (4.22)
* `ex:1.4.baxter#gamma` [REVIEWED] — Parameter gamma of the uniform bipolar-oriented maps (Baxter permutations) family
* `ex:1.4.baxter#nu` [REVIEWED] — Step law nu of the uniform bipolar-oriented maps (Baxter permutations) family
* `ex:1.4.baxter#rho` [REVIEWED] — Correlation rho of the uniform bipolar-oriented maps (Baxter permutations) family
* `ex:1.4.baxter#weights` [REVIEWED] — The uniform bipolar-oriented maps (Baxter permutations) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.kangulation#gamma` [REVIEWED] — Parameter gamma of the bipolar-oriented k-angulations (k >= 3) family
* `ex:1.4.kangulation#nu` [REVIEWED] — Step law nu of the bipolar-oriented k-angulations (k >= 3) family
* `ex:1.4.kangulation#rho` [REVIEWED] — Correlation rho of the bipolar-oriented k-angulations (k >= 3) family
* `ex:1.4.kangulation#weights` [REVIEWED] — The bipolar-oriented k-angulations (k >= 3) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.poset_edges#gamma` [REVIEWED] — Parameter gamma of the plane bipolar posets counted by edges family
* `ex:1.4.poset_edges#nu` [REVIEWED] — Step law nu of the plane bipolar posets counted by edges family
* `ex:1.4.poset_edges#q` [REVIEWED] — Existence and uniqueness of the parameter q for the plane bipolar posets counted by edges family
* `ex:1.4.poset_edges#rho` [REVIEWED] — Correlation rho of the plane bipolar posets counted by edges family
* `ex:1.4.poset_edges#weights` [REVIEWED] — The plane bipolar posets counted by edges weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.poset_vertices#gamma` [REVIEWED] — Parameter gamma of the plane bipolar posets counted by vertices and plane permutations family
* `ex:1.4.poset_vertices#nu` [REVIEWED] — Step law nu of the plane bipolar posets counted by vertices and plane permutations family
* `ex:1.4.poset_vertices#rho` [REVIEWED] — Correlation rho of the plane bipolar posets counted by vertices and plane permutations family
* `ex:1.4.poset_vertices#weights` [REVIEWED] — The plane bipolar posets counted by vertices and plane permutations weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.schnyder#gamma` [REVIEWED] — Parameter gamma of the Schnyder-wood decorated maps (1.24) family
* `ex:1.4.schnyder#nu` [REVIEWED] — Step law nu of the Schnyder-wood decorated maps (1.24) family
* `ex:1.4.schnyder#rho` [REVIEWED] — Correlation rho of the Schnyder-wood decorated maps (1.24) family
* `ex:1.4.schnyder#weights` [REVIEWED] — The Schnyder-wood decorated maps (1.24) weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.strong_baxter#gamma` [REVIEWED] — Parameter gamma of the strong Baxter permutations family
* `ex:1.4.strong_baxter#nu` [REVIEWED] — Step law nu of the strong Baxter permutations family
* `ex:1.4.strong_baxter#q` [REVIEWED] — Existence and uniqueness of the parameter q for the strong Baxter permutations family
* `ex:1.4.strong_baxter#rho` [REVIEWED] — Correlation rho of the strong Baxter permutations family
* `ex:1.4.strong_baxter#weights` [REVIEWED] — The strong Baxter permutations weights satisfy (1.1) and (1.3)-(1.5)
* `ex:1.4.triangulation#gamma` [REVIEWED] — Parameter gamma of the uniform bipolar-oriented triangulations family
* `ex:1.4.triangulation#nu` [REVIEWED] — Step law nu of the uniform bipolar-oriented triangulations family
* `ex:1.4.triangulation#rho` [REVIEWED] — Correlation rho of the uniform bipolar-oriented triangulations family
* `ex:1.4.triangulation#weights` [REVIEWED] — The uniform bipolar-oriented triangulations weights satisfy (1.1) and (1.3)-(1.5)
* `lem:3.5#j-bijection` [PROPOSED] — J-restriction of the KMSW bijection
* `lem:3.5#j-law` [PROPOSED] — Law of the KMSW image of the J-conditioned walk
* `lem:5.3#E01prime-description` [REVIEWED] — phi maps leftmost to rightmost paths: E'_{0,1} is the closed region between rightmost paths
* `lem:5.3#mirror-construction` [REVIEWED] — Mirror map M' = phi(M_{-inf,inf}), root edge and region E'_{0,1}
* `lem:5.3#planarity-w` [REVIEWED] — Planarity: P_{x_0} meets beta_1^V at a first point w; segment inside E_{0,1}; w lies between x_0 and z
* `lem:5.3#stage-map` [REVIEWED] — E'_{0,1} = non-missing edges of M'_{s,0} plus edges for the missing upper-right boundary edges
* `lem:5.3#z-endpoint-case` [REVIEWED] — Case: z is an endpoint of an edge of E_{0,1} (claim immediate)
* `lem:5.9#step-laplace-to-pgf-adapter` [PROPOSED] — Adapter from the Laplace expansion of an integer law to the pgf-defect form (substitution r=e^{-y}, 1-r = 1-e^{-y} ~ y)
* `lem:6.1#expansion` [REVIEWED] — Expand (6.3) with the Taylor formula (5.6) at (R,-L) and take expectations
* `lem:6.1#remainder` [REVIEWED] — The remainder is o(a^{2+eta}) in expectation (dominated convergence over atoms of nu)
* `lem:6.11#step-one-plus-nu-glue` [PROPOSED] — Glue from the 1+nu Laplace expansion to the tail asymptotic (T_2, Karamata, monotone density twice)
* `lem:6.3#cut-vertices` [REVIEWED] — Infinitely many cut vertices: X(k)<0 and Y(j)<0 for infinitely many k, j
* `lem:6.3#mean-nonpositive` [REVIEWED] — E[X(1)-X(0)] <= 0 and E[Y(1)-Y(0)] <= 0 (law of large numbers with possibly infinite mean)
* `lem:6.7#boundary-estimate` [REVIEWED] — (6.23): abs(V1(t)), abs(U2(t)) <= C1 (abs(eps)+abs(delta-bar))^eta on (-r0,r0)\{0}
* `lem:8.1#finite-induction` [REVIEWED] — Lemma 8.1 for finite maps: almost surely for every n, any two directed paths in M^0_{0,n} with the same endpoints have the same length (inductive argument on n)
* `lem:8.1#limit` [REVIEWED] — Passage to M^0_{-inf,inf}: sending b -> infinity then a -> -infinity (Remark 3.4); two directed paths use finitely many edges, each non-missing in M^0_{a,b} for |a|,b large
* `lem:8.1#stationarity` [REVIEWED] — By stationarity of the increments of Z^0, M^0_{a,b} has the same law as M^0_{0,b-a}; hence almost surely any two directed paths in M^0_{a,b} with the same endpoints have the same length (all a < b)
* `lem:8.2#completion` [REVIEWED] — The completed map M-bar_{0,n+1} (missing edges made non-missing) is a bipolar-oriented map with source s; there is a directed path from s to every vertex; it embeds as a submap/image in M^0_{-inf,inf}
* `lem:8.2#recursion-reduction` [REVIEWED] — Reduction to the recursion (8.2): diam_L(M^0_{0,n+1}) = max{diam_L(M^0_{0,n}), max_{x in V(M^0_{0,n+1})} LDP(x,y)} with y the terminal vertex of lambda_{n+1}
* `lem:A.6#sin-bound` [REVIEWED] — sin(kt) <= k sin(t) on (0,pi) for integers k>=1
* `prop:2.3#nm-invariance` [REVIEWED] — m-n and T1 are independent of the choice of logarithms (n,m shift together)
* `prop:4.3#case1-Eless` [REVIEWED] — Case 1 on E-tilde^{<0}: x_1 = y_1, hence X(1)-Y(1) = 0
* `prop:4.5#as-finite` [REVIEWED] — Almost sure facts for L: every level l>=1 is hit (tau_l < infinity) and tau < infinity
* `prop:4.5#skip-free` [REVIEWED] — Prop 4.5, Step 4: S_{i-k} = S_0 independent of the level (upward skip-freeness, strong Markov at tau_{i-k})
* `prop:4.6#E-measurable` [REVIEWED] — M-hat_{0,inf} = M_II union M_IV union M_V and E^k_ij is measurable with respect to M-hat prime_{0,inf}
* `prop:4.6#I-measurable` [REVIEWED] — On E^k_ij: I_{x0,y} in sigma(M_II,M_V); I_{y,x-1} and I_{z0,z1} in sigma(M_III,M_IV)
* `prop:4.6#J-index` [REVIEWED] — On E^k_ij the exit index J of beta_0^V from M_{0,tau} equals i+1-k (y_J = y_{i+1-k})
* `prop:4.6#geo-x0` [REVIEWED] — Leftmost infinite XDP geodesic from x_0 lies in M_II union M_V
* `prop:4.6#geo-xm1` [REVIEWED] — Leftmost infinite XDP geodesic from x_{-1}=z_0 lies in M_III union M_IV
* `prop:4.6#geo-z1` [REVIEWED] — Leftmost infinite XDP geodesic from z_1 lies in M_III union M_IV
* `prop:4.6#laws-yz` [REVIEWED] — Conditional law of (I_{y,x-1}, I_{z0,z1}) given E^k_ij is that of (X(j+1)-X(0), Y(0)-Y(1)) for independent copies
* `prop:4.6#route-x-entry-formula` [PROPOSED] — Route X entry formula: A = opt over s of [c_s + X'(j+1+s) - X'(j+1)] with c_s measurable with respect to the walk up to tau
* `prop:4.6#route-x-law-of-A` [PROPOSED] — Route X law of A: Y(J) is a function of the hat-map and 1_E an event of the dual hat-map, so A given E has the law of Y(0) - Y(i+1-k)
* `prop:5.6#U2-growth` [REVIEWED] — U2(z)=o(abs(z)^{-1}) on D^+ via Lemma A.7
* `prop:6.2#bounded` [REVIEWED] — The ratio eps/delta-bar is bounded along sequences t_n -> 0
* `prop:6.2#error-arg-modulus` [REVIEWED] — Error term (6.5), argument (6.6) and modulus (6.7) as t down to 0
* `prop:6.2#limit-roots` [REVIEWED] — Subsequential limits of eps/delta-bar are roots of the quadratic
* `prop:6.2#negative-t` [REVIEWED] — The case t up to 0 by complex conjugation
* `prop:6.2#select-root` [REVIEWED] — eps/delta-bar has a limit lambda in {lambda_+,lambda_-} as t down to 0
* `rem:6.4#arg-ranges` [REVIEWED] — arg(eps(t)) in [0,pi/2] and arg(delta-bar(t)) in [-pi/2,0] for t in (0,pi)
* `sec7#boundary-prefix` [REVIEWED] — Boundary prefix identities: beta_0^{R}(k + sigma_0^R) = beta_n^R(k + sigma_n^R) and the L analog; x_{k+sigma_0^R} = x^n_{k+sigma_n^R}, x_{-k-sigma_0^L} = x^n_{-k-sigma_n^L} (live indexing)
* `sec7#busemann-common-w` [REVIEWED] — A common target w with Busemann identities X(l) = XDP_{M_{0,inf}}(x_l,w) - XDP_{M_{0,inf}}(x_0,w) and X_n(l) = XDP_{M_{n,inf}}(x^n_l,w) - XDP_{M_{n,inf}}(x^n_0,w) for all l in the finite boundary ranges
* `sec7#coupling-hat` [REVIEWED] — Coupling of Z^ and Z via S_m = the m-th time lambda_n lies in M^_{0,inf} ((7.9), (7.10))
* `sec7#hat-source-sink` [REVIEWED] — x_0 and x_r are the source and sink of M^(r); tau^_r^R is the first m for which the initial vertex of lambda^_m is x_r
* `sec7#live-index` [REVIEWED] — Live-vertex indexing: boundary counts sigma and index identities refer to the x_k with outgoing edges
* `sec7#path-stays` [REVIEWED] — (7.16)/(7.29): every directed path in M_{0,inf} from x^n_{sigma_n^R} stays in M_{n,inf}, hence XDP_{M_{n,inf}}(x^n_{sigma_n^R}, w) = XDP_{M_{0,inf}}(x_{sigma_0^R}, w)
* `sec7#tau-lower-tail` [REVIEWED] — Lower-tail estimate P(tau_r <= A^{-1/2} r^2) -> 0 as A -> infinity, uniformly in r (Kolmogorov)
* `sec7#tau-order-n2` [REVIEWED] — tau_{-n} and tau_n are of order n^2 (tightness of tau_{+-n}/n^2, uniformly in n)
* `sec7#tau-uniform-tail` [REVIEWED] — P(tau_{-m} > n) <= C m n^{-1/2} uniformly in m and n (analog of [BG25, (7.8)])
* `thm:1.6#alpha-ranges` [REVIEWED] — Tail exponents alpha_L = d_L/2 in (1/2,1) and alpha_S = d_S/2 in (1,3/2)
* `thm:1.6#glue.ldp` [REVIEWED] — Gluing and reversal of the two limiting halves in the local Skorokhod topology (LDP)
* `thm:1.6#glue.sdp` [REVIEWED] — Gluing and reversal of the two limiting halves in the local Skorokhod topology (SDP)
* `thm:1.6#halves-independent` [REVIEWED] — The two halves X restricted to [0,inf) and X(-.) restricted to [0,inf) are asymptotically independent
* `thm:1.9.va#step4-moments-AB` [REVIEWED] — E[A]=sigma_L^2/(2 nu(1,-1)) and E[B]=-rho sigma_L sigma_R/nu(1,-1)
* `thm:1.9.vb#step3-uniform-bound` [REVIEWED] — Step 3: uniform bound k^{d_S/2}P(X(0)-X(-1)>k | A,B)<=C(A+B) via Lemma 6.12
<!-- END PROOF DEPGRAPH GENERATED -->
