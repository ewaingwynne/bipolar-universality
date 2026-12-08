# Slice A packet (extractor-A/sonnet)

Slice A: paper.txt L104-L1552 plus Appendix B L5734-L5764 (Sections 1-3).

## Nodes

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-global-4/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-global-4/sonnet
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


## Coverage

ITEM: inv:heading:L107
KIND: heading
SOURCE: source/paper.txt#heading_L107@L107-L107
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L110:Mie13
KIND: citation
SOURCE: source/paper.txt#cite_L110_Mie13@L110-L110
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L118:LP08
KIND: citation
SOURCE: source/paper.txt#cite_L118_LP08@L118-L118
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L120:BJM14
KIND: citation
SOURCE: source/paper.txt#cite_L120_BJM14@L120-L120
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L128:DG20
KIND: citation
SOURCE: source/paper.txt#cite_L128_DG20@L128-L128
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L128:GP22
KIND: citation
SOURCE: source/paper.txt#cite_L128_GP22@L128-L128
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L132:MS20
KIND: citation
SOURCE: source/paper.txt#cite_L132_MS20@L132-L132
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L137:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L137_BG25@L137-L137
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.1
KIND: definition
SOURCE: source/paper.txt#definition_1.1@L140-L140
DISPOSITION: NODE def:1.1
REASON: Definition 1.1 is the node def:1.1 (directed planar map, acyclic and bipolar orientation)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet

ITEM: inv:definition:1.2
KIND: definition
SOURCE: source/paper.txt#definition_1.2@L150-L150
DISPOSITION: NODE def:1.2
REASON: Definition 1.2 is the node def:1.2 (LDP, SDP, XDP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet

ITEM: inv:cite:L163:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L163_BG25@L163-L163
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L164:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L164_KMSW19@L164-L164
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L175:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L175_BG25@L175-L175
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L183:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L183_BG25@L183-L183
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L185:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L185_BG25@L185-L185
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L185:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L185_BGW26a@L185-L185
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L189:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L189_BG25@L189-L189
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1 opening overview (exposition; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L200
KIND: heading
SOURCE: source/paper.txt#heading_L200@L200-L200
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.3
KIND: definition
SOURCE: source/paper.txt#definition_1_3@L210-L210
DISPOSITION: NODE def:1.3
REASON: Definition 1.3 is the node def:1.3 (with (1.1), (1.2))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.1
KIND: display
SOURCE: source/paper.txt#eq_1_1@L218-L218
DISPOSITION: NODE def:1.3, asm:weights
REASON: (1.1) nonnegativity of the weights: part of Def 1.3 and of the standing assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.2
KIND: display
SOURCE: source/paper.txt#eq_1_2@L227-L227
DISPOSITION: NODE def:1.3
REASON: (1.2) is the law of M_n in Definition 1.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.3
KIND: display
SOURCE: source/paper.txt#eq_1_3@L235-L235
DISPOSITION: NODE asm:weights
REASON: (1.3) is part of the standing assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.4
KIND: display
SOURCE: source/paper.txt#eq_1_4@L241-L241
DISPOSITION: NODE asm:weights
REASON: (1.4) is part of the standing assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.5
KIND: display
SOURCE: source/paper.txt#eq_1_5@L248-L248
DISPOSITION: NODE asm:weights
REASON: (1.5) is part of the standing assumption
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.6
KIND: display
SOURCE: source/paper.txt#eq_1_6@L261-L261
DISPOSITION: NODE eq:1.6
REASON: step law nu
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.7
KIND: display
SOURCE: source/paper.txt#eq_1_7@L269-L269
DISPOSITION: NODE eq:1.7, eq:1.7#centered, eq:1.7#sigma-pos
REASON: (1.7): display node plus its two derivation steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.8
KIND: display
SOURCE: source/paper.txt#eq_1_8@L272-L272
DISPOSITION: NODE eq:1.8
REASON: (2+eta)-moments of the marginals
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.9
KIND: display
SOURCE: source/paper.txt#eq_1_9@L275-L275
DISPOSITION: NODE eq:1.9, eq:1.9#rho-range
REASON: (1.9): display node plus the range step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L277:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L277_KMSW19@L277-L277
DISPOSITION: EXCLUDED
REASON: footnote 2 (conditions for non-emptiness of M_{n,l,r}); footnote, not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L277:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L277_BGW26a@L277-L277
DISPOSITION: EXCLUDED
REASON: footnote 2 (conditions for non-emptiness of M_{n,l,r}, [BGW26a, Lemma A.1]); footnote, not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.10
KIND: display
SOURCE: source/paper.txt#eq_1_10@L287-L287
DISPOSITION: NODE def:rhoOfGamma, def:gammaOf, eq:1.10#gamma-exists
REASON: (1.10) is the relation rho(gamma) (def:rhoOfGamma), the parameter gamma (def:gammaOf) and the existence-uniqueness step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L290:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L290_KMSW19@L290-L290
DISPOSITION: EXCLUDED
REASON: attribution of the KMSW bijection; the cited bijection is the leaf ext:kmsw19-thm2 (L1526)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L292:DMS21
KIND: citation
SOURCE: source/paper.txt#cite_L292_DMS21@L292-L292
DISPOSITION: EXCLUDED
REASON: heuristic LQG universality discussion (L292-297)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L294:GHS20
KIND: citation
SOURCE: source/paper.txt#cite_L294_GHS20@L294-L294
DISPOSITION: EXCLUDED
REASON: heuristic LQG universality discussion (L292-297)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L300:BS01
KIND: citation
SOURCE: source/paper.txt#cite_L300_BS01@L300-L300
DISPOSITION: EXCLUDED
REASON: attribution of Benjamini-Schramm convergence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L302:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L302_BGW26a@L302-L302
DISPOSITION: NODE ext:bgw26a-prop2.11
REASON: [BGW26a, Prop 2.11]: leaf used for the infinite map as local limit and KMSW encoding
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L303:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L303_BG25@L303-L303
DISPOSITION: EXCLUDED
REASON: attribution: definitions parallel to [BG25, Section 1.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L304:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L304_KMSW19@L304-L304
DISPOSITION: NODE ext:kmsw19-sec1.2
REASON: cyclic structure of edges at a vertex: leaf used to define the leftmost outgoing edge
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L311:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L311_KMSW19@L311-L311
DISPOSITION: EXCLUDED
REASON: terminology ("northwest path") only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L312:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L312_KMSW19@L312-L312
DISPOSITION: EXCLUDED
REASON: terminology / convention comparison only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.4
KIND: definition
SOURCE: source/paper.txt#definition_1_4@L326-L326
DISPOSITION: NODE def:1.4
REASON: Definition 1.4 is the node def:1.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L330:GHS20
KIND: citation
SOURCE: source/paper.txt#cite_L330_GHS20@L330-L330
DISPOSITION: EXCLUDED
REASON: footnote 4 (comparison remark on exponential moments); footnote, not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:1
KIND: display
SOURCE: source/paper.txt#figure_1@L359-L359
DISPOSITION: EXCLUDED
REASON: figure illustrating M_{0,inf}; no proof depends on content shown only there
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L369:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L369_BGW26a@L369-L369
DISPOSITION: NODE ext:bgw26a-lem2.13
REASON: [BGW26a, Lemma 2.13]: leaf identifying M_{0,inf} with the KMSW-explored submap
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L378:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L378_BG25@L378-L378
DISPOSITION: EXCLUDED
REASON: attribution: existence of the Busemann function is proved in [BGW26a]; the re-export leaf is ext:bgw26a-thm1.6 (L389)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.11
KIND: display
SOURCE: source/paper.txt#eq_1_11@L383-L383
DISPOSITION: EXCLUDED
REASON: heuristic definition of X(k) as XDP(x_k,inf) - XDP(x_0,inf) that the paper itself says does not make literal sense; the rigorous version is (1.12) in Prop 1.5 (feeds no node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:1.5
KIND: proposition
SOURCE: source/paper.txt#proposition_1_5@L389-L389
DISPOSITION: NODE prop:1.5
REASON: root prop:1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L389:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L389_BGW26a@L389-L389
DISPOSITION: NODE ext:bgw26a-thm1.6
REASON: [BGW26a, Theorem 1.6]: leaf behind prop:1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.12
KIND: display
SOURCE: source/paper.txt#eq_1_12@L403-L403
DISPOSITION: NODE prop:1.5
REASON: (1.12) is the defining property of the Busemann function in Prop 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L405
KIND: heading
SOURCE: source/paper.txt#heading_L405@L405-L405
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.6
KIND: theorem
SOURCE: source/paper.txt#theorem_1_6@L408-L408
DISPOSITION: NODE thm:1.6.ldp, thm:1.6.sdp, def:LevyPartitionLaw, def:IsNegStableSubordinatorLaw, def:IsSpectrallyPositiveStableLaw, def:busemannScalingPath, def:IsStrictStableLaw, def:stableExponent
REASON: Theorem 1.6 is two anchored roots, one per bullet, with the stable-law vocabulary and the rescaled path as definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.13
KIND: display
SOURCE: source/paper.txt#eq_1_13@L412-L412
DISPOSITION: NODE def:dL, def:dS, def:skL, def:skS
REASON: (1.13) are the four definition anchors d_L, d_S, sk_L, sk_S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L429:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L429_BG25@L429-L429
DISPOSITION: EXCLUDED
REASON: remark on the special triangulation case (comparison with [BG25]); not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L430:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L430_BG25@L430-L430
DISPOSITION: EXCLUDED
REASON: comparison sentence "Theorem 1.6 is exactly [BG25, Theorem 1.6]" in the triangulation case; not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L433:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L433_BGW26a@L433-L433
DISPOSITION: EXCLUDED
REASON: attribution of Prop 1.7 to [BGW26a]; the leaf is ext:bgw26a-thm1.7 (L434)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L433:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L433_BG25@L433-L433
DISPOSITION: EXCLUDED
REASON: attribution (building on the strategies of [BG25])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:1.7
KIND: proposition
SOURCE: source/paper.txt#proposition_1_7@L434-L434
DISPOSITION: NODE prop:1.7.i, prop:1.7.ii, prop:1.7.iii, prop:1.7.iv
REASON: Prop 1.7: one anchored root per item (i)-(iv)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L434:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L434_BGW26a@L434-L434
DISPOSITION: NODE ext:bgw26a-thm1.7
REASON: [BGW26a, Theorem 1.7]: leaf behind prop:1.7.i-iv
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L438:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L438_BGW26a@L438-L438
DISPOSITION: EXCLUDED
REASON: footnote 6 (coalescence gives admissible sequences, [BGW26a, Lemma 2.15]); footnote, not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:1.8
KIND: claim
SOURCE: source/paper.txt#remark_1_8@L460-L460
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: Remark 1.8 (comparison with [BG25]; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L460:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L460_BG25@L460-L460
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: Remark 1.8 (comparison with [BG25]; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.9
KIND: theorem
SOURCE: source/paper.txt#theorem_1_9@L473-L473
DISPOSITION: NODE thm:1.9.va, thm:1.9.vb, thm:1.9.vb_centered
REASON: Theorem 1.9: (va), (vb) and the centering sentence (AUTO-7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.14
KIND: display
SOURCE: source/paper.txt#eq_1_14@L476-L476
DISPOSITION: NODE thm:1.9.va
REASON: (1.14) is part of the statement of Thm 1.9(va)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.15
KIND: display
SOURCE: source/paper.txt#eq_1_15@L481-L481
DISPOSITION: NODE thm:1.9.va
REASON: (1.15) is part of the statement of Thm 1.9(va)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.16
KIND: display
SOURCE: source/paper.txt#eq_1_16@L484-L484
DISPOSITION: NODE thm:1.9.va
REASON: (1.16) is part of the statement of Thm 1.9(va)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.17
KIND: display
SOURCE: source/paper.txt#eq_1_17@L490-L490
DISPOSITION: NODE thm:1.9.va
REASON: (1.17) is part of the statement of Thm 1.9(va)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.18
KIND: display
SOURCE: source/paper.txt#eq_1_18@L495-L495
DISPOSITION: NODE thm:1.9.vb
REASON: (1.18) is part of the statement of Thm 1.9(vb)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.19
KIND: display
SOURCE: source/paper.txt#eq_1_19@L500-L500
DISPOSITION: NODE thm:1.9.vb
REASON: (1.19) is part of the statement of Thm 1.9(vb)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.20
KIND: display
SOURCE: source/paper.txt#eq_1_20@L504-L504
DISPOSITION: NODE thm:1.9.vb
REASON: (1.20) is part of the statement of Thm 1.9(vb)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.21
KIND: display
SOURCE: source/paper.txt#eq_1_21@L510-L510
DISPOSITION: NODE thm:1.9.vb
REASON: (1.21) is part of the statement of Thm 1.9(vb)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L516
KIND: proof-region
SOURCE: source/paper.txt#proof_L516@L516-L516
DISPOSITION: NODE thm:1.6.ldp, thm:1.6.sdp, thm:1.6#alpha-ranges, thm:1.6#fclt-right.ldp, thm:1.6#fclt-left.ldp, thm:1.6#fclt-right.sdp, thm:1.6#fclt-left.sdp, thm:1.6#skew.ldp, thm:1.6#skew.sdp, thm:1.6#halves-independent, thm:1.6#glue.ldp, thm:1.6#glue.sdp, ext:standard-skorokhod-continuous-mapping
REASON: proof of Thm 1.6: FCLT applications per half and per case, skewness computation, independence, gluing
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L517:Whi02
KIND: citation
SOURCE: source/paper.txt#cite_L517_Whi02@L517-L517
DISPOSITION: NODE ext:whi02-thm4.5.1-4.5.3
REASON: heavy-tailed FCLT: leaf used by the Thm 1.6 proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L527
KIND: heading
SOURCE: source/paper.txt#heading_L527@L527-L527
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L529:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L529_BG25@L529-L529
DISPOSITION: EXCLUDED
REASON: exposition: Section 1.3 is obtained "by the same proofs as [BG25, Section 7]"; the adapted [BG25] lemmas are bg25: nodes of slice E
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L533:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L533_BG25@L533-L533
DISPOSITION: EXCLUDED
REASON: exposition: proofs not repeated, see Section 7 (slice E)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.10
KIND: definition
SOURCE: source/paper.txt#definition_1_10@L540-L540
DISPOSITION: NODE def:MRight, def:leftTiltedMass, def:leftTiltedTotal, def:leftTiltedLaw
REASON: Definition 1.10 is split into M_r, the unnormalized mass, the constant C~_r and the law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.22
KIND: display
SOURCE: source/paper.txt#eq_1_22@L553-L553
DISPOSITION: NODE def:leftTiltedMass, def:leftTiltedLaw
REASON: (1.22) is the weight and normalized law of the left-tilted map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L564:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L564_BG25@L564-L564
DISPOSITION: EXCLUDED
REASON: attribution: counterpart of [BG25, Definition 1.10]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L566:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L566_BG25@L566-L566
DISPOSITION: EXCLUDED
REASON: attribution: generalization of [BG25, Theorem 1.11]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.11
KIND: corollary
SOURCE: source/paper.txt#corollary_1_11@L567-L567
DISPOSITION: NODE cor:1.11, def:IsRightBdyVtx
REASON: root cor:1.11 and the right boundary vertex definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L594:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L594_BG25@L594-L594
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: edge-count remark after Cor 1.11 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L624:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L624_BGW26a@L624-L624
DISPOSITION: NODE ext:bgw26a-prop2.11
REASON: [BGW26a, Prop 2.11]: leaf for the iid-step encoding Z of M_{-inf,inf}, used by the cell M_{0,n}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.12
KIND: corollary
SOURCE: source/paper.txt#corollary_1_12@L632-L632
DISPOSITION: NODE cor:1.12
REASON: root cor:1.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.23
KIND: display
SOURCE: source/paper.txt#eq_1_23@L635-L635
DISPOSITION: NODE cor:1.12
REASON: (1.23) is the conclusion of Cor 1.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:corollary:1.13
KIND: corollary
SOURCE: source/paper.txt#corollary_1_13@L644-L644
DISPOSITION: NODE cor:1.13, def:HasOutEdge, def:HasInEdge, def:IsLowerBdyVtx, def:IsUpperBdyVtx, def:IsLRHeadVtx
REASON: root cor:1.13 and the boundary vocabulary of its bullets
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L664
KIND: heading
SOURCE: source/paper.txt#heading_L664@L664-L664
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L675:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L675_BG25@L675-L675
DISPOSITION: EXCLUDED
REASON: example commentary ("the setting of [BG25]")
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L691:BBMF11
KIND: citation
SOURCE: source/paper.txt#cite_L691_BBMF11@L691-L691
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L692:Bax64
KIND: citation
SOURCE: source/paper.txt#cite_L692_Bax64@L692-L692
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L697:BGSP26
KIND: citation
SOURCE: source/paper.txt#cite_L697_BGSP26@L697-L697
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L717:Sch89
KIND: citation
SOURCE: source/paper.txt#cite_L717_Sch89@L717-L717
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L718:FPS09
KIND: citation
SOURCE: source/paper.txt#cite_L718_FPS09@L718-L718
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L719:LSW24
KIND: citation
SOURCE: source/paper.txt#cite_L719_LSW24@L719-L719
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.24
KIND: display
SOURCE: source/paper.txt#eq_1_24@L721-L721
DISPOSITION: NODE ex:1.4.schnyder, ex:1.4.schnyder#weights, ex:1.4.schnyder#nu, ex:1.4.schnyder#rho, ex:1.4.schnyder#gamma
REASON: (1.24) are the Schnyder weights
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L728:GHS20
KIND: citation
SOURCE: source/paper.txt#cite_L728_GHS20@L728-L728
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L738:BL24
KIND: citation
SOURCE: source/paper.txt#cite_L738_BL24@L738-L738
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L740:BGSP26
KIND: citation
SOURCE: source/paper.txt#cite_L740_BGSP26@L740-L740
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L748:BGRR18
KIND: citation
SOURCE: source/paper.txt#cite_L748_BGRR18@L748-L748
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L760:BGSP26
KIND: citation
SOURCE: source/paper.txt#cite_L760_BGSP26@L760-L760
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L776:FNS24
KIND: citation
SOURCE: source/paper.txt#cite_L776_FNS24@L776-L776
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L814:BGSP26
KIND: citation
SOURCE: source/paper.txt#cite_L814_BGSP26@L814-L814
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L871:FNS24
KIND: citation
SOURCE: source/paper.txt#cite_L871_FNS24@L871-L871
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L873:BGSP26
KIND: citation
SOURCE: source/paper.txt#cite_L873_BGSP26@L873-L873
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L879
KIND: heading
SOURCE: source/paper.txt#heading_L879@L879-L879
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.25
KIND: display
SOURCE: source/paper.txt#eq_1_25@L894-L894
DISPOSITION: NODE def:DiagWeights.c, def:DiagWeights.nuMass, def:DiagWeights.nu, eq:1.25#walk-structure
REASON: (1.25) is nu^0 (c, masses, law) and the structural claims about the walk
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L906:CHN20
KIND: citation
SOURCE: source/paper.txt#cite_L906_CHN20@L906-L906
DISPOSITION: EXCLUDED
REASON: combinatorial interpretation or forward reference of a Section 1.4/1.5 example (rulings R1, R2: [BGSP26] and the permutation/poset interpretations stay out); not part of the claimed nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:1.14
KIND: proposition
SOURCE: source/paper.txt#proposition_1_14@L911-L911
DISPOSITION: NODE prop:1.14
REASON: root prop:1.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.26
KIND: display
SOURCE: source/paper.txt#eq_1_26@L939-L939
DISPOSITION: NODE prop:1.14, def:maxDrawup, def:DiagWeights.sigmaL
REASON: (1.26) is the conclusion of Prop 1.14 with the maximal-drawup functional (E-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L945
KIND: heading
SOURCE: source/paper.txt#heading_L945@L945-L945
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L946:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L946_BG25@L946-L946
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L953:MS17
KIND: citation
SOURCE: source/paper.txt#cite_L953_MS17@L953-L953
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:2
KIND: display
SOURCE: source/paper.txt#figure_2@L978-L978
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L980:MS17
KIND: citation
SOURCE: source/paper.txt#cite_L980_MS17@L980-L980
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:conjecture:1.15
KIND: claim
SOURCE: source/paper.txt#conjecture_1_15@L989-L989
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L989:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L989_BG25@L989-L989
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.27
KIND: display
SOURCE: source/paper.txt#eq_1_27@L1002-L1002
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1009:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1009_BG25@L1009-L1009
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:conjecture:1.16
KIND: claim
SOURCE: source/paper.txt#conjecture_1_16@L1012-L1012
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1020:BGW26b
KIND: citation
SOURCE: source/paper.txt#cite_L1020_BGW26b@L1020-L1020
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:conjecture:1.17
KIND: claim
SOURCE: source/paper.txt#conjecture_1_17@L1025-L1025
DISPOSITION: EXCLUDED
REASON: pre-marked EXCLUDED in INVENTORY.md: §1.6 directed γ-LQG metric, Conjectures 1.15-1.17 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1034
KIND: heading
SOURCE: source/paper.txt#heading_L1034@L1034-L1034
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1036:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1036_BG25@L1036-L1036
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1040:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1040_BG25@L1040-L1040
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1041:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1041_BG25@L1041-L1041
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1045:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1045_BG25@L1045-L1045
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1069
KIND: heading
SOURCE: source/paper.txt#heading_L1069@L1069-L1069
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.1
KIND: display
SOURCE: source/paper.txt#eq_2_1@L1077-L1077
DISPOSITION: NODE def:laplacePsi, def:laplacePhi
REASON: (2.1) are the Laplace transforms Psi, Phi
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:2.1
KIND: proposition
SOURCE: source/paper.txt#proposition_2_1@L1081-L1081
DISPOSITION: NODE prop:2.1
REASON: root prop:2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.2
KIND: display
SOURCE: source/paper.txt#eq_2_2@L1084-L1084
DISPOSITION: NODE prop:2.1
REASON: (2.2) is part of Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.3
KIND: display
SOURCE: source/paper.txt#eq_2_3@L1086-L1086
DISPOSITION: NODE prop:2.1
REASON: (2.3) is part of Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:2.2
KIND: claim
SOURCE: source/paper.txt#remark_2.2@L1091-L1091
DISPOSITION: NODE thm:1.9.va#eq1.14
REASON: ERRATA R2 keeps Remark 2.2 in the graph; its relation c_L = c_ell/Gamma(1-d_L/2) is the conclusion of thm:1.9.va#eq1.14 (paper L3381 "as claimed in Remark 2.2"). A separate rem:2.2 node would feed no frozen root, which the graph invariants forbid (AUTO-15)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-87d54917
REVIEWER: reviewer-global-3/sonnet

ITEM: inv:heading:L1100
KIND: heading
SOURCE: source/paper.txt#heading_L1100@L1100-L1100
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.4
KIND: display
SOURCE: source/paper.txt#eq_2_4@L1105-L1105
DISPOSITION: NODE def:charFunG, def:charFunH
REASON: (2.4) defines G and H for the SDP case: the frozen anchors owned by slice B (canonical IDs from the anchor table)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.5
KIND: display
SOURCE: source/paper.txt#eq_2_5@L1109-L1109
DISPOSITION: NODE def:laplacePsi, def:laplacePhi
REASON: (2.5) are the Laplace transforms Psi, Phi (SDP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:2.3
KIND: proposition
SOURCE: source/paper.txt#proposition_2_3@L1120-L1120
DISPOSITION: NODE prop:2.3
REASON: root prop:2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.6
KIND: display
SOURCE: source/paper.txt#eq_2_6@L1123-L1123
DISPOSITION: NODE prop:2.3
REASON: (2.6) is part of Prop 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.7
KIND: display
SOURCE: source/paper.txt#eq_2_7@L1125-L1125
DISPOSITION: NODE prop:2.3
REASON: (2.7) is part of Prop 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:2.4
KIND: claim
SOURCE: source/paper.txt#remark_2.4@L1130-L1130
DISPOSITION: NODE rem:2.4
REASON: Remark 2.4 stays a graph node by ERRATA R2; it records c_S = c_s (d_S/2-1)/Gamma(2-d_S/2), derived in thm:1.9.vb#eq1.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global-3/sonnet

ITEM: inv:heading:L1137
KIND: heading
SOURCE: source/paper.txt#heading_L1137@L1137-L1137
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1139:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1139_BG25@L1139-L1139
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1141:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1141_BG25@L1141-L1141
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1152:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1152_BG25@L1152-L1152
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1157:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1157_BG25@L1157-L1157
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1189:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1189_BG25@L1189-L1189
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1195:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1195_BG25@L1195-L1195
DISPOSITION: EXCLUDED
REASON: comparison with [BG25] in the Section 2 proof-techniques overview (no proof uses it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.9
KIND: display
SOURCE: source/paper.txt#eq_2_9@L1215-L1215
DISPOSITION: EXCLUDED
REASON: (2.9) belongs to the heuristic proof outline of Section 2.3 (Steps 1-5); the rigorous statements are Props 5.2/6.2 (lambda, (2.9)-(2.11)), Lemma 5.3 ((2.12)) and Props 5.5/6.8, owned by slices C/D; the outline feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.10
KIND: display
SOURCE: source/paper.txt#eq_2_10@L1222-L1222
DISPOSITION: EXCLUDED
REASON: (2.10) belongs to the heuristic proof outline of Section 2.3 (Steps 1-5); the rigorous statements are Props 5.2/6.2 (lambda, (2.9)-(2.11)), Lemma 5.3 ((2.12)) and Props 5.5/6.8, owned by slices C/D; the outline feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.11
KIND: display
SOURCE: source/paper.txt#eq_2_11@L1228-L1228
DISPOSITION: EXCLUDED
REASON: (2.11) belongs to the heuristic proof outline of Section 2.3 (Steps 1-5); the rigorous statements are Props 5.2/6.2 (lambda, (2.9)-(2.11)), Lemma 5.3 ((2.12)) and Props 5.5/6.8, owned by slices C/D; the outline feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.12
KIND: display
SOURCE: source/paper.txt#eq_2_12@L1311-L1311
DISPOSITION: EXCLUDED
REASON: (2.12) belongs to the heuristic proof outline of Section 2.3 (Steps 1-5); the rigorous statements are Props 5.2/6.2 (lambda, (2.9)-(2.11)), Lemma 5.3 ((2.12)) and Props 5.5/6.8, owned by slices C/D; the outline feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1338
KIND: heading
SOURCE: source/paper.txt#heading_L1338@L1338-L1338
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1342
KIND: heading
SOURCE: source/paper.txt#heading_L1342@L1342-L1342
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:3.1
KIND: display
SOURCE: source/paper.txt#eq_3_1@L1352-L1352
DISPOSITION: NODE eq:3.1
REASON: convention (3.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:3.2
KIND: display
SOURCE: source/paper.txt#eq_3_2@L1358-L1358
DISPOSITION: NODE eq:3.2
REASON: convention (3.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:3.3
KIND: display
SOURCE: source/paper.txt#eq_3_3@L1364-L1364
DISPOSITION: NODE eq:3.3
REASON: convention (3.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1369
KIND: heading
SOURCE: source/paper.txt#heading_L1369@L1369-L1369
DISPOSITION: EXCLUDED
REASON: heading (no mathematical content; its section is covered by the items below it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1370:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L1370_BG25@L1370-L1370
DISPOSITION: EXCLUDED
REASON: attribution: Section 3.2 follows [BG25, Section 3.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:3.1
KIND: definition
SOURCE: source/paper.txt#definition_3_1@L1377-L1377
DISPOSITION: NODE def:3.1
REASON: Definition 3.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:3.2
KIND: definition
SOURCE: source/paper.txt#definition_3_2@L1389-L1389
DISPOSITION: NODE def:3.2
REASON: Definition 3.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1410:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L1410_KMSW19@L1410-L1410
DISPOSITION: EXCLUDED
REASON: attribution of the KMSW bijection; the used leaf is ext:kmsw19-thm2 (Lemma 3.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:3.4
KIND: display
SOURCE: source/paper.txt#eq_3_4@L1413-L1413
DISPOSITION: NODE eq:3.4
REASON: step set I
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:3.3
KIND: definition
SOURCE: source/paper.txt#definition_3_3@L1417-L1417
DISPOSITION: NODE def:3.3
REASON: Definition 3.3 (KMSW procedure)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1440:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L1440_KMSW19@L1440-L1440
DISPOSITION: EXCLUDED
REASON: footnote 15 (reflection and drawing conventions); recorded in the NOTE of def:3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1441:DMS21
KIND: citation
SOURCE: source/paper.txt#cite_L1441_DMS21@L1441-L1441
DISPOSITION: EXCLUDED
REASON: footnote 15 (continuum analogue); not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1443:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L1443_KMSW19@L1443-L1443
DISPOSITION: EXCLUDED
REASON: footnote 15 (drawing convention); recorded in the NOTE of def:3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:3
KIND: display
SOURCE: source/paper.txt#figure_3@L1473-L1473
DISPOSITION: EXCLUDED
REASON: figure illustrating the KMSW procedure; Def 3.3 is stated in words and no proof uses content only shown in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:remark:3.4
KIND: claim
SOURCE: source/paper.txt#remark_3_4@L1508-L1508
DISPOSITION: NODE rem:3.4
REASON: Remark 3.4 stays a node (R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:3.5
KIND: lemma
SOURCE: source/paper.txt#lemma_3_5@L1526-L1526
DISPOSITION: NODE lem:3.5, lem:3.5#j-bijection, lem:3.5#j-law, def:FacesIn, def:weightRepJ
REASON: root lem:3.5 with its two proof steps and its two definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1526:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite_L1526_KMSW19@L1526-L1526
DISPOSITION: NODE ext:kmsw19-thm2
REASON: [KMSW19, Theorem 2]: leaf behind lem:3.5#j-bijection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L1526:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L1526_BGW26a@L1526-L1526
DISPOSITION: NODE ext:bgw26a-thm2.5, ext:bgw26a-cor2.6
REASON: [BGW26a, Theorem 2.5 and Corollary 2.6]: leaves behind lem:3.5 (J = I case)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:3.5
KIND: display
SOURCE: source/paper.txt#eq_3_5@L1542-L1542
DISPOSITION: NODE lem:3.5, def:weightRepJ
REASON: (3.5) is the conclusion of Lemma 3.5 with the weight definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5735:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5735_BG25@L5735-L5735
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5736:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5736_BGW26a@L5736-L5736
DISPOSITION: NODE app:B#table1
REASON: introduction of Table 1 (counterparts in the present paper or in [BGW26a])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5738:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5738_BG25@L5738-L5738
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5740:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5740_BG25@L5740-L5740
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5741:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5741_BG25@L5741-L5741
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5742:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5742_BG25@L5742-L5742
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5743:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5743_BG25@L5743-L5743
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5744:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5744_BG25@L5744-L5744
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5745:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5745_BG25@L5745-L5745
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5746:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5746_BG25@L5746-L5746
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5747:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5747_BG25@L5747-L5747
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5748:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5748_BG25@L5748-L5748
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5749:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5749_BG25@L5749-L5749
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5749:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5749_BGW26a@L5749-L5749
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem2.7.1
REASON: row Lemma 3.6 <-> [BGW26a, Lemma 2.7(1)]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5750:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5750_BG25@L5750-L5750
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5750:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5750_BGW26a@L5750-L5750
DISPOSITION: NODE app:B#table1, ext:bgw26a-prop2.11
REASON: row Prop 3.9 <-> [BGW26a, Prop 2.11]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5751:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5751_BG25@L5751-L5751
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5751:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5751_BGW26a@L5751-L5751
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem2.13
REASON: row Lemma 3.10 <-> [BGW26a, Lemma 2.12]; printed 2.12 is a Remark, read Lemma 2.13 (erratum E-3): leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5752:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5752_BG25@L5752-L5752
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5753:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5753_BG25@L5753-L5753
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5753:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5753_BGW26a@L5753-L5753
DISPOSITION: NODE app:B#table1, ext:bgw26a-def3.1
REASON: row Def 4.1 <-> [BGW26a, Def 3.1]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5754:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5754_BG25@L5754-L5754
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5754:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5754_BGW26a@L5754-L5754
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem3.10
REASON: row Lemma 4.10 <-> [BGW26a, Lemma 3.10]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5755:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5755_BG25@L5755-L5755
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5755:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5755_BGW26a@L5755-L5755
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem3.11
REASON: row Lemma 4.11 <-> [BGW26a, Lemma 3.11]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5756:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5756_BG25@L5756-L5756
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5756:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5756_BGW26a@L5756-L5756
DISPOSITION: NODE app:B#table1, ext:bgw26a-prop4.1
REASON: row Prop 5.1 <-> [BGW26a, Prop 4.1]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5757:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5757_BG25@L5757-L5757
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5757:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5757_BGW26a@L5757-L5757
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem4.4
REASON: row Lemma 5.4 <-> leftmost case of [BGW26a, Lemma 4.4]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5758:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5758_BG25@L5758-L5758
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5758:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite_L5758_BGW26a@L5758-L5758
DISPOSITION: NODE app:B#table1, ext:bgw26a-lem4.13
REASON: row Lemma 5.13 <-> [BGW26a, Lemma 4.13]: leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L5762:BG25
KIND: citation
SOURCE: source/paper.txt#cite_L5762_BG25@L5762-L5762
DISPOSITION: NODE app:B#table1
REASON: Table 1 left-column or caption citation of a [BG25] item (a bg25: node of slice E); mapped to the correspondence hub app:B#table1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L233:standing-assumptions
KIND: assumption
SOURCE: source/paper.txt#L233_standing_assumptions@L233-L249
DISPOSITION: NODE asm:weights
REASON: the standing assumptions (1.3)-(1.5) and the fixed constant eta
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L250:nu-centered-probability
KIND: claim
SOURCE: source/paper.txt#L250_nu_centered_probability@L250-L272
DISPOSITION: NODE eq:1.6, eq:1.7#centered, eq:1.8, eq:1.7#sigma-pos
REASON: "the two assumptions ensure that there exists a centered probability distribution nu ... with finite (2+eta)-moments": derived in the nodes for (1.6)-(1.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L264:eq1.2-wellposed
KIND: claim
SOURCE: source/paper.txt#L264_eq1_2_wellposed@L264-L265
DISPOSITION: NODE def:1.3
REASON: "thanks to Lemma 3.5 the probability measure in (1.2) is well defined": recorded in the NOTE of def:1.3 (finite non-empty set, positive total weight); no root consumes it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L273:rho-range
KIND: claim
SOURCE: source/paper.txt#L273_rho_range@L273-L275
DISPOSITION: NODE eq:1.9#rho-range, eq:1.9
REASON: "thanks to (1.5), Cov(L,R) = rho sigma_L sigma_R with rho in (-1,0)"
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L283:trivial-case
KIND: claim
SOURCE: source/paper.txt#L283_trivial_case@L283-L284
DISPOSITION: EXCLUDED
REASON: pointer to Section 1.5 for the trivial case rho = -1 (asm:weights0, def:DiagWeights); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L289:kmsw-encoding
KIND: claim
SOURCE: source/paper.txt#L289_kmsw_encoding@L289-L291
DISPOSITION: NODE lem:3.5, def:3.3
REASON: M_n is encoded by a conditioned walk via the KMSW bijection: Def 3.3 and Lemma 3.5 (J = I case)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L292:lqg-universality-heuristic
KIND: claim
SOURCE: source/paper.txt#L292_lqg_universality_heuristic@L292-L297
DISPOSITION: EXCLUDED
REASON: heuristic LQG universality-class discussion ([DMS21, GHS20, DG20]); not used by a proof and feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L298:infinite-map
KIND: definition
SOURCE: source/paper.txt#L298_infinite_map@L298-L302
DISPOSITION: NODE def:1.1#infinite-map, ext:bgw26a-prop2.11
REASON: the infinite Omega-weighted map as local limit and KMSW image
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L303:leftmost-paths
KIND: definition
SOURCE: source/paper.txt#L303_leftmost_paths@L303-L324
DISPOSITION: NODE def:1.1#paths, ext:kmsw19-sec1.2
REASON: leftmost/rightmost directed paths and beta_0^L, beta_0^R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L368:m0inf-kmsw-explored
KIND: claim
SOURCE: source/paper.txt#L368_m0inf_kmsw_explored@L368-L370
DISPOSITION: NODE def:1.4#kmsw-explored, ext:bgw26a-lem2.13
REASON: M_{0,inf} is the submap explored by KMSW after time 0 ([BGW26a, Lemma 2.13])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L371:xk-enumeration
KIND: definition
SOURCE: source/paper.txt#L371_xk_enumeration@L371-L378
DISPOSITION: NODE def:1.4#xk
REASON: boundary vertices x_k having an outgoing edge, and the remark why not all boundary vertices do
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L380:busemann-heuristic
KIND: claim
SOURCE: source/paper.txt#L380_busemann_heuristic@L380-L387
DISPOSITION: EXCLUDED
REASON: heuristic motivation for the Busemann function (the text says it does not make literal sense); rigorous form is Prop 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L427:universality-class-remark
KIND: claim
SOURCE: source/paper.txt#L427_universality_class_remark@L427-L430
DISPOSITION: EXCLUDED
REASON: remark that d_L, d_S, sk_L, sk_S depend only on gamma and that Thm 1.6 specializes to [BG25, Thm 1.6]; comparison, no proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L431:five-properties
KIND: proof-region
SOURCE: source/paper.txt#L431_five_properties@L431-L433
DISPOSITION: NODE thm:1.6.ldp, thm:1.6.sdp
REASON: announcement that Thm 1.6 follows from the five properties and the FCLT; the deduction is the proof of Thm 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L437:footnote6-sequence
KIND: claim
SOURCE: source/paper.txt#L437_footnote6_sequence@L437-L440
DISPOSITION: EXCLUDED
REASON: footnote 6 (existence of admissible sequences w_j by coalescence); footnote, not used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L441:footnote7-parametrisation
KIND: claim
SOURCE: source/paper.txt#L441_footnote7_parametrisation@L441-L445
DISPOSITION: EXCLUDED
REASON: footnote 7 (motivation for parametrizing exponents by d_L, d_S); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L446:footnote8-skewness
KIND: definition
SOURCE: source/paper.txt#L446_footnote8_skewness@L446-L451
DISPOSITION: NODE def:stableExponent, def:IsStrictStableLaw
REASON: footnote 8 defines the skewness parameter used in Thm 1.6; modelled by the stable-law vocabulary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L471:fifth-property-intro
KIND: claim
SOURCE: source/paper.txt#L471_fifth_property_intro@L471-L472
DISPOSITION: EXCLUDED
REASON: transition sentence introducing Thm 1.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L514:thm16-follows
KIND: proof-region
SOURCE: source/paper.txt#L514_thm16_follows@L514-L514
DISPOSITION: NODE thm:1.6.ldp, thm:1.6.sdp
REASON: "Theorem 1.6 immediately follows from Prop 1.7 and Thm 1.9": the proof of Thm 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L527:sec13-intro
KIND: claim
SOURCE: source/paper.txt#L527_sec13_intro@L527-L534
DISPOSITION: EXCLUDED
REASON: exposition of Section 1.3 (laws chosen so the statements follow from Thm 1.6 and [BG25]); the adaptations are in Section 7 (slice E)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L536:notation-sfl
KIND: definition
SOURCE: source/paper.txt#L536_notation_sfl@L536-L539
DISPOSITION: NODE def:leftTiltedMass
REASON: notation s(m), f_{a,b}(m), l(m) used in (1.22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L563:def110-wellposed
KIND: claim
SOURCE: source/paper.txt#L563_def110_wellposed@L563-L564
DISPOSITION: NODE def:1.10.wd, def:1.10.prob
REASON: "the distribution in Def 1.10 is well defined: C~_r is finite; see Lemma 7.1"
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L601:footnote9-positivity
KIND: claim
SOURCE: source/paper.txt#L601_footnote9_positivity@L601-L603
DISPOSITION: NODE def:1.10.wd
REASON: footnote 9 (positivity of the total mass): part of def:1.10.wd; positivity holds for every Omega (S1 T5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L608:edgecount-consequence
KIND: claim
SOURCE: source/paper.txt#L608_edgecount_consequence@L608-L614
DISPOSITION: EXCLUDED
REASON: consequence of the excluded edge-count remark (L594-599): LDP/SDP distances comparable to s(M~(r))^{1/d}; ruling R2 (edge-count remark after Cor 1.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L616:cell-M0n
KIND: definition
SOURCE: source/paper.txt#L616_cell_M0n@L616-L626
DISPOSITION: NODE def:3.3#cell-M0n, def:StageVtx, def:instQuiverStageVtx
REASON: the size-n KMSW cell M_{0,n} and its vertex/edge vocabulary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L627:cell-heuristic
KIND: claim
SOURCE: source/paper.txt#L627_cell_heuristic@L627-L629
DISPOSITION: EXCLUDED
REASON: belief that M_{0,n} behaves like a weighted bipolar map in the bulk, and the mated-CRT cell analogy: heuristic
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L639:lower-upper-boundary
KIND: definition
SOURCE: source/paper.txt#L639_lower_upper_boundary@L639-L642
DISPOSITION: NODE def:IsLowerBdyVtx, def:IsUpperBdyVtx
REASON: lower and upper boundary of M_{0,n} (Def 3.2 reading)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L665:ex-triangulation
KIND: claim
SOURCE: source/paper.txt#L665_ex_triangulation@L665-L675
DISPOSITION: NODE ex:1.4.triangulation, ex:1.4.triangulation#weights, ex:1.4.triangulation#nu, ex:1.4.triangulation#rho, ex:1.4.triangulation#gamma
REASON: uniform bipolar triangulations: weights, nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L676:ex-baxter
KIND: claim
SOURCE: source/paper.txt#L676_ex_baxter@L676-L690
DISPOSITION: NODE ex:1.4.baxter, ex:1.4.baxter#weights, ex:1.4.baxter#nu, ex:1.4.baxter#rho, ex:1.4.baxter#gamma
REASON: weights 2^{-(a+b)}: nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L680:baxter-uniform-claim
KIND: claim
SOURCE: source/paper.txt#L680_baxter_uniform_claim@L680-L682
DISPOSITION: EXCLUDED
REASON: combinatorial claim that the weighted measure is uniform (prod 2^{-(a_f+b_f)} is constant); outside (1.3)-(1.10) (S1 G16(d)), R1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L691:baxter-permutations
KIND: claim
SOURCE: source/paper.txt#L691_baxter_permutations@L691-L702
DISPOSITION: EXCLUDED
REASON: Baxter permutation bijection and the [BGSP26] exponent 3/4; forward reference out of scope (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L703:ex-kangulation
KIND: claim
SOURCE: source/paper.txt#L703_ex_kangulation@L703-L713
DISPOSITION: NODE ex:1.4.kangulation, ex:1.4.kangulation#weights, ex:1.4.kangulation#nu, ex:1.4.kangulation#rho, ex:1.4.kangulation#gamma
REASON: k-angulation weights: nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L715:ex-schnyder
KIND: claim
SOURCE: source/paper.txt#L715_ex_schnyder@L715-L727
DISPOSITION: NODE ex:1.4.schnyder, ex:1.4.schnyder#weights, ex:1.4.schnyder#nu, ex:1.4.schnyder#rho, ex:1.4.schnyder#gamma
REASON: Schnyder weights (1.24): nu, rho, gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L728:schnyder-recovery
KIND: claim
SOURCE: source/paper.txt#L728_schnyder_recovery@L728-L743
DISPOSITION: EXCLUDED
REASON: recovery of the Schnyder triangulation, Schnyder-wood permutations and the [BGSP26] exponent 2/3; combinatorial/forward reference (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L744:ex-strong-baxter
KIND: claim
SOURCE: source/paper.txt#L744_ex_strong_baxter@L744-L758
DISPOSITION: NODE ex:1.4.strong_baxter, ex:1.4.strong_baxter#weights, ex:1.4.strong_baxter#nu, ex:1.4.strong_baxter#rho, ex:1.4.strong_baxter#gamma, ex:1.4.strong_baxter#q
REASON: strong Baxter weights: q, nu, rho, gamma (the combinatorial remarks of L744-749 are not claims)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L759:strong-baxter-lis
KIND: claim
SOURCE: source/paper.txt#L759_strong_baxter_lis@L759-L766
DISPOSITION: EXCLUDED
REASON: [BGSP26, Thm 1.14] exponent alpha = 1/d_L(gamma) approx 0.879 for strong Baxter permutations; forward reference (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L775:plane-posets-def
KIND: claim
SOURCE: source/paper.txt#L775_plane_posets_def@L775-L790
DISPOSITION: EXCLUDED
REASON: definition of plane bipolar posets and the equivalence with steps (1,-1), (-x,y) x,y >= 1 ([FNS24]); combinatorial interpretation (S1 G16(d)), the weights are given explicitly in L791-795 and L824-832
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L791:ex-poset-edges
KIND: claim
SOURCE: source/paper.txt#L791_ex_poset_edges@L791-L812
DISPOSITION: NODE ex:1.4.poset_edges, ex:1.4.poset_edges#weights, ex:1.4.poset_edges#nu, ex:1.4.poset_edges#rho, ex:1.4.poset_edges#gamma, ex:1.4.poset_edges#q
REASON: plane bipolar posets by edges: q_e, nu_e, rho_e, gamma_e (the uniformity claim in L796-800 is combinatorial and not a claim of nu, rho, gamma)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L813:poset-edges-lis
KIND: claim
SOURCE: source/paper.txt#L813_poset_edges_lis@L813-L822
DISPOSITION: EXCLUDED
REASON: [BGSP26, Thm 1.15] exponent alpha_e approx 0.659; forward reference (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L824:ex-poset-vertices
KIND: claim
SOURCE: source/paper.txt#L824_ex_poset_vertices@L824-L836
DISPOSITION: NODE ex:1.4.poset_vertices, ex:1.4.poset_vertices#weights, ex:1.4.poset_vertices#nu, ex:1.4.poset_vertices#rho, ex:1.4.poset_vertices#gamma
REASON: plane bipolar posets by vertices: q_v, omega^v, nu_v
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L837:poset-vertices-uniform
KIND: claim
SOURCE: source/paper.txt#L837_poset_vertices_uniform@L837-L860
DISPOSITION: EXCLUDED
REASON: exact KMSW description of the fixed-vertex uniform measure under conditioning on the number of (1,-1) steps; combinatorial, not one of the finite-size conditionings of the results (S1 G16(d)), R1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L861:poset-vertices-critical
KIND: claim
SOURCE: source/paper.txt#L861_poset_vertices_critical@L861-L865
DISPOSITION: NODE ex:1.4.poset_vertices, ex:1.4.poset_vertices#weights, ex:1.4.poset_vertices#nu, ex:1.4.poset_vertices#rho, ex:1.4.poset_vertices#gamma
REASON: the critical infinite map is in the framework: rho_v, gamma_v (the exponent 5/8 is a [BGSP26] forward reference)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L866:poset-vertices-lis
KIND: claim
SOURCE: source/paper.txt#L866_poset_vertices_lis@L866-L877
DISPOSITION: EXCLUDED
REASON: plane permutations bijection ([FNS24]) and the [BGSP26, Thm 1.16] exponent 5/8; forward reference (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L879:omega0-assumption
KIND: assumption
SOURCE: source/paper.txt#L879_omega0_assumption@L879-L884
DISPOSITION: NODE asm:weights0, def:DiagWeights
REASON: weights Omega^0 of Section 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L896:rho-gamma-zero
KIND: claim
SOURCE: source/paper.txt#L896_rho_gamma_zero@L896-L900
DISPOSITION: NODE asm:weights0
REASON: convention rho = -1, gamma = 0 for Omega^0 (S1 T6) and the set H of diagonal indices; conventions recorded in asm:weights0, not used by the statement of Prop 1.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L902:z0-walk
KIND: definition
SOURCE: source/paper.txt#L902_z0_walk@L902-L904
DISPOSITION: NODE def:DiagWeights.lawZ, eq:1.25#walk-structure
REASON: the walk Z^0 with iid nu^0-increments, centered, L^0 = -R^0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L904:causal-maps
KIND: claim
SOURCE: source/paper.txt#L904_causal_maps@L904-L907
DISPOSITION: EXCLUDED
REASON: relation of M^0_{-inf,inf} (only (h,h)-faces) to causal maps [CHN20, ArL99]; see Remark 8.3 (excluded by R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L908:order-sqrt-n-pointer
KIND: claim
SOURCE: source/paper.txt#L908_order_sqrt_n_pointer@L908-L910
DISPOSITION: EXCLUDED
REASON: pointer sentence announcing Prop 1.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L914:diam-definitions
KIND: definition
SOURCE: source/paper.txt#L914_diam_definitions@L914-L931
DISPOSITION: NODE def:diamL, def:diamS, def:3.3#cell-M0n-diag
REASON: definitions of diam_L, diam_S and the gamma = 0 cell M^0_{0,n}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1049:overview-new-approach
KIND: proof-region
SOURCE: source/paper.txt#L1049_overview_new_approach@L1049-L1063
DISPOSITION: EXCLUDED
REASON: overview of the new idea (the Busemann function Y, Section 4 functional equation); heuristic exposition of results in slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1064:reduction-to-laplace
KIND: proof-region
SOURCE: source/paper.txt#L1064_reduction_to_laplace@L1064-L1067
DISPOSITION: EXCLUDED
REASON: sentence that (1.14), (1.18) follow from Props 2.1, 2.3 by Tauberian lemmas and the remaining claims of Thm 1.9 are simple: a pointer to the full proofs at L3355-3480 (thm:1.9.va#proof, slice C) and L4199-4440 (thm:1.9.vb#proof, slice D), which carry the dependency on prop:2.1, prop:2.3, lem:5.9, lem:6.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1070:support-ldp
KIND: claim
SOURCE: source/paper.txt#L1070_support_ldp@L1070-L1071
DISPOSITION: NODE eq:2.1#support-ldp
REASON: X(1)-X(0), Y(1)-Y(0) supported on Z_{<=-1} (LDP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1071:charfun-ldp
KIND: definition
SOURCE: source/paper.txt#L1071_charfun_ldp@L1071-L1074
DISPOSITION: NODE def:charFunG, def:charFunH
REASON: G, H for the LDP case: frozen anchors owned by slice B (anchor table range L1066-1075)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1097:laplace-key-input
KIND: claim
SOURCE: source/paper.txt#L1097_laplace_key_input@L1097-L1098
DISPOSITION: EXCLUDED
REASON: sentence that the Laplace asymptotics are the key input to Thm 1.9(va); pointer to Section 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1101:support-sdp
KIND: claim
SOURCE: source/paper.txt#L1101_support_sdp@L1101-L1102
DISPOSITION: NODE eq:2.4#support-sdp
REASON: X(1)-X(0), Y(1)-Y(0) supported on Z_{>=-1} (SDP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1103:charfun-sdp
KIND: definition
SOURCE: source/paper.txt#L1103_charfun_sdp@L1103-L1106
DISPOSITION: NODE def:charFunG, def:charFunH
REASON: G, H for the SDP case: frozen anchors owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1112:footnote13
KIND: claim
SOURCE: source/paper.txt#L1112_footnote13@L1112-L1115
DISPOSITION: EXCLUDED
REASON: footnote 13 (support differs in the LDP/SDP case, consequence for Section 6); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1134:laplace-key-input-sdp
KIND: claim
SOURCE: source/paper.txt#L1134_laplace_key_input_sdp@L1134-L1135
DISPOSITION: EXCLUDED
REASON: sentence that the Laplace asymptotics are the key input to Thm 1.9(vb); pointer to Section 6.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1138:problem-A
KIND: proof-region
SOURCE: source/paper.txt#L1138_problem_A@L1138-L1190
DISPOSITION: EXCLUDED
REASON: Section 2.3 Problem A and its solution (Y, the functional equation, (2.8)): heuristic outline of Section 4 (Props 4.2, 4.3, 4.6 are slice B nodes); (2.8) restates Prop 4.3; feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1184:eq-2.8
KIND: display
SOURCE: source/paper.txt#L1184_eq_2_8@L1184-L1188
DISPOSITION: EXCLUDED
REASON: (2.8) is the functional equation = Prop 4.3 (nodes prop:4.3.ldp/sdp owned by slice B); the inline display is a heuristic restatement (the mechanical inventory missed it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1191:problem-B
KIND: proof-region
SOURCE: source/paper.txt#L1191_problem_B@L1191-L1202
DISPOSITION: EXCLUDED
REASON: Section 2.3 Problem B: heuristic discussion (why the [BG25] method yields only rational exponents)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1203:solution-B-steps
KIND: proof-region
SOURCE: source/paper.txt#L1203_solution_B_steps@L1203-L1336
DISPOSITION: EXCLUDED
REASON: Section 2.3 Solution to Problem B, Steps 1-5 (holomorphic extension, logarithmic reduction T_1, T_2, boundary control, Poisson/gradient bound, convergence): heuristic outline; the rigorous steps are Lemma A.1, Props 5.2, 5.5, 5.7, 6.2, 6.8 and Section 6.2 (slices C, D); feeds no root independently
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1343:notation-H
KIND: definition
SOURCE: source/paper.txt#L1343_notation_H@L1343-L1346
DISPOSITION: NODE eq:3.1
REASON: notation H^+ and closed H^+ introduced with convention (3.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1371:planar-map-conventions
KIND: definition
SOURCE: source/paper.txt#L1371_planar_map_conventions@L1371-L1376
DISPOSITION: NODE def:3.1
REASON: acyclic orientation convention and notation V(m), E(m), F(m)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1384:four-boundary-sets
KIND: claim
SOURCE: source/paper.txt#L1384_four_boundary_sets@L1384-L1387
DISPOSITION: NODE def:3.1
REASON: the external-face boundary of the maps considered consists of four sets of consecutive missing/non-missing edges
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1403:left-right-boundary-names
KIND: definition
SOURCE: source/paper.txt#L1403_left_right_boundary_names@L1403-L1404
DISPOSITION: NODE def:3.2
REASON: naming of left/right boundary for bipolar maps without missing edges
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1406:active-edge
KIND: definition
SOURCE: source/paper.txt#L1406_active_edge@L1406-L1408
DISPOSITION: NODE def:3.2
REASON: the active edge of a map with missing edges
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1504:translation-invariance
KIND: claim
SOURCE: source/paper.txt#L1504_translation_invariance@L1504-L1505
DISPOSITION: NODE def:3.3
REASON: the KMSW map depends only on the increments (unchanged under Z -> Z + z): recorded in the NOTE of def:3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L5734:table1
KIND: claim
SOURCE: source/paper.txt#L5734_table1@L5734-L5764
DISPOSITION: NODE app:B#table1
REASON: Appendix B Table 1: the dictionary between [BG25, Section 7] results and their counterparts; mapped to the correspondence hub
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
## Report

**Source ranges read.** paper.txt L104-L1552 in full (L104-L199 only to confirm the R2 pre-exclusions), L1553-L1557 (footnote 16), Appendix B L5734-L5764; L1596-L1680 (Prop 4.2 statement, for `prop:4.2.iii` / `prop:4.2.exists_y`), L3355-L3385 and L4199-L4225 (proofs of (1.14), (1.18) behind Remarks 2.2, 2.4). Formulas checked in `source/universality.pdf` pp. 5-6, 8-9, 13-15, 20-22 (transcript agrees; the conjugate bars of (2.8) confirmed). Secondary: `source/busemann.txt` only to identify cited items (Thm 1.6, 1.7, 2.5, Cor 2.6, Lemma 2.7, Prop 2.11, Lemma 2.13, Defs/Lemmas of Table 1). `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md` (slice A), `graph/anchor-table.md`, `review/source-audit/S1.md`, and the statement parts of the 63 slice-A frozen files (26 theorem anchors, 37 definition anchors) under `BipolarUniversality/Frozen/{Anchors,Defs}`.

**Counts.** 154 nodes (63 frozen anchors: 25 `theorem`, 1 `lemma` (lem:3.5), 37 `definition`; 2 assumptions; 17 external; 8 displays; 43 steps; 7 applications; 3 claims (rem:2.2, rem:2.4, app:B#table1); the remaining definitions are unfrozen source definitions). 352 `EDGE` lines (= DEPS entries; no ROUTES). Coverage: 271 `ITEM` records = 202 inventory items of slice A + 69 added `inv:Lnnn:slug` items; 139 map to nodes, 132 are EXCLUDED (the pre-marked R2 items, headings, attribution citations, footnotes, heuristics, forward references). Every own node is named by at least one coverage item; no cycles among own nodes; every anchor of the table with slice A is present with identity fields copied exactly (note: the table has 26 slice-A theorem anchors, the spec text says 27).

**Cross-slice edges (canonical IDs not owned here).** Assembly nodes: `thm:1.9.va#proof`, `thm:1.9.vb#proof`, `thm:1.9.vb_centered#proof` (from `thm:1.9.*`), `prop:2.1#proof`, `prop:2.3#proof`, `cor:1.11#proof`, `cor:1.12#proof`, `cor:1.13#proof`, `def:1.10.wd#proof`, `def:1.10.prob#proof`, `prop:1.14#proof`. Other: `def:charFunG`, `def:charFunH` (from `def:laplacePsi`, `def:laplacePhi`); `prop:4.2.iii` (from `eq:2.1#support-ldp`, `eq:2.4#support-sdp`); `prop:4.2.exists_y` (from `prop:2.1`, `prop:2.3`); `lem:5.9` (from `rem:2.2`); `lem:6.11` (from `rem:2.4`). Inbound expectations for the merger: slice E's `bg25:` nodes should depend on `app:B#table1`; slices C/D/B/E may cite `eq:3.1`-`eq:3.3`, `eq:1.7`, `eq:1.9`, `eq:1.6`, `def:3.3`, `def:1.4`, `def:1.4#xk`, `ext:bgw26a-*` (all owned here).

**Alternate routes.** None in slice A (no `KIND: route` nodes). The AUTO-10, AUTO-3/5, AUTO-6 and Cor 1.13 skip-free re-routes lie in slices B, C, D, E.

**SOURCE_GAP nodes (40).** `eq:1.7#sigma-pos` (S1 G13d), `eq:1.9#rho-range` (G13e), `eq:1.10#gamma-exists` (G13f, T6), `lem:3.5#j-bijection`, `lem:3.5#j-law` (S1 P9, G9: the J-restriction is not in [KMSW19] / [BGW26a]), `thm:1.6#alpha-ranges`, `thm:1.6#halves-independent`, `thm:1.6#glue.ldp`, `thm:1.6#glue.sdp` (S1 G10, P1, Q2), `eq:1.25#walk-structure` (G14), and for each of the seven examples the steps `#weights`, `#nu`, `#rho`, `#gamma` plus `#q` for strong_baxter and poset_edges (S1 G16(a)-(c)): 30 nodes.

**New `ext:` IDs (17).** `ext:kmsw19-sec1.2`, `ext:kmsw19-thm2`, `ext:bgw26a-thm1.6`, `ext:bgw26a-thm1.7`, `ext:bgw26a-thm2.5`, `ext:bgw26a-cor2.6`, `ext:bgw26a-prop2.11`, `ext:bgw26a-lem2.13`, `ext:bgw26a-lem2.7.1`, `ext:bgw26a-def3.1`, `ext:bgw26a-lem3.10`, `ext:bgw26a-lem3.11`, `ext:bgw26a-prop4.1`, `ext:bgw26a-lem4.4`, `ext:bgw26a-lem4.13`, `ext:whi02-thm4.5.1-4.5.3`, `ext:standard-skorokhod-continuous-mapping`. The ten Table-1 leaves are owned here because Appendix B is in slice A and A is alphabetically first. `ext:bgw26a-lem2.13` also covers the Table-1 row printed as Lemma 2.12 (E-3).

**Uncertainty list.**
1. Nodes feeding no root within this packet: `eq:3.1`-`eq:3.3` (conventions, consumed by C/D), the seven Table-1 leaves and `app:B#table1` (consumed by E's `bg25:` nodes), `rem:2.2`, `rem:2.4`. For the remarks, a dependency of `thm:1.9.va`/`vb` would create a cycle through `thm:1.9.*#proof`; the merger should let C/D's assembly nodes record them as by-products, or accept them as orphans.
2. Section 2.3 (Problem A/B, Steps 1-5, (2.8)-(2.12)) and the sentence L1064-1067 are EXCLUDED as heuristic outline duplicating Sections 4-6 and Appendix A (owned by B, C, D). The spec lists "§2.3" and "the reduction of Thm 1.9 to Props 2.1/2.3 if stated there" as slice-A ownership; I judged them non-proof exposition. If the reviewer disagrees, C/D's nodes already carry the content.
3. Definitions 1.1, 1.2 (LDP, SDP) lie in the pre-excluded overview (L104-199) but every statement uses them; they are not nodes (the sealed `XDPKind.dist` models them).
4. Statement-level dependencies: every root about "the Busemann function X" depends on `prop:1.5` (object identification), and roots using Y depend on `prop:4.2.exists_y`; the frozen statements take these as hypotheses, so this is topology only. Say if you want these edges dropped.
5. `thm:1.6#fclt-*` use Prop 1.7(i)-(iii) and Thm 1.9; Prop 1.7(iv) is deliberately not an input of the proof of Thm 1.6.
6. Table 1 is modelled as one claim hub `app:B#table1` (deps only on the BGW26a leaves; in-paper counterparts omitted to avoid cycles).
7. Anchor-table `range` columns for the examples (e.g. Baxter L691-712, Schnyder L729-748) are offset from the true lines (Baxter L676-690, Schnyder L715-743); I used the true lines.
8. The eq (1.2) well-definedness claim "thanks to Lemma 3.5" is recorded in `def:1.3` NOTE with no edge (no root consumes it).
9. `lem:3.5` PROOF_SOURCE is the lemma statement lines (the lemma is proved only by citation); footnote 16 is in slice B's line range and is cited in the NOTE only.
10. Inline items added: L1184 (2.8), L1070/L1101 support claims, L1071/L1103 (G, H definitions: mapped to B's anchors `def:charFunG/H`).

**Confirmations.** No Lean evidence was sought (only the statements of the 63 slice-A frozen files were read for statement fidelity; no proof bodies, `Internal/`, `Infrastructure/`, `.lake/`, `STATUS.md`, `review/plans`, `review/approvals`, `tools/ref` were opened). No anchor ABI was edited or inferred: all `FROZEN_*` fields were copied from `graph/anchor-table.md`. The only file written is `graph/packets/slice-A.md`; nothing else in the project was changed, no commit, no Lean run, no subagents.
