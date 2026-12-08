# Slice E extraction packet (proposed; extractor-E/sonnet)

Range: paper.txt L4570-L5222 (section 7, section 8) plus [BG25] v2 section 7 (`source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt` L5205-L6109). Schema: DEPGRAPH.template.md and DEPGRAPH_COVERAGE.template.md; spec: graph/EXTRACTION_SPEC.md.

## Nodes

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

NODE: ext:standard-fatou
KIND: external
TITLE: Fatou lemma
STATEMENT_SOURCE: external:standard#fatou
PROOF_SOURCE: external:standard#proof
CONTRACT_ID: ext.standard-fatou
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y_n >= 0 measurable
SOURCE_QUANTIFIERS: no free quantifier (all objects fixed as in the hypotheses)
SOURCE_CONCLUSION: for non-negative random variables Y_n, E[liminf Y_n] <= liminf E[Y_n]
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
EDGE: prop:1.7.iii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | X(k)-X(k-1) >= -1 for k >= 1 (SDP): downward skip-free
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | independence of the increments
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | identical distribution of the increments on k >= 1
EDGE: thm:1.9.vb | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | tail (1.18) of the upward jump, index d_S/2
EDGE: thm:1.9.vb_centered | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | centered increments
EDGE: sec7#exponent-bookkeeping | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | 3/4 -> 2/d_S
EDGE: cor:1.13#skipfree-first-passage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | first-passage bound for the skip-free centered walk X restricted to [0,inf) gives (7.21)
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
DEPS: ext:standard-skipfree-first-passage, ext:standard-stable-domain-scale, prop:1.7.iii, prop:1.7.i, prop:1.7.ii, thm:1.9.vb, thm:1.9.vb_centered
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-skipfree-first-passage | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | hitting-time theorem P(T_m = n) = (m/n) P(S_n = -m)
EDGE: prop:1.7.iii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | downward skip-free increments
EDGE: prop:1.7.i | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | independent increments
EDGE: prop:1.7.ii | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | identically distributed increments for k >= 1
EDGE: thm:1.9.vb | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | regularly varying upward tail of index d_S/2
EDGE: thm:1.9.vb_centered | source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518 | centered increments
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global-1/sonnet
REVIEWER: -
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by reviewer-global-1 (fix F4), completed by the orchestrator: standard consequence of the stable functional limit theorem (Gnedenko-Kolmogorov; Skorokhod).

## Coverage

ITEM: inv:heading:L4570
KIND: heading
SOURCE: source/paper.txt#heading-L4570@L4570-L4570
DISPOSITION: EXCLUDED
REASON: section heading (7, adaptations); content covered by the nodes of section 7 (sec7#*, bg25:* chains, cor:1.11-1.13 assembly nodes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4571:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4571-BG25@L4571-L4571
DISPOSITION: NODE bg25:thm1.12, bg25:thm1.13, cor:1.11#proof, bg25:lem7.2, bg25:lem7.4, bg25:lem7.6, sec7#boundary-prefix, sec7#busemann-common-w, sec7#path-stays, bg25:lem7.2#small-n, bg25:lem7.2#combine, bg25:lem7.3, bg25:lem7.4#X-bounds, bg25:lem7.4#diff-bound, bg25:lem7.4#step3-conclude, bg25:lem7.6#tau-ceil, bg25:lem7.6#on-LR, bg25:lem7.6#M0n-ge, ext:standard-stable-law-scaling-tail, bg25:lem7.2#product, bg25:lem7.2#tau-hit, bg25:lem7.3#stable-domination, bg25:lem7.2#iid-tail
REASON: [BG25, Theorems 1.11-1.13] are the sources the three corollaries adapt: bg25:thm1.12, bg25:thm1.13 and (for Cor 1.11) the Lemmas 7.9-7.13 chain under cor:1.11#proof; BG25 sections 7.1 and 7.2 (Lemmas 7.2-7.4 and 7.6 with their sub-steps sec7#boundary-prefix, sec7#busemann-common-w, sec7#path-stays, bg25:lem7.2#*, bg25:lem7.3#*, bg25:lem7.4#*, bg25:lem7.6#* and the leaf ext:standard-stable-law-scaling-tail) have no paper.txt statement item of their own and are attached here as the lemma chains of Theorems 1.12 and 1.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4572:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4572-BG25@L4572-L4572
DISPOSITION: NODE bg25:lem7.1, bg25:lem7.5, bg25:lem7.9, bg25:lem7.1#geodesics, bg25:lem7.1#exit-vertex, bg25:lem7.1#w-choice, bg25:lem7.1#boundary-segment, bg25:lem7.1#arith, bg25:lem7.5#w-choice, bg25:lem7.5#concat
REASON: [BG25, Section 7]: the three subsections are represented by their lemma chains (7.1-7.4, 7.5-7.8, 7.9-7.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4574:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4574-BG25@L4574-L4574
DISPOSITION: NODE bg25:lem7.1
REASON: [BG25] Table 1 reference: the dictionary node app:B#table1 (slice A/B) is consumed by the bg25: nodes; here represented by bg25:lem7.1 as its first consumer
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4576:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4576-BG25@L4576-L4576
DISPOSITION: NODE sec7#exponent-bookkeeping
REASON: exponent replacement 3/4 -> 1/d_L, 3/8 -> 1/d_S and the general step law (1.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.1
KIND: display
SOURCE: source/paper.txt#eq-7.1@L4585-L4585
DISPOSITION: NODE eq:7.1, sec7#tau-ladder
REASON: (7.1): strict descending ladder process (H,T)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.2
KIND: display
SOURCE: source/paper.txt#eq-7.2@L4593-L4593
DISPOSITION: NODE eq:7.2, sec7#live-index, ext:bgw26a-rem2.12
REASON: (7.2): tau_k, with the live-vertex indexing (S4 P5/E-3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4597:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4597-BG25@L4597-L4597
DISPOSITION: NODE eq:7.2
REASON: [BG25, (5.2)] replaced by (7.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4598:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4598-BGW26a@L4598-L4598
DISPOSITION: NODE ext:bgw26a-lem4.3, sec7#tau-ladder
REASON: [BGW26a, Lemma 4.3]: tau characterization (external leaf)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4601:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4601-BG25@L4601-L4601
DISPOSITION: NODE sec7#tau-ladder
REASON: [BG25, (5.3)] replaced by the Lemma 4.3 characterization (sec7#tau-ladder)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4602:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4602-BG25@L4602-L4602
DISPOSITION: NODE sec7#tau-estimates
REASON: "all the estimates of tau_k used in [BG25] still hold": unit sec7#tau-estimates and its sub-nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4605:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L4605-Fel71@L4605-L4605
DISPOSITION: NODE sec7#tau-tail, sec7#tau-iid
REASON: [Fel71, XII.7 Thm 1a; XVIII.5 Thm 1]: tail P(tau_1 > x) ~ C x^{-1/2}; ext leaves ext:fel71-* are owned by slice C
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4611
KIND: proof-region
SOURCE: source/paper.txt#proof-L4611@L4611-L4611
DISPOSITION: NODE cor:1.12#proof, sec7#sigma-concentration, sec7#boundary-length-bound
REASON: Proof of Cor 1.12: assembly node cor:1.12#proof and the one listed modification (7.12), via the chain bg25:thm1.12 -> bg25:lem7.1-7.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4611:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4611-BG25@L4611-L4611
DISPOSITION: NODE bg25:thm1.12
REASON: [BG25, Theorem 1.12] adapted
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4613:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4613-BG25@L4613-L4613
DISPOSITION: NODE sec7#sigma-concentration
REASON: [BG25, (7.12)]: Hoeffding replaced by finite variance (error C A^{-2 eps})
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4617
KIND: proof-region
SOURCE: source/paper.txt#proof-L4617@L4617-L4617
DISPOSITION: NODE cor:1.13#proof, cor:1.13#reversal, cor:1.13#joint-constant, ext:standard-union-bound, bg25:lem7.8#bullet1
REASON: Proof of Cor 1.13: assembly node, the modified last paragraph (reversal) and the joint-constant step; the unmodified part is bg25:thm1.13 and bg25:lem7.5-7.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4617:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4617-BG25@L4617-L4617
DISPOSITION: NODE bg25:thm1.13
REASON: [BG25, Theorem 1.13] adapted
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4618:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4618-BG25@L4618-L4618
DISPOSITION: NODE bg25:lem7.8, cor:1.13#reversal
REASON: [BG25, proof of Lemma 7.8]: last paragraph replaced by the reversal argument
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.1
KIND: lemma
SOURCE: source/paper.txt#lemma-7.1@L4646-L4646
DISPOSITION: NODE lem:7.1, lem:7.1.integrable
REASON: Lemma 7.1: aggregate lem:7.1 and the frozen claim (7.4), lem:7.1.integrable
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.3
KIND: display
SOURCE: source/paper.txt#eq-7.3@L4659-L4659
DISPOSITION: NODE lem:7.1, ext:bgw26a-lem2.18
REASON: (7.3): external leaf ext:bgw26a-lem2.18 consumed by lem:7.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.4
KIND: display
SOURCE: source/paper.txt#eq-7.4@L4666-L4666
DISPOSITION: NODE lem:7.1.integrable
REASON: (7.4) is the frozen anchor lem:7.1.integrable
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4672:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4672-BGW26a@L4672-L4672
DISPOSITION: NODE def:1.10.wd#boundary-length
REASON: [BGW26a, Lemma 2.7(1)]: boundary lengths; leaf ext:bgw26a-lem2.7.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4676
KIND: proof-region
SOURCE: source/paper.txt#proof-L4676@L4676-L4676
DISPOSITION: NODE lem:7.1, lem:7.1#as-finite, lem:7.1#martingale-stopping, lem:7.1#overshoot-integrable, lem:7.1#fatou, lem:7.1#on-E-bound, lem:7.1#conditional, ext:standard-optional-stopping
REASON: Proof of Lemma 7.1: steps lem:7.1#* (a.s. finiteness, martingale/optional stopping, overshoot integrability, Fatou, bound on E, conditioning)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4676:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4676-BGW26a@L4676-L4676
DISPOSITION: NODE ext:bgw26a-lem2.18
REASON: [BGW26a, Lemma 2.18] = (7.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4677:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4677-BG25@L4677-L4677
DISPOSITION: EXCLUDED
REASON: strategy citation: "we then prove the second claim ... following [BG25, Lemma 3.12]"; the paper gives the proof in full (lem:7.1#* steps), no [BG25] result is consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4694:Chu01
KIND: citation
SOURCE: source/paper.txt#cite-L4694-Chu01@L4694-L4694
DISPOSITION: NODE ext:chu01-thm8.4.7, lem:7.1#overshoot-integrable
REASON: [Chu01, Theorem 8.4.7]: external leaf used in the overshoot integrability step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.5
KIND: display
SOURCE: source/paper.txt#eq-7.5@L4722-L4722
DISPOSITION: NODE eq:7.5
REASON: (7.5): renewal function U
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4728:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4728-BG25@L4728-L4728
DISPOSITION: NODE eq:7.5
REASON: [BG25, (4.1)]: counterpart of the renewal function definition (7.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4730:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4730-BGW26a@L4730-L4730
DISPOSITION: NODE ext:bgw26a-lem3.9, eq:7.6
REASON: [BGW26a, Lemma 3.9]: external leaf giving (7.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.6
KIND: display
SOURCE: source/paper.txt#eq-7.6@L4733-L4733
DISPOSITION: NODE eq:7.6
REASON: (7.6): U(x)/x -> c_U
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:definition:7.2
KIND: definition
SOURCE: source/paper.txt#definition-7.2@L4739-L4739
DISPOSITION: NODE def:7.2.wd, def:7.2.prob, def:uJump, def:MRightMarked, def:uTiltedMass, def:uTiltedTotal, def:uTiltedLaw, def:7.2#marginal-mass, def:7.2#finite, def:7.2#positive, def:7.2#pair-space
REASON: Def 7.2: two frozen roots (well-definedness, law), five frozen definition anchors and the justification steps def:7.2#*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.7
KIND: display
SOURCE: source/paper.txt#eq-7.7@L4748-L4748
DISPOSITION: NODE def:uTiltedMass, def:uTiltedLaw, def:7.2.prob
REASON: (7.7): the weight and the law of (M(r), z(r))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4775:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4775-BG25@L4775-L4775
DISPOSITION: NODE def:7.2.wd, def:7.2#finite
REASON: [BG25] (comparison with Def 1.10 weights; finiteness of C_r)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4778:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4778-BG25@L4778-L4778
DISPOSITION: NODE def:7.2#marginal-mass, def:1.10.prob#normalize
REASON: [BG25, second item of Def 1.10]: the marginal law of M(r)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:corollary:7.3
KIND: corollary
SOURCE: source/paper.txt#corollary-7.3@L4783-L4783
DISPOSITION: NODE cor:7.3
REASON: Cor 7.3 frozen anchor
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4799
KIND: proof-region
SOURCE: source/paper.txt#proof-L4799@L4799-L4799
DISPOSITION: NODE cor:1.11#proof, eq:7.8
REASON: Proof of Cor 1.11 assuming Cor 7.3: assembly node and the steps cor:1.11#*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.8
KIND: display
SOURCE: source/paper.txt#eq-7.8@L4802-L4802
DISPOSITION: NODE eq:7.8
REASON: (7.8): M finite by asymptotic linearity of U
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4820:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4820-BG25@L4820-L4820
DISPOSITION: NODE sec7#hat-submap
REASON: [BG25, Section 7.3]: M-hat_{0,inf} and (M-hat(r), z-hat(r))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4828:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4828-BGW26a@L4828-L4828
DISPOSITION: NODE ext:bgw26a-lem4.2, sec7#hat-submap
REASON: [BGW26a, Lemma 4.2]: reachability, external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4834:BD94
KIND: citation
SOURCE: source/paper.txt#cite-L4834-BD94@L4834-L4834
DISPOSITION: NODE ext:bd94-conditioning, sec7#hat-walk
REASON: [BD94]: conditioning a walk to stay non-negative (external leaf)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4835:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4835-BGW26a@L4835-L4835
DISPOSITION: NODE sec7#hat-walk
REASON: [BGW26a, Proposition 4.1]: encoding of the conditioned map; leaf ext:bgw26a-prop4.1 is owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4837:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4837-BGW26a@L4837-L4837
DISPOSITION: NODE sec7#coupling-hat
REASON: [BGW26a, Lemma 4.13]: coupling of Z-hat and Z; leaf ext:bgw26a-lem4.13 owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.9
KIND: display
SOURCE: source/paper.txt#eq-7.9@L4840-L4840
DISPOSITION: NODE sec7#coupling-hat
REASON: (7.9): S_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.10
KIND: display
SOURCE: source/paper.txt#eq-7.10@L4849-L4849
DISPOSITION: NODE sec7#coupling-hat
REASON: (7.10): coupling of the increments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4855:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4855-BG25@L4855-L4855
DISPOSITION: NODE cor:1.11#proof
REASON: [BG25, Theorem 1.11]: assembly node cor:1.11#proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.4
KIND: lemma
SOURCE: source/paper.txt#lemma-7.4@L4858-L4858
DISPOSITION: NODE lem:7.4, bg25:lem7.9, lem:7.4#bipolar-no-missing
REASON: Lemma 7.4: root lem:7.4 with its BG25 counterpart bg25:lem7.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4858:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4858-BG25@L4858-L4858
DISPOSITION: NODE bg25:lem7.9
REASON: [BG25, Lemma 7.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.11
KIND: display
SOURCE: source/paper.txt#eq-7.11@L4860-L4860
DISPOSITION: NODE eq:7.11
REASON: (7.11): hat tau
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.12
KIND: display
SOURCE: source/paper.txt#eq-7.12@L4877-L4877
DISPOSITION: NODE lem:7.4, bg25:lem7.9#sizes
REASON: (7.12): A^{-1} r^2 <= #E(M^(r)) <= A r^2 with probability tending to one as A -> infinity, uniformly in r; part of the conclusion of Lemma 7.4, proved in bg25:lem7.9#sizes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4881
KIND: proof-region
SOURCE: source/paper.txt#proof-L4881@L4881-L4881
DISPOSITION: NODE lem:7.4, bg25:lem7.9, bg25:lem7.9#marginal-RN, bg25:lem7.9#marginal-law, bg25:lem7.9#persistent-min, bg25:lem7.9#cond-law-z, bg25:lem7.9#sizes
REASON: Proof of Lemma 7.4: bg25:lem7.9 with its steps and the listed modifications (U in place of ell+1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4881:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4881-BG25@L4881-L4881
DISPOSITION: NODE bg25:lem7.9
REASON: [BG25, Lemma 7.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4883:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4883-BG25@L4883-L4883
DISPOSITION: NODE bg25:lem7.9#marginal-RN
REASON: [BG25, the first display after (7.35)]: Radon-Nikodym derivative modification
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4891:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4891-BGW26a@L4891-L4891
DISPOSITION: NODE ext:bgw26a-sec3.1, bg25:lem7.9#marginal-RN
REASON: [BGW26a, Section 3.1]: the h-transform by U (external leaf)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4893:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4893-BG25@L4893-L4893
DISPOSITION: NODE bg25:lem7.9#persistent-min
REASON: [BG25, Lemma 4.10]: replaced by [BGW26a, Lemma 3.10]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4893:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4893-BGW26a@L4893-L4893
DISPOSITION: NODE bg25:lem7.9#persistent-min
REASON: [BGW26a, Lemma 3.10]: leaf ext:bgw26a-lem3.10 owned by slice B/C
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4906:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4906-BG25@L4906-L4906
DISPOSITION: NODE sec7#hat-source-sink, bg25:eq7.37
REASON: [BG25, Section 7.3]: the identification of x_0 and x_r as the source and sink of M^(r) and (7.37)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.5
KIND: lemma
SOURCE: source/paper.txt#lemma-7.5@L4910-L4910
DISPOSITION: NODE lem:7.5, bg25:lem7.10
REASON: Lemma 7.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4910:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4910-BG25@L4910-L4910
DISPOSITION: NODE bg25:lem7.10
REASON: [BG25, Lemma 7.10]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.13
KIND: display
SOURCE: source/paper.txt#eq-7.13@L4914-L4914
DISPOSITION: NODE lem:7.5
REASON: (7.13): conclusion of Lemma 7.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4916
KIND: proof-region
SOURCE: source/paper.txt#proof-L4916@L4916-L4916
DISPOSITION: NODE lem:7.5, bg25:lem7.10, bg25:lem7.10#tau-upper, bg25:lem7.10#inclusion, bg25:lem7.10#apply-cor1.12, bg25:eq7.37
REASON: Proof of Lemma 7.5: bg25:lem7.10 steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4916:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4916-BG25@L4916-L4916
DISPOSITION: NODE bg25:lem7.10
REASON: [BG25, Lemma 7.10]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.6
KIND: lemma
SOURCE: source/paper.txt#lemma-7.6@L4918-L4918
DISPOSITION: NODE lem:7.6, bg25:lem7.11
REASON: Lemma 7.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4918:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4918-BG25@L4918-L4918
DISPOSITION: NODE bg25:lem7.11
REASON: [BG25, Lemma 7.11]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.14
KIND: display
SOURCE: source/paper.txt#eq-7.14@L4922-L4922
DISPOSITION: NODE lem:7.6
REASON: (7.14): conclusion of Lemma 7.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4924
KIND: proof-region
SOURCE: source/paper.txt#proof-L4924@L4924-L4924
DISPOSITION: NODE lem:7.6, bg25:lem7.11, bg25:lem7.11#reduction, bg25:lem7.11#G-prob, bg25:lem7.11#RN-law, bg25:lem7.11#CS-estimate, bg25:lem7.11#Lhat-lower, bg25:lem7.11#conclude
REASON: Proof of Lemma 7.6: bg25:lem7.11 steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4924:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4924-BG25@L4924-L4924
DISPOSITION: NODE bg25:lem7.11
REASON: [BG25, Lemma 7.11]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4926:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4926-BG25@L4926-L4926
DISPOSITION: NODE bg25:lem7.11#RN-law
REASON: [BG25, the first display after (7.43)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4932:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L4932-BGW26a@L4932-L4932
DISPOSITION: NODE ext:bgw26a-sec3.1, bg25:lem7.11#RN-law
REASON: [BGW26a, Section 3.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4933:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4933-BG25@L4933-L4933
DISPOSITION: NODE bg25:lem7.11#CS-estimate
REASON: [BG25, Step 2 of the proof of Lemma 7.11]: the Cauchy-Schwarz estimate is Step 3 of v2 (S4 T4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.7
KIND: lemma
SOURCE: source/paper.txt#lemma-7.7@L4937-L4937
DISPOSITION: NODE lem:7.7, bg25:lem7.12
REASON: Lemma 7.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4937:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4937-BG25@L4937-L4937
DISPOSITION: NODE bg25:lem7.12
REASON: [BG25, Lemma 7.12]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.15
KIND: display
SOURCE: source/paper.txt#eq-7.15@L4942-L4942
DISPOSITION: NODE lem:7.7
REASON: (7.15): conclusion of Lemma 7.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4944
KIND: proof-region
SOURCE: source/paper.txt#proof-L4944@L4944-L4944
DISPOSITION: NODE lem:7.7, bg25:lem7.12, bg25:lem7.12#tau-lower, bg25:lem7.12#inclusion, bg25:lem7.12#right-boundary, bg25:lem7.12#apply-lem7.6, bg25:lem7.6#inf-bound, bg25:lem7.6#combine
REASON: Proof of Lemma 7.7: bg25:lem7.12 steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4944:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4944-BG25@L4944-L4944
DISPOSITION: NODE bg25:lem7.12
REASON: [BG25, Lemma 7.12]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:7.8
KIND: lemma
SOURCE: source/paper.txt#lemma-7.8@L4946-L4946
DISPOSITION: NODE lem:7.8, bg25:lem7.13
REASON: Lemma 7.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4946:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4946-BG25@L4946-L4946
DISPOSITION: NODE bg25:lem7.13
REASON: [BG25, Lemma 7.13]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:7.16
KIND: display
SOURCE: source/paper.txt#eq-7.16@L4950-L4950
DISPOSITION: NODE lem:7.8
REASON: (7.16): conclusion of Lemma 7.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L4952
KIND: proof-region
SOURCE: source/paper.txt#proof-L4952@L4952-L4952
DISPOSITION: NODE lem:7.8, bg25:lem7.13, bg25:lem7.13#step1-reachable, bg25:lem7.13#step1-cor1.13-bullet1, bg25:lem7.13#step1-planar-crossing, bg25:lem7.13#step2-decoration, bg25:lem7.13#step2-reversal-law, bg25:lem7.13#step2-y-prime, bg25:lem7.13#step2-subadditivity, bg25:lem7.13#step2-coupling, bg25:lem7.13#step2-ordering, bg25:lem7.13#step2-planarity-meet, bg25:lem7.13#final-concat
REASON: Proof of Lemma 7.8: bg25:lem7.13 steps (Steps 1 and 2 with the listed modifications)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4952:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4952-BG25@L4952-L4952
DISPOSITION: NODE bg25:lem7.13
REASON: [BG25, Lemma 7.13]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4954:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4954-BG25@L4954-L4954
DISPOSITION: NODE bg25:lem7.13#step1-reachable, bg25:lem7.13#step1-cor1.13-bullet1, bg25:lem7.13#step1-planar-crossing
REASON: [BG25, Step 1 of the proof of Lemma 7.13]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L4963:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L4963-BG25@L4963-L4963
DISPOSITION: NODE bg25:lem7.13#step2-decoration, bg25:lem7.13#step2-reversal-law, bg25:lem7.13#step2-y-prime, bg25:lem7.13#step2-subadditivity, bg25:lem7.13#step2-coupling, bg25:lem7.13#step2-ordering, bg25:lem7.13#step2-planarity-meet
REASON: [BG25, Step 2 of the proof of Lemma 7.13]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5014:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L5014-BG25@L5014-L5014
DISPOSITION: NODE bg25:lem7.13#final-concat
REASON: [BG25, Proof of Lemma 7.13]: last paragraph
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L5016
KIND: proof-region
SOURCE: source/paper.txt#proof-L5016@L5016-L5016
DISPOSITION: NODE cor:7.3, cor:7.3#transfer-law, cor:7.3#union-bound, sec7#hat-source-sink
REASON: Proof of Cor 7.3: transfer by Lemma 7.4 and the union bound over Lemmas 7.5-7.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L5020
KIND: heading
SOURCE: source/paper.txt#heading-L5020@L5020-L5020
DISPOSITION: EXCLUDED
REASON: section heading (8, causal maps and gamma = 0); content covered by lem:8.1, lem:8.2, prop:1.14#proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:8.1
KIND: lemma
SOURCE: source/paper.txt#lemma-8.1@L5034-L5034
DISPOSITION: NODE lem:8.1, def:8.1#M-ab, sec8#hh-faces
REASON: Lemma 8.1 frozen anchor with the setup definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L5039
KIND: proof-region
SOURCE: source/paper.txt#proof-L5039@L5039-L5039
DISPOSITION: NODE lem:8.1#finite-induction, lem:8.1#stationarity, lem:8.1#limit
REASON: Proof of Lemma 8.1: finite induction, stationarity, limit (S4 G16, G17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:8.2
KIND: lemma
SOURCE: source/paper.txt#lemma-8.2@L5058-L5058
DISPOSITION: NODE lem:8.2, def:drawupMax
REASON: Lemma 8.2 frozen anchor and the frozen definition D_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:8.1
KIND: display
SOURCE: source/paper.txt#eq-8.1@L5068-L5068
DISPOSITION: NODE lem:8.2
REASON: (8.1): the conclusion of Lemma 8.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L5070
KIND: proof-region
SOURCE: source/paper.txt#proof-L5070@L5070-L5070
DISPOSITION: NODE lem:8.2#reduce-LDP, lem:8.2#base-case, lem:8.2#recursion-reduction, lem:8.2#UL-length, lem:8.2#completion, lem:8.2#no-longer-path, lem:8.2#recursion
REASON: Proof of Lemma 8.2: reduction, base case, recursion, boundary length (E-1), completion (P12), no longer path
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:8.2
KIND: display
SOURCE: source/paper.txt#eq-8.2@L5083-L5083
DISPOSITION: NODE lem:8.2#recursion, lem:8.2#recursion-reduction
REASON: (8.2): recursion (with the E-1 +1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5107:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L5107-BGW26a@L5107-L5107
DISPOSITION: NODE lem:8.2#UL-length
REASON: [BGW26a, Lemma 2.7(1)]: length of the upper-left boundary
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:figure:9
KIND: proof-region
SOURCE: source/paper.txt#figure-9@L5147-L5147
DISPOSITION: EXCLUDED
REASON: Figure 9 illustrates Remark 8.3 (upper-left tree and causal map; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L5165
KIND: proof-region
SOURCE: source/paper.txt#proof-L5165@L5165-L5165
DISPOSITION: NODE prop:1.14#proof, prop:1.14#donsker, prop:1.14#functional, prop:1.14#cmt, prop:1.14#conclude, ext:standard-donsker, ext:standard-continuous-mapping-theorem
REASON: Proof of Prop 1.14: Donsker, functional (E-2), continuous mapping, Lemma 8.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5196:CHN20
KIND: citation
SOURCE: source/paper.txt#cite-L5196-CHN20@L5196-L5196
DISPOSITION: EXCLUDED
REASON: [CHN20, ArL99]: pointer to the literature on causal maps in Remark 8.3 (ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:remark:8.3
KIND: claim
SOURCE: source/paper.txt#remark-8.3@L5198-L5198
DISPOSITION: EXCLUDED
REASON: Remark 8.3 (causal maps; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5199:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite-L5199-KMSW19@L5199-L5199
DISPOSITION: EXCLUDED
REASON: Remark 8.3 (causal maps; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5199:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L5199-BG25@L5199-L5199
DISPOSITION: EXCLUDED
REASON: Remark 8.3 (causal maps; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L5207:KMSW19
KIND: citation
SOURCE: source/paper.txt#cite-L5207-KMSW19@L5207-L5207
DISPOSITION: EXCLUDED
REASON: Remark 8.3 (causal maps; ruling R2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4576:exponent-replacement
KIND: proof-region
SOURCE: source/paper.txt#sec7@L4573-L4579
DISPOSITION: NODE sec7#exponent-bookkeeping
REASON: unlabeled paragraph: replacement of the exponents and of the step law throughout section 7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4580:ladder-process
KIND: proof-region
SOURCE: source/paper.txt#sec7@L4580-L4591
DISPOSITION: NODE sec7#tau-ladder, sec7#tau-iid
REASON: paragraph around (7.1): strict descending ladder process and a.s. finiteness of T_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4597:tau-characterization
KIND: proof-region
SOURCE: source/paper.txt#sec7@L4593-L4601
DISPOSITION: NODE sec7#tau-ladder, sec7#live-index, ext:bgw26a-lem4.3
REASON: paragraph around (7.2): tau_k and its characterization; hidden live-vertex indexing (S4 P5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4602:tau-estimates
KIND: proof-region
SOURCE: source/paper.txt#sec7@L4602-L4607
DISPOSITION: NODE sec7#tau-estimates, sec7#tau-order-n2, sec7#tau-tail, sec7#tau-iid, sec7#tau-uniform-tail, sec7#tau-lower-tail
REASON: unlabeled paragraph on the estimates of tau_k (order n^2, iid increments, regular-variation tail)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4619:cor1.13-reversal
KIND: proof-region
SOURCE: source/paper.txt#cor-1.13-proof@L4619-L4637
DISPOSITION: NODE cor:1.13#reversed-encoding, cor:1.13#dual-law, cor:1.13#dual-weights, cor:1.13#boundary-swap
REASON: unlabeled paragraph: finite-map reversal, dual step law and weights (E-4: conjugate bars)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4640:def110-well-defined
KIND: proof-region
SOURCE: source/paper.txt#def110@L4638-L4675
DISPOSITION: NODE def:1.10.wd#boundary-length, def:1.10.wd#total-mass, def:1.10.wd#positivity, def:1.10.wd#proof, def:1.10.prob#normalize, def:1.10.prob#proof
REASON: paragraph justifying that Definition 1.10 is well defined (L4638-L4645) and the derivation from Lemma 7.1 (L4667-L4675): L(tau) = ell(m) on {M-prime(r) = m}, comparison of (7.3) and (1.22), C~_r finite and positive
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4770:def72-well-defined
KIND: proof-region
SOURCE: source/paper.txt#def72@L4766-L4782
DISPOSITION: NODE def:7.2#marginal-mass, def:7.2#finite, def:7.2#positive, def:7.2#pair-space
REASON: paragraph justifying Definition 7.2: marginal mass bounded by sup (U(l)/(l+1)) times the Definition 1.10 mass
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4814:cor111-RN
KIND: proof-region
SOURCE: source/paper.txt#cor-1.11-proof@L4799-L4818
DISPOSITION: NODE cor:1.11#RN-bound, cor:1.11#marginal-transfer, cor:1.11#delta-rescale
REASON: unlabeled paragraphs of the proof of Cor 1.11: Radon-Nikodym bound, transfer, rescaling of delta
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4985:lem78-coupling
KIND: proof-region
SOURCE: source/paper.txt#lem-7.8-proof@L4985-L5013
DISPOSITION: NODE bg25:lem7.13#step2-coupling, bg25:lem7.13#step2-ordering, bg25:lem7.13#step2-planarity-meet
REASON: unlabeled paragraph: coupling of z-hat(r) with z-hat-prime(r) and planarity (S4 T3: denominator U(ell))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L5085:lem82-recursion
KIND: proof-region
SOURCE: source/paper.txt#lem-8.2-proof@L5085-L5132
DISPOSITION: NODE lem:8.2#recursion-reduction, lem:8.2#UL-length, lem:8.2#completion, lem:8.2#no-longer-path
REASON: paragraphs of the proof of Lemma 8.2 after (8.2) (E-1, P12, P14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L5172:prop114-functional
KIND: proof-region
SOURCE: source/paper.txt#prop-1.14-proof@L5172-L5192
DISPOSITION: NODE prop:1.14#functional, prop:1.14#cmt
REASON: unlabeled paragraph: continuity of the functional at continuous functions (E-2: maximal drawup)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L5192:prop114-conclusion
KIND: proof-region
SOURCE: source/paper.txt#prop-1.14-proof@L5192-L5193
DISPOSITION: NODE prop:1.14#conclude, ext:standard-slutsky
REASON: final sentence of the proof of Prop 1.14 (the +1 shift from E-1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L5043:lem81-Mab
KIND: proof-region
SOURCE: source/paper.txt#lem-8.1-proof@L5043-L5050
DISPOSITION: NODE def:8.1#M-ab, lem:8.1#stationarity
REASON: paragraph introducing M^0_{a,b} and stationarity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L4640:bg25-sdp-skipfree
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.6-proof@L5510-L5518
DISPOSITION: NODE bg25:lem7.6#regularity, cor:1.13#route-paper, cor:1.13#route-skipfree, cor:1.13#skipfree-first-passage, ext:standard-stable-domain-scale, cor:1.13#levy-regular, ext:standard-portmanteau, ext:standard-levy-regularity-spectrally-positive, ext:standard-skipfree-first-passage
REASON: BG25 Lemma 7.6 regularity input (7.21): the paper route (Thm 1.6 scaling limit and Levy regularity) and the skip-free first-passage re-route (S4 section 2.2 item 2, G7; EXTRACTION_SPEC section 3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L5628:bg25-sdp-exit
KIND: proof-region
SOURCE: source/secondary/bg25-arxiv-2510.26123v2/bg25-v2.txt#lem7.8-proof@L5563-L5648
DISPOSITION: NODE bg25:lem7.8#step3-geodesic, bg25:lem7.8#step3-w, bg25:lem7.8#step3-conclude, sec7#Mn-stationarity, bg25:lem7.4#step3-join, bg25:lem7.8#step1-bounds, bg25:lem7.8#step2-diff, bg25:lem7.7
REASON: BG25 Lemma 7.8 for SDP: Step 1 (bounds on X and X_n, L5569-L5588), Step 2 (index identities and (7.30), L5589-L5621), Step 3 (exit vertex, suffix, choice of w, L5622-L5648; S4 G9), with its inputs bg25:lem7.7 (maximum bound, Lemma 7.7), sec7#Mn-stationarity and bg25:lem7.4#step3-join (the LDP Step 3 analog)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

## Report

**Source ranges read.** `source/paper.txt` L4570-L5222 in full (section 7, section 8; transcript), plus BG25 v2 `bg25-v2.txt` L5205-L5660 (sections 7.1, 7.2, start of 7.3) for the statements and proofs of Lemmas 7.1-7.8 and Theorems 1.12, 1.13; the BG25 section 7.3 text (Lemmas 7.9-7.13) was used only through the earlier-written nodes. `review/source-audit/S4.md` (G1-G17, P5, P8, P12-P14, T3-T5, T9, Q3, Q6, F1, F2), `ERRATA.md` entries E-1 to E-4 as summarized in `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md` (slice-E rows), `graph/anchor-table.md`, the statements of the 12 frozen anchor files, and the slice A/B/C packets (IDs and style; slice D read only to check name clashes). PDF pages for the formulas of section 7 were NOT re-viewed after the context was summarized; formulas were taken from the transcript and checked against S4 (garbled conjugate bars handled as E-4).

**Node and edge counts.** 186 nodes by KIND: 104 step, 19 lemma, 18 external, 12 application, 12 claim, 8 definition, 6 theorem, 5 display, 2 route. Of these, 12 are frozen anchors (theorem: `lem:7.1.integrable`, `def:7.2.wd`, `def:7.2.prob`, `cor:7.3`, `lem:8.1`, `lem:8.2`; definition: `def:uJump`, `def:MRightMarked`, `def:uTiltedMass`, `def:uTiltedTotal`, `def:uTiltedLaw`, `def:drawupMax`) and 18 are external leaves; the six `#proof` assembly nodes are claims. 591 EDGE lines (DEPS plus ROUTES): 408 to nodes of this slice (34 of them to the slice's external leaves), 183 to canonical IDs owned by other slices. Checked in a scratch merged database (A+B+C+D+E, externals deduplicated): no dangling dependency, no cycle, every slice-E node reaches a header root, one EDGE line per DEPS/ROUTES entry, IDs unique. `proof_depgraph.py --check` reports nothing for slice-E nodes; its remaining output concerns other slices' records (placeholder quantifiers, the header `GRAPH_VERSION: 1`, dashboard markers, manifest CORPUS), none of which I touched.

**Coverage.** 113 `ITEM:` records: all 98 slice-E items of `graph/INVENTORY.md` plus 15 added `inv:Lnnn:slug` proof-region items. 104 map to nodes; 9 are EXCLUDED: `inv:heading:L4570`, `inv:heading:L5020` (headings), `inv:cite:L4677:BG25` (strategy citation, proof given in full), `inv:figure:9`, `inv:cite:L5196:CHN20` (both illustrate Remark 8.3, R2), and the four R2 inventory exclusions (`inv:remark:8.3`, `inv:cite:L5199:KMSW19`, `inv:cite:L5199:BG25`, `inv:cite:L5207:KMSW19`). The figure's KIND is `proof-region` and Remark 8.3's is `claim` (the coverage schema has neither `figure` nor `remark`).

**Cross-slice edges (IDs I do not own).** `app:B#table1` (dictionary hub, consumed by the `bg25:` nodes), `asm:weights`, `asm:weights0`, `cor:1.12`, `cor:1.13` (consumed by `bg25:lem7.10#apply-cor1.12` and `bg25:lem7.13#step1-cor1.13-bullet1`), `def:1.1#infinite-map`, `def:1.1#paths`, `def:1.3`, `def:1.4`, `def:1.4#kmsw-explored`, `def:1.4#xk`, `def:3.2`, `def:3.3`, `def:3.3#cell-M0n`, `def:3.3#cell-M0n-diag`, `def:DiagWeights.lawZ`, `def:DiagWeights.sigmaL`, `def:HasOutEdge`, `def:IsRightBdyVtx`, `def:MRight`, `def:dL`, `def:dS`, `def:diamL`, `def:diamS`, `def:gammaOf`, `def:leftTiltedLaw/Mass/Total`, `def:maxDrawup`, `eq:1.6`-`eq:1.9`, `eq:1.7#centered`, `eq:1.10#gamma-exists`, `eq:1.25#walk-structure`, `prop:1.5`, `prop:1.7.i/ii/iii`, `rem:3.4`, `thm:1.6.sdp`, `thm:1.9.va`, `thm:1.9.vb`, `thm:1.9.vb_centered`, and the ext leaves `ext:bgw26a-lem2.7`, `-lem2.7.1`, `-lem2.8`, `-lem2.13`, `-lem3.10`, `-lem3.11`, `-lem4.4`, `-lem4.13`, `-prop4.1`, `ext:fel71-xii.7-thm1a`, `ext:fel71-xviii.5-thm1`, `ext:standard-doob-maximal-inequality`, `ext:standard-strong-markov`. Requests to other slices: slice A roots `cor:1.12`, `cor:1.13`, `prop:1.14`, `def:1.10.wd`, `def:1.10.prob`, `cor:1.11` should list `cor:1.12#proof`, `cor:1.13#proof`, `prop:1.14#proof`, `def:1.10.wd#proof`, `def:1.10.prob#proof`, `cor:1.11#proof` (slice A already does for 1.12, 1.13, 1.14); `app:B#table1` should keep consuming the `bg25:` nodes (direction `bg25:` -> `app:B#table1`).

**Alternate routes.** `bg25:lem7.6#regularity` (the (7.21) input to Cor 1.13 bullet 3; DEPS none, ROUTES two): `cor:1.13#route-paper` (Thm 1.6 SDP plus Levy regularity, through the step `cor:1.13#levy-regular`) beside `cor:1.13#route-skipfree` (AUTO-16, S4 G7; inputs Prop 1.7(i)-(iii) and Thm 1.9(vb) and centering `thm:1.9.vb_centered`, plus the leaf `ext:standard-skipfree-first-passage`; cited S4 G7). The paper's Cor 1.12/1.13 proofs are otherwise single-route; the finite-map reversal in Cor 1.13 is the paper's only modification besides (7.12).

**SOURCE_GAP nodes (about 40).** From S4: G1 `bg25:lem7.1#exit-vertex`, `#boundary-segment`; G2 `bg25:lem7.2#iid-tail`; G3 `bg25:lem7.3#stable-domination`, `bg25:lem7.7`; G5/G9 `sec7#busemann-common-w`, `bg25:lem7.8#step3-geodesic`, `#step3-w`; G6 `bg25:lem7.4#step3-join`; G7 `cor:1.13#levy-regular`, `bg25:lem7.6#regularity`; G8 `sec7#tau-order-n2`, `#tau-uniform-tail`, `#tau-lower-tail`, `bg25:lem7.2#tau-hit`, `bg25:lem7.6#tau-ceil`; G10 `cor:1.13#reversed-encoding`, `#dual-weights`; G12 `bg25:lem7.5#concat`; G11/G13-G15 in the `bg25:lem7.9`-`7.13` steps and `sec7#coupling-hat`, `sec7#hat-source-sink`, `bg25:lem7.13#step1-planar-crossing`, `#step2-planarity-meet`; G16 `lem:8.1#finite-induction`; G17 `lem:8.1#stationarity`, `#limit`; P5/E-3 `sec7#live-index`, `sec7#boundary-prefix`, `sec7#path-stays`; P12 `lem:8.2#completion`; P14 `lem:8.2#recursion-reduction`; plus `def:1.10.wd#positivity`, `def:7.2#positive` and `bg25:eq7.37` / `bg25:lem7.11` (own gaps, see their NOTEs). Errata: E-1 in `lem:8.2#UL-length` (and `#base-case`, `#recursion`, `prop:1.14#conclude`), E-2 in `prop:1.14#functional`, E-3 in `ext:bgw26a-rem2.12`, `bg25:lem7.8#step3-geodesic`, `sec7#live-index`, E-4 in `cor:1.13#dual-law`.

**New `ext:` IDs (18, orchestrator to deduplicate).** `ext:bgw26a-lem2.18`, `ext:bgw26a-lem4.3`, `ext:bgw26a-lem3.9`, `ext:bgw26a-lem4.2`, `ext:bgw26a-rem2.12`, `ext:bgw26a-sec3.1`, `ext:chu01-thm8.4.7`, `ext:bd94-conditioning`, `ext:standard-optional-stopping`, `ext:standard-fatou` (also defined by slice D: duplicate, keep one), `ext:standard-donsker`, `ext:standard-continuous-mapping-theorem`, `ext:standard-stable-law-scaling-tail`, `ext:standard-portmanteau`, `ext:standard-levy-regularity-spectrally-positive`, `ext:standard-union-bound`, `ext:standard-skipfree-first-passage`, `ext:standard-slutsky`.

**Uncertainty list.**
1. Line locators for sub-steps of the BG25 chains (`B(...)` slugs) are paragraph-level, about 3-5 lines of tolerance; the `sec7-*`, `cor-1.13-proof`, `lem-8.*` slugs are nominal anchors. They were not verified by the tool with `--source-root`.
2. Cross-slice IDs `bg25:lem7.9`-`7.13` and `lem:7.4`-`7.8` (written before the context summary) were re-checked only by the graph tool, not re-read against the BG25 text.
3. `bg25:lem7.4#diff-bound` and `bg25:lem7.8#step2-diff` record the BG25 sign slip (S4 P8) as harmless; the formal statement should use an equality or absolute values.
4. `bg25:lem7.6#combine`: the exponent bookkeeping A^{-1/2}k^{2/d_S} with k = ceil(A^{-1/2} n^{1/2}) gives A^{-1/2-1/d_S} n^{1/d_S} >= A^{-1} n^{1/d_S} only if d_S >= 2; I assumed this and flagged it in the NOTE (S4 did not check it).
5. `bg25:lem7.8#step3-conclude` depends on `bg25:lem7.4#step3-join` for the claim that x and z are boundary vertices x_l, x^n_k; BG25 uses the analogous fact implicitly.
6. `ext:standard-skipfree-first-passage` states the first-passage fact for a centered skip-free walk with index alpha = d_S/2 in (1,2) as a standard black box; its exact form (Kemperman, Feller II) is transcribed from how the route uses it, not from a book.
7. `cor:1.13#joint-constant` records the union bound for a single C over the three bullets (AUTO-12); [BG25] leaves it implicit.
8. Remark 8.3 and everything attached to it are EXCLUDED under ruling R2, including Figure 9 and the CHN20 pointer.
9. The merged check ran on the packets as written at the time; slice D was still being written, so edges to D-owned IDs were only checked against D's current text.

**Confirmations.** No Lean evidence was sought (no proof body, status, axiom or `STATUS.md` was read; only the 12 frozen anchor statements were read, for identity); the `FROZEN_*` fields were copied from `graph/anchor-table.md`. Only `graph/packets/slice-E.md` was written in the project (generator scripts and the scratch merged database live in the scratchpad outside the project); no other project file was touched, nothing was committed, no Lean was run, no subagent was spawned.
