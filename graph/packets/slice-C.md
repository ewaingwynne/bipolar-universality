# Slice C extraction packet (proposed; extractor-C/sonnet)

Range: paper.txt L2374-L3536 (section 5) and L5223-L5733 (Appendix A). Schema: DEPGRAPH.template.md and DEPGRAPH_COVERAGE.template.md; spec: graph/EXTRACTION_SPEC.md.

## Nodes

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

NODE: ext:bgw26a-lem4.4
KIND: external
TITLE: BGW26a Lemma 4.4: coalescence of leftmost XDP geodesics
STATEMENT_SOURCE: external:BGW26a#lem4.4
PROOF_SOURCE: external:BGW26a#proof
CONTRACT_ID: ext.bgw26a-lem4.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: XDP in {LDP,SDP}; M_{0,inf} the one-sided infinite map; boundary vertices x_k with outgoing edge
SOURCE_QUANTIFIERS: almost surely; for all k,k' in Z
SOURCE_CONCLUSION: almost surely, for each k there is a unique leftmost (and a unique rightmost) XDP geodesic P_{x_k} to infinity, and for all k,k' the leftmost geodesics from x_k and x_k' coalesce (eventually coincide up to shifts)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 / AUTO-5 route: modeled by its top-level input and the adapter. The adapter takes Psi(y) = E[e^{-yZ}] = 1 - C y^nu(1+o(1)) of an integer law to the pgf-defect form by r = e^{-y} (1 - r ~ y) (S2 G14). DLQG1 real_tauberian_below_one is NOT the provider (characteristic-function form, S2 G14).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-global-4/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global-2/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Not in the paper (the paper cites [Fel71]/[BGT87]); required by AUTO-3/AUTO-5 (S2 G14). Plausible but unstated, hence SOURCE_GAP.


## Coverage

ITEM: inv:heading:L2374
KIND: heading
SOURCE: source/paper.txt#heading-L2374@L2374-L2374
DISPOSITION: EXCLUDED
REASON: section heading (5, LDP case); content covered by the nodes of 5.1-5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.1
KIND: display
SOURCE: source/paper.txt#eq-5.1@L2386-L2386
DISPOSITION: NODE eq:5.1
REASON: display represented by eq:5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.2
KIND: display
SOURCE: source/paper.txt#eq-5.2@L2392-L2392
DISPOSITION: NODE eq:5.2
REASON: display represented by eq:5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.3
KIND: display
SOURCE: source/paper.txt#eq-5.3@L2402-L2402
DISPOSITION: NODE eq:5.3
REASON: display represented by eq:5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.4
KIND: display
SOURCE: source/paper.txt#eq-5.4@L2412-L2412
DISPOSITION: NODE eq:5.4
REASON: display represented by eq:5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2416
KIND: heading
SOURCE: source/paper.txt#heading-L2416@L2416-L2416
DISPOSITION: EXCLUDED
REASON: subsection heading 5.1; content covered by lem:5.1 and prop:5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:5.1
KIND: lemma
SOURCE: source/paper.txt#lemma-5.1@L2417-L2508
DISPOSITION: NODE lem:5.1
REASON: statement and proof closure of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.5
KIND: display
SOURCE: source/paper.txt#eq-5.5@L2420-L2420
DISPOSITION: NODE lem:5.1
REASON: display (5.5) is the conclusion of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2423
KIND: proof-region
SOURCE: source/paper.txt#proof-L2423@L2423-L2508
DISPOSITION: NODE lem:5.1#expectation, lem:5.1#bound-A, lem:5.1#limit-A, lem:5.1#atom-complement, eq:5.8, eq:5.6, eq:5.7, ext:standard-taylor-integral-remainder, ext:standard-dominated-convergence
REASON: proof of Lemma 5.1 split into Taylor expansion (5.6)-(5.7), expectation identity, the three remainder estimates and dominated convergence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.6
KIND: display
SOURCE: source/paper.txt#eq-5.6@L2426-L2426
DISPOSITION: NODE eq:5.6
REASON: display represented by eq:5.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.7
KIND: display
SOURCE: source/paper.txt#eq-5.7@L2436-L2436
DISPOSITION: NODE eq:5.7
REASON: display represented by eq:5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.8
KIND: display
SOURCE: source/paper.txt#eq-5.8@L2452-L2452
DISPOSITION: NODE eq:5.8
REASON: display represented by eq:5.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:5.2
KIND: proposition
SOURCE: source/paper.txt#proposition-5.2@L2510-L2648
DISPOSITION: NODE prop:5.2
REASON: statement and proof closure of Proposition 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.9
KIND: display
SOURCE: source/paper.txt#eq-5.9@L2512-L2512
DISPOSITION: NODE eq:5.9
REASON: display represented by eq:5.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.10
KIND: display
SOURCE: source/paper.txt#eq-5.10@L2525-L2525
DISPOSITION: NODE prop:5.2, prop:5.2#error-5.10, prop:5.2#negative-t
REASON: display (5.10) is the first conclusion of Prop 5.2 (t down to 0 by the error-term step, t up to 0 by conjugation)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.11
KIND: display
SOURCE: source/paper.txt#eq-5.11@L2536-L2536
DISPOSITION: NODE prop:5.2, prop:5.2#arg-5.11, prop:5.2#negative-t
REASON: display (5.11) is the argument conclusion of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.12
KIND: display
SOURCE: source/paper.txt#eq-5.12@L2541-L2541
DISPOSITION: NODE prop:5.2, prop:5.2#modulus-5.12, prop:5.2#negative-t
REASON: display (5.12) is the modulus conclusion of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2544
KIND: proof-region
SOURCE: source/paper.txt#proof-L2544@L2544-L2648
DISPOSITION: NODE prop:5.2#bounded, prop:5.2#limit-roots, prop:5.2#select-root, prop:5.2#error-5.10, prop:5.2#arg-5.11, prop:5.2#modulus-5.12, prop:5.2#negative-t, eq:5.13, eq:5.14
REASON: proof of Prop 5.2 split into boundedness, limit points, root selection by connectedness, error term, argument, modulus and negative t
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.13
KIND: display
SOURCE: source/paper.txt#eq-5.13@L2546-L2546
DISPOSITION: NODE eq:5.13
REASON: display represented by eq:5.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.14
KIND: display
SOURCE: source/paper.txt#eq-5.14@L2557-L2557
DISPOSITION: NODE eq:5.14
REASON: display represented by eq:5.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.15
KIND: display
SOURCE: source/paper.txt#eq-5.15@L2582-L2582
DISPOSITION: NODE prop:5.2#limit-roots
REASON: display (5.15) is the limit-point estimate inside prop:5.2#limit-roots
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2650
KIND: heading
SOURCE: source/paper.txt#heading-L2650@L2650-L2650
DISPOSITION: EXCLUDED
REASON: subsection heading 5.2; content covered by lem:5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:5.3
KIND: lemma
SOURCE: source/paper.txt#lemma-5.3@L2652-L2850
DISPOSITION: NODE lem:5.3
REASON: statement and proof closure of Lemma 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:figure:7
KIND: proof-region
SOURCE: source/paper.txt#figure-7@L2672-L2672
DISPOSITION: EXCLUDED
REASON: figure with the two regions E_{0,1} and E'_{0,1} for Lemma 5.3; the regions are defined in the text of the proof (lem:5.3#E01-region, lem:5.3#mirror-construction), no proof content only shown in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2677
KIND: proof-region
SOURCE: source/paper.txt#proof-L2677@L2677-L2850
DISPOSITION: NODE lem:5.3#reduction, lem:5.3#E01-region, lem:5.3#geodesics-coalesce, lem:5.3#planarity-w, lem:5.3#z-endpoint-case, lem:5.3#length-inequality, lem:5.3#bound-X1, lem:5.3#mirror-construction, lem:5.3#mirror-law, lem:5.3#E01prime-description, lem:5.3#walk-setup, lem:5.3#stage-map, lem:5.3#UR-count, lem:5.3#reversed-walk, lem:5.3#ladder-tail, lem:5.3#doob, lem:5.3#tail-sum, lem:5.3#tail-E01, lem:5.3#tail-X1, ext:standard-doob-maximal-inequality
REASON: proof of Lemma 5.3: reduction to a tail bound, Step 1 (planar bound |X(1)|<=#E_{0,1}), Step 2a (mirror coupling and (5.17)), Step 2b (ladder and Doob tails)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2689:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L2689-BGW26a@L2689-L2689
DISPOSITION: NODE ext:bgw26a-lem2.15
REASON: citation of [BGW26a, Lemma 2.15] used to obtain the coalescence point of beta_0^V, beta_1^V
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2693:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L2693-BGW26a@L2693-L2693
DISPOSITION: NODE ext:bgw26a-lem4.4
REASON: citation of [BGW26a, Lemma 4.4] used for coalescence of leftmost LDP geodesics
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.16
KIND: display
SOURCE: source/paper.txt#eq-5.16@L2735-L2735
DISPOSITION: NODE eq:5.16
REASON: display represented by eq:5.16
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:2.14
KIND: lemma
SOURCE: source/paper.txt#lemma-2.14@L2751-L2751
DISPOSITION: NODE ext:bgw26a-lem2.14
REASON: mechanical-inventory fragment 'Lemma 2.14]' is the citation [BGW26a, Lemma 2.14]; external leaf (reflection symmetry and encoding of the reflected map)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2772:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L2772-BGW26a@L2772-L2772
DISPOSITION: NODE ext:bgw26a-lem2.8
REASON: citation of [BGW26a, Lemma 2.8] (active edges share the initial vertex)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2782:BGW26a
KIND: citation
SOURCE: source/paper.txt#cite-L2782-BGW26a@L2782-L2782
DISPOSITION: NODE ext:bgw26a-lem2.7
REASON: citation of [BGW26a, Lemma 2.7 (1)] (boundary-length formula)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.17
KIND: display
SOURCE: source/paper.txt#eq-5.17@L2790-L2790
DISPOSITION: NODE eq:5.17
REASON: display represented by eq:5.17
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2820:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L2820-Fel71@L2820-L2820
DISPOSITION: NODE ext:fel71-xii.7-thm1a
REASON: citation of [Fel71, XII.7, Thm 1a] (ladder epoch tail)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2849:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L2849-Fel71@L2849-L2849
DISPOSITION: NODE ext:fel71-xviii.5-thm1
REASON: citation of [Fel71, XVIII.5, Thm 1] (footnote 18: verifies hypotheses of XII.7 Thm 1a)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2854
KIND: heading
SOURCE: source/paper.txt#heading-L2854@L2854-L2854
DISPOSITION: EXCLUDED
REASON: subsection heading 5.3; content covered by the nodes of 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.18
KIND: display
SOURCE: source/paper.txt#eq-5.18@L2891-L2891
DISPOSITION: NODE eq:5.18
REASON: display represented by eq:5.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.19
KIND: display
SOURCE: source/paper.txt#eq-5.19@L2894-L2894
DISPOSITION: NODE eq:5.19
REASON: display represented by eq:5.19
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.20
KIND: display
SOURCE: source/paper.txt#eq-5.20@L2904-L2904
DISPOSITION: NODE eq:5.20
REASON: display represented by eq:5.20
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:5.4
KIND: lemma
SOURCE: source/paper.txt#lemma-5.4@L2930-L2951
DISPOSITION: NODE lem:5.4
REASON: statement and proof closure of Lemma 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.21
KIND: display
SOURCE: source/paper.txt#eq-5.21@L2933-L2933
DISPOSITION: NODE lem:5.4, lem:5.4#arg-sum, lem:5.4#U2-bound
REASON: display (5.21) is the first conclusion of Lemma 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.22
KIND: display
SOURCE: source/paper.txt#eq-5.22@L2936-L2936
DISPOSITION: NODE lem:5.4, lem:5.4#a-le-sqrt-t
REASON: display (5.22) is the second conclusion of Lemma 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2939
KIND: proof-region
SOURCE: source/paper.txt#proof-L2939@L2939-L2951
DISPOSITION: NODE lem:5.4#arg-sum, lem:5.4#U2-bound, lem:5.4#a-le-sqrt-t
REASON: proof of Lemma 5.4 split into the argument bound, the modulus bound and (5.22) via Lemma 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.23
KIND: display
SOURCE: source/paper.txt#eq-5.23@L2954-L2954
DISPOSITION: NODE eq:5.23
REASON: display represented by eq:5.23
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.24
KIND: display
SOURCE: source/paper.txt#eq-5.24@L2970-L2970
DISPOSITION: NODE eq:5.24
REASON: display represented by eq:5.24
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.25
KIND: display
SOURCE: source/paper.txt#eq-5.25@L2981-L2981
DISPOSITION: NODE eq:5.25
REASON: display represented by eq:5.25
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:5.5
KIND: proposition
SOURCE: source/paper.txt#proposition-5.5@L2989-L2994
DISPOSITION: NODE prop:5.5
REASON: statement and proof closure of Proposition 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:5.6
KIND: proposition
SOURCE: source/paper.txt#proposition-5.6@L2996-L3002
DISPOSITION: NODE prop:5.6
REASON: statement and proof closure of Proposition 5.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:5.7
KIND: proposition
SOURCE: source/paper.txt#proposition-5.7@L3004-L3028
DISPOSITION: NODE prop:5.7.a, prop:5.7.b, def:halfDiskOpen, def:halfDiskPunctured
REASON: Prop 5.7 is frozen as two anchors (AUTO-2: extension and gradient bound), with the two frozen domain definitions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.26
KIND: display
SOURCE: source/paper.txt#eq-5.26@L3024-L3024
DISPOSITION: NODE prop:5.7.b
REASON: display represented by prop:5.7.b
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3026
KIND: proof-region
SOURCE: source/paper.txt#proof-L3026@L3026-L3237
DISPOSITION: NODE prop:5.7#poisson-extension, prop:5.7#reflection-remainder, prop:5.7#laurent-removable, prop:5.7#gradient-remainder, prop:5.7#gradient-poisson-integral, prop:5.7#gradient-poisson-power, prop:5.7#gradient-combination, ext:abr01-thm2.4-cor2.5, ext:standard-poisson-halfplane, ext:standard-schwarz-reflection-harmonic
REASON: proof of Prop 5.7 split into Poisson extension, reflected remainder, Laurent argument, gradient of R, gradient of the Poisson part, combination
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.27
KIND: display
SOURCE: source/paper.txt#eq-5.27@L3036-L3036
DISPOSITION: NODE prop:5.7#poisson-extension
REASON: display (5.27) (bounded continuous extension) inside prop:5.7#poisson-extension
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.28
KIND: display
SOURCE: source/paper.txt#eq-5.28@L3048-L3048
DISPOSITION: NODE prop:5.7#poisson-extension
REASON: display (5.28) (Poisson integral) inside prop:5.7#poisson-extension
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.29
KIND: display
SOURCE: source/paper.txt#eq-5.29@L3052-L3052
DISPOSITION: NODE prop:5.7#poisson-extension
REASON: display (5.29) (boundary limits) inside prop:5.7#poisson-extension
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.30
KIND: display
SOURCE: source/paper.txt#eq-5.30@L3057-L3057
DISPOSITION: NODE prop:5.7#poisson-extension
REASON: display (5.30) (H=S on the segment) inside prop:5.7#poisson-extension
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.31
KIND: display
SOURCE: source/paper.txt#eq-5.31@L3083-L3083
DISPOSITION: NODE prop:5.7#reflection-remainder
REASON: display (5.31) (R=o(1/|z|)) inside prop:5.7#reflection-remainder
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3089:ABR01
KIND: citation
SOURCE: source/paper.txt#cite-L3089-ABR01@L3089-L3089
DISPOSITION: NODE ext:abr01-thm9.17
REASON: citation of [ABR01, Thm 9.17] (annulus expansion of harmonic functions)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.32
KIND: display
SOURCE: source/paper.txt#eq-5.32@L3091-L3091
DISPOSITION: NODE prop:5.7#laurent-removable
REASON: display (5.32) (annulus expansion) inside prop:5.7#laurent-removable
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.33
KIND: display
SOURCE: source/paper.txt#eq-5.33@L3144-L3144
DISPOSITION: NODE prop:5.7#gradient-remainder
REASON: display (5.33) (boundedness of R) inside prop:5.7#gradient-remainder
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.34
KIND: display
SOURCE: source/paper.txt#eq-5.34@L3159-L3159
DISPOSITION: NODE prop:5.7#gradient-remainder
REASON: display (5.34) (interior gradient estimate for R) inside prop:5.7#gradient-remainder
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.35
KIND: display
SOURCE: source/paper.txt#eq-5.35@L3178-L3178
DISPOSITION: NODE prop:5.7#gradient-poisson-integral
REASON: display (5.35) (Poisson integral at x+iy) inside prop:5.7#gradient-poisson-integral
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.36
KIND: display
SOURCE: source/paper.txt#eq-5.36@L3196-L3196
DISPOSITION: NODE prop:5.7#gradient-poisson-integral
REASON: display (5.36) (gradient bound by the integral of |S~|/(t^2+y^2)) inside prop:5.7#gradient-poisson-integral
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3239
KIND: proof-region
SOURCE: source/paper.txt#proof-L3239@L3239-L3258
DISPOSITION: NODE prop:5.5#V1-bounded, prop:5.5#apply-5.7
REASON: proof of Prop 5.5: discharge of the hypotheses of Prop 5.7 for V1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3260
KIND: proof-region
SOURCE: source/paper.txt#proof-L3260@L3260-L3275
DISPOSITION: NODE prop:5.6#U2-growth, prop:5.6#apply-5.7
REASON: proof of Prop 5.6: discharge of the hypotheses of Prop 5.7 (first part) for U2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:5.8
KIND: lemma
SOURCE: source/paper.txt#lemma-5.8@L3277-L3280
DISPOSITION: NODE lem:5.8
REASON: statement and proof closure of Lemma 5.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3282
KIND: proof-region
SOURCE: source/paper.txt#proof-L3282@L3282-L3303
DISPOSITION: NODE lem:5.8#cauchy-riemann-gradient, lem:5.8#cauchy-limit, lem:5.8#U2-limit
REASON: proof of Lemma 5.8: Cauchy-Riemann gradient, Cauchy criterion, limit of U2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3309
KIND: proof-region
SOURCE: source/paper.txt#proof-L3309@L3309-L3353
DISPOSITION: NODE prop:2.1#log-limits, prop:2.1#eps-delta-asymptotics, prop:2.1#theta-value, prop:2.1#exclude-theta-minus, prop:2.1#proof
REASON: proof of Prop 2.1: logarithmic limits, exponentiation, value of theta, exclusion of theta_-, conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.37
KIND: display
SOURCE: source/paper.txt#eq-5.37@L3311-L3311
DISPOSITION: NODE prop:2.1#log-limits
REASON: display (5.37) restates (5.24); inside prop:2.1#log-limits
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.38
KIND: display
SOURCE: source/paper.txt#eq-5.38@L3314-L3314
DISPOSITION: NODE prop:2.1#log-limits
REASON: display (5.38) restates (5.25); inside prop:2.1#log-limits
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.39
KIND: display
SOURCE: source/paper.txt#eq-5.39@L3339-L3339
DISPOSITION: NODE prop:2.1#eps-delta-asymptotics
REASON: display (5.39) (asymptotics of eps(iy))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.40
KIND: display
SOURCE: source/paper.txt#eq-5.40@L3343-L3343
DISPOSITION: NODE prop:2.1#eps-delta-asymptotics
REASON: display (5.40) (asymptotics of delta(iy))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L3355
KIND: heading
SOURCE: source/paper.txt#heading-L3355@L3355-L3355
DISPOSITION: EXCLUDED
REASON: subsection heading 5.4; content covered by lem:5.9 and thm:1.9.va#proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:5.9
KIND: lemma
SOURCE: source/paper.txt#lemma-5.9@L3361-L3374
DISPOSITION: NODE lem:5.9, lem:5.9#route-fel71, lem:5.9#route-bgt87, lem:5.9#route-dlqg1, lem:5.9#step-laplace-to-pgf-adapter, ext:dlqg1-tauberian
REASON: statement of Lemma 5.9 with its routes (source citations and AUTO-3 DLQG1 route)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3361:Fel71
KIND: citation
SOURCE: source/paper.txt#cite-L3361-Fel71@L3361-L3361
DISPOSITION: NODE ext:fel71-example-c-p447
REASON: citation [Fel71, Example (c), p. 447]: source route for Lemma 5.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L3361:BGT87
KIND: citation
SOURCE: source/paper.txt#cite-L3361-BGT87@L3361-L3361
DISPOSITION: NODE ext:bgt87-cor8.1.7
REASON: citation [BGT87, Cor 8.1.7]: alternative source route for Lemma 5.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3376
KIND: proof-region
SOURCE: source/paper.txt#proof-L3376@L3376-L3381
DISPOSITION: NODE thm:1.9.va#eq1.14
REASON: proof of (1.14): Lemma 5.9 applied with (2.2), and the relation c_L=c_ell/Gamma(1-d_L/2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.41
KIND: display
SOURCE: source/paper.txt#eq-5.41@L3385-L3385
DISPOSITION: NODE eq:5.41
REASON: display represented by eq:5.41
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L3392
KIND: proof-region
SOURCE: source/paper.txt#proof-L3392@L3392-L3535
DISPOSITION: NODE thm:1.9.va#step1-notation, thm:1.9.va#step2-lower, thm:1.9.va#step2-upper, eq:5.42, thm:1.9.va#step3-mixture, eq:5.45, thm:1.9.va#step3-left, thm:1.9.va#step4-uniform-bound, thm:1.9.va#step4-moments-AB, thm:1.9.va#step4-dominated, thm:1.9.va#proof
REASON: proof of (1.15)-(1.16): four steps (notation, one-big-jump asymptotics, conditional tails, unconditional limit by dominated convergence) and the assembly
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.42
KIND: display
SOURCE: source/paper.txt#eq-5.42@L3413-L3413
DISPOSITION: NODE eq:5.42
REASON: display represented by eq:5.42
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.43
KIND: display
SOURCE: source/paper.txt#eq-5.43@L3430-L3430
DISPOSITION: NODE thm:1.9.va#step2-upper
REASON: display (5.43) (limsup bound for S_a) inside thm:1.9.va#step2-upper
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.44
KIND: display
SOURCE: source/paper.txt#eq-5.44@L3440-L3440
DISPOSITION: NODE thm:1.9.va#step3-mixture
REASON: display (5.44) (conditional representation) is thm:1.9.va#step3-mixture
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.45
KIND: display
SOURCE: source/paper.txt#eq-5.45@L3470-L3470
DISPOSITION: NODE eq:5.45
REASON: display represented by eq:5.45
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:5.46
KIND: display
SOURCE: source/paper.txt#eq-5.46@L3480-L3480
DISPOSITION: NODE thm:1.9.va#step4-uniform-bound
REASON: display (5.46) (uniform tail bound) is thm:1.9.va#step4-uniform-bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.1
KIND: display
SOURCE: source/paper.txt#eq-A.1@L5233-L5233
DISPOSITION: NODE eq:A.1
REASON: display represented by eq:A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.1
KIND: lemma
SOURCE: source/paper.txt#lemma-A.1@L5237-L5241
DISPOSITION: NODE lem:A.1, ext:standard-weierstrass-holomorphic-limits
REASON: statement and proof closure of Lemma A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5242
KIND: proof-region
SOURCE: source/paper.txt#proof-L5242@L5242-L5290
DISPOSITION: NODE lem:A.1#uniform-bound, lem:A.1
REASON: proof of Lemma A.1: uniform tail estimate and Weierstrass theorem
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.2
KIND: lemma
SOURCE: source/paper.txt#lemma-A.2@L5292-L5302
DISPOSITION: NODE lem:A.2
REASON: statement and proof closure of Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.2
KIND: display
SOURCE: source/paper.txt#eq-A.2@L5294-L5294
DISPOSITION: NODE lem:A.2
REASON: display (A.2) is the tail hypothesis of Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.3
KIND: display
SOURCE: source/paper.txt#eq-A.3@L5301-L5301
DISPOSITION: NODE lem:A.2
REASON: display (A.3) is the conclusion of Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5303
KIND: proof-region
SOURCE: source/paper.txt#proof-L5303@L5303-L5341
DISPOSITION: NODE lem:A.2#bound, lem:A.2#negative-t
REASON: proof of Lemma A.2: estimate for t in (0,1/2) and the symmetric case
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.4
KIND: display
SOURCE: source/paper.txt#eq-A.4@L5306-L5306
DISPOSITION: NODE lem:A.2#bound
REASON: display (A.4) (tail sums S_n) inside lem:A.2#bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.5
KIND: display
SOURCE: source/paper.txt#eq-A.5@L5314-L5314
DISPOSITION: NODE lem:A.2#bound
REASON: display (A.5) (splitting of the sum at 1/(2t)) inside lem:A.2#bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.6
KIND: display
SOURCE: source/paper.txt#eq-A.6@L5339-L5339
DISPOSITION: NODE lem:A.2#bound
REASON: display (A.6) (final bound C'' t^alpha) inside lem:A.2#bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.3
KIND: lemma
SOURCE: source/paper.txt#lemma-A.3@L5343-L5355
DISPOSITION: NODE lem:A.3
REASON: statement and proof closure of Lemma A.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5356
KIND: proof-region
SOURCE: source/paper.txt#proof-L5356@L5356-L5384
DISPOSITION: NODE lem:A.3#triangle-equality, lem:A.3#gcd
REASON: proof of Lemma A.3: equality in the triangle inequality, then the gcd argument
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.4
KIND: lemma
SOURCE: source/paper.txt#lemma-A.4@L5386-L5388
DISPOSITION: NODE lem:A.4
REASON: statement and proof closure of Lemma A.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5389
KIND: proof-region
SOURCE: source/paper.txt#proof-L5389@L5389-L5403
DISPOSITION: NODE lem:A.4
REASON: proof of Lemma A.4 is the one-line computation inside lem:A.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.5
KIND: lemma
SOURCE: source/paper.txt#lemma-A.5@L5405-L5415
DISPOSITION: NODE lem:A.5
REASON: statement and proof closure of Lemma A.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5416
KIND: proof-region
SOURCE: source/paper.txt#proof-L5416@L5416-L5433
DISPOSITION: NODE lem:A.5
REASON: proof of Lemma A.5 is the strict triangle inequality inside lem:A.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.6
KIND: lemma
SOURCE: source/paper.txt#lemma-A.6@L5435-L5438
DISPOSITION: NODE lem:A.6
REASON: statement and proof closure of Lemma A.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5439
KIND: proof-region
SOURCE: source/paper.txt#proof-L5439@L5439-L5451
DISPOSITION: NODE lem:A.6#imag-part, lem:A.6#sin-bound
REASON: proof of Lemma A.6: imaginary part identity (A.7) and the sin(kt)<=k sin t bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.7
KIND: display
SOURCE: source/paper.txt#eq-A.7@L5444-L5444
DISPOSITION: NODE lem:A.6#imag-part
REASON: display (A.7) (imaginary part of eps) is lem:A.6#imag-part
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.7
KIND: lemma
SOURCE: source/paper.txt#lemma-A.7@L5453-L5459
DISPOSITION: NODE lem:A.7
REASON: statement and proof closure of Lemma A.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.8
KIND: display
SOURCE: source/paper.txt#eq-A.8@L5457-L5457
DISPOSITION: NODE lem:A.7
REASON: display (A.8) is the conclusion of Lemma A.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5460
KIND: proof-region
SOURCE: source/paper.txt#proof-L5460@L5460-L5492
DISPOSITION: NODE lem:A.7#lower-bound-estimate, lem:A.7
REASON: proof of Lemma A.7: non-vanishing from A.3, A.5 and the quantitative real-part bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:A.8
KIND: lemma
SOURCE: source/paper.txt#lemma-A.8@L5494-L5508
DISPOSITION: NODE lem:A.8
REASON: statement and proof closure of Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.9
KIND: display
SOURCE: source/paper.txt#eq-A.9@L5497-L5497
DISPOSITION: NODE lem:A.8
REASON: display (A.9) (the half-disc D^o) is part of the statement of Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.10
KIND: display
SOURCE: source/paper.txt#eq-A.10@L5507-L5507
DISPOSITION: NODE lem:A.8, lem:A.8#re-im-bounds
REASON: display (A.10) is the conclusion of Lemma A.8, proved in lem:A.8#re-im-bounds
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L5509
KIND: proof-region
SOURCE: source/paper.txt#proof-L5509@L5509-L5733
DISPOSITION: NODE lem:A.8#moment-setup, lem:A.8#Kn-positivity, lem:A.8#AB-functions, lem:A.8#factorization, lem:A.8#M-region, lem:A.8#epsilon-formula, lem:A.8#phi-log, lem:A.8#log-definition, lem:A.8#lower-bound, lem:A.8#upper-bound, lem:A.8#re-im-bounds, ext:standard-minimum-principle-harmonic
REASON: proof of Lemma A.8 split into moment setup, K_n positivity, A and B, factorization, the region U, the formula for eps, L_phi, the definition of L_eps and the bounds
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.11
KIND: display
SOURCE: source/paper.txt#eq-A.11@L5523-L5523
DISPOSITION: NODE lem:A.8#moment-setup
REASON: display (A.11) inside lem:A.8#moment-setup
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.12
KIND: display
SOURCE: source/paper.txt#eq-A.12@L5530-L5530
DISPOSITION: NODE lem:A.8#moment-setup
REASON: display (A.12) inside lem:A.8#moment-setup
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.13
KIND: display
SOURCE: source/paper.txt#eq-A.13@L5569-L5569
DISPOSITION: NODE lem:A.8#Kn-positivity
REASON: display (A.13) inside lem:A.8#Kn-positivity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.14
KIND: display
SOURCE: source/paper.txt#eq-A.14@L5600-L5600
DISPOSITION: NODE lem:A.8#AB-functions
REASON: display (A.14) inside lem:A.8#AB-functions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.15
KIND: display
SOURCE: source/paper.txt#eq-A.15@L5612-L5612
DISPOSITION: NODE lem:A.8#AB-functions
REASON: display (A.15) inside lem:A.8#AB-functions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.16
KIND: display
SOURCE: source/paper.txt#eq-A.16@L5625-L5625
DISPOSITION: NODE lem:A.8#factorization
REASON: display (A.16) is lem:A.8#factorization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.17
KIND: display
SOURCE: source/paper.txt#eq-A.17@L5644-L5644
DISPOSITION: NODE lem:A.8#M-region
REASON: display (A.17) inside lem:A.8#M-region
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.18
KIND: display
SOURCE: source/paper.txt#eq-A.18@L5652-L5652
DISPOSITION: NODE lem:A.8#M-region
REASON: display (A.18) inside lem:A.8#M-region
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L5671:Sch14
KIND: citation
SOURCE: source/paper.txt#cite-L5671-Sch14@L5671-L5671
DISPOSITION: NODE ext:sch14-prop1.21
REASON: citation of [Sch14, Prop 1.21] (holomorphic logarithm of phi)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.19
KIND: display
SOURCE: source/paper.txt#eq-A.19@L5673-L5673
DISPOSITION: NODE lem:A.8#log-definition
REASON: display (A.19) is lem:A.8#log-definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.20
KIND: display
SOURCE: source/paper.txt#eq-A.20@L5683-L5683
DISPOSITION: NODE lem:A.8#lower-bound
REASON: display (A.20) is lem:A.8#lower-bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:A.21
KIND: display
SOURCE: source/paper.txt#eq-A.21@L5711-L5711
DISPOSITION: NODE lem:A.8#upper-bound
REASON: display (A.21) is lem:A.8#upper-bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2440:expectation-identity
KIND: proof-region
SOURCE: source/paper.txt#L2440-expectation-identity@L2440-L2455
DISPOSITION: NODE lem:5.1#expectation
REASON: expectation identity in the proof of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2456:remainder-bound-A
KIND: proof-region
SOURCE: source/paper.txt#L2456-remainder-bound-A@L2456-L2481
DISPOSITION: NODE lem:5.1#bound-A
REASON: remainder bound on A in the proof of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2482:remainder-limit-A
KIND: proof-region
SOURCE: source/paper.txt#L2482-remainder-limit-A@L2482-L2488
DISPOSITION: NODE lem:5.1#limit-A
REASON: pointwise limit on A in the proof of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2489:remainder-atom-complement
KIND: proof-region
SOURCE: source/paper.txt#L2489-remainder-atom-complement@L2489-L2499
DISPOSITION: NODE lem:5.1#atom-complement
REASON: the atom (1,-1) in the proof of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2500:dominated-convergence
KIND: proof-region
SOURCE: source/paper.txt#L2500-dominated-convergence@L2500-L2508
DISPOSITION: NODE eq:5.8
REASON: dominated convergence closing the proof of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2559:ratio-bounded
KIND: proof-region
SOURCE: source/paper.txt#L2559-ratio-bounded@L2559-L2576
DISPOSITION: NODE prop:5.2#bounded
REASON: boundedness of eps-bar/delta in the proof of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2577:limit-points
KIND: proof-region
SOURCE: source/paper.txt#L2577-limit-points@L2577-L2587
DISPOSITION: NODE prop:5.2#limit-roots
REASON: limit points are roots in the proof of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2588:root-selection
KIND: proof-region
SOURCE: source/paper.txt#L2588-root-selection@L2588-L2602
DISPOSITION: NODE prop:5.2#select-root
REASON: connectedness argument selecting lambda
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2603:error-term
KIND: proof-region
SOURCE: source/paper.txt#L2603-error-term@L2603-L2628
DISPOSITION: NODE prop:5.2#error-5.10
REASON: error term o(a^eta) in the proof of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2629:arg-and-modulus
KIND: proof-region
SOURCE: source/paper.txt#L2629-arg-and-modulus@L2629-L2640
DISPOSITION: NODE prop:5.2#arg-5.11, prop:5.2#modulus-5.12
REASON: argument and modulus asymptotics in the proof of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2641:negative-t
KIND: proof-region
SOURCE: source/paper.txt#L2641-negative-t@L2641-L2648
DISPOSITION: NODE prop:5.2#negative-t
REASON: negative t by conjugation in the proof of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2677:reduction-to-tail
KIND: proof-region
SOURCE: source/paper.txt#L2677-reduction-to-tail@L2677-L2684
DISPOSITION: NODE lem:5.3#reduction
REASON: reduction of Lemma 5.3 to the tail bound via Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2685:step1-region
KIND: proof-region
SOURCE: source/paper.txt#L2685-step1-region@L2685-L2691
DISPOSITION: NODE lem:5.3#E01-region, lem:5.3#bound-X1
REASON: construction of E_{0,1} and the claim abs(X(1))<=#E_{0,1} (Step 1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2692:step1-geodesics-planarity
KIND: proof-region
SOURCE: source/paper.txt#L2692-step1-geodesics-planarity@L2692-L2704
DISPOSITION: NODE lem:5.3#geodesics-coalesce, lem:5.3#planarity-w, lem:5.3#z-endpoint-case
REASON: geodesics, planarity and the case split in Step 1 of Lemma 5.3 (SOURCE_GAP S2 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2705:step1-length-inequality
KIND: proof-region
SOURCE: source/paper.txt#L2705-step1-length-inequality@L2705-L2715
DISPOSITION: NODE lem:5.3#length-inequality
REASON: length computation concluding Step 1 of Lemma 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2716:step2-tail-E01
KIND: proof-region
SOURCE: source/paper.txt#L2716-step2-tail-E01@L2716-L2719
DISPOSITION: NODE lem:5.3#tail-E01
REASON: Step 2 target: P(#E_{0,1}>=n)<=C' n^{-1/2}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2720:step2a-mirror-construction
KIND: proof-region
SOURCE: source/paper.txt#L2720-step2a-mirror-construction@L2720-L2736
DISPOSITION: NODE lem:5.3#mirror-construction, eq:5.16
REASON: mirror map and coupling (5.16) in Step 2a of Lemma 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2737:step2a-mirror-law
KIND: proof-region
SOURCE: source/paper.txt#L2737-step2a-mirror-law@L2737-L2739
DISPOSITION: NODE lem:5.3#mirror-law
REASON: KMSW encoding of the mirror map with law nu' (Step 2a of Lemma 5.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2740:step2a-region-description
KIND: proof-region
SOURCE: source/paper.txt#L2740-step2a-region-description@L2740-L2746
DISPOSITION: NODE lem:5.3#E01prime-description
REASON: left/right exchange and the description of E'_{0,1} (SOURCE_GAP S2 G2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2747:step2a-walk-setup
KIND: proof-region
SOURCE: source/paper.txt#L2747-step2a-walk-setup@L2747-L2758
DISPOSITION: NODE lem:5.3#walk-setup
REASON: backward ladder time and L'(s)=L'(0)=0 in Step 2a
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2759:step2a-stage-map
KIND: proof-region
SOURCE: source/paper.txt#L2759-step2a-stage-map@L2759-L2775
DISPOSITION: NODE lem:5.3#stage-map
REASON: finite map M'_{s,0} and description of E'_{0,1} (SOURCE_GAP S2 G3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2776:step2a-UR-count
KIND: proof-region
SOURCE: source/paper.txt#L2776-step2a-UR-count@L2776-L2789
DISPOSITION: NODE lem:5.3#UR-count
REASON: boundary-length count UR_- in Step 2a
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2792:step2b-reversed-walk
KIND: proof-region
SOURCE: source/paper.txt#L2792-step2b-reversed-walk@L2792-L2818
DISPOSITION: NODE lem:5.3#reversed-walk
REASON: time-reversed walk in Step 2b of Lemma 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2819:step2b-ladder-tail
KIND: proof-region
SOURCE: source/paper.txt#L2819-step2b-ladder-tail@L2819-L2822
DISPOSITION: NODE lem:5.3#ladder-tail
REASON: ladder-time tail via [Fel71] in Step 2b
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2823:step2b-sum-and-doob
KIND: proof-region
SOURCE: source/paper.txt#L2823-step2b-sum-and-doob@L2823-L2843
DISPOSITION: NODE lem:5.3#tail-sum, lem:5.3#doob
REASON: union split and Doob maximal inequality in Step 2b
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2845:step2b-conclusion
KIND: proof-region
SOURCE: source/paper.txt#L2845-step2b-conclusion@L2845-L2848
DISPOSITION: NODE lem:5.3#tail-E01, lem:5.3#tail-X1
REASON: conclusion of Step 2b: N=N'<=tau'+UR and the tail bound for X(1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2856:GH-extension
KIND: proof-region
SOURCE: source/paper.txt#L2856-GH-extension@L2855-L2878
DISPOSITION: NODE eq:5.18#GH-extension
REASON: extension of G,H to the closed half-plane via Lemma A.1 (unlabeled claim at the start of 5.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2880:domains-D
KIND: definition
SOURCE: source/paper.txt#L2880-domains-D@L2880-L2888
DISPOSITION: NODE def:5.3.1
REASON: definition of D^o and D^+ (unlabeled)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2898:T-regularity
KIND: proof-region
SOURCE: source/paper.txt#L2898-T-regularity@L2898-L2903
DISPOSITION: NODE eq:5.18#regularity
REASON: regularity of Log eps, Log delta, T1, T2 (unlabeled claim)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2907:boundary-values
KIND: proof-region
SOURCE: source/paper.txt#L2907-boundary-values@L2907-L2927
DISPOSITION: NODE eq:5.20#boundary-values
REASON: boundary values of V1 and U2 on the real axis (unlabeled display and text)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2952:limits-and-extension
KIND: proof-region
SOURCE: source/paper.txt#L2952-limits-and-extension@L2952-L2958
DISPOSITION: NODE eq:5.23
REASON: limits of V1,U2 at 0 and continuity on the real segment (text around (5.23))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2959:imag-axis-positivity
KIND: proof-region
SOURCE: source/paper.txt#L2959-imag-axis-positivity@L2959-L2967
DISPOSITION: NODE eq:5.24#imag-axis-positive
REASON: positivity of eps(iy), delta(iy) (unlabeled claim)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3033:step1-poisson
KIND: proof-region
SOURCE: source/paper.txt#L3033-step1-poisson@L3033-L3058
DISPOSITION: NODE prop:5.7#poisson-extension
REASON: Step 1 of the proof of Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3059:step2-reflection
KIND: proof-region
SOURCE: source/paper.txt#L3059-step2-reflection@L3059-L3084
DISPOSITION: NODE prop:5.7#reflection-remainder
REASON: Step 2 (decomposition, reflection) of Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3085:step2-laurent
KIND: proof-region
SOURCE: source/paper.txt#L3085-step2-laurent@L3085-L3140
DISPOSITION: NODE prop:5.7#laurent-removable
REASON: Laurent expansion and removable singularity in Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3141:step2-gradient-R
KIND: proof-region
SOURCE: source/paper.txt#L3141-step2-gradient-R@L3141-L3174
DISPOSITION: NODE prop:5.7#gradient-remainder
REASON: boundedness and interior gradient estimate for R in Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3175:step3-gradient-H-integral
KIND: proof-region
SOURCE: source/paper.txt#L3175-step3-gradient-H-integral@L3175-L3199
DISPOSITION: NODE prop:5.7#gradient-poisson-integral
REASON: Step 3, differentiation under the integral
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3200:step3-power-estimate
KIND: proof-region
SOURCE: source/paper.txt#L3200-step3-power-estimate@L3200-L3231
DISPOSITION: NODE prop:5.7#gradient-poisson-power
REASON: Step 3, power estimate with the scaling t=ys
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3232:step4-combination
KIND: proof-region
SOURCE: source/paper.txt#L3232-step4-combination@L3232-L3237
DISPOSITION: NODE prop:5.7#gradient-combination
REASON: Step 4 of Prop 5.7: gradient bound for S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3324:exponentiate
KIND: proof-region
SOURCE: source/paper.txt#L3324-exponentiate@L3324-L3343
DISPOSITION: NODE prop:2.1#eps-delta-asymptotics
REASON: exponentiation step in the proof of Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3345:theta-value
KIND: proof-region
SOURCE: source/paper.txt#L3345-theta-value@L3345-L3350
DISPOSITION: NODE prop:2.1#theta-value
REASON: value of theta_pm in the proof of Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3351:exclude-theta-minus
KIND: proof-region
SOURCE: source/paper.txt#L3351-exclude-theta-minus@L3351-L3353
DISPOSITION: NODE prop:2.1#exclude-theta-minus
REASON: exclusion of theta_- in the proof of Prop 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3355:section-intro
KIND: proof-region
SOURCE: source/paper.txt#L3355-section-intro@L3355-L3359
DISPOSITION: NODE thm:1.9.va#proof
REASON: statement of the aim of 5.4: proof of the estimates of Thm 1.9 (va), the assembly node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3377:cL-relation
KIND: proof-region
SOURCE: source/paper.txt#L3377-cL-relation@L3377-L3381
DISPOSITION: NODE thm:1.9.va#eq1.14
REASON: relation c_L = c_ell/Gamma(1-d_L/2) claimed in Remark 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3393:step1-notation
KIND: proof-region
SOURCE: source/paper.txt#L3393-step1-notation@L3393-L3410
DISPOSITION: NODE thm:1.9.va#step1-notation
REASON: Step 1 of the proof of (1.15)-(1.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3411:step2-sums
KIND: proof-region
SOURCE: source/paper.txt#L3411-step2-sums@L3411-L3436
DISPOSITION: NODE eq:5.42, thm:1.9.va#step2-lower, thm:1.9.va#step2-upper
REASON: Step 2 of the proof of (1.15)-(1.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3437:step3-conditional
KIND: proof-region
SOURCE: source/paper.txt#L3437-step3-conditional@L3437-L3475
DISPOSITION: NODE thm:1.9.va#step3-mixture, eq:5.45, thm:1.9.va#step3-left
REASON: Step 3 of the proof of (1.15)-(1.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3476:step4-uniform
KIND: proof-region
SOURCE: source/paper.txt#L3476-step4-uniform@L3476-L3507
DISPOSITION: NODE thm:1.9.va#step4-uniform-bound
REASON: first half of Step 4 of the proof of (1.15)-(1.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3513:step4-moments-AB
KIND: proof-region
SOURCE: source/paper.txt#L3513-step4-moments-AB@L3513-L3516
DISPOSITION: NODE thm:1.9.va#step4-moments-AB
REASON: values of E[A], E[B] (direct computation, SOURCE_GAP S2 G11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L3517:step4-dominated
KIND: proof-region
SOURCE: source/paper.txt#L3517-step4-dominated@L3517-L3535
DISPOSITION: NODE thm:1.9.va#step4-dominated
REASON: dominated convergence in Step 4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5304:A2-negative-t
KIND: proof-region
SOURCE: source/paper.txt#L5304-A2-negative-t@L5304-L5305
DISPOSITION: NODE lem:A.2#negative-t
REASON: the case t<0 'treated similarly' in Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5321:A2-summation-by-parts
KIND: proof-region
SOURCE: source/paper.txt#L5321-A2-summation-by-parts@L5321-L5340
DISPOSITION: NODE lem:A.2#bound
REASON: summation by parts in Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5368:A3-gcd
KIND: proof-region
SOURCE: source/paper.txt#L5368-A3-gcd@L5368-L5384
DISPOSITION: NODE lem:A.3#gcd
REASON: gcd argument in Lemma A.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5446:A6-sin-bound
KIND: proof-region
SOURCE: source/paper.txt#L5446-A6-sin-bound@L5446-L5452
DISPOSITION: NODE lem:A.6#sin-bound
REASON: sin(kt)<=k sin t via Chebyshev bounds (SOURCE_GAP S2 G12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5466:A7-lower-bound
KIND: proof-region
SOURCE: source/paper.txt#L5466-A7-lower-bound@L5466-L5492
DISPOSITION: NODE lem:A.7#lower-bound-estimate
REASON: quantitative bound in Lemma A.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5519:A8-moments
KIND: proof-region
SOURCE: source/paper.txt#L5519-A8-moments@L5519-L5534
DISPOSITION: NODE lem:A.8#moment-setup
REASON: moment setup in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5535:A8-Kn
KIND: proof-region
SOURCE: source/paper.txt#L5535-A8-Kn@L5535-L5572
DISPOSITION: NODE lem:A.8#Kn-positivity
REASON: K_n positivity in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5585:A8-AB
KIND: proof-region
SOURCE: source/paper.txt#L5585-A8-AB@L5585-L5613
DISPOSITION: NODE lem:A.8#AB-functions
REASON: functions A and B in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5614:A8-factorization
KIND: proof-region
SOURCE: source/paper.txt#L5614-A8-factorization@L5614-L5636
DISPOSITION: NODE lem:A.8#factorization
REASON: factorization (A.16) in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5637:A8-M-region
KIND: proof-region
SOURCE: source/paper.txt#L5637-A8-M-region@L5637-L5653
DISPOSITION: NODE lem:A.8#M-region
REASON: region U and logarithm of M in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5654:A8-epsilon-formula
KIND: proof-region
SOURCE: source/paper.txt#L5654-A8-epsilon-formula@L5654-L5668
DISPOSITION: NODE lem:A.8#epsilon-formula
REASON: eps = 4 sin^2(z/2) M(e^{iz}) in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5666:A8-phi-log
KIND: proof-region
SOURCE: source/paper.txt#L5666-A8-phi-log@L5666-L5672
DISPOSITION: NODE lem:A.8#phi-log
REASON: holomorphic logarithm of phi in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5678:A8-lower-bound
KIND: proof-region
SOURCE: source/paper.txt#L5678-A8-lower-bound@L5678-L5685
DISPOSITION: NODE lem:A.8#lower-bound
REASON: lower bound (A.20) in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5686:A8-upper-bound
KIND: proof-region
SOURCE: source/paper.txt#L5686-A8-upper-bound@L5686-L5712
DISPOSITION: NODE lem:A.8#upper-bound
REASON: upper bound (A.21) in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L5713:A8-re-im-bounds
KIND: proof-region
SOURCE: source/paper.txt#L5713-A8-re-im-bounds@L5713-L5733
DISPOSITION: NODE lem:A.8#re-im-bounds
REASON: real and imaginary part bounds in Lemma A.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

## Report

**Source ranges read.** `source/paper.txt` L2374-L3536 (section 5) and L5223-L5733 (Appendix A) in full; read-only context L205-L300, L383-L520 (Sec. 1.1-1.3, Thm 1.9), L1060-L1135 (Prop 2.1, Remark 2.2), L1340-L1376 (Sec. 3.1 conventions), L1610-L1720 and L2300-L2345 (Props 4.2, 4.3, Cor 4.8). PDF `source/universality.pdf` pages 38-47, 53-54, 85-87 viewed for formulas (overlines on eps-bar, T1/T2, Prop 2.1 proof, Lemma 5.9, Steps 1-2 of (1.15)-(1.16), Lemma A.8); PDF pages 48-52, 55-56 and 81-84 were NOT viewed (transcript used there; formulas are clean). `source/busemann.txt` statements of [BGW26a] Lemmas 2.7, 2.8, 2.14, 2.15, 4.4 (to identify and describe the external leaves). `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`, `graph/anchor-table.md`, `review/source-audit/S2.md`, and the statements of the frozen files `prop_5_7_extension.lean`, `prop_5_7_gradient.lean`, `halfDiskOpen.lean`, `halfDiskPunctured.lean`. BG25 v2 not read (the spec assigns no BG25 passage to slice C; no "as in [BG25]" occurs in my ranges).

**Node and edge counts.** 151 nodes: 127 ordinary (78 step, 2 application, 18 claim, 13 lemma, 3 proposition, 9 display, 1 non-frozen definition `def:5.3.1`, 3 route) + 4 frozen anchors (`prop:5.7.a`, `prop:5.7.b`, `def:halfDiskOpen`, `def:halfDiskPunctured`) + 20 external leaves; the 2 assembly nodes `prop:2.1#proof` and `thm:1.9.va#proof` are counted among the claims. 348 EDGE lines (DEPS plus ROUTES): 260 to nodes of this slice, 24 to the slice's external leaves, 64 to canonical IDs I do not own. A format check with `proof_depgraph.py --check` on a temporary database in the scratchpad (header plus these nodes, plus the coverage) reported only "dangling dependency" for cross-slice IDs. Every node reaches one of `prop:2.1#proof`, `thm:1.9.va#proof`, `prop:5.7.a/b`, or the SDP-only `lem:A.6`/`lem:A.8` (see uncertainty 3).

**Coverage.** 185 `ITEM:` records: all 120 slice-C items of `graph/INVENTORY.md` plus 65 added `inv:Lnnn:slug` items (sub-steps of proofs and unlabeled claims). 179 map to nodes; 6 are EXCLUDED (the five section headings and Figure 7 `inv:figure:7`, whose regions are defined in the proof text). Coverage KIND for the figure is written as `proof-region` because the coverage schema has no `figure` kind.

**Cross-slice edges (canonical IDs I do not own).** `prop:1.5`, `prop:1.7.i`, `prop:1.7.ii`, `prop:1.7.iii`, `prop:1.7.iv`, `prop:2.1` (statement, consumed by `thm:1.9.va#eq1.14` and `eq:5.41`), `prop:4.2.exists_y`, `prop:4.2.i`, `prop:4.2.ii`, `prop:4.2.iii`, `prop:4.2.iv`, `prop:4.2.v`, `prop:4.3.ldp`, `prop:4.5`, `cor:4.8`, `lem:3.5`, `def:3.1`, `def:3.3`, `def:EEvent`, `def:charFunG`, `def:charFunH`, `eq:1.6`, `eq:1.7`, `eq:1.8`, `eq:1.9`, `eq:1.10`, `eq:1.13`, `eq:2.1`, `eq:3.2`, `eq:3.3`. Requests to other slices: the slice-A roots `prop:2.1` and `thm:1.9.va` should list `prop:2.1#proof` and `thm:1.9.va#proof` in DEPS; `rem:2.2` (slice A) should depend on `thm:1.9.va#eq1.14` (the proof of c_L = c_ell/Gamma(1-d_L/2)); slice D consumes `prop:5.7.a/b`, `lem:A.1`-`lem:A.8`, `def:halfDiskOpen`, `def:halfDiskPunctured`.

**Alternate routes.** `lem:5.9` (DEPS `-`, ROUTES three): `lem:5.9#route-fel71` and `lem:5.9#route-bgt87` (the paper's two alternative citations, each a leaf external) beside the AUTO-3/AUTO-5 route `lem:5.9#route-dlqg1` (leaf `ext:dlqg1-tauberian`, modeled by its top-level input only, ERRATA cited in NOTE). No other route in slice C: the Lemma 5.3 mirror coupling is the paper's only route (S2 Q1's option (b), avoiding the mirror, is a Lean-side choice, not a source route).

**SOURCE_GAP nodes (7).** `lem:5.3#planarity-w` and `lem:5.3#z-endpoint-case` (S2 G1), `lem:5.3#E01prime-description` (S2 G2), `lem:5.3#stage-map` (S2 G3), `prop:5.6#U2-growth` (S2 P9: missing upper bound abs(eps)<=2), `thm:1.9.va#step4-moments-AB` (S2 G11: "a direct computation"), `lem:A.6#sin-bound` (S2 G12: "Chebyshev bounds").

**New `ext:` IDs (20, orchestrator to deduplicate).** `ext:bgw26a-lem2.7`, `ext:bgw26a-lem2.8`, `ext:bgw26a-lem2.14`, `ext:bgw26a-lem2.15`, `ext:bgw26a-lem4.4`, `ext:fel71-xii.7-thm1a`, `ext:fel71-xviii.5-thm1`, `ext:fel71-example-c-p447`, `ext:bgt87-cor8.1.7`, `ext:abr01-thm9.17`, `ext:abr01-thm2.4-cor2.5`, `ext:sch14-prop1.21`, `ext:standard-taylor-integral-remainder`, `ext:standard-dominated-convergence`, `ext:standard-doob-maximal-inequality`, `ext:standard-poisson-halfplane`, `ext:standard-schwarz-reflection-harmonic`, `ext:standard-weierstrass-holomorphic-limits`, `ext:standard-minimum-principle-harmonic`, `ext:dlqg1-tauberian` (canonical ID from the spec, first needed here). Likely also cited by slice A/B/D: `ext:bgw26a-lem2.15` (Prop 1.5 footnote 6), `ext:bgw26a-lem2.7/2.8/4.4`, `ext:standard-dominated-convergence`, `ext:standard-schwarz-reflection-harmonic`.

**Uncertainty list.**
1. `eq:5.1` depends on `def:charFunG` / `def:charFunH`, assuming they are the LDP characteristic functions of 2.1 / 4.2 (paper.txt:L1066-L1075); not verified (those anchors belong to A/B).
2. `lem:5.3#mirror-law`: the paper cites [BGW26a, Lemma 2.14] for the bi-infinite walk, but BGW26a Lemma 2.14 is the reflection symmetry (dual weights Omega*, dual law nu*(-x,y)=nu(-y,x)). I modeled it as the provider of the mirror law and flagged the printed formula nu'(i,-j)=nu(j,-i) as a typo (S2 P11). That the reflected map has a KMSW encoding with law nu* (BGW26a Prop 2.11 / Lemma 2.13) is not an explicit dependency; flagged, not a SOURCE_GAP.
3. `lem:A.6` and `lem:A.8` are SDP-only tools; in slice C they feed no slice-C or slice-A root, only slice D (section 6). If D does not cite them they would become "feeds no current root".
4. Granularity: displays that are conclusions of lemmas ((5.5), (5.10)-(5.12), (5.21)-(5.22), (5.26), (A.2)-(A.3), (A.8)-(A.10)) are mapped to the owning lemma node, and displays inside proofs ((5.27)-(5.36), (5.37)-(5.40), (A.4)-(A.21)) to the step nodes, rather than given separate display nodes. Prop 5.2's proof is split in seven steps; Lemma 5.3 in 19.
5. The statement fields of `prop:5.7.a/b` are normalized from the paper (with "after possibly shrinking r0" kept), not from the Lean files; I did not compare them with the frozen Lean reading (AUTO-2, S2 P4/P5).
6. `lem:5.9` has empty DEPS and three route nodes; the two source routes are listed as separate OR routes because the paper joins the citations with "or". Statements of the external leaves from Feller, BGT87, ABR01, Sch14 are transcribed from how the paper uses them, not from the cited books.
7. Locators for sub-steps are paragraph-level (about 2 lines of tolerance); the proof-region extras in Coverage use the same ranges.
8. `eq:5.3`, `eq:5.4`, `eq:5.8`, `eq:5.14`, `eq:5.17`, `eq:5.23`, `eq:5.24`, `eq:5.25` are KIND `claim` (derived statements), while (5.6), (5.9), (5.13), (5.18)-(5.20) are `display` (definitions); this is a judgment call. `thm:1.9.va#step1-notation` carries 10 dependencies because it is the single place where i.i.d. and independence of the Y_r and X_s are used.
9. Mechanical inventory item `inv:lemma:2.14` ("Lemma 2.14]. Define the backward ladder time") is a fragment of the citation [BGW26a, Lemma 2.14]; mapped to `ext:bgw26a-lem2.14`.
10. Transcript issues recorded in NOTEs: overlines dropped (E-4), `gamma in (0,sqrt 2)`, `nu'` typo (P11), "eta from (1.3)" (T1), `nu` exponent clash in Lemma 5.9 (T2), `:=:=` (T6).

**Confirmations.** No Lean evidence was sought (no proof body, status, axiom or `STATUS.md` was read); only the statements of the four frozen files owned by slice C were read, for identity and source statement. No anchor ABI was edited or inferred: the four `FROZEN_*` field sets were copied from `graph/anchor-table.md`. Only `graph/packets/slice-C.md` was written in the project (helper scripts and a temporary lint database live in the scratchpad outside the project); `graph/packets/slice-A.md` and every other file are untouched; nothing was committed, no Lean was run, no subagent was spawned.
