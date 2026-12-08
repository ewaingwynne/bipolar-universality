# Slice D extraction packet (paper.txt L3537-L4569: section 6, the SDP case)

EXTRACTOR: extractor-D/sonnet; EXTRACTION_SPEC frozen 2026-12-07; STATUS: PROPOSED (no node REVIEWED).

## Nodes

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 / AUTO-5 (ERRATA): the route depends on the glue step lem:6.11#step-one-plus-nu-glue, which holds the edge to the canonical leaf ext:dlqg1-tauberian (defined in slice C). Lemma 6.11 is the 1+nu expansion, not the below-one form of Lemma 5.9; the glue from the 1+nu Laplace expansion to the T_2 Laplace transform (Karamata and the monotone density theorem twice) is a SOURCE_GAP step, not a source step. DLQG1 real_tauberian_above_one is the characteristic-function version and is not the provider.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-global-2/sonnet
REVIEWER: reviewer-global-4/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 G11/Q1: not a source step (paper cites a Tauberian theorem); needed by AUTO-3/AUTO-5. reviewer-global-3: the node now depends on the leaf, since its conclusion (the full tail asymptotic) cannot hold without the Tauberian input.


## Coverage

ITEM: inv:heading:L3537
KIND: heading
SOURCE: source/paper.txt#sec6@L3537-L3537
DISPOSITION: EXCLUDED
REASON: section heading; the opening paragraph L3538-3540 is exposition (see inv:L3538:sec6-intro)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.1
KIND: display
SOURCE: source/paper.txt#eq6.1@L3551-L3551
DISPOSITION: NODE eq:6.1
REASON: definition of G and H (SDP characteristic functions), with the laws f, g, h of L3540-3548
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.2
KIND: display
SOURCE: source/paper.txt#eq6.2@L3558-L3558
DISPOSITION: NODE eq:6.2
REASON: definition of eps and delta-bar (bars per PDF p.56, E-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.3
KIND: display
SOURCE: source/paper.txt#eq6.3@L3574-L3574
DISPOSITION: NODE eq:6.3
REASON: the functional equation in expectation form
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L3578
KIND: heading
SOURCE: source/paper.txt#sec6.1@L3578-L3578
DISPOSITION: EXCLUDED
REASON: subsection heading '6.1 Asymptotics for eps(t)/delta(t)'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.1
KIND: lemma
SOURCE: source/paper.txt#lem6.1@L3582-L3587
DISPOSITION: NODE lem:6.1, lem:6.1#expansion, lem:6.1#remainder
REASON: statement node plus the two omitted-proof steps (SOURCE_GAP S3 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.4
KIND: display
SOURCE: source/paper.txt#eq6.4@L3585-L3585
DISPOSITION: NODE lem:6.1
REASON: display (6.4) is the conclusion of Lemma 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:6.2
KIND: proposition
SOURCE: source/paper.txt#prop6.2@L3589-L3617
DISPOSITION: NODE prop:6.2, prop:6.2#bounded, prop:6.2#limit-roots, prop:6.2#select-root, prop:6.2#error-arg-modulus, prop:6.2#negative-t
REASON: statement node plus the five steps of the omitted proof (SOURCE_GAP S3 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.5
KIND: display
SOURCE: source/paper.txt#eq6.5@L3604-L3604
DISPOSITION: NODE prop:6.2, prop:6.2#error-arg-modulus, prop:6.2#negative-t
REASON: display (6.5) is part of the conclusion of Prop 6.2 (t down to 0 and t up to 0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.6
KIND: display
SOURCE: source/paper.txt#eq6.6@L3613-L3613
DISPOSITION: NODE prop:6.2, prop:6.2#error-arg-modulus, prop:6.2#negative-t
REASON: display (6.6) is part of the conclusion of Prop 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.7
KIND: display
SOURCE: source/paper.txt#eq6.7@L3617-L3617
DISPOSITION: NODE prop:6.2, prop:6.2#error-arg-modulus
REASON: display (6.7) is part of the conclusion of Prop 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.3
KIND: lemma
SOURCE: source/paper.txt#lem6.3@L3622-L3622
DISPOSITION: NODE lem:6.3
REASON: statement node (zero means)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3628
KIND: proof-region
SOURCE: source/paper.txt#lem6.3-proof@L3628-L3664
DISPOSITION: NODE lem:6.3#cut-vertices, lem:6.3#mean-nonpositive, lem:6.3#char-fn-taylor, lem:6.3#case-split
REASON: proof of Lemma 6.3 split into the geometric input, the SLLN argument, the characteristic-function expansion, and the case split
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L3642:Dur19
KIND: citation
SOURCE: source/paper.txt#lem6.3-taylor@L3642-L3642
DISPOSITION: NODE ext:dur19-thm3.3.18
REASON: explicitly invoked in the proof of Lemma 6.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:remark:6.4
KIND: claim
SOURCE: source/paper.txt#rem6.4@L3667-L3675
DISPOSITION: NODE rem:6.4, rem:6.4#arg-ranges
REASON: Remark 6.4 is used by the proof of Prop 2.3 (lambda=lambda_+, theta=arccos rho) and by T1; so NOT excluded (ruling R2 exception)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.8
KIND: display
SOURCE: source/paper.txt#eq6.8@L3672-L3672
DISPOSITION: NODE rem:6.4
REASON: display (6.8) is the conclusion of Remark 6.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L3676
KIND: heading
SOURCE: source/paper.txt#sec6.2@L3676-L3676
DISPOSITION: EXCLUDED
REASON: subsection heading '6.2 Choice of logarithm and its properties'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.9
KIND: display
SOURCE: source/paper.txt#eq6.9@L3692-L3692
DISPOSITION: NODE eq:6.9
REASON: definition of eps(z), delta(z) on the closed upper half-plane
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.10
KIND: display
SOURCE: source/paper.txt#eq6.10@L3719-L3719
DISPOSITION: NODE eq:6.10, eq:6.10#route-paper, eq:6.10#route-explicit
REASON: definition of Lzeta_p (6.10); the choice of logarithms is the AUTO-6 route node pair
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.11
KIND: display
SOURCE: source/paper.txt#eq6.11@L3720-L3720
DISPOSITION: NODE eq:6.10, eq:6.10#route-paper, eq:6.10#route-explicit
REASON: definition of Lzeta_r (6.11), same node as (6.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.5
KIND: lemma
SOURCE: source/paper.txt#lem6.5@L3728-L3743
DISPOSITION: NODE lem:6.5, lem:6.5#route-paper, lem:6.5#route-explicit
REASON: statement node plus the paper route and the AUTO-6 explicit-branch route (n=0, m=2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3745
KIND: proof-region
SOURCE: source/paper.txt#lem6.5-proof@L3745-L3877
DISPOSITION: NODE lem:6.5#arg-bookkeeping, lem:6.5#sector-neighbourhood, lem:6.5#integer-constant, lem:6.5#independence-of-s, lem:6.5#negative-axis, lem:6.5#route-paper
REASON: proof of Lemma 6.5: argument bookkeeping and Steps 1-2 as step nodes inside the paper route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.12
KIND: display
SOURCE: source/paper.txt#eq6.12@L3761-L3761
DISPOSITION: NODE lem:6.5#arg-bookkeeping
REASON: (6.12) is a conclusion of the arg bookkeeping
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.13
KIND: display
SOURCE: source/paper.txt#eq6.13@L3766-L3766
DISPOSITION: NODE lem:6.5#arg-bookkeeping
REASON: (6.13) is a conclusion of the arg bookkeeping
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:8
KIND: proof-region
SOURCE: source/paper.txt#fig8@L3786-L3786
DISPOSITION: EXCLUDED
REASON: figure/caption illustrating the construction defined in the text (sectors S'_+, S_+, set U_s); no content used by a proof that is not stated in the text
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.14
KIND: display
SOURCE: source/paper.txt#eq6.14@L3800-L3800
DISPOSITION: NODE lem:6.5#sector-neighbourhood
REASON: (6.14) is inside the sector construction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.15
KIND: display
SOURCE: source/paper.txt#eq6.15@L3812-L3812
DISPOSITION: NODE lem:6.5#sector-neighbourhood
REASON: (6.15) defines U_s
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.16
KIND: display
SOURCE: source/paper.txt#eq6.16@L3837-L3837
DISPOSITION: NODE lem:6.5#integer-constant
REASON: (6.16): Lzeta_p=Log zeta_p+2 pi i n_s
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.17
KIND: display
SOURCE: source/paper.txt#eq6.17@L3843-L3843
DISPOSITION: NODE lem:6.5#integer-constant
REASON: (6.17): Im Lzeta_p on the real interval
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.18
KIND: display
SOURCE: source/paper.txt#eq6.18@L3852-L3852
DISPOSITION: NODE lem:6.5#independence-of-s
REASON: (6.18): independence of n_s of s
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.19
KIND: display
SOURCE: source/paper.txt#eq6.19@L3864-L3864
DISPOSITION: NODE lem:6.5#negative-axis
REASON: (6.19): the negative axis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.6
KIND: lemma
SOURCE: source/paper.txt#lem6.6@L3879-L3890
DISPOSITION: NODE lem:6.6
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3892
KIND: proof-region
SOURCE: source/paper.txt#lem6.6-proof@L3892-L3910
DISPOSITION: NODE lem:6.6#extension, lem:6.6#log-taylor
REASON: proof of Lemma 6.6 as two steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.20
KIND: display
SOURCE: source/paper.txt#eq6.20@L3939-L3939
DISPOSITION: NODE eq:6.20
REASON: definition of T1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.21
KIND: display
SOURCE: source/paper.txt#eq6.21@L3943-L3943
DISPOSITION: NODE eq:6.21
REASON: definition of T2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.22
KIND: display
SOURCE: source/paper.txt#eq6.22@L3949-L3949
DISPOSITION: NODE eq:6.22
REASON: harmonic parts of T1, T2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.7
KIND: lemma
SOURCE: source/paper.txt#lem6.7@L3972-L3977
DISPOSITION: NODE lem:6.7
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.23
KIND: display
SOURCE: source/paper.txt#eq6.23@L3974-L3974
DISPOSITION: NODE lem:6.7, lem:6.7#boundary-estimate
REASON: (6.23) is the first conclusion of Lemma 6.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.24
KIND: display
SOURCE: source/paper.txt#eq6.24@L3976-L3976
DISPOSITION: NODE lem:6.7, lem:6.7#linear-bound
REASON: (6.24) is the second conclusion of Lemma 6.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3978
KIND: proof-region
SOURCE: source/paper.txt#lem6.7-proof@L3978-L3992
DISPOSITION: NODE lem:6.7#boundary-estimate, lem:6.7#linear-bound
REASON: proof of Lemma 6.7 as two steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.25
KIND: display
SOURCE: source/paper.txt#eq6.25@L3994-L3994
DISPOSITION: NODE eq:6.25
REASON: limits and continuous extension to (-r0,r0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.26
KIND: display
SOURCE: source/paper.txt#eq6.26@L4014-L4014
DISPOSITION: NODE eq:6.26
REASON: U1 on the imaginary axis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.27
KIND: display
SOURCE: source/paper.txt#eq6.27@L4019-L4019
DISPOSITION: NODE eq:6.27
REASON: U2 on the imaginary axis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:6.8
KIND: proposition
SOURCE: source/paper.txt#prop6.8@L4028-L4033
DISPOSITION: NODE prop:6.8
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4034
KIND: proof-region
SOURCE: source/paper.txt#prop6.8-proof@L4034-L4056
DISPOSITION: NODE prop:6.8#apply-5.7, prop:6.8#V1-bounded
REASON: proof of Prop 6.8: verification of the hypotheses of Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:6.9
KIND: proposition
SOURCE: source/paper.txt#prop6.9@L4057-L4061
DISPOSITION: NODE prop:6.9
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4062
KIND: proof-region
SOURCE: source/paper.txt#prop6.9-proof@L4062-L4075
DISPOSITION: NODE prop:6.9#apply-5.7, prop:6.9#U2-growth
REASON: proof of Prop 6.9: verification of the hypotheses of Prop 5.7(a)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.10
KIND: lemma
SOURCE: source/paper.txt#lem6.10@L4077-L4080
DISPOSITION: NODE lem:6.10
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4082
KIND: proof-region
SOURCE: source/paper.txt#lem6.10-proof@L4082-L4101
DISPOSITION: NODE lem:6.10#cauchy-riemann-gradient, lem:6.10#cauchy-limit, lem:6.10#U2-limit, ext:standard-cauchy-riemann
REASON: proof of Lemma 6.10 in three steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4111
KIND: proof-region
SOURCE: source/paper.txt#prop2.3-proof@L4111-L4196
DISPOSITION: NODE prop:2.3#proof, prop:2.3#log-limits, prop:2.3#iy-signs, prop:2.3#eps-delta-asymptotics, prop:2.3#m-minus-n, prop:2.3#theta-value
REASON: proof of Prop 2.3 (assembly node plus the steps; the exclusion argument and explicit routes are separate items)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.29
KIND: display
SOURCE: source/paper.txt#eq6.29@L4137-L4137
DISPOSITION: NODE prop:2.3#log-limits
REASON: (6.29): modulus of zeta_r(iy)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.30
KIND: display
SOURCE: source/paper.txt#eq6.30@L4149-L4149
DISPOSITION: NODE prop:2.3#eps-delta-asymptotics
REASON: (6.30)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.31
KIND: display
SOURCE: source/paper.txt#eq6.31@L4153-L4153
DISPOSITION: NODE prop:2.3#eps-delta-asymptotics
REASON: (6.31)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.32
KIND: display
SOURCE: source/paper.txt#eq6.32@L4186-L4186
DISPOSITION: NODE prop:2.3#exclude-alpha-gt-2
REASON: (6.32): the hypothesis alpha>2 of the exclusion argument
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L4193
KIND: claim
SOURCE: source/paper.txt#eq6.32-fatou@L4193-L4193
DISPOSITION: NODE prop:2.3#exclude-alpha-gt-2
REASON: mechanical mis-detection: L4193 is the garbled fraction of the Fatou display in the exclusion of alpha>2, not a heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L4199
KIND: heading
SOURCE: source/paper.txt#sec6.3@L4199-L4199
DISPOSITION: EXCLUDED
REASON: subsection heading '6.3 Tail asymptotics'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.11
KIND: lemma
SOURCE: source/paper.txt#lem6.11@L4203-L4214
DISPOSITION: NODE lem:6.11, lem:6.11#route-bgt87, lem:6.11#route-dlqg1, lem:6.11#step-one-plus-nu-glue
REASON: statement node with the source route and the AUTO-3/AUTO-5 route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L4203:BGT87
KIND: citation
SOURCE: source/paper.txt#lem6.11@L4203-L4203
DISPOSITION: NODE ext:bgt87-thm8.1.6
REASON: the cited Tauberian theorem is the leaf of the source route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4216
KIND: proof-region
SOURCE: source/paper.txt#thm1.9-vb-1.18@L4216-L4221
DISPOSITION: NODE thm:1.9.vb#eq1.18
REASON: proof of (1.18) and the relation of Remark 2.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.33
KIND: display
SOURCE: source/paper.txt#eq6.33@L4224-L4224
DISPOSITION: NODE eq:6.33
REASON: tail of Y(1)-Y(0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:6.12
KIND: lemma
SOURCE: source/paper.txt#lem6.12@L4230-L4237
DISPOSITION: NODE lem:6.12
REASON: statement node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.34
KIND: display
SOURCE: source/paper.txt#eq6.34@L4236-L4236
DISPOSITION: NODE lem:6.12
REASON: (6.34) is the conclusion of Lemma 6.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4243
KIND: proof-region
SOURCE: source/paper.txt#lem6.12-proof@L4243-L4416
DISPOSITION: NODE lem:6.12#reduction, lem:6.12#truncation, lem:6.12#truncated-variance, lem:6.12#bennett-bound, eq:6.39, lem:6.12#lower-tail
REASON: proof of Lemma 6.12: two steps, split into the reduction, truncation, variance, Bennett, mgf and lower-tail nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.35
KIND: display
SOURCE: source/paper.txt#eq6.35@L4252-L4252
DISPOSITION: NODE lem:6.12#truncation
REASON: (6.35)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.36
KIND: display
SOURCE: source/paper.txt#eq6.36@L4258-L4258
DISPOSITION: NODE lem:6.12#truncation
REASON: (6.36)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.37
KIND: display
SOURCE: source/paper.txt#eq6.37@L4269-L4269
DISPOSITION: NODE lem:6.12#truncation
REASON: (6.37)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L4282:DL01
KIND: citation
SOURCE: source/paper.txt#lem6.12-step1@L4282-L4282
DISPOSITION: NODE ext:dl01-bennett
REASON: Bennett's inequality explicitly invoked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.38
KIND: display
SOURCE: source/paper.txt#eq6.38@L4316-L4316
DISPOSITION: NODE lem:6.12#bennett-bound
REASON: (6.38)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.39
KIND: display
SOURCE: source/paper.txt#eq6.39@L4339-L4339
DISPOSITION: NODE eq:6.39
REASON: mgf bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L4421
KIND: proof-region
SOURCE: source/paper.txt#vb-proof@L4421-L4569
DISPOSITION: NODE thm:1.9.vb#step1-notation, thm:1.9.vb#step1-mixture, eq:6.40, thm:1.9.vb#step2-conditional, thm:1.9.vb#step3-uniform-bound, thm:1.9.vb#step3-dominated, thm:1.9.vb#step4-centered, thm:1.9.vb#proof, thm:1.9.vb_centered#proof
REASON: proof of (1.19)-(1.20) (Steps 1-3) and of the centered claim (Step 4), as step nodes plus the two assembly nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:6.40
KIND: display
SOURCE: source/paper.txt#eq6.40@L4463-L4463
DISPOSITION: NODE eq:6.40
REASON: tails of T_m and S_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3538:sec6-intro
KIND: proof-region
SOURCE: source/paper.txt#sec6-intro@L3538-L3539
DISPOSITION: EXCLUDED
REASON: exposition: the section carries out the strategy of section 2.3; no claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3540:laws-fgh
KIND: definition
SOURCE: source/paper.txt#eq6.1@L3540-L3552
DISPOSITION: NODE eq:6.1
REASON: definitions of f, g, h and their supports (g,h on Z>=-1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3561:nonvanishing
KIND: claim
SOURCE: source/paper.txt#eq6.2-nonvanishing@L3561-L3565
DISPOSITION: NODE eq:6.2#nonvanishing
REASON: existence of r>0 with eps, delta-bar non-zero on (-r,r)\{0}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3566:prop43-equation
KIND: claim
SOURCE: source/paper.txt#eq6.3@L3566-L3573
DISPOSITION: NODE eq:6.3
REASON: the displayed equation from Prop 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3580:lem61-proof-omitted
KIND: proof-region
SOURCE: source/paper.txt#lem6.1-proof-omitted@L3580-L3581
DISPOSITION: NODE lem:6.1#expansion, lem:6.1#remainder, prop:6.2#bounded, prop:6.2#limit-roots, prop:6.2#select-root, prop:6.2#error-arg-modulus, prop:6.2#negative-t
REASON: 'We omit their proofs, since they are very similar to the corresponding proofs in the LDP case': modeled as SOURCE_GAP step nodes (S3 G1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3629:lem63-cut-vertices
KIND: proof-region
SOURCE: source/paper.txt#lem6.3-cut-vertices@L3629-L3635
DISPOSITION: NODE lem:6.3#cut-vertices, ext:bgw26a-prop3.3
REASON: geometric half of Lemma 6.3 with the cited [BGW26a, Prop 3.3] (SOURCE_GAP S3 P2/G2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3633:lem63-slln
KIND: proof-region
SOURCE: source/paper.txt#lem6.3-slln@L3633-L3637
DISPOSITION: NODE lem:6.3#mean-nonpositive, ext:standard-slln
REASON: E[X]<=0 by the law of large numbers (SOURCE_GAP S3 G3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3638:lem63-taylor
KIND: proof-region
SOURCE: source/paper.txt#lem6.3-taylor@L3638-L3643
DISPOSITION: NODE lem:6.3#char-fn-taylor
REASON: first-order expansion of G and H
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3644:lem63-case-split
KIND: proof-region
SOURCE: source/paper.txt#lem6.3-cases@L3644-L3664
DISPOSITION: NODE lem:6.3#case-split
REASON: three cases a,b all contradicting (6.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3677:GH-extension
KIND: claim
SOURCE: source/paper.txt#eq6.9@L3677-L3700
DISPOSITION: NODE eq:6.9
REASON: extension of G,H to the closed upper half-plane via Lemma A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3712:choice-of-logarithms
KIND: claim
SOURCE: source/paper.txt#eq6.10@L3700-L3724
DISPOSITION: NODE eq:6.10, eq:6.10#route-paper, eq:6.10#route-explicit
REASON: existence of holomorphic logarithms of eps, delta on D^o (Lemma A.8): paper route and AUTO-6 explicit route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3725:lem65-motivation
KIND: proof-region
SOURCE: source/paper.txt#sec6.2-motive@L3725-L3727
DISPOSITION: EXCLUDED
REASON: transition sentence announcing how Lemma 6.5 will be used
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3745:lem65-nonvanishing
KIND: proof-region
SOURCE: source/paper.txt#lem6.5-proof@L3745-L3785
DISPOSITION: NODE lem:6.5#arg-bookkeeping
REASON: non-vanishing of zeta_p on D^+, congruence of arguments and (6.12)-(6.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3796:lem65-step1
KIND: proof-region
SOURCE: source/paper.txt#lem6.5-step1@L3796-L3859
DISPOSITION: NODE lem:6.5#sector-neighbourhood, lem:6.5#integer-constant, lem:6.5#independence-of-s
REASON: Step 1: extension to the positive real axis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3860:lem65-step2
KIND: proof-region
SOURCE: source/paper.txt#lem6.5-step2@L3860-L3871
DISPOSITION: NODE lem:6.5#negative-axis
REASON: Step 2: extension to the negative real axis
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3872:lem65-assembly
KIND: proof-region
SOURCE: source/paper.txt#lem6.5-step2@L3872-L3877
DISPOSITION: NODE lem:6.5#route-paper, lem:6.5
REASON: D^+=D^o u (0,r0) u (-r0,0): the two extensions combine to the continuous extension of Lzeta_p
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3904:roadmap-6.2
KIND: proof-region
SOURCE: source/paper.txt#sec6.2-roadmap@L3904-L3927
DISPOSITION: EXCLUDED
REASON: exposition: roadmap of the argument and differences with section 5; no new claim (the differences are re-derived in the nodes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L3928
KIND: heading
SOURCE: source/paper.txt#sec6.2.1@L3928-L3928
DISPOSITION: EXCLUDED
REASON: subsubsection heading '6.2.1'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3946:T-regularity
KIND: claim
SOURCE: source/paper.txt#eq6.22@L3946-L3952
DISPOSITION: NODE eq:6.22
REASON: T1, T2 holomorphic, T1 and Re T2 extend continuously, harmonic conjugates
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3953:T-boundary-values
KIND: claim
SOURCE: source/paper.txt#eq6.22-boundary@L3953-L3971
DISPOSITION: NODE eq:6.22#boundary-values
REASON: boundary values of V1 and U2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3993:limits-6.25
KIND: claim
SOURCE: source/paper.txt#eq6.25@L3993-L3998
DISPOSITION: NODE eq:6.25
REASON: limits (6.25) and the extension V1(0)=U2(0)=0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3999:imag-axis
KIND: claim
SOURCE: source/paper.txt#eq6.26@L3999-L4021
DISPOSITION: NODE eq:6.26, eq:6.27
REASON: computation of T1(iy), T2(iy), giving (6.26), (6.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4022:encoded-by-harmonic
KIND: proof-region
SOURCE: source/paper.txt#eq6.27@L4022-L4024
DISPOSITION: EXCLUDED
REASON: exposition: the Laplace asymptotics are encoded by U1, U2 on the imaginary axis; no claim beyond (6.26)-(6.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4045:footnote-23
KIND: proof-region
SOURCE: source/paper.txt#fn23@L4045-L4048
DISPOSITION: EXCLUDED
REASON: footnote 23: remark that the continuous extension is only on the real interval; no content used by a proof beyond item (ii) of Prop 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L4026
KIND: heading
SOURCE: source/paper.txt#sec6.2.2@L4026-L4026
DISPOSITION: EXCLUDED
REASON: subsubsection heading '6.2.2'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L4076
KIND: heading
SOURCE: source/paper.txt#sec6.2.3@L4076-L4076
DISPOSITION: EXCLUDED
REASON: subsubsection heading '6.2.3'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4103:combining-6.10
KIND: claim
SOURCE: source/paper.txt#prop2.3-proof@L4103-L4108
DISPOSITION: NODE prop:2.3#log-limits, eq:6.9
REASON: combination of Lemma 6.10 with (6.26),(6.27): asymptotics of Psi, Phi
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4134:eq-6.28
KIND: display
SOURCE: source/paper.txt#eq6.28@L4134-L4134
DISPOSITION: NODE prop:2.3#log-limits
REASON: display (6.28) (absent from the mechanical inventory)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4140:signs-iy
KIND: proof-region
SOURCE: source/paper.txt#prop2.3-proof@L4140-L4145
DISPOSITION: NODE prop:2.3#iy-signs, ext:standard-jensen
REASON: eps(iy), delta(iy) real and non-positive (Jensen, Lemma 6.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4156:m-minus-n
KIND: proof-region
SOURCE: source/paper.txt#prop2.3-proof@L4156-L4162
DISPOSITION: NODE prop:2.3#m-minus-n, prop:2.3#m-minus-n#route-exclusion, prop:2.3#m-minus-n#route-explicit, prop:2.3#nm-invariance, prop:2.3#theta-value
REASON: identification m-n=2 and the exponent (m-n)-theta/pi=1+gamma^2/4: paper route, AUTO-6 explicit route, invariance (SOURCE_GAP S3 P6) and the value of the exponent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4163:exclude-lt-1
KIND: proof-region
SOURCE: source/paper.txt#prop2.3-proof@L4163-L4181
DISPOSITION: NODE prop:2.3#exclude-alpha-lt-1
REASON: exclusion of alpha<1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4182:exclude-gt-2
KIND: proof-region
SOURCE: source/paper.txt#prop2.3-proof@L4182-L4196
DISPOSITION: NODE prop:2.3#exclude-alpha-gt-2, ext:standard-fatou
REASON: exclusion of alpha>2 via Fatou
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4222:eq-6.33-proof
KIND: proof-region
SOURCE: source/paper.txt#eq6.33@L4222-L4225
DISPOSITION: NODE eq:6.33
REASON: 'Exactly in the same way' proof of (6.33)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4228:roadmap-1.19
KIND: proof-region
SOURCE: source/paper.txt#vb-roadmap@L4228-L4228
DISPOSITION: EXCLUDED
REASON: exposition: roadmap of the proof of (1.19)-(1.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4247:lem612-reduction
KIND: proof-region
SOURCE: source/paper.txt#lem6.12-reduction@L4244-L4251
DISPOSITION: NODE lem:6.12#reduction
REASON: trivial cases and large-parameter reduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4273:lem612-variance
KIND: proof-region
SOURCE: source/paper.txt#lem6.12-step1@L4273-L4283
DISPOSITION: NODE lem:6.12#truncated-variance
REASON: second-moment bound for the truncated variables
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4379:lem612-lower-tail
KIND: proof-region
SOURCE: source/paper.txt#lem6.12-step2@L4379-L4416
DISPOSITION: NODE lem:6.12#lower-tail
REASON: Markov bound and choice of lambda
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4424:vb-step1
KIND: proof-region
SOURCE: source/paper.txt#vb-step1@L4424-L4435
DISPOSITION: NODE thm:1.9.vb#step1-notation
REASON: Step 1: notation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4437:vb-step1-mixture
KIND: proof-region
SOURCE: source/paper.txt#vb-step1@L4437-L4458
DISPOSITION: NODE thm:1.9.vb#step1-mixture
REASON: Step 1: Cor 4.8 representation and P(E^k_ij)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4460:vb-step2
KIND: proof-region
SOURCE: source/paper.txt#vb-step2@L4460-L4482
DISPOSITION: NODE thm:1.9.vb#step2-conditional, eq:6.40
REASON: Step 2: conditional tail asymptotics
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4485:vb-step3-uniform
KIND: proof-region
SOURCE: source/paper.txt#vb-step3@L4485-L4525
DISPOSITION: NODE thm:1.9.vb#step3-uniform-bound, lem:6.12
REASON: Step 3: uniform bound via Lemma 6.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4526:vb-step3-moments
KIND: proof-region
SOURCE: source/paper.txt#vb-step3@L4526-L4532
DISPOSITION: NODE thm:1.9.vb#step3-dominated
REASON: E[A], E[B] and integrability ('a direct computation'); the computation is the one of slice C (thm:1.9.va#step4-moments-AB, SOURCE_GAP S2 G11), cited as a dependency of the dominated-convergence node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4532:vb-step3-dominated
KIND: proof-region
SOURCE: source/paper.txt#vb-step3@L4532-L4545
DISPOSITION: NODE thm:1.9.vb#step3-dominated
REASON: dominated convergence for the mixture
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L4546:vb-step4
KIND: proof-region
SOURCE: source/paper.txt#vb-step4@L4546-L4569
DISPOSITION: NODE thm:1.9.vb#step4-centered, thm:1.9.vb_centered#proof
REASON: Step 4: E[X(0)-X(-1)]=0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3630:cite-BGW26a-prop3.3
KIND: citation
SOURCE: source/paper.txt#lem6.3-cut-vertices@L3630-L3630
DISPOSITION: NODE ext:bgw26a-prop3.3
REASON: [BGW26a, Proposition 3.3] explicitly invoked in the proof of Lemma 6.3 (not in the mechanical inventory)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

## Report

**Source ranges read.** `source/paper.txt` L3537-L4569 (slice D) in full, and the PDF `source/universality.pdf` pages 56-72 (all of section 6 up to the start of section 7) for every formula; the PDF confirms the bars: `delta-bar(t) := 1 - conj(H(t)) = 1 - H(-t)` in (6.2), `conj(lambda)` in (6.5), `delta-bar` in (6.3)-(6.7) and in the error terms of Lemmas 6.5-6.7, `delta(t) = conj(delta-bar(t))` on p.59 (E-4). Read-only context: L389-L520 (Prop 1.5, 1.7, Thm 1.9 statements and (1.13)), L1100-L1135 (Props 2.3, Remark 2.4), L1610-L1700 and L2300-L2345 (Props 4.2, 4.3, Cor 4.8). `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/EXTRACTOR_BRIEF.md`, `graph/INVENTORY.md` (slice D rows), `graph/anchor-table.md` (slice D owns no frozen anchor: every theorem/definition anchor touched here is owned by A, B or C), `review/source-audit/S3.md` in full (all SOURCE_GAP notes cite its IDs), and the already written packets `graph/packets/slice-A.md` and `slice-C.md` (node IDs and statements). Not read: BG25 v2 (the spec assigns no BG25 passage to slice D; "the same proof as (5.42)/(5.45)" refers to section 5.4 of this paper), `source/busemann.txt` (the statement of [BGW26a, Prop 3.3] in `ext:bgw26a-prop3.3` is taken from the description in S3 P2, not from the companion paper), PDF pages 48-50 (Prop 5.7 is consumed through slice C's anchors), any Lean file (not even the frozen ones: slice D owns no anchor).

**Node and edge counts.** 95 nodes: 87 ordinary (49 step, 14 claim, 8 lemma, 8 route, 5 display, 3 proposition; the 3 assembly nodes `prop:2.3#proof`, `thm:1.9.vb#proof`, `thm:1.9.vb_centered#proof` are claims) plus 8 external leaves; 0 frozen anchors. 337 EDGE lines (DEPS plus ROUTES): 197 to nodes of this slice (8 of them to the slice's own externals, 8 route edges), 140 to canonical IDs of other slices (56 distinct IDs). A structural check with `proof_depgraph.py --report` on a temporary database in the scratchpad (slices A and C node sections plus stubs for the slice-B IDs plus this slice) reported no error on any slice-D node or coverage record (only the expected stub and header errors of the temporary file); every slice-D node reaches one of the three assembly nodes; no cycle.

**Coverage.** 116 `ITEM:` records: all 71 slice-D items of `graph/INVENTORY.md` plus 45 added `inv:Lnnn:slug` items (sub-steps of proofs, the missing display (6.28), a citation not in the inventory, transition/roadmap paragraphs, subsubsection headings, footnote 23). 102 map to nodes; 14 are EXCLUDED: 7 headings (`inv:heading:L3537`, `L3578`, `L3676`, `L4199` from the inventory; `L3928`, `L4026`, `L4076` added), `inv:figure:8` (kind written `proof-region`, the schema has no `figure`), and 6 exposition paragraphs (`inv:L3538:sec6-intro`, `inv:L3725:lem65-motivation`, `inv:L3904:roadmap-6.2`, `inv:L4022:encoded-by-harmonic`, `inv:L4045:footnote-23`, `inv:L4228:roadmap-1.19`). The mechanical item `inv:heading:L4193` is a garbled display fragment of the Fatou computation, not a heading: mapped to `prop:2.3#exclude-alpha-gt-2`. Remark 6.4 (`inv:remark:6.4`) is NOT excluded because the proof of Prop 2.3 and the definition of T1 use it (ruling R2 exception).

**Cross-slice edges (canonical IDs I do not own).** From A: `prop:1.5`, `prop:1.7.i`-`prop:1.7.iv`, `prop:2.3` (statement, consumed by `thm:1.9.vb#eq1.18` and `eq:6.33`), `eq:1.6`-`eq:1.9`, `eq:1.10#gamma-exists`, `def:rhoOfGamma`, `def:gammaOf`, `def:dS`, `def:laplacePsi`, `def:laplacePhi`, `eq:2.4#support-sdp`, `eq:3.2`, `eq:3.3`, `def:1.4#xk`, `ext:bgw26a-prop4.1`. From B (IDs taken from `graph/anchor-table.md`, not yet seen as nodes): `prop:4.2.exists_y`, `prop:4.2.i`-`prop:4.2.v`, `prop:4.3.sdp`, `prop:4.5`, `cor:4.8`, `def:EEvent`, `def:charFunG`, `def:charFunH`. From C: `prop:5.7.a`, `prop:5.7.b`, `def:halfDiskOpen`, `def:halfDiskPunctured`, `lem:A.1`, `lem:A.3`, `lem:A.4`, `lem:A.6`, `lem:A.8` and its steps `lem:A.8#M-region`, `#epsilon-formula`, `#lower-bound`, `#upper-bound`, `eq:5.6`, `eq:5.7`, `eq:5.9`, `eq:5.45`, `thm:1.9.va#step2-lower`, `#step2-upper`, `#step3-left`, `#step4-moments-AB`, `ext:standard-dominated-convergence`, `ext:dlqg1-tauberian`. Requests: slice A's `rem:2.4` (already depends on `lem:6.11`) should also depend on `thm:1.9.vb#eq1.18` (the proof of the relation c_S = c_s (d_S/2-1)/Gamma(2-d_S/2)); `prop:2.3`, `thm:1.9.vb`, `thm:1.9.vb_centered` already list the three assembly nodes; slice C's `lem:A.6` and `lem:A.8` now feed roots through `rem:6.4#arg-ranges`, `eq:6.10#route-paper`/`route-explicit` and `prop:6.8/6.9`, so they are not orphans.

**Alternate routes (8 route nodes).** (1) AUTO-6, three owners that must be taken consistently: `eq:6.10` (choice of the logarithms Leps, Ldelta, Lzeta_p, Lzeta_r): `eq:6.10#route-paper` (abstract logarithms through Lemma A.8) beside `eq:6.10#route-explicit` (L_eps = 2 Log z + Log(eps/z^2), top-level inputs only); `lem:6.5` (extension and the integers n, m): `lem:6.5#route-paper` (sectors, connectedness, Steps 1-2 as step nodes) beside `lem:6.5#route-explicit` (n=0, m=2); `prop:2.3#m-minus-n` (m-n=2): `prop:2.3#m-minus-n#route-exclusion` (the exponent bounds alpha in [1,2], two exclusion steps) beside `prop:2.3#m-minus-n#route-explicit` (with the invariance step `prop:2.3#nm-invariance`). (2) AUTO-3/AUTO-5: `lem:6.11` (DEPS `-`, ROUTES two): source route `lem:6.11#route-bgt87` (leaf `ext:bgt87-thm8.1.6`) beside `lem:6.11#route-dlqg1` (leaf `ext:dlqg1-tauberian`, owned by slice C). Cor 1.13's skip-free route is not in this slice.

**SOURCE_GAP nodes (13).** `lem:6.1#expansion`, `lem:6.1#remainder`, `prop:6.2#bounded`, `prop:6.2#limit-roots`, `prop:6.2#select-root`, `prop:6.2#error-arg-modulus`, `prop:6.2#negative-t` (S3 G1: proofs omitted, "very similar to the LDP case"), `lem:6.3#cut-vertices` (S3 P2/P3/G2: the geodesic-inclusion sentence), `lem:6.3#mean-nonpositive` (S3 G3: law of large numbers with infinite mean), `rem:6.4#arg-ranges` (S3 P1: "for all t in (0,pi)"), `lem:6.7#boundary-estimate` (S3 P4: (6.23) needs one more shrink of r0), `prop:2.3#nm-invariance` (S3 P6: not in the paper, needed for the explicit route), `thm:1.9.vb#step3-uniform-bound` (S3 P9: the tail bound for real t >= 1 and the constant C0). Reused gap, not mine: `thm:1.9.va#step4-moments-AB` (S2 G11, "a direct computation" of E[A], E[B]).

**New `ext:` IDs (8, orchestrator to deduplicate).** `ext:bgt87-thm8.1.6`, `ext:dur19-thm3.3.18`, `ext:dl01-bennett`, `ext:bgw26a-prop3.3`, `ext:standard-jensen`, `ext:standard-fatou`, `ext:standard-slln`, `ext:standard-cauchy-riemann`. Likely also cited by slice E or others: `ext:standard-jensen`, `ext:standard-fatou`. The union bound and Markov's inequality are below the step threshold and are not leaves.

**Uncertainty list.**
1. Slice-B IDs (`prop:4.3.sdp`, `prop:4.5`, `cor:4.8`, `def:EEvent`, `def:charFunG`, `def:charFunH`, `prop:4.2.*`) come from the anchor table, not from a slice-B packet. `eq:6.1` assumes `def:charFunG/H` are the SDP characteristic functions e^{+isk} of (2.4)/(4.2).
2. The AUTO-6 modeling needs a judgment: I put the route pairs on three nodes (`eq:6.10`, `lem:6.5`, `prop:2.3#m-minus-n`) because the explicit branch changes the construction of the logarithms, the proof of Lemma 6.5 and the determination of m-n. Taking the paper route for one and the explicit route for another is consistent only because m-n and T1 are branch independent (`prop:2.3#nm-invariance`). Consumers of the bounds (A.10) (`prop:6.8#V1-bounded`, `prop:6.9#U2-growth`) cite `lem:A.8` directly as the paper does; for the explicit branch these bounds transfer by a constant shift (not a node). The orchestrator may prefer a single route pair.
3. `lem:6.11#route-dlqg1` is modeled by its top-level input only (spec). The glue from the 1+nu Laplace expansion to the tail-sum Laplace transform (S3 G11, Q1) is a non-trivial Lean-side bridge that is not exposed as a node; slice C's `ext:dlqg1-tauberian` describes the below-one pgf-defect form, which is not Lemma 6.11's hypothesis.
4. The omitted proofs of Lemma 6.1 and Prop 6.2 are modeled as SOURCE_GAP steps with edges only to the shared Taylor displays `eq:5.6`, `eq:5.7` and the roots display `eq:5.9`, not to the LDP lemma nodes (S3 section 3: one abstract lemma for both cases). A reviewer may want an edge to `lem:5.1`/`prop:5.2` instead.
5. `eq:6.40`, `thm:1.9.vb#step2-conditional` depend on `thm:1.9.va#step2-lower/upper`, `step3-left` and `eq:5.45` as templates of "identical"/"same" proofs (listed changes: non-negative Z>=0 summands with exponent d_S/2 in (1,2), roles of S and T swapped, deterministic shift a-b); these LDP nodes are stated for the LDP variables, so the real dependency is an abstract lemma on sums with regularly varying tails.
6. `ext:bgw26a-prop3.3` is described from S3 P2 only (busemann.txt not read); the identification of the quadrant map with the region of M_{0,inf} is `ext:bgw26a-prop4.1` (slice A).
7. `lem:6.12` and the Bennett proof: S3 G12 suggests DLQG1 `heavyTail_maximal` as a Lean route; it is not an adopted AUTO decision, so no route node.
8. Remark 6.4 is kept as a node (not excluded). `rem:6.4#arg-ranges` needs eps, delta-bar != 0 on the range (S3 P1); I restricted nothing in the SOURCE fields, the repair is in NOTE.
9. alpha = d_S/2 is printed as in (1,2) but lies in (1,3/2) (S3 T2); recorded in NOTE only, SOURCE fields follow the paper.
10. Locators are paragraph-level, with a tolerance of about two lines (Lemma 6.5 Steps 1-2, Lemma 6.12 steps, Props 6.8-6.9 items). Coverage `proof-region` items inside the same range reuse these ranges.
11. `lem:6.6#extension` and `lem:6.5#arg-bookkeeping` rely on "after possibly shrinking r0" with the explicit radii of S3 P5; r0 is existential in the SOURCE fields (AUTO-4).

**Confirmations.** No Lean evidence was sought (no proof body, status, axiom, `STATUS.md`, `Internal/`, `Infrastructure/`, `.lake/`, `review/plans/` or `review/approvals/` was read; no Lean file at all was read); no anchor ABI was edited or inferred (slice D owns no frozen anchor; all `FROZEN_*` fields are `-`); only `graph/packets/slice-D.md` was written in the project (generator scripts and a temporary lint database live in the scratchpad outside the project); `graph/packets/slice-A.md`, `slice-B.md`, `slice-C.md` and every other file are untouched; nothing was committed, no Lean was run, no subagent was spawned.
