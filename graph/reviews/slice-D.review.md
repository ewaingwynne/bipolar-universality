# Slice D topology review

REVIEWER: reviewer-D/sonnet
SLICE: D (L3537-L4569, section 6; Prop 2.3 proof; proofs of Thm 1.9 (vb) and its centering)
RECORDS REVIEWED: the 95 nodes with EXTRACTOR extractor-D/sonnet (DEPGRAPH.md) and the 116 coverage items with EXTRACTOR extractor-D/sonnet (DEPGRAPH_COVERAGE.md). The orchestrator's merge edits (eq:3.1 on prop:2.3#eps-delta-asymptotics; rem:2.4 on thm:1.9.vb#step1-notation; ext-node attachments in coverage) sit inside these records and were judged as part of them.

Source spans re-read: paper.txt L3537-L4569 in full (section 6, Lemmas 6.1-6.12, Props 6.2, 6.8, 6.9, Remark 6.4, (6.1)-(6.40), proof of Prop 2.3, proof of (1.18)-(1.21) and Step 4); L455-L515 (Prop 1.7 (iii)-(iv), Thm 1.9 (vb) statement); L1060-L1140 (Props 2.1, 2.3, Remarks 2.2, 2.4, (2.4)-(2.5)); L1335-L1366 (conventions (3.1)-(3.3)); PDF pages 56, 57, 67 (bars in (6.2), (6.3), (6.5), (6.34); statement of Lemmas 6.11 and 6.12). Also read: EXTRACTION_SPEC.md, ERRATA.md (R2, AUTO-3..7, AUTO-15, E-4), inventory.json (all 71 slice D items), anchor-table identity (slice D owns no frozen anchor; every FROZEN_* field of the 95 nodes is `-`), and the merged statements of lem:A.1/A.3/A.4/A.6/A.8, prop:5.7.a/b, eq:5.9, eq:5.7, cor:4.8, prop:4.5, prop:4.2.v, prop:4.3.sdp, def:charFunG/H, def:laplacePsi, prop:2.3, thm:1.9.vb, thm:1.9.vb_centered, rem:2.4, eq:3.1, eq:2.4#support-sdp, thm:1.9.va#step2-step4 and eq:5.42/5.45 (context only). busemann.txt L1559-L1590 (statement of [BGW26a, Prop 3.3]). I did not read the source audits S1-S4; SOURCE_GAP notes citing them were judged against the raw source. No Lean file was read.

Mechanical checks (all clean for slice D): every DEPS/ROUTES target exists in DEPGRAPH.md; the EDGE set of every node equals DEPS union ROUTES; field order is the template order; all nodes carry TOPOLOGY_STATUS PROPOSED and FROZEN_* `-`; ROUTE_FOR of the eight route nodes matches the ROUTES of their targets; every inventory item of slice D has a coverage record, every slice D node is named by some coverage item, and every coverage item that names a node names an existing slice D node.

Tally: nodes 95 reviewed, 88 PASS, 7 FAIL. Coverage items 116 reviewed, 116 PASS, 0 FAIL. New records proposed: none.

Judgement on the orchestrator's decisions (made independently):
- eq:3.1 on prop:2.3#eps-delta-asymptotics: the dependency is legitimate only as the paper's global square-root convention (3.1) (the roots in (6.30)-(6.31) are of positive reals, where (3.1) is the positive root, so it is vacuous). As in slice C the EDGE locator is wrong: it cites eq:3.1's own span L1343-L1354, not the consumer's use site (L4146-L4155). Keep the edge, correct the locator (F1).
- rem:2.4 on thm:1.9.vb#step1-notation, locator L4432-L4434: ACCEPTED. L4432-L4434 is exactly "with c_S = c_s ... as in Remark 2.4"; it is the consumer's use site. rem:2.4 itself depends on thm:1.9.vb#eq1.18 (its proof), which step1-notation also lists, so the edge is transitively implied, but the source cites the remark explicitly and R2/AUTO-15 require the node to feed a root; no cycle. Keep.
- Ext-node attachments (ext:bgw26a-prop3.3 to inv:L3629 and inv:L3630, ext:standard-slln to inv:L3633, ext:standard-jensen to inv:L4140, ext:standard-fatou to inv:L4182, ext:standard-cauchy-riemann to inv:proof:L4082, ext:dur19 to inv:cite:L3642, ext:bgt87 to inv:cite:L4203, ext:dl01 to inv:cite:L4282): ACCEPTED, each external is cited in the paragraph its item covers. ext:standard-dominated-convergence (used in lem:6.1#remainder and thm:1.9.vb#step3-dominated) is owned by slice C and is not attached in slice D coverage; acceptable.
- AUTO-3/AUTO-5 for Lemma 6.11: accepted. lem:6.11 has empty DEPS and the two routes (BGT87 citation; ext:dlqg1-tauberian). The integer-valued restriction of the DLQG1 route is discharged at both consumers (thm:1.9.vb#eq1.18 via prop:1.7.iii and eq:2.4#support-sdp; eq:6.33 via prop:4.2.iii). nu in (0,1), mu1=1, C=c_s>0 are discharged at eq1.18 through prop:2.3 and def:dS.
- AUTO-6 explicit logarithm: accepted as route nodes beside the abstract logarithm (eq:6.10, lem:6.5, prop:2.3#m-minus-n). Observation, no verdict change: the routes are coupled in prose only (NOTE: "must be taken together"). In DEPGRAPH semantics lem:6.5 can be closed through lem:6.5#route-explicit (n=0, m=2 for the explicit Lzeta_p) while eq:6.10 is closed through the abstract route; n, m are properties of one fixed Lzeta_p, so the orchestrator should keep the NOTE-level coupling (or add eq:6.10#route-explicit to lem:6.5#route-explicit DEPS if the lint allows an edge to a route node). Likewise prop:2.3#m-minus-n#route-explicit re-lists the A.8 inputs instead of consuming lem:6.5#route-explicit, which is where n=0, m=2 is derived; harmless but duplicated.
- Remark 6.4 kept as a node (used in the proof of Prop 2.3 L4156 and in the definition of T1): accepted. rem:6.4#arg-ranges correctly exposes SOURCE_GAP S3 P1 (stated for (0,pi); A.6 gives the closed quadrant and nonvanishing only near 0).

Other observations (no verdict change):
- The SOURCE_GAP steps (lem:6.1, prop:6.2 steps for the omitted proofs; lem:6.3#cut-vertices, #mean-nonpositive; lem:6.7#boundary-estimate; thm:1.9.vb#step3-uniform-bound; prop:2.3#nm-invariance) state asserted bridges without supplying arguments. Pass.
- lem:6.3#cut-vertices lists ext:bgw26a-prop4.1 although the paper cites only Prop 3.3; the SOURCE_GAP note justifies it (S3 P2/G2). Pass. The ext:bgw26a-prop3.3 conclusion says "cut vertices through which every directed path passes"; [BGW26a] states only "the map has infinitely many cut vertices". Cosmetic; the leaf's role is unaffected.
- prop:2.3#proof states c_s := sqrt(sigma_L/sigma_R) e^{c1/2} in its conclusion (the source shows it in (6.30)-(6.31)); it is a proof output, not a hypothesis, so Prop 2.3's "exists c_s > 0" is not weakened. Pass.
- eq:6.40 and thm:1.9.vb#step2-conditional model "identical to the proof below (5.42)" / "same proof as (5.45)" by edges to the slice C template nodes with the listed changes in NOTE; this matches the spec step threshold.

## 1. Node verdicts

PASS eq:6.1
PASS eq:6.2
PASS eq:6.2#nonvanishing
PASS eq:6.3
PASS lem:6.1#expansion
PASS lem:6.1#remainder
PASS lem:6.1
PASS prop:6.2#bounded
PASS prop:6.2#limit-roots
PASS prop:6.2#select-root
FAIL prop:6.2#error-arg-modulus: (6.6) is obtained from (6.5) via the principal argument (3.2) being continuous at lambda; eq:3.2 is missing (F7)
PASS prop:6.2#negative-t
PASS prop:6.2
PASS lem:6.3#cut-vertices
PASS lem:6.3#mean-nonpositive
PASS lem:6.3#char-fn-taylor
PASS lem:6.3#case-split
PASS lem:6.3
PASS rem:6.4#arg-ranges
PASS rem:6.4
FAIL eq:6.9: EDGE locators to def:laplacePsi/def:laplacePhi point to L4103-L4105 (proof of Prop 2.3), not to the display (2.5)/(6.9) at L3906-L3908 (F2)
PASS eq:6.10#route-paper
PASS eq:6.10#route-explicit
PASS eq:6.10
PASS lem:6.5#arg-bookkeeping
PASS lem:6.5#sector-neighbourhood
PASS lem:6.5#integer-constant
PASS lem:6.5#independence-of-s
FAIL lem:6.5#negative-axis: EDGE to eq:6.2 cites a conjugation symmetry that is not in L3860-L3866; the (6.13) bookkeeping already lives in lem:6.5#arg-bookkeeping (F3)
PASS lem:6.5#route-paper
PASS lem:6.5#route-explicit
PASS lem:6.5
PASS lem:6.6#extension
PASS lem:6.6#log-taylor
PASS lem:6.6
PASS eq:6.20
PASS eq:6.21
PASS eq:6.22
PASS eq:6.22#boundary-values
PASS lem:6.7#boundary-estimate
PASS lem:6.7#linear-bound
PASS lem:6.7
PASS eq:6.25
PASS eq:6.26
PASS eq:6.27
FAIL prop:6.8#V1-bounded: conclusion "with (ii) bounded on D^+" consumes eq:6.25 (item (ii)), which is not a dependency; the eq:6.22 EDGE locator describes (ii) instead (F4)
PASS prop:6.8#apply-5.7
PASS prop:6.8
PASS prop:6.9#U2-growth
PASS prop:6.9#apply-5.7
PASS prop:6.9
PASS lem:6.10#cauchy-riemann-gradient
PASS lem:6.10#cauchy-limit
PASS lem:6.10#U2-limit
PASS lem:6.10
PASS prop:2.3#log-limits
PASS prop:2.3#iy-signs
FAIL prop:2.3#eps-delta-asymptotics: EDGE locator to eq:3.1 cites the prerequisite's own source span (L1343-L1354), not the consumer's use site (F1)
PASS prop:2.3#exclude-alpha-lt-1
PASS prop:2.3#exclude-alpha-gt-2
PASS prop:2.3#nm-invariance
PASS prop:2.3#m-minus-n#route-exclusion
PASS prop:2.3#m-minus-n#route-explicit
PASS prop:2.3#m-minus-n
PASS prop:2.3#theta-value
PASS prop:2.3#proof
PASS ext:bgt87-thm8.1.6
PASS lem:6.11#route-bgt87
PASS lem:6.11#route-dlqg1
PASS lem:6.11
PASS thm:1.9.vb#eq1.18
PASS eq:6.33
PASS lem:6.12#reduction
PASS lem:6.12#truncation
PASS lem:6.12#truncated-variance
FAIL lem:6.12#bennett-bound: direct use of the large-parameter reduction ("increasing the lower bound on t^alpha/m", m large, L4301-L4312) is not a dependency (F5)
PASS eq:6.39
PASS lem:6.12#lower-tail
PASS lem:6.12
PASS thm:1.9.vb#step1-notation
PASS thm:1.9.vb#step1-mixture
PASS eq:6.40
PASS thm:1.9.vb#step2-conditional
FAIL thm:1.9.vb#step3-uniform-bound: premises of Lemma 6.12 are not all discharged by direct dependencies: alpha=d_S/2 in (1,2) needs def:dS, and the i.i.d. structure of X_s-1, Y_r-1 needs thm:1.9.vb#step1-notation (F6)
PASS thm:1.9.vb#step3-dominated
PASS thm:1.9.vb#step4-centered
PASS thm:1.9.vb#proof
PASS thm:1.9.vb_centered#proof
PASS ext:dur19-thm3.3.18
PASS ext:dl01-bennett
PASS ext:bgw26a-prop3.3
PASS ext:standard-jensen
PASS ext:standard-fatou
PASS ext:standard-slln
PASS ext:standard-cauchy-riemann
## 2. Coverage verdicts

PASS inv:heading:L3537
PASS inv:eq:6.1
PASS inv:eq:6.2
PASS inv:eq:6.3
PASS inv:heading:L3578
PASS inv:lemma:6.1
PASS inv:eq:6.4
PASS inv:proposition:6.2
PASS inv:eq:6.5
PASS inv:eq:6.6
PASS inv:eq:6.7
PASS inv:lemma:6.3
PASS inv:proof:L3628
PASS inv:cite:L3642:Dur19
PASS inv:remark:6.4
PASS inv:eq:6.8
PASS inv:heading:L3676
PASS inv:eq:6.9
PASS inv:eq:6.10
PASS inv:eq:6.11
PASS inv:lemma:6.5
PASS inv:proof:L3745
PASS inv:eq:6.12
PASS inv:eq:6.13
PASS inv:figure:8
PASS inv:eq:6.14
PASS inv:eq:6.15
PASS inv:eq:6.16
PASS inv:eq:6.17
PASS inv:eq:6.18
PASS inv:eq:6.19
PASS inv:lemma:6.6
PASS inv:proof:L3892
PASS inv:eq:6.20
PASS inv:eq:6.21
PASS inv:eq:6.22
PASS inv:lemma:6.7
PASS inv:eq:6.23
PASS inv:eq:6.24
PASS inv:proof:L3978
PASS inv:eq:6.25
PASS inv:eq:6.26
PASS inv:eq:6.27
PASS inv:proposition:6.8
PASS inv:proof:L4034
PASS inv:proposition:6.9
PASS inv:proof:L4062
PASS inv:lemma:6.10
PASS inv:proof:L4082
PASS inv:proof:L4111
PASS inv:eq:6.29
PASS inv:eq:6.30
PASS inv:eq:6.31
PASS inv:eq:6.32
PASS inv:heading:L4193
PASS inv:heading:L4199
PASS inv:lemma:6.11
PASS inv:cite:L4203:BGT87
PASS inv:proof:L4216
PASS inv:eq:6.33
PASS inv:lemma:6.12
PASS inv:eq:6.34
PASS inv:proof:L4243
PASS inv:eq:6.35
PASS inv:eq:6.36
PASS inv:eq:6.37
PASS inv:cite:L4282:DL01
PASS inv:eq:6.38
PASS inv:eq:6.39
PASS inv:proof:L4421
PASS inv:eq:6.40
PASS inv:L3538:sec6-intro
PASS inv:L3540:laws-fgh
PASS inv:L3561:nonvanishing
PASS inv:L3566:prop43-equation
PASS inv:L3580:lem61-proof-omitted
PASS inv:L3629:lem63-cut-vertices
PASS inv:L3633:lem63-slln
PASS inv:L3638:lem63-taylor
PASS inv:L3644:lem63-case-split
PASS inv:L3677:GH-extension
PASS inv:L3712:choice-of-logarithms
PASS inv:L3725:lem65-motivation
PASS inv:L3745:lem65-nonvanishing
PASS inv:L3796:lem65-step1
PASS inv:L3860:lem65-step2
PASS inv:L3872:lem65-assembly
PASS inv:L3904:roadmap-6.2
PASS inv:heading:L3928
PASS inv:L3946:T-regularity
PASS inv:L3953:T-boundary-values
PASS inv:L3993:limits-6.25
PASS inv:L3999:imag-axis
PASS inv:L4022:encoded-by-harmonic
PASS inv:L4045:footnote-23
PASS inv:heading:L4026
PASS inv:heading:L4076
PASS inv:L4103:combining-6.10
PASS inv:L4134:eq-6.28
PASS inv:L4140:signs-iy
PASS inv:L4156:m-minus-n
PASS inv:L4163:exclude-lt-1
PASS inv:L4182:exclude-gt-2
PASS inv:L4222:eq-6.33-proof
PASS inv:L4228:roadmap-1.19
PASS inv:L4247:lem612-reduction
PASS inv:L4273:lem612-variance
PASS inv:L4379:lem612-lower-tail
PASS inv:L4424:vb-step1
PASS inv:L4437:vb-step1-mixture
PASS inv:L4460:vb-step2
PASS inv:L4485:vb-step3-uniform
PASS inv:L4526:vb-step3-moments
PASS inv:L4532:vb-step3-dominated
PASS inv:L4546:vb-step4
PASS inv:L3630:cite-BGW26a-prop3.3
## 3. Fixes

### F1 prop:2.3#eps-delta-asymptotics

Only the locator of the eq:3.1 edge changes (DEPS unchanged).

```
EDGE: eq:3.1 | source/paper.txt#prop2.3-proof@L4146-L4155 | square-root convention (3.1) for the roots in (6.30)-(6.31) (positive reals, so the positive root)
```

### F2 eq:6.9

```
EDGE: def:laplacePsi | source/paper.txt#eq6.9@L3906-L3908 | Psi(y)=G(iy)=1-eps(iy) (2.5), (6.9)
EDGE: def:laplacePhi | source/paper.txt#eq6.9@L3906-L3908 | Phi(y)=H(iy)=1-delta(iy) (2.5), (6.9)
```

### F3 lem:6.5#negative-axis

delete the EDGE line(s) to `eq:6.2`

```
DEPS: lem:6.5#independence-of-s, lem:6.5#arg-bookkeeping
EDGE: lem:6.5#independence-of-s | source/paper.txt#lem6.5-step2@L3860-L3866 | the same argument as Step 1 with -theta, on [-r0+s,-s]
EDGE: lem:6.5#arg-bookkeeping | source/paper.txt#lem6.5-step2@L3860-L3871 | (6.13) replaces (6.12)
```

### F4 prop:6.8#V1-bounded

```
DEPS: eq:6.10, lem:A.8, eq:6.20, eq:6.22, eq:6.25
EDGE: eq:6.10 | source/paper.txt#prop6.8-proof@L4040-L4046 | Lzeta_p=Leps+Ldelta
EDGE: lem:A.8 | source/paper.txt#prop6.8-proof@L4043-L4045 | Im Leps, Im Ldelta bounded on D^o (for the explicit branch the same bound holds, constant shift)
EDGE: eq:6.20 | source/paper.txt#prop6.8-proof@L4038-L4042 | V1=Im T1
EDGE: eq:6.22 | source/paper.txt#prop6.8-proof@L4038-L4040 | V1=Im T1 as in (6.22)
EDGE: eq:6.25 | source/paper.txt#prop6.8-proof@L4044-L4045 | V1 bounded on the real axis (item (ii)), hence bounded on D^+ = D^o union (-r0,r0)\{0}
```

### F5 lem:6.12#bennett-bound

```
DEPS: ext:dl01-bennett, lem:6.12#truncated-variance, lem:6.12#truncation, lem:6.12#reduction
EDGE: ext:dl01-bennett | source/paper.txt#lem6.12-step1@L4283-L4290 | Bennett's inequality [DL01, Exercise 2.2 in Section 2.6]
EDGE: lem:6.12#truncated-variance | source/paper.txt#lem6.12-step1@L4274-L4283 | variance bound V and the bound W^_l<=C theta t
EDGE: lem:6.12#truncation | source/paper.txt#lem6.12-step1@L4252-L4273 | reduction of the upper tail to the centered truncated sum (6.35)-(6.37)
EDGE: lem:6.12#reduction | source/paper.txt#lem6.12-step1@L4301-L4312 | "m sufficiently large" and "increasing the lower bound on t^alpha/m": the large-parameter regime
```

### F6 thm:1.9.vb#step3-uniform-bound

```
DEPS: lem:6.12, lem:6.3, thm:1.9.vb#step1-notation, thm:1.9.vb#step1-mixture, thm:1.9.vb#eq1.18, eq:6.33, prop:1.7.iii, prop:4.2.iii, def:dS
EDGE: lem:6.12 | source/paper.txt#vb-step3@L4490-L4510 | (6.34) for the centered variables with alpha=d_S/2 in (1,2)
EDGE: lem:6.3 | source/paper.txt#vb-step3@L4494-L4496 | X_s-1, Y_r-1 have mean zero
EDGE: thm:1.9.vb#step1-notation | source/paper.txt#vb-step3@L4490-L4492 | X_s-1=X'(s)-X'(s-1), Y_r-1=Y'(r)-Y'(r-1): the i.i.d. variables to which Lemma 6.12 is applied
EDGE: thm:1.9.vb#step1-mixture | source/paper.txt#vb-step3@L4497-L4504 | conditional law T~_b-S~_a given (A,B)
EDGE: thm:1.9.vb#eq1.18 | source/paper.txt#vb-step3@L4490-L4492 | tail bound P(Z>t)<=C0 t^{-alpha} for X(1)-X(0)
EDGE: eq:6.33 | source/paper.txt#vb-step3@L4490-L4492 | tail bound for Y(1)-Y(0)
EDGE: prop:1.7.iii | source/paper.txt#vb-step3@L4494-L4496 | bounded below by -1
EDGE: prop:4.2.iii | source/paper.txt#vb-step3@L4494-L4496 | bounded below by -1
EDGE: def:dS | source/paper.txt#vb-step3@L4486-L4489 | alpha:=d_S/2 in (1,2) (hypothesis alpha in (1,2) of Lemma 6.12)
```

### F7 prop:6.2#error-arg-modulus

```
DEPS: lem:6.1, prop:6.2#select-root, eq:5.9, eq:1.9, eq:3.2
EDGE: lem:6.1 | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | abs(zeta-lambda)=(2/sigma_R^2) abs(q(zeta))/abs(zeta-lambda')=o(a^eta) from (6.4)
EDGE: prop:6.2#select-root | source/paper.txt#prop6.2-proof-omitted@L3580-L3581 | zeta -> lambda
EDGE: eq:5.9 | source/paper.txt#prop6.2-proof-omitted@L3589-L3600 | lambda_pm=(sigma_L/sigma_R)e^{i theta_pm}; modulus sigma_L/sigma_R; Im lambda != 0 so arg is smooth at lambda
EDGE: eq:1.9 | source/paper.txt#prop6.2-proof-omitted@L3589-L3600 | rho in (-1,0): non-real roots
EDGE: eq:3.2 | source/paper.txt#prop6.2@L3609-L3614 | principal argument (3.2) is continuous (indeed smooth) at lambda, which is off the cut, turning (6.5) into (6.6)
```
