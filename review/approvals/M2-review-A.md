# M2 review, scope A (Defs/ and Anchors/ of the statement-surface draft, Sections 1-6 and 1.4 examples)

Reviewer: fresh auditor (Sonnet). Source: `source/universality.pdf` pages 5-9, 12-15, 18-19, 25-29, 31-32, 37-38, 48
(read as images, not paper.txt). Checked against ERRATA R1-R3, AUTO-1..12, E-1..E-4 and `next-packet-pending.md`.
Dependency semantics checked in `.lake/packages/bipolarbusemann` and `.lake/packages/DirectedDistances`
(`wholeLineGlue`, `StablePartitionLaw`, `Weights`, `Zwalk`, `Step.vec`, `IsBusemann`, `qSideMap`, `lemma45`).
Numerical checks: `python3 -I tools/ref/examples.py report` (all seven example families agree with the claims; rho_e = -0.72515,
rho_v = -0.80902 = -cos(pi/5), strong Baxter rho = -0.21508, Schnyder rho = -0.70711, triangulation/Baxter/k-angulation rho = -1/2).
I also re-derived every nu, rho, gamma, c and the (1.4) normalisation of the examples by hand (see section 5).
I ran `build.sh Defs/dL Anchors/thm_1_6_ldp` once (it rewrote identical copies in `_mirror`/`_out` of the scope's tree; nothing else touched).
No replacement text was needed, so no scratch dir `.lake/probes/review-A/` was created.

## Summary

No blocker, no major finding. All declarations in scope: ACCEPT (a few with minor remarks that need no Lean change, except
the PROVENANCE note for `LevyPartitionLaw`). The extra conjuncts the drafter flagged are all strengthenings (OK).

## 1. Theorem 1.6 and stable-law definitions (highest priority)

- `thm_1_6_ldp`: ACCEPT. `thm_1_6_sdp`: ACCEPT.
  - Exponent and skewness: dL, dS, skL, skS match (1.13) (PDF p. 8) symbol for symbol; `skL(gammaOf W)` equals `(1+2rho)/(1-2rho)` for
    the actual `W.rho` exactly (cos(arccos(-rho)) = -rho for every rho in [-1,1]; (sqrt x)^2 = x since the argument is >= 0), so no junk
    values enter. alpha = dL/2 in (1/2,1), dS/2 in (1,3/2) (gamma in (0,sqrt 2)), consistent with the `alpha<1` / `1<alpha` clauses
    and `alpha != 1`.
  - Skewness sign: I re-derived the paper's `-sk` for the reversed half from footnote 8 and the proof (sk = (c+ - c-)/(c+ + c-); for the
    reversed process the upward jumps are the downward jumps of X(0)-X(-1), i.e. c-): beta_L = -sk. With (1.17) c+/c- = 1/(-4 rho) gives
    sk_L = (1+2rho)/(1-2rho); with (1.21) it gives sk_S = -(1+2rho)/(1-2rho). Matches skL, skS and the `-skL`, `-skS` in the anchors.
  - `stableExponent`: Psi(u) = c|u|^alpha (1 - i beta tan(pi alpha/2) sign u), E exp(iuZ_t) = exp(-t Psi(u)): this is Samorodnitsky-Taqqu with
    beta = (C+ - C-)/(C+ + C-) = footnote 8's beta. Checked both special cases by hand: negative alpha-stable subordinator (alpha<1):
    Psi = a cos(pi alpha/2)|u|^alpha (1 + i tan(pi alpha/2) sign u), i.e. beta = -1, c > 0; spectrally positive alpha in (1,2):
    Psi = -cos(pi alpha/2)|u|^alpha (1 - i tan(pi alpha/2) sign u), i.e. beta = +1, c > 0. Agrees with DLQG1's
    `LdpStableHalfLaw`/`SdpStableHalfLaw` (alpha = 2/3: 1 + i sqrt3 sign u; alpha = 4/3: same). `IsNegStableSubordinatorLaw` and
    `IsSpectrallyPositiveStableLaw` therefore mean what the paper says; "strictly stable" is built in (no drift term, alpha != 1).
  - `LevyPartitionLaw`: verbatim copy of DLQG1 `StablePartitionLaw` (checked line by line). It pins all finite-dimensional laws of a
    cadlag path started at 0, hence the law on `CadlagLocalZero`. Includes repeated times and k = 0. Satisfiable (a Levy process exists).
    Minor: needs the Apache-2.0 attribution header/PROVENANCE entry (the drafter already says so).
  - Negative time (pending item): `wholeLineGlue` is `x(t)` for t >= 0 and `y.leftLim(-t)` for t < 0, so the glued path is cadlag and
    `y(s) = f((-s)-)`: exactly the right-continuous reversal described in the docstring and in `next-packet-pending.md`. The product
    `mu_R x mu_L` with first coordinate = right half, second = reversed left half matches `wholeLineGlueZero (p.1 right, p.2 left)`.
    Independence of the halves is encoded by the product measure. The reading is faithful (fdd of X(-.) and of its cadlag modification agree).
  - Binders/bins: W (data), X (data), hX (measurability of the random variable X: its being a random variable is part of the paper's
    meaning), hB (definition of "the Busemann function of Prop 1.5": a.s. `BusemannAlong xdp univ ... (xk (shiftSeq xi 0)) X`). hB is not
    a smuggled premise: it is the paper's X. Non-vacuity: `prop_1_5` (second conjunct) supplies a measurable X for every W, xdp.
    `Measurable X` for X : (Z -> Step) -> Z -> Z uses the product sigma-algebra on Z -> Z, which is the right one.
  - Quantifier order: `exists cR cL muR muL` after W, X; scales existential as the paper does not name them (pending Q-C, default).
    `TendstoInDistribution` with `fun _ => W.lawZ` needs the probability instance supplied by `instIsProbabilityMeasureLawZ`
    (compiles). k real, `atTop` on R: stronger than integer k and than the literal reading; `busemannScalingPath` uses `max k 1`
    junk for k < 1, irrelevant for atTop, and X(0) = 0 a.s. so the glue hypothesis (value 0 at 0) is met.
  - Strength vs paper: equal (the paper gives type, exponent, skewness, independence; no scale). Not weaker.
  - Remark only: `AEMeasurable` of the rescaled path into the local-J1 Borel space is part of `TendstoInDistribution`; true (DLQG1 has
    the fdd/separability infrastructure), a proof obligation, not a statement defect.
- `busemannScalingPath`: ACCEPT (matches k^{-2/d} X(floor(k t))).
- `IsStrictStableLaw`, `IsNegStableSubordinatorLaw`, `IsSpectrallyPositiveStableLaw`, `LevyPartitionLaw`, `stableExponent`: ACCEPT.
- `instIsProbabilityMeasureLawZ`: ACCEPT (a Prop-valued instance; cannot clash with the dependency's internal one).

## 2. Theorem 1.9

- `thm_1_9_va`: ACCEPT. (1.14): P(X1-X0 < -k); (1.15): P(X0-X(-1) > k) with c+ = cL sigmaL sigmaR/(2 nu(1,-1)); (1.16): P(X0-X(-1) < -k)
  with c- = cL (-rho) sigmaL sigmaR/nu(1,-1). The Lean constants `cL * (sigmaL*sigmaR/(2*nu_east.toReal))` and
  `cL * (-rho*sigmaL*sigmaR/nu_east.toReal)` match (1.17) (PDF p. 9). `nuMass east = c` is finite and positive, so `.toReal` loses nothing.
  The exponent is `-(dL/2)`; o is taken at atTop over real k with `k^(-(dL/2))` (positive for k>0). `W.lawZ.real` of a set is fine (the sets are
  measurable). Single witness cL for all three: as in the paper (AUTO-7).
- `thm_1_9_vb`: ACCEPT. (1.18)-(1.20) with (1.21): c+ = cS(-rho)sigmaL sigmaR/nu, c- = cS sigmaL sigmaR/(2 nu): matches (the roles of
  1/2 and -rho are swapped relative to LDP, as in the PDF). Exponent dS/2. Event for (1.18) is `k < X1 - X0` (">" in the paper).
- `thm_1_9_vb_centered`: ACCEPT (strengthening, see section 7). Integrable plus the two integrals = 0.

## 3. Propositions 2.1, 2.3

- `prop_2_1`: ACCEPT. Psi(y) = 1 - cl y^{dL/2}(1+o(1)) is stated as Psi - (1 - cl y^{dL/2}) = o(y^{dL/2}) (equivalent because cl > 0);
  Phi has the factor sigmaR/sigmaL (PDF (2.3)); one shared cl > 0; y -> 0+ via `nhdsWithin 0 (Ioi 0)`.
- `prop_2_3`: ACCEPT. (2.6), (2.7) with sigmaR/sigmaL and cs > 0 shared; plus sign.
- `charFunG`, `charFunH`, `laplacePsi`, `laplacePhi`: ACCEPT. LDP: exp(-i t k), SDP: exp(+i t k) as in (2.1), (2.4), (4.1), (4.2).
  Psi(y) = G(iy): LDP gives E e^{y X(1)} (finite since X(1) <= -1 a.s.), SDP E e^{-y X(1)} (finite since X(1) >= -1 a.s.): so the Bochner
  integral is a genuine integral (integrand a.s. bounded), never the junk 0. The integral against `lawZ` equals the sum in (4.1)/(4.2)
  by Prop 1.7(iii) / 4.2(iii) (support); `X ξ 1 - X ξ 0` is the increment (X(0) = 0 a.s.). H uses `Y 1 - Y 0`.
  `t : C` makes `laplacePsi y = charFunG (I*y)` literally the paper's definition.

## 4. Prop 4.3, 4.5, 4.6, Cor 4.8, Lemma 3.5

- `prop_4_3_ldp`: ACCEPT. PDF p. 29 (image checked): (4.5) = sum nu(i,j) conj(G)^j H^{-i}. Lean: conj on G with exponent `vec.2` (= j),
  H with `-vec.1` (= -i). Correct. Sum is over `Step` (the index set I) with `Step.vec = (i,j)`; east = (1,-1) gives conj(G)^{-1} H^{-1};
  faces (-x,y) give conj(G)^y H^{x}. nu(i,j) = `(nuMass st).toReal`. `t in Ioo(-r,r)` real, cast to C.
- `prop_4_3_sdp`: ACCEPT. (4.6) = sum nu(i,j) G^j conj(H)^{-i}: bar on H, not on G. Correct. Consistent with the derivation at the end of the
  proof (p. 37): `G conj(H) = sum nu(-i,j) G^{j+1} conj(H)^{i+1} + nu(1,-1)`; dividing by G conj(H) gives exactly the Lean summand.
- Extra conjuncts (Q5) in both: `G t != 0`, `H t != 0`, `Summable`. All true and implied by the paper's proof: G, H continuous with G(0) = H(0) = 1
  (the paper itself shrinks r for non-vanishing in the last paragraph of the proof, so this is the same r); summability: for non-east
  steps the exponents are `y >= 0` and `x >= 0`, |G|,|H| <= 1, so the terms are bounded by nu(st), and east contributes one finite term.
  Strengthening (OK); the Summable conjunct is necessary, since `tsum` of a non-summable family would be 0, not the paper's sum.
- `prop_4_5` (with `EEvent`, `tauNeg`): ACCEPT. tau = inf{n >= 1 : L(n) < 0} as `iInf` in `N-infty` (top if empty); `EEvent` requires
  `tauNeg = n` finite, `Zwalk n .1 = -k` and `Zwalk n - Zwalk (n-1) = (-i, j)`; `(n:Z)-1` is fine because n >= 1. `Step.face i j` has
  `vec = (-i, j)`. Conclusion in ENNReal `nu(face i j)/nu(east)`. Hypotheses `1 <= k <= i`, j in N: as in the paper. `Zwalk` has Z(0) = 0 and
  increments `xi 1, xi 2, ...` (checked `Zwalk`/`shiftSeq` indexing agree).
- `prop_4_6`: ACCEPT. The three variables are exactly (4.9): `Y0 - Y(i+1-k)`, `Y(i+1-k) - X(-1)`, `Y1_0 - Y1_1` (Y1 = Y_{-1} along z_k,
  `zVtx`). Joint independence under `cond lawZ (EEvent k i j)` as `iIndepFun ![..]`. The three `IdentDistrib` to the unconditional laws of
  `Y'(0)-Y'(i+1-k)`, `X'(j+1)-X'(0)` (uses X(0) = 0), `Y''(0)-Y''(1)` are the paper's identities in law. "Independent copies, independent
  of all events" is equivalent to: conditional joint law = product of the unconditional marginal laws, which is what is stated (the three
  conditional marginals are the unconditional ones and they are jointly independent). `hν : 0 < nuMass (face i j)` makes the conditioning
  event of positive probability by Prop 4.5. Normalisation of X and Y at x_0 is common (X(0) = Y(0) = 0), so `Y(m) - X(-1)` really is
  U(y_m) - U(x_{-1}). Nat subtraction `i+1-k` is safe (k <= i).
- `cor_4_8`: ACCEPT. On E^k_ij, (A,B) = (i+1-k, j+1) (a sum over the unique (k,i,j) for which the indicator is 1). Conditioning on all events and on (A,B) is conditioning on the
  atoms E^k_ij of positive probability (they partition a full-measure set since tau < infinity a.s.); (A,B) is constant on each atom, so the
  per-atom formulation is equivalent to the paper's. The conclusion `-Y'(i+1-k) + X'(j+1)` with independent copies as the image of
  `lawZ x lawZ` is (4.23). Not weaker; only measurability of the integrands (hX, hY) is used.
- `lemma_3_5`: ACCEPT. Face-type convention: `Step.face x y` is the step (-x,y) with type (y+1, x+1), as in (1.6) and in the KMSW construction on
  p. 25 (left boundary y+1, right boundary x+1); `FacesIn` and `weightRepJ` use exactly `a = y+1, b = x+1` and `omega (y+1) (x+1)`.
  Bijection: conjunct 1 gives for every walk with steps in J a unique image class with only J-faces, conjunct 2 for every J-class a unique
  preimage cone-walk with steps in J, so it is a full bijection between the two sets in the paper. `J` contains east; east is excluded from
  the weight product automatically (only `Step.face`). Second part: hypothesis is positivity of the conditioning event (cone event and
  all increments xi_1..xi_{n-1} in J), conclusion `exists C > 0` before the class `M` (no dependence on M), `cond ... = C^-1 * weight`.
  The finprod `weightRepJ` has finite multiplicative support (faceCount = 0 for all but finitely many types, 0^0 = 1) so it is the paper's product.
  `FacesIn` over every representative equals "some representative" (isomorphism invariance) and is not vacuous.
  Binder note: `h𝒥` is a paper premise, `hn hl hr` are the paper's `n,l,r >= 1`; no hidden premise.

## 5. Definitions

- `gammaOf`: ACCEPT; `sqrt((4/pi) arccos(-rho))`; for rho in (-1,0) this is the unique gamma in (0,sqrt 2) with rho = -cos(gamma^2 pi/4)
  (arccos in (0, pi/2)). Total function; no junk issue for valid weights.
- `rhoOfGamma`, `dL`, `dS`, `skL`, `skS`: ACCEPT (checked against (1.10), (1.13)).
- `EEvent`, `tauNeg`: ACCEPT (see Prop 4.5). `FacesIn`, `weightRepJ`: ACCEPT (see Lemma 3.5).
- `halfDiskOpen` (0 < Im z, 0 < |z| < r0), `halfDiskPunctured` (0 <= Im z, 0 < |z| < r0): ACCEPT, match D° and D+ on p. 48. Duplicated
  against `Harmonic.halfDiskOpen/Punctured` under a different full name (fine, but the linking lemma must be `rfl`/`Iff.rfl`).

## 6. Re-export anchors (only what they say vs. the paper)

- `prop_1_5`: ACCEPT. Almost sure existence (via the dependency's `BusemannExistsAlong`, which carries uniqueness) plus a measurable
  version (extra, a strengthening that is also in the sealed anchor).
- `prop_1_7_i..iv`: ACCEPT. (i) `iIndepFun` over k in Z of `X k - X (k-1)`. (ii) k >= 1 same law as k = 1, k <= 0 same law as k = 0 (increment
  X(0)-X(-1)). (iii) a.s. for all k >= 1: LDP <= -1, SDP >= -1. (iv) support of law of X(1) is not a singleton (X(1) = X(1)-X(0)).
- `prop_4_2_*` (i, ii, iii, iv, v, exists_y, exists_z, law_z): ACCEPT. Indexing with `k : PNat` and `(k:N)-1` is safe; (v) is independence of
  the whole processes `(Y k)_{k in N}` and `(X k)_{k in N}` (X|[0,inf)); `law_z` is `Y1 =d Y`. The existence anchors carry the extra "has a
  measurable version" conjunct (same as the sealed ones; strengthening).
- `prop_4_7`: ACCEPT. Only the leftmost geodesic is stated (the paper's Prop 4.7 says "leftmost XDP geodesic"), left side `side = true`,
  right side `false`, both inclusive of the geodesic as in the paper; extra a.s. `isSome` conjunct (strengthening, see section 7). `left = true`
  is the dependency's leftmost.
- `Checks/ReexportProofs.lean`: not re-run; I only checked statements.

## 7. Proposition 5.7

- `prop_5_7_extension`: ACCEPT. (i) harmonic on D° (`HarmonicOnNhd`, D° open), continuous on D+; (ii) `t -> S t` continuous and bounded on (-r0,r0), *including
  t = 0* (as in the PDF: S is defined on D+ u {0} and (ii) says continuous on the whole interval); (iii) `S = o(|z|^-1)` along D+ at 0
  (`nhdsWithin D+ 0`; 0 is not in D+, so the filter is the punctured one). Conclusion `ContinuousOn S (insert 0 D+)`. This uses the given
  value S(0): because (ii) forces the limit along the real axis to be S(0), "extends continuously" is the same as continuity of S itself at 0, so the
  reading is faithful. Stating it on the full r0 instead of "after possibly shrinking r0" is a strengthening, and in fact equivalent: continuity on D+ is
  already assumed, only continuity at 0 is local. S : C -> R only matters on D+ u {0} (all hypotheses are restricted to it).
- `prop_5_7_gradient`: ACCEPT. (iv) `|S t| <= C |t|^xi`, xi in (0,1); conclusion `exists r1 in (0,r0], C > 0` with `||gradient S (I*y)|| <= C y^(xi-1)`
  for 0 < y < r1 (the "after possibly shrinking r0"). `gradient` of a real function on C = R^2 in the real inner product space structure is the Euclidean gradient
  and is well-defined at the points of D° (harmonic functions are smooth). Not weaker.

## 8. The seven section-1.4 examples (PDF pp. 12-15)

Common: each anchor is `exists W : Weights` with the displayed omega and the claimed nuMass, rho, gammaOf; (1.3)-(1.5) are the `Weights` fields (eta > 0
arbitrary is equivalent to eta in (0,1) because a^{2+eta'} <= a^{2+eta} for eta' <= eta and a >= 1). nu(1,-1) = c = 1/(1 + sum omega), nu(-x,y) = c omega_{y+1,x+1}.
(1.5) holds in each family (omega_{1,2} > 0 for 1,2; Schnyder (1,2); k-angulation a+b=k has a != b for k >= 3; both posets (2,3); strong Baxter (1,2)).

- `example_triangulation`: ACCEPT. c = 1/3; (x,y) = (1,0) -> omega_{1,2}; (0,1) -> omega_{2,1}; rest 0. rho = -1/2, gamma = sqrt(4/3) (cos(pi/3) = 1/2).
- `example_baxter`: ACCEPT. sum omega = 1 so c = 1/2; (1.4): sum (a-1)2^{-a} = 1 for each coordinate; nu(-x,y) = 2^{-1} 2^{-(x+y+2)} = 2^{-x-y-3}; checked Var L = Var R = 2, Cov = -1, rho = -1/2; gamma^2 = 4/3.
- `example_kangulation`: ACCEPT (k >= 3). sum omega = 2/(k-2), c = (k-2)/k; (1.4): sum_{a=1}^{k-1}(a-1) = (k-1)(k-2)/2 gives 1; nu(-x,y) = 2/(k(k-1)) on x+y = k-2; rho = -1/2 (python table for k = 3,4,5,6,10). Lean uses ENNReal/NNReal divisions with nonzero denominators.
- `example_schnyder`: ACCEPT. omega_{a,b} = 2^{-a} 1_{b=2}; c = 1/2; nu(-x,y) = c omega_{y+1,x+1}: x+1 = 2, so x = 1 and value 2^{-y-2}. rho = -1/sqrt2, gamma = 1 (cos(pi/4)).
- `example_strong_baxter`: ACCEPT. q^3 = (1-q)^2 has a unique root in (0,1) (f = q^3-(1-q)^2 is increasing with f(0) = -1, f(1) = 1); (1.4): sum_{a>=2}(a-1) q^{a+1} = q^3/(1-q)^2 = 1 iff the equation; sum omega = q^2 + 2q^3/(1-q), so c = (1-q)/(1-q+q^2+q^3); nu(0,0) = c q^2; nu(-x,0) = c q^{x+2}; nu(0,y) = c q^{y+2} (the Lean `if x = 0 or y = 0 then c q^{x+y+2}` covers all three); rho = -(1-q)/2 ~ -0.215, gamma = sqrt((4/pi) arccos((1-q)/2)) ~ 1.313. The first conjunct (`exists!`) is the paper's "unique solution", the second quantifies over every such q (so equivalent to the paper).
- `example_poset_edges`: ACCEPT. q^4 = (1-q)^3 unique in (0,1); (1.4): (q^2/(1-q)^2)(q^2/(1-q)) = q^4/(1-q)^3 = 1; c = 1/(1+q^4/(1-q)^2) = 1/(2-q) by the equation; nu(-x,y) = c q^{x+y+2} for x,y >= 1; rho_e = -(2-q)/2 ~ -0.7252, gamma_e ~ 0.9834. Matches the python table.
- `example_poset_vertices`: ACCEPT. q = (3-sqrt5)/2 solves q/(1-q)^2 = 1; sum omega = q/(1-q), c = 1-q; nu(-x,y) = q^{x+y}, x,y >= 1; rho = -(2-q)/2 = -(1+sqrt5)/4 = -cos(pi/5), gamma = 2/sqrt5 (gamma^2 pi/4 = pi/5). Natural subtraction `a+b-2` is safe on a,b >= 2.

Consistency of anchored text with the PDF: the displayed numerical approximations and [BGSP26] exponents are not stated (R1).

## 9. Extra conjuncts the drafter flagged (open questions 5, 7, 8, 11)

| Anchor | Extra | Verdict |
| --- | --- | --- |
| prop_4_3_ldp / sdp (Q5) | `G t != 0`, `H t != 0`, `Summable` for t in (-r, r) | Strengthening, OK. True by continuity and G(0)=H(0)=1 (paper's own last paragraph), and absolute summability from |G|,|H| <= 1 on the non-east steps. Needed so that zpow and tsum are the paper's. |
| thm_1_9_vb_centered (Q5) | `Integrable` of both increments | Strengthening, OK. In SDP X(1)-X(0) >= -1 and P(>k) ~ k^{-dS/2} with dS/2 > 1; X(0)-X(-1) has tails k^{-dS/2} on both sides, so both are integrable; avoids the junk 0 of a Bochner integral. Split from (vb) with no shared witness (AUTO-7). |
| prop_4_7 (Q7) | only leftmost; a.s. `isSome` of both sides | Not a weakening: the paper's Prop 4.7 is stated for the leftmost XDP geodesic. `isSome` is a strengthening (definedness), also proven in the dependency's `lemma45`. OK. |
| prop_5_7_extension (Q8) | conclusion on the full r0 | Strengthening (in fact equivalent), OK. |
| example_strong_baxter, example_poset_edges (Q11) | `exists! q` conjunct | The paper asserts uniqueness in (0,1); faithful, true (monotone defining polynomial). OK. |
| prop_1_5, prop_4_2_exists_y/z | "has a measurable version" | Strengthening, shared with the sealed anchors. OK. |
| thm_1_6 / all X-anchors | `Measurable X` binder, a.s. `BusemannAlong` | Not extra premises: they define "the Busemann function" as a random variable. Non-vacuous by prop_1_5 / prop_4_2_exists_*. |

Nothing in scope is a weakening or a changed claim.

## 10. Minor remarks (no change required)

1. `LevyPartitionLaw` is an Apache-2.0 copy of DLQG1 `StablePartitionLaw`: add the attribution header and the PROVENANCE entry (hard rule on copied code).
2. Thm 1.6 is stated for real k (stronger than integer k); `busemannScalingPath` has a junk value for k < 1; both irrelevant for the filter atTop.
3. `gammaOf` is a total function; it equals the paper's gamma exactly for rho in [-1,0), and nothing in the anchors depends on rho in (-1,0) except through the paper's (1.9), a theorem, not a binder.
4. The frozen docstring of `thm_1_6_*` should mention that `mu_L` is the law of the right-continuous reversal (it does; the author's pending packet item covers it).
5. Dependency usage: `XDPKind.ldp`/`.sdp` only appear as arguments to `BusemannAlong`/charFun selectors; no use of `XDPKind.dist` in scope, so the `⊥`/`⊤` conventions are not exercised here.
