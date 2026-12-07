# Brief S1 — source audit of §§1–4 (paper.txt L107–2373) and §1.4 examples

Range: §1 (Defs 1.1–1.4, (1.1)–(1.13), Prop 1.5, Thm 1.6, Prop 1.7, Thm 1.9 with (1.14)–(1.21), Def 1.10 (1.22),
Cors 1.11–1.13, §1.4 examples, §1.5 (1.25), Prop 1.14 (1.26)), §2 statements (Props 2.1, 2.3, Remarks 2.2, 2.4; the
heuristic §2.3 only to cross-check later sections), §3 (conventions (3.1)–(3.3), Defs 3.1–3.3, Remark 3.4, Lemma 3.5
with the step subset J), §4 (Def 4.1, Prop 4.2, (4.1)–(4.2), Prop 4.3 (4.5)–(4.6), τ (4.7), E^k_ij (4.8), Prop 4.5 and
its 5-step proof, Prop 4.6 and its proof, Prop 4.7, Cor 4.8, proof of Prop 4.3).

Specific tasks:
1. Statement audit as in the common instructions. In particular: Thm 1.6 — exact meaning of "local Skorokhod
   topology on ℝ", the reversal X(−·) (left/right limits), strict stability, the skewness sign convention (footnote 8)
   and the formula sk = (c⁺ − c⁻)/(c⁺ + c⁻) from (1.17)/(1.21); check sk_L, sk_S in (1.13) follow from (1.17), (1.21).
   Check (1.10) defines γ uniquely in (0, √2) from ρ ∈ (−1,0) (the PDF has γ ∈ (0,√2)? verify the range).
   Thm 1.9: which tails are claimed for k → ∞, and E[·] = 0 in the SDP case.
2. Lemma 3.5 vs [BGW26a, Thm 2.5, Cor 2.6]: does the J-restricted statement follow? Note the face type
   (y+1, −x+1) in the PDF (L1533) vs (y+1, x+1) in Def 3.3 (L1488) — sign typo?
3. §4: check Prop 4.5's 5 steps in full (time-space reversal, the sum over n, the identification with ν(1,−1)⁻¹).
   Write `tools/ref/prop45.py`: exact or high-precision numeric check of P(E^k_ij) = ν(−i,j)/ν(1,−1) for two or three
   step laws ν (triangulation; uniform bipolar ν(1,−1)=1/2, ν(−x,y)=2^{−x−y−3}; a random finitely supported ν
   satisfying (1.3)–(1.5)), e.g. by truncated dynamic programming over walk prefixes with L ≥ 0.
   Prop 4.6 / Cor 4.8 / proof of Prop 4.3: reconstruct the decomposition (Fig. 5: M_I … M_V) precisely, list every
   independence/law claim and which [BGW26a] result or earlier step justifies it; derive (4.5)/(4.6) from Cor 4.8
   symbolically and check the algebra (powers G^j H^{−i}, the role of i+1−k and j+1). If feasible, a Monte Carlo
   check of (4.5) using the bipolar-busemann reference models (simulate the KMSW map, compute X(1)−X(0) and
   Y(1)−Y(0) via finite-window geodesics, estimate G, H at a few small t and test Σ ν(i,j) G^j H^{−i} ≈ 1);
   report honestly if too expensive.
4. §1.4 (ruling R1: in scope): for each of the seven families check (1.3)–(1.5) (η?), compute c, ν, σ_L, σ_R, ρ and
   γ exactly/numerically and compare with the stated values (q³ = (1−q)², q_e⁴ = (1−q_e)³, q_v = (3−√5)/2, the
   triangulation, Baxter, k-angulations, Schnyder). Note: plane bipolar posets and the vertex-counted model have
   ν(−x,y) only for x,y ≥ 1 — check (1.4) and (1.5) and the claimed ρ. Put the code in `tools/ref/examples.py`.

Then follow `briefs/_source_audit_common.md`. Report: `review/source-audit/S1.md`.
