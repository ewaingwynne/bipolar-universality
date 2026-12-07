# Brief S3 — source audit of §6 (SDP analysis, L3537–4569)

Range: §6 opening and (6.1)–(6.3), Lemma 6.1, Prop 6.2, Lemma 6.3 (zero means; uses [BGW26a, Prop 3.3]), Remark 6.4,
§6.2 (abstract logarithms L_ε, L_δ, ζ_p, ζ_r, the choice of branches, (6.5)–(6.22)), Lemmas 6.5–6.7, Props 6.8–6.9,
Lemma 6.10, proof of Prop 2.3, §6.3 (Lemma 6.11 Tauberian above one, Lemma 6.12 tail bound for sums, derivation of
(1.18)–(1.21), E = 0, Remark 2.4's constant).

Specific tasks:
1. Statement audit as in the common instructions. §6.2 is the riskiest part of the paper for Lean: reconstruct the
   construction of the continuous logarithms precisely (domain, simple connectivity / path lifting used, continuity up
   to the boundary away from 0, the integers n, m in Lemma 6.5, why they exist and how they are pinned down). List
   every topological fact used (lifting through exp, homotopy invariance, winding) with a precise statement.
2. Numerics `tools/ref/sdp_analysis.py`: λ_± for the SDP case (Prop 6.2), α ∈ (1,2) with α = d_S/2 = 1 + γ²/4,
   the constants (1.21), the Tauberian above one constant Cν/Γ(1−ν) (check against [BGT87 Thm 8.1.6] conventions).
3. Lemma 6.3: check the argument E[X] ≤ 0 and ≥ 0 (renewal / infinitely many common vertices) and what [BGW26a]
   results it uses (Prop 3.3, Lemma 2.15?).
4. Lemma 6.12: check the proof (truncation / Fuk–Nagaev-type), the constant's dependence, the range α ∈ (1,2).
5. Compare the SDP route with §5: list exactly which §5 results are reused verbatim (Prop 5.7) and which are re-proved.

Then follow `briefs/_source_audit_common.md`. Report: `review/source-audit/S3.md`.
