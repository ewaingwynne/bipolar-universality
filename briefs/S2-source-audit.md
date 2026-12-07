# Brief S2 — source audit of §5 (LDP analysis, L2374–3536) and Appendix A (L5223–5733)

Range: §5.1 (ε, δ, (5.1)–(5.8), Lemma 5.1, Prop 5.2 with λ_± (5.9)), §5.2 (Lemma 5.3 and its geometric proof, which
uses the map side — check what it uses from §4 and [BGW26a]), §5.3 (Log branch choice, T_1, T_2, Lemma 5.4 (5.21)–
(5.22), Props 5.5–5.7, Lemma 5.8), §5.4 (proof of Prop 2.1, Lemma 5.9 Tauberian, derivation of (1.14)–(1.17) and of
Remark 2.2's c_L = c_ℓ/Γ(1−d_L/2)), Appendix A (Q (A.1), Lemmas A.1–A.8 and proofs).

Specific tasks:
1. Statement audit as in the common instructions. For Prop 5.7 write the hypotheses (i)–(v?) precisely, including
   footnote 20 (continuity), and check the proof (Poisson integral on the half-disk, reflection, gradient bound) at
   the level of detail a Lean proof needs; list every classical fact used ([ABR01] references) with a precise
   statement — these are the BUILD items for the harmonic-analysis toolkit.
2. Check the asymptotic algebra numerically with `tools/ref/ldp_analysis.py`: (a) λ_± solve the quadratic and
   arg λ_± = θ_± = ±arccos ρ; (b) α = arg(λ)/π + n with the stated choice gives α = d_L/2 = 1 − γ²/4 under
   ρ = −cos(γ²π/4) (check the identity for many γ); (c) R = σ_L/σ_R; (d) (1.17) c_L^± and the sign/branch claims
   (ε(iy), δ(iy) real with the same sign); (e) the Tauberian constant C/Γ(1−ν).
3. Lemma 5.1: check the Taylor remainder bound r_{m,n}(u,v) with (2+η)-moments, uniformly over steps (m,n) ∈ I,
   including the (−1,−1) case; is η the one from (1.3) or (1.8)?
4. Lemma 5.9: state exactly what [Fel71]/[BGT87 Cor 8.1.7] give and whether DLQG1's `real_tauberian_below_one`
   (see `review/M0-survey-analysis.md` if present) matches.
5. Appendix A: check each lemma's hypotheses vs where it is used (A.4 at L2930, A.6 with Remark 6.4, A.8 in §6).

Then follow `briefs/_source_audit_common.md`. Report: `review/source-audit/S2.md`.
