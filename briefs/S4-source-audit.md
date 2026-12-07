# Brief S4 — source audit of §7 (finite maps, L4570–5019), §8 (γ = 0, L5020–5222), Appendix B, against [BG25] §7

Range: §7 opening ((7.1) ladder process, τ_k (7.2), the [BGW26a, Lemma 4.3] characterization, the tail claims
P(τ_{−1} > x) ~ C_L x^{−1/2} [Fel71]), proofs of Cors 1.12 and 1.13 (with the time-reversal / dual-weights
modification), Lemma 7.1 ((7.3)–(7.6), U asymptotically linear), Def 7.2 (7.7), Cor 7.3, proof of Cor 1.11 from
Cor 7.3, Lemmas 7.4–7.8 and their stated modifications of [BG25, Lemmas 7.9–7.13], proof of Cor 7.3; §8 (Ω⁰, ν⁰,
Lemma 8.1, Lemma 8.2 with D_n, proof of Prop 1.14 via Donsker); Appendix B Table 1.

Specific tasks:
1. Statement audit as in the common instructions.
2. For each "the proof is the same as [BG25, …]" (Cors 1.12, 1.13, Lemmas 7.5–7.8, Cor 7.3): read the [BG25] proof in
   `bg25-v2.txt` / `tex/finite.tex` and list, step by step, every place where triangulation-specific facts are used
   (3-step walk, bounded increments/Hoeffding, exact laws, Pitman transform, symmetry Prop 5.9 of [BG25], explicit
   constants 3/4, 3/8, specific renewal function) and what replaces them here (the paper's stated modifications, or a
   gap G if none is stated). Use Table 1 (Appendix B) for the [BG25] → present correspondence and check it.
   Also note which [BG25 §7] results the DLQG1 formalization proves (`~/ext-src/dlqg1/CORRESPONDENCE.md`, Section7
   files) — their Lean proofs are the porting template; flag DLQG1 errata recorded for §7
   (`~/ext-src/dlqg1/docs/ERRATA-AND-DEVIATIONS.md`) that also affect our §7.
3. Lemma 7.1 and Def 7.2: check the computation of the conditional law (7.3)–(7.5) and the normalization / finiteness of
   the U-tilted law (7.7); check the claim "Corollary 1.11 follows immediately" from Cor 7.3 (L4799).
4. §8: check Lemma 8.1 (all directed paths between two vertices have the same length — induction on n for M⁰_{0,n},
   then the infinite map), Lemma 8.2 (diam_L = diam_S = D_n exactly — including the definition of diam_S as a sup over
   pairs with SDP < ∞), and the Donsker/continuous-mapping step (which functional; continuity on C[0,1]; σ_{L⁰}).
   A small Python check `tools/ref/causal.py`: build M⁰_{0,n} for random walks with ν⁰ via the KMSW procedure (reuse
   the bipolar-busemann `kmsw.py`) and verify Lemmas 8.1–8.2 exhaustively for small n.

Then follow `briefs/_source_audit_common.md`. Report: `review/source-audit/S4.md`.
