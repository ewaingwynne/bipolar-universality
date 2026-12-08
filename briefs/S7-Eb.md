# Brief S7-E (continuation) — finish Cor 1.12

Read `briefs/S7-E.md` first (goal `cor_1_12_proof`, route, reuse list, hard rules — they bind you). A first worker landed
`Internal/Section7/CellLdpUpperBdy.lean` (committed; do not edit): `ur_track_depth`, `ur_eq_lamId`, `head_ur_eq_endId`,
`tail_ur_eq_endId`, `xk_pos_head`, and `upper_target` (every upper-boundary vertex of `stageN ζ n` reaches, inside the cell,
some `endId ζ (n + eta (stepShift ζ n) (k−1)) true` = the vertex x^n_k of M_{n,∞}, 1 ≤ k ≤ σ^R_n). Its plan: route
upper-left vertices to the first east vertex along UL so only the right boundary x^n_k of M_{n,∞} is needed.

Remaining, in order (the first worker's list):
1. Lower-boundary dictionary: every live lower-boundary vertex of the cell is `xk ζ l` with −σ^L_0 < l ≤ σ^R_0 (LL list
   lemma, `westVtx`/`WestOut`, `ll_edge_time`/`westOut_iff_firstLe` in `BdyTimes.lean`, counts in `LiveIndex.lean`).
2. Plane-level identification of the upper targets with x^n_k (`SamePlaneVtx`, `planeVtx_right_merge`, `right_merge_time`).
3. Distance comparison from the `{n ≤ t}` plane quiver to `{0 ≤ t}` (a prefunctor; `planeEmb_ldp_le`/`planeInclEmb_ldp_le`).
4. Deterministic bound: under the Busemann/admissibility/locality hypotheses for M_{0,∞} and M_{n,∞} with a common target
   (FuncEq machinery: `FutureOnlyFrom`, `SamePlaneVtx`, `half_fin_eq_of_futureOnlyFrom`, `east_match`,
   `ae_futureOnlyFrom_xk`), every cell path has length ≤ 4K when |X|, |X_n| ≤ K on the relevant index ranges.
5. `cellLdpUpper`: 1 − δ/2 ≤ P(∀ x y, ldp ≤ ⌊C n^{1/dL}⌋) with `busemannSup_ldp` for X and X_n (stationarity: shift
   invariance of `W.lawZ`), maximal bounds for σ's; small n by enlarging C.
6. `Cor112.lean`: measurability, union bound with `cellLdpLower`, `cor_1_12_proof` verbatim.

Files: new only (`CellLdpUpper*.lean`, `Cor112.lean`), ≤ 1500 lines each; drafts in `.lake/probes/s7e/`. Another worker
concurrently writes `Internal/Section7/{CellSdpLower*,Cor113Rev}.lean` — do not touch. Report as hard rule 10 requires.
