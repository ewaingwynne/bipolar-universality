# Brief Route X P7+P8 (continuation) — finish Prop 4.3

Read `briefs/FuncEq-P7P8.md` first: goal, route, file rules and hard rules are unchanged. A first worker
landed (committed, building, sorry-free; do not edit them, add new files):
- `Internal/FuncEq/FirstStepBus.lean`: `EvInc`, `ZGood`, transport, `sub_eq_of_evInc`
  (`BusGood X ζ → YGood X ζ → xk ζ 1 = some a → yVtx ζ 1 = some b → EvInc X ζ a b c → busLim X ζ 1 - busLimY X ζ 1 = c`).
- `Internal/FuncEq/FirstStepStage.lean`: `ul_corr`, `yVtx_shift`, `yVtx_one_eq_zero_head`.
- `Internal/FuncEq/FirstStepZero.lean`: `S_zero_face` (first step `face x y`, x ≥ 1 ⇒ S = 0), `S_zero_east`
  (first step east, shifted walk exits at level ≤ −2 ⇒ S = 0), `mem_EsetN_iff`.

Remaining, in dependency order (the first worker's plan; adjust if the paper's proof L2082–L2312 is simpler):
1. **Case 2** (first step `face 0 y`): S = X'(y+1) − Y'(1) for the shifted walk `shiftN 1 ζ`, via `x₁ ~ x'_{y+1}`
   (`eta_shift_eq`) and `y₁ ~ y'₁` (`yVtx_shift`).
2. **Case 1** (first step east, `shiftN 1 ζ ∈ EsetN 1 i j`): S = Afun + Bfun + Cfun of the shifted walk; needs a
   transfer lemma from `Vtx ξ'` to `Vtx ξ` (`eqv_glue`, shift a ↦ a+1) so that `ae_z_y_same` carries over.
3. Characteristic-function computations: with a(u) = E e^{iuX(1)}, b(u) = E e^{−iuY(1)} (match the frozen
   `charFunG`/`charFunH` sign conventions!), powers a^m, b^m from i.i.d. increments (`thm_1_7_i`, Busemann
   `prop_1_8_*`), independence of X(1), Y(1) (`prop_1_8_v`), and ∫_{E¹ᵢⱼ} e^{iu(A+B+C)} = P(E)·b^{i}a^{j+1}b from
   the sealed `prop_4_6` / `cor_4_8` / `prop_4_5` (check the exponents against your Case 1 formula).
4. Measure-level first-step decomposition on `lawN`: ζ 0 independent of `shiftN 1 ζ` (i.i.d.), P(E¹ᵢⱼ) =
   ν(face i j)/ν(east) (sealed `prop_4_5`), complement handled by `S_zero_*`.
5. Undivided identity ab = ν(east) + Σ ν(face x y) a^{y+1} b^{x+1} for all real u; choose r with G, H ≠ 0 on
   (−r, r); divide; summability (bounded by ν(st)·const on (−r, r)).
6. `Prop43.lean`: `prop_4_3_ldp_proof`, `prop_4_3_sdp_proof`, statements verbatim from the anchors.

Land items as clean modules as you go. If you cannot finish, report exact Lean statements of what remains.
Another worker writes `Internal/Sec5/` and `Infrastructure/Sec5Aux/` concurrently — ignore those.
