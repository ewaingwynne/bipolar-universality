# Provenance of vendored and copied code

| File | Origin | Changes | Licence |
|---|---|---|---|
| `tools/*` | `~/bipolar-busemann/tools` @ ca90e81 (author's own project) | module prefix `BipolarBusemann` → `BipolarUniversality`; `clos.py` also resolves `BipolarBusemann` | author's own code |
| `BipolarUniversality/Infrastructure/DLQG1Imports.lean` | `~/bipolar-busemann/BipolarBusemann/Infrastructure/DLQG1Imports.lean` @ ca90e81 | header | author's own code |
| `BipolarUniversality/Infrastructure/StableFCLT/*` (13 of 14 files; `CharFunZero` moved from UST `WindowLimit`) | `~/directed-distance-ust` @ 49cf5c9, `DirectedUST/Infrastructure/LimitTheory/HeavyTail/*` (author's own project) | namespace; exponent 3/2 → α; `psiKappa` → generic ψ; UST `Frozen.*` imports replaced by local `evalAt`/`scalingPathR`; per-file change list in each header | author's own code |
| `BipolarUniversality/Frozen/Defs/LevyPartitionLaw.lean` | DLQG1 @ 5c4602b, `DirectedDistances/PaperProofs/Section1/BusemannConvergenceIdentified.lean` (`StablePartitionLaw`), Apache-2.0 | generic exponent Ψ, namespace; attribution in the file banner | Apache-2.0 |
| `BipolarUniversality/Internal/Lemma53/RingFun.lean` (`ring_exists_RF`) | bipolar-busemann @ ca90e81, `BipolarBusemann/Internal/Section4/ContainRing.lean` (`ring_exists_R`), same author group, private | proof text reused with one extra clause (the rotation relation is a partial function) | same as source |

Dependencies (not copied): `bipolarbusemann` (Lake, `ewaingwynne/bipolar-busemann` @ ca90e81, private), and transitively
DLQG1 (`jacopoborga/DLQG1-bipolar-triangulations-Lean` @ 5c4602b, Apache-2.0) and Mathlib (`9d581dff`). Any copied DLQG1
lemma gets an attribution header naming the source file and commit 5c4602b, and a row here.
