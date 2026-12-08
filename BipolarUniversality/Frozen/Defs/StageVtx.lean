/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.KMSW.KState
public import BipolarBusemann.Frozen.KMSW.KState_edge

/-!
# `StageVtx`: the vertices of a KMSW stage map

Section 1.3.2, `paper.txt:L614-631`, PDF p. 11 and Definition 3.3: `M_{0,n}` is the directed map with missing edges
produced by the KMSW procedure from `Z|_{[0,n]}`, i.e. the frozen state `stage ξ 0 n`. Its vertices are the vertex
ids `< nv` of the state. A type synonym, so that no global `Quiver ℕ` instance is created.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The vertices `V(M)` of the map encoded by a KMSW state `s`: the ids `v < s.nv`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}

end BipolarUniversality
