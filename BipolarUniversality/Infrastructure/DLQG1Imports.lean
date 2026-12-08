/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import DirectedDistances.DirectedPath.Separator
public import DirectedDistances.DirectedPath.LongestDistance
public import DirectedDistances.DirectedPath.Acyclic
public import DirectedDistances.PlanarMap.CombinatorialMap
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound
public import DirectedDistances.PlanarMap.BipolarBoundaryData
public import DirectedDistances.PlanarMap.PlanarFaceCycleSpace
public import DirectedDistances.PlanarMap.MirrorMap
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic
public import DirectedDistances.PlanarMap.FiniteBipolarBoundary
public import DirectedDistances.PlanarMap.PermutationSplice
public import DirectedDistances.Probability.BSLocalCriterionSubspace
public import DirectedDistances.Probability.BSLocalCylinderMeasurable
public import DirectedDistances.Probability.FiniteAlphabetHoeffding
public import DirectedDistances.Probability.CountableMarkovTrajectory
public import DirectedDistances.Probability.IIDHewittSavage
public import DirectedDistances.Probability.CutIndependence
public import DirectedDistances.Probability.IndependenceTwoSided
public import DirectedDistances.Probability.ShiftIndependenceInduction
public import DirectedDistances.Probability.RenewalCountDichotomy
public import DirectedDistances.Probability.CountableRegenerationAssembly
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal
public import DirectedDistances.Probability.SkorokhodJ1LocalProjectiveLimit
public import DirectedDistances.Probability.SkorokhodJ1WindowConvergence
public import DirectedDistances.Probability.SkorokhodJ1WindowContinuityTimes
public import DirectedDistances.Probability.SkorokhodJ1WindowCylinder
public import DirectedDistances.Probability.SkorokhodJ1WindowBorel
public import DirectedDistances.Probability.SkorokhodJ1WindowDEvalInterior
public import DirectedDistances.Probability.ScaledPartialSumWindow
public import DirectedDistances.Probability.ScaledWindowModulusGtOne
public import DirectedDistances.Probability.SkewedStableProcessFdd
public import DirectedDistances.Probability.SkewedStableHexpOfPos
public import DirectedDistances.Probability.PowerTailBounds
public import DirectedDistances.Probability.ProductLawConvergence
public import DirectedDistances.Probability.TwoSidedFluctuation

/-!
# The DLQG1 modules this project may import

The generic part of DLQG1 (jacopoborga/DLQG1-bipolar-triangulations-Lean @ 5c4602b, Apache-2.0)
that the bipolar-busemann M0 surveys found importable (inherited unchanged; extensions need a
closure check with `tools/closure/clos.py` and a row here): quiver distances and extremal paths,
finite combinatorial maps and their mirror, the ball-class local topology criterion, finite-alphabet
Hoeffding, countable Markov trajectories, Hewitt–Savage and independence-across-cuts tools. Each
import closure was checked with `tools/closure/clos.py` (at most 10 DLQG1 modules). Downstream files
import the individual modules they need, not this file; it exists so that the M0 gate builds the
whole allowed set once.

AUTO-11 (2026-12-07) adds the 17 Skorokhod/stable-FCLT modules from
`DirectedDistances.Probability` used by Theorem 1.6 (`review/plans/fclt-design.md` §3.2: union closure
63 modules, 19,294 lines, all under `Probability`, no triangulation-specific code).
-/
