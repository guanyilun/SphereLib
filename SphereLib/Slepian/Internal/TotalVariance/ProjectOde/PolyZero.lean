import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.PolyZero`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PolyZero

theorem main : SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poPolyZero := by
  intro p hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change Polynomial.IsRoot p x
  exact hp x hx


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PolyZero
