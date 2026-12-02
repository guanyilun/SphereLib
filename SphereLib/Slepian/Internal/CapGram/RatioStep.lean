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
import SphereLib.Slepian.Internal.CapGram.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.CapGram.Defs

/-! The proof of `CapGram.RatioStep`. -/

namespace SphereLib.Slepian.Internal.CapGram.RatioStep

theorem main : ∀ (l m : ℕ), m < l →
    SphereLib.Slepian.Internal.CapGram.Defs.t1Ratio l (m + 1) * SphereLib.Slepian.Internal.CapGram.Defs.t1Lambda l m = SphereLib.Slepian.Internal.CapGram.Defs.t1Ratio l m := by
  intro l m hml
  have hsub : l - m = (l - (m + 1)) + 1 := by omega
  have hden : l + (m + 1) = (l + m) + 1 := by omega
  unfold SphereLib.Slepian.Internal.CapGram.Defs.t1Ratio
    SphereLib.Slepian.Internal.CapGram.Defs.t1Lambda
  rw [hsub, hden, Nat.factorial_succ, Nat.factorial_succ]
  have hcast : (↑(l - (m + 1) + 1) : ℝ) = (l : ℝ) - (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : m + 1 ≤ l)]
    push_cast
    ring
  have hcast' : (↑(l - (m + 1)) : ℝ) + 1 = (l : ℝ) - (m : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  push_cast
  rw [hcast']
  field_simp
  <;> ring


end SphereLib.Slepian.Internal.CapGram.RatioStep
