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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! Definitions used by the proof of `SpectrumInUnit`. -/

namespace SphereLib.Slepian.Internal.SpectrumInUnit.Defs

noncomputable def h0Weight (m : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) ^ m

noncomputable def h0Transfer (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ m) *
    Polynomial.derivative^[m] (h0Weight m * Polynomial.derivative^[m] p)

noncomputable def h0Scale (l m : ℕ) : ℝ :=
  Real.sqrt ((2 * l + 1) / 2 * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))

noncomputable def h0Gram {ι : Type} (f : ι → ℝ → ℝ) (a b : ℝ) : Matrix ι ι ℂ :=
  fun i j => ((∫ x in a..b, f i x * f j x : ℝ) : ℂ)


end SphereLib.Slepian.Internal.SpectrumInUnit.Defs
