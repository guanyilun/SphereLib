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

/-! Definitions used by the proof of `CapGram`. -/

namespace SphereLib.Slepian.Internal.CapGram.Defs

noncomputable def t1Shifted (l : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)

noncomputable def t1Weight : Polynomial ℝ := 1 - Polynomial.X ^ 2

noncomputable def t1Jet (l m : ℕ) : Polynomial ℝ :=
  Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)

noncomputable def t1Ratio (l m : ℕ) : ℝ :=
  ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)

noncomputable def t1Lambda (l m : ℕ) : ℝ :=
  ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1)

noncomputable def t1Square (l m : ℕ) : Polynomial ℝ :=
  Polynomial.C (t1Ratio l m) * t1Weight ^ m * t1Jet l m ^ 2

noncomputable def t1Flux (l m : ℕ) : Polynomial ℝ :=
  Polynomial.C (t1Ratio l m) * t1Weight ^ m * t1Jet l m * t1Jet l (m + 1)

noncomputable def t1Kernel (l k : ℕ) : Polynomial ℝ :=
  t1Square l 0 + 2 * ∑ m ∈ Finset.range k, t1Square l (m + 1)


end SphereLib.Slepian.Internal.CapGram.Defs
