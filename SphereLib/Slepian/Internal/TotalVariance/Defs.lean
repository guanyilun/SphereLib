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

/-! Definitions used by the proof of `TotalVariance`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Defs

noncomputable def t2P (l : ℕ) : Polynomial ℝ := SphereLib.Slepian.legendrePoly l

noncomputable def t2D (l m : ℕ) : Polynomial ℝ := Polynomial.derivative^[m] (t2P l)

noncomputable def t2Op (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) * p.derivative.derivative -
    Polynomial.C (2 * (m : ℝ) + 2) * Polynomial.X * p.derivative

noncomputable def t2Eig (l m : ℕ) : ℝ := (l : ℝ) * (l + 1) - (m : ℝ) * (m + 1)

noncomputable def t2Rho (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

noncomputable def t2Dot (x y φ : ℝ) : ℝ := x * y + t2Rho x * t2Rho y * Real.cos φ

noncomputable def t2Coef (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * Real.cos ((m : ℝ) * φ)) / (2 * Real.pi)

noncomputable def t2Q (L : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (L + 1), Polynomial.C (2 * (l : ℝ) + 1) * t2P l

noncomputable def t2Block (L m : ℕ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (L + 1 - m), SphereLib.Slepian.assocLegendreN (m + i) m x *
    SphereLib.Slepian.assocLegendreN (m + i) m y

noncomputable def t2Kernel (L : ℕ) (r : ℝ) : ℝ := (t2Q L).eval (Real.cos r)

noncomputable def t2Arc (a b u : ℝ) : ℝ :=
  if (u - a)^2 < b^2 then 2 / Real.sqrt (b^2 - (u - a)^2) else 0

noncomputable def t2Cut (c y : ℝ) : ℝ := if y < c then 1 else 0

noncomputable def t2Area (c r : ℝ) : ℝ :=
  ∫ x in c..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    t2Cut c (t2Dot x (Real.cos r) φ)

noncomputable def t2Weight (c r : ℝ) : ℝ := t2Area c r * Real.sin r / (8 * Real.pi)

noncomputable def t2J (l : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.cos (((l : ℝ) + 1 / 2) * t) / Real.sqrt (Real.cos t - Real.cos r)

noncomputable def t2I (n r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, Real.sin (n * t) * Real.sin (t / 2) / Real.sqrt (Real.cos t - Real.cos r)

noncomputable def t2H (r v : ℝ) : ℝ :=
  (Real.sin (r * (1 - v) / 2) / r) /
    Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2))

noncomputable def t2Osc (h : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, Real.sin (T * (1 - v)) * h v / Real.sqrt v

noncomputable def t2N (L : ℕ) : ℝ := (L : ℝ) + 1

noncomputable def t2Amp (L : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sqrt (t2N L) / (Real.sin (r / 2) * Real.sqrt (Real.sin r))

noncomputable def t2Phase (L : ℕ) (r : ℝ) : ℝ := Real.sin (t2N L * r - Real.pi / 4)

noncomputable def t2Power (Θ : ℝ) (L : ℕ) (r : ℝ) : ℝ :=
  t2Weight (Real.cos Θ) r * t2Kernel L r ^ 2

noncomputable def t2K (Θ : ℝ) : ℝ := Real.sin Θ / Real.pi ^ 2


end SphereLib.Slepian.Internal.TotalVariance.Defs
