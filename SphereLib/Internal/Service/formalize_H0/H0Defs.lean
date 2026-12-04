import Mathlib
import SphereLib.Internal.Service.Base

/-! definitions of blueprint H0 -/

namespace SphereLib.Internal.Service.formalize_H0.H0Defs

noncomputable def h0Weight (m : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) ^ m

noncomputable def h0Transfer (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ m) *
    Polynomial.derivative^[m] (h0Weight m * Polynomial.derivative^[m] p)

noncomputable def h0Scale (l m : ℕ) : ℝ :=
  Real.sqrt ((2 * l + 1) / 2 * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))

noncomputable def h0Gram {ι : Type} (f : ι → ℝ → ℝ) (a b : ℝ) : Matrix ι ι ℂ :=
  fun i j => ((∫ x in a..b, f i x * f j x : ℝ) : ℂ)


end SphereLib.Internal.Service.formalize_H0.H0Defs
