import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ECTEL2_whole
open Matrix

/-! node ECTEL2 assembled -/

namespace SphereLib.Internal.Interval.ECTEL2

theorem whole : ∀ (m k : ℕ) (Q : ℝ) (A B : Fin k → Matrix (Fin m) (Fin m) ℂ),
  let Contr : Matrix (Fin m) (Fin m) ℂ → Prop := fun T =>
    ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  (∀ j, Contr (A j)) → (∀ j, Contr (B j)) →
  (∀ j, ∀ T : Matrix (Fin m) (Fin m) ℂ, Contr T → ‖(T * (A j - B j)).trace‖ ≤ Q) →
  ‖(List.ofFn A).prod.trace - (List.ofFn B).prod.trace‖ ≤ k * Q := SphereLib.Internal.Interval.ECTEL2_whole.main

theorem main : ∀ (m k : ℕ) (Q : ℝ) (A B : Fin k → Matrix (Fin m) (Fin m) ℂ),
  let Contr : Matrix (Fin m) (Fin m) ℂ → Prop := fun T =>
    ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  (∀ j, Contr (A j)) → (∀ j, Contr (B j)) →
  (∀ j, ∀ T : Matrix (Fin m) (Fin m) ℂ, Contr T → ‖(T * (A j - B j)).trace‖ ≤ Q) →
  ‖(List.ofFn A).prod.trace - (List.ofFn B).prod.trace‖ ≤ k * Q := whole


end SphereLib.Internal.Interval.ECTEL2
