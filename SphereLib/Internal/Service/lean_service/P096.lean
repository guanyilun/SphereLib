import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.P096_whole

/-! node P096 assembled -/

namespace SphereLib.Internal.Service.lean_service.P096

theorem whole : ∀ n : ℕ, 1 ≤ n →
  (∫ z : Fin (n - 1) → ℝ,
    ∏ i : Fin n,
      1 / (2 * Real.pi * Real.cosh
        (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
          (if h : (finRotate n i).val < n - 1 then
            z ⟨(finRotate n i).val, h⟩ else 0)) / 2))) =
    1 / (2 * Real.pi) *
      ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n := SphereLib.Internal.Service.lean_service.P096_whole.main

theorem main : ∀ n : ℕ, 1 ≤ n →
  (∫ z : Fin (n - 1) → ℝ,
    ∏ i : Fin n,
      1 / (2 * Real.pi * Real.cosh
        (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
          (if h : (finRotate n i).val < n - 1 then
            z ⟨(finRotate n i).val, h⟩ else 0)) / 2))) =
    1 / (2 * Real.pi) *
      ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n := whole


end SphereLib.Internal.Service.lean_service.P096
