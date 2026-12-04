import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.P095_whole

/-! node P095 assembled -/

namespace SphereLib.Internal.Service.lean_service.P095

theorem whole : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2)))| ≤ C := SphereLib.Internal.Service.lean_service.P095_whole.main

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2)))| ≤ C := whole


end SphereLib.Internal.Service.lean_service.P095
