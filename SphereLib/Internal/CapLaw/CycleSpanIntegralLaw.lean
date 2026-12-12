import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CycleSpanIntegralLaw.CycleSpanIntegralFormula

/-! node P099 assembled -/

namespace SphereLib.Internal.CapLaw.CycleSpanIntegralLaw

theorem whole : ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (K : ℝ → ℝ), Continuous K →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, K (x i - x (finRotate n i))) =
    ∫ z : Fin (n - 1) → ℝ,
      max 0 (ℓ - span z) *
        ∏ i : Fin n,
          K (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0))) := SphereLib.Internal.CapLaw.CycleSpanIntegralLaw.CycleSpanIntegralFormula.main

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (K : ℝ → ℝ), Continuous K →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, K (x i - x (finRotate n i))) =
    ∫ z : Fin (n - 1) → ℝ,
      max 0 (ℓ - span z) *
        ∏ i : Fin n,
          K (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0))) := whole


end SphereLib.Internal.CapLaw.CycleSpanIntegralLaw
