import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CycleSpanCoordinateChange.CycleSpanCoordinateFormula

/-! node P109 assembled -/

namespace SphereLib.Internal.CapLaw.CycleSpanCoordinateChange

theorem whole : ∀ (n : ℕ) (hn : 2 ≤ n) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
  (F : (Fin (n - 1) → ℝ) → ℝ), Continuous F →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      F (fun i : Fin (n - 1) =>
        x ⟨i.val, by omega⟩ - x ⟨n - 1, by omega⟩)) =
    ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := SphereLib.Internal.CapLaw.CycleSpanCoordinateChange.CycleSpanCoordinateFormula.main

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
  (F : (Fin (n - 1) → ℝ) → ℝ), Continuous F →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      F (fun i : Fin (n - 1) =>
        x ⟨i.val, by omega⟩ - x ⟨n - 1, by omega⟩)) =
    ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := whole


end SphereLib.Internal.CapLaw.CycleSpanCoordinateChange
