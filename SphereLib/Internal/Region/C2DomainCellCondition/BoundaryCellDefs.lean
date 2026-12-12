import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint C2CELLS2_whole -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs

/-- The cell condition with its pair budget restricted to SHORT pairs (distance < δ/2); the long pairs are paid by the
crossing bound (`long_pairs`). -/
noncomputable def c2ShortLayout (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < τ → ∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    ∃ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (U : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (exc : Fin e → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (cell i)) ∧ (∀ i, MeasurableSet (exc i)) ∧
      Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧ Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧
      (∀ i j, Disjoint (cell i) (exc j)) ∧
      (∀ i, U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧ (∀ i, SphereLib.Slepian.regionArea (exc i) ≤ C * δ ^ 2) ∧
      (∀ i, SphereLib.Slepian.regionArea (symmDiff (Ω ∩ cell i) (SphereLib.Slepian.rotCell δ 1 (U i))) +
          SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ cell i) (SphereLib.Slepian.rotCell δ (-1) (U i))) ≤
        C * κ * δ ^ 3) ∧
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
            (@ite ℝ (δ / 2 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') (Classical.propDecidable _) (0 : ℝ) 1) *
            (@ite ℝ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i))
              (Classical.propDecidable _) (0 : ℝ) 1) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
        C * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u


end SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
