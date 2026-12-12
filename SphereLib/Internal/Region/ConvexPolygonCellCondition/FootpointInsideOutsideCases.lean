import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.ExteriorFootpointSeparation
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCaseCombination
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! node POLYCELLS2_pl_feet2_pf_cases2 assembled -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointInsideOutsideCases

theorem fc_foot :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
      Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤ |s - t| + |h| := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointDistanceBound.main <;> assumption)

theorem fc_lon :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
      |s - s'| ≤ 11 / 10 * Real.arccos ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j)) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.main <;> assumption)

theorem fc_cell :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ), 0 < δ → δ < 1 →
      |h| < 1 → |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
      SphereLib.Slepian.toSphere θ φ = (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) →
      ((θ, φ) ∈ pgCell n v δ R σ j k ↔
        (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ)) := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.main <;> assumption)

theorem fc_in :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
    ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
      (θ, φ) ∈ pgCell n v δ R σ i k →
      ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
      Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤ |s - t| + |h|) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
      |s - s'| ≤ 11 / 10 * Real.arccos ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j))) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ), 0 < δ → δ < 1 →
      |h| < 1 → |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
      SphereLib.Slepian.toSphere θ φ = (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) →
      ((θ, φ) ∈ pgCell n v δ R σ j k ↔
        (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ))) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
    ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k ∧ (θ', φ') ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound.main <;> assumption)

theorem fc_out :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
        pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
    ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
      (θ, φ) ∈ pgCell n v δ R σ i k →
      ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
      Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤ |s - t| + |h|) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
      |s - s'| ≤ 11 / 10 * Real.arccos ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j))) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ), 0 < δ → δ < 1 →
      |h| < 1 → |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
      SphereLib.Slepian.toSphere θ φ = (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) →
      ((θ, φ) ∈ pgCell n v δ R σ j k ↔
        (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ))) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
    ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ (∃ i, (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ i ∧ (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ i) →
      (∀ i k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.ExteriorFootpointSeparation.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.ExteriorFootpointSeparation.main <;> assumption)

theorem fc_assemble :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
    ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k ∧ (θ', φ') ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
    ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ (∃ i, (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ i ∧ (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ i) →
      (∀ i k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCaseCombination.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCaseCombination.main <;> assumption)

theorem main :
    (∀ (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ), x ⬝ᵥ x = 1 → n₁ ⬝ᵥ n₁ = 1 → n₂ ⬝ᵥ n₂ = 1 → n₁ ⬝ᵥ n₂ = 0 →
      |x ⬝ᵥ n₁| ≤ s → |x ⬝ᵥ n₂| ≤ s → s ≤ 1 / 2 → 0 ≤ x ⬝ᵥ crossProduct n₁ n₂ →
      Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
        pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v :=
  fun _ hnear => fc_assemble
    (fc_in SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.main SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.main fc_foot fc_lon fc_cell)
    (fc_out hnear SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.main SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.main fc_foot fc_lon fc_cell)


end SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointInsideOutsideCases
