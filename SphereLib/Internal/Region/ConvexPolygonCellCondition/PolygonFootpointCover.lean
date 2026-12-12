import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PerpendicularAngleBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorSideWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointInsideOutsideCases
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! node POLYCELLS2_pl_feet2 assembled -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonFootpointCover

theorem pf_perp : ∀ (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ), x ⬝ᵥ x = 1 → n₁ ⬝ᵥ n₁ = 1 → n₂ ⬝ᵥ n₂ = 1 → n₁ ⬝ᵥ n₂ = 0 →
    |x ⬝ᵥ n₁| ≤ s → |x ⬝ᵥ n₂| ≤ s → s ≤ 1 / 2 → 0 ≤ x ⬝ᵥ crossProduct n₁ n₂ →
    Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PerpendicularAngleBound.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.PerpendicularAngleBound.main <;> assumption)

theorem pf_near : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
    ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
      pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorSideWitness.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorSideWitness.main <;> assumption)

theorem pf_cases2 :
    (∀ (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ), x ⬝ᵥ x = 1 → n₁ ⬝ᵥ n₁ = 1 → n₂ ⬝ᵥ n₂ = 1 → n₁ ⬝ᵥ n₂ = 0 →
      |x ⬝ᵥ n₁| ≤ s → |x ⬝ᵥ n₂| ≤ s → s ≤ 1 / 2 → 0 ≤ x ⬝ᵥ crossProduct n₁ n₂ →
      Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
        pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v := by first | exact SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointInsideOutsideCases.main | (apply SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointInsideOutsideCases.main <;> assumption)

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v :=
  pf_cases2 pf_perp pf_near


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonFootpointCover
