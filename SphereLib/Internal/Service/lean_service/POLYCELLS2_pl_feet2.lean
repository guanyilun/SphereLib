import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_perp
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_near
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2
open Matrix
open SphereLib.Internal.Service.lean_service.POLYCELLS2Defs

/-! node POLYCELLS2_pl_feet2 assembled -/

namespace SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2

theorem pf_perp : ∀ (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ), x ⬝ᵥ x = 1 → n₁ ⬝ᵥ n₁ = 1 → n₂ ⬝ᵥ n₂ = 1 → n₁ ⬝ᵥ n₂ = 0 →
    |x ⬝ᵥ n₁| ≤ s → |x ⬝ᵥ n₂| ≤ s → s ≤ 1 / 2 → 0 ≤ x ⬝ᵥ crossProduct n₁ n₂ →
    Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_perp.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_perp.main <;> assumption)

theorem pf_near : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
    ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
      pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_near.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_near.main <;> assumption)

theorem pf_cases2 :
    (∀ (x n₁ n₂ : Fin 3 → ℝ) (s : ℝ), x ⬝ᵥ x = 1 → n₁ ⬝ᵥ n₁ = 1 → n₂ ⬝ᵥ n₂ = 1 → n₁ ⬝ᵥ n₂ = 0 →
      |x ⬝ᵥ n₁| ≤ s → |x ⬝ᵥ n₂| ≤ s → s ≤ 1 / 2 → 0 ≤ x ⬝ᵥ crossProduct n₁ n₂ →
      Real.arccos (x ⬝ᵥ crossProduct n₁ n₂) ≤ 2 * s) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
      ∀ θ φ θ' φ' : ℝ, (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      ∃ i, 0 ≤ pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧
        pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ SphereLib.Slepian.sphereDist θ φ θ' φ') →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2.main <;> assumption)

theorem main : ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v :=
  pf_cases2 pf_perp pf_near


end SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2
