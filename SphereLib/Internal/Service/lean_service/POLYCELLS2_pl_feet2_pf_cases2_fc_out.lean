import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_near
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_vertex
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_rest
open Matrix
open SphereLib.Internal.Service.lean_service.POLYCELLS2Defs

/-! node POLYCELLS2_pl_feet2_pf_cases2_fc_out assembled -/

namespace SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out

theorem fo_near :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (θ φ : ℝ) (i : Fin (n + 3)), (θ, φ) ∈ pgOmega n v →
      (∀ e, pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ pgNrm n v e ⬝ᵥ SphereLib.Slepian.toSphere θ φ) → pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ < τ →
      ∃ s h : ℝ, 0 ≤ s ∧ s ≤ pgLen n v i ∧ 0 ≤ h ∧ Real.sin h = pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧ h ≤ Real.pi / 2 ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_near.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_near.main <;> assumption)

theorem fo_vertex :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (s h θ φ : ℝ), 0 < δ → δ < τ → pgShift n δ σ →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ / 2 →
      SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i →
      (∀ k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ ∨
        Real.arccos (v (finRotate (n + 3) i) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_vertex.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_vertex.main <;> assumption)

theorem fo_rest :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (θ φ : ℝ) (i : Fin (n + 3)), (θ, φ) ∈ pgOmega n v →
      (∀ e, pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ≤ pgNrm n v e ⬝ᵥ SphereLib.Slepian.toSphere θ φ) → pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ < τ →
      ∃ s h : ℝ, 0 ≤ s ∧ s ≤ pgLen n v i ∧ 0 ≤ h ∧ Real.sin h = pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ ∧ h ≤ Real.pi / 2 ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (s h θ φ : ℝ), 0 < δ → δ < τ → pgShift n δ σ →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ / 2 →
      SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i →
      (∀ k, k < pgCount n v δ (pgK n v * δ) i → (θ, φ) ∉ pgCell n v δ (pgK n v * δ) σ i k) →
      Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ ∨
        Real.arccos (v (finRotate (n + 3) i) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) < pgK n v * δ + 5 / 4 * δ) →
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
    Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_rest.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out_fo_rest.main <;> assumption)

theorem main :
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
    Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' :=
  fo_rest fo_near fo_vertex


end SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_feet2_pf_cases2_fc_out
