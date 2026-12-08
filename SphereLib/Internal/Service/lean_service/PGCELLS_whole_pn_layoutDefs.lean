import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs

/-! definitions of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs

/-- (G1) the masks are exact for the region `Ω` (as POLYCELLS2's plMask, with `Ω` in place of the convex polygon). -/
def pnMask (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgShift n δ σ → ∀ i k, k < SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) i →
    SphereLib.Slepian.regionArea (symmDiff (Ω ∩ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ 1 (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgFrame n v i (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCentre n v δ σ i k)))) +
      SphereLib.Slepian.regionArea (symmDiff ((Ω)ᶜ ∩ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ (-1) (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgFrame n v i (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCentre n v δ σ i k)))) ≤ 0

/-- (G4) short separated pairs of `Ω` start near a foot (as POLYCELLS2's plFeet, with `Ω`). -/
def pnFeet (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ ((∃ i k, k < SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) i ∧ (θ, φ) ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k ∧
            (θ', φ') ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k) ∨
         (∃ i, (θ, φ) ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i ∧ (θ', φ') ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i)) →
      ∃ i k, k ≤ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) i ∧
        Real.arccos (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgPt n v i (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgStart n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ
          SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ'

/-- The vertices in reverse order: the same polygon traversed the other way, so every edge normal flips. -/
def pnRev (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) : Fin (n + 3) → Fin 3 → ℝ := fun i => v (Fin.rev i)

/-- As `pnFeet`, for points off the planes through `q` and each vertex: the fan apex `-q` and the spokes through
the vertices lie on them, and there the parity definition of `Ω` is wrong. -/
def pnFeetG (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
      (∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ φ] ≠ 0) →
      (∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ' φ'] ≠ 0) → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ ((∃ i k, k < SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) i ∧ (θ, φ) ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k ∧
            (θ', φ') ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCell n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i k) ∨
         (∃ i, (θ, φ) ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i ∧ (θ', φ') ∈ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgExc n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i)) →
      ∃ i k, k ≤ SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgCount n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) i ∧
        Real.arccos (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgPt n v i (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgStart n v δ (SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ
          SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ'


end SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
