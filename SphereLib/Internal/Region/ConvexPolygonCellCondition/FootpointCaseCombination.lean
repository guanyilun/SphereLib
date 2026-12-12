import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_assemble of blueprint POLYCELLS2_pl_feet2_pf_cases2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCaseCombination

theorem main :
    ((∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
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
∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v → plFeet n v) := by
  intro hIn hOut n v hpoly hcore
  obtain ⟨τI, hτIpos, hτI⟩ := hIn n v hpoly hcore
  obtain ⟨τO, hτOpos, hτO⟩ := hOut n v hpoly hcore
  refine ⟨min τI τO, lt_min hτIpos hτOpos, ?_⟩
  intro δ hδ0 hδlt σ hσ θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π hx hy hdist hmask
  have hcell : ¬ (∃ i k, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i ∧
      (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k ∧
      (θ', φ') ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) :=
    fun h => hmask (Or.inl h)
  have hexc : ¬ (∃ i, (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i ∧
      (θ', φ') ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i) :=
    fun h => hmask (Or.inr h)
  by_cases hin : ∃ i k, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i ∧
      (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k
  · exact hτI δ hδ0 (lt_of_lt_of_le hδlt (min_le_left τI τO)) σ hσ θ φ θ' φ'
      hθ0 hθπ hθ'0 hθ'π hx hy hdist hcell hin
  · have hnin : ∀ i k, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i →
        (θ, φ) ∉ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k := by
      intro i k hk hc
      exact hin ⟨i, ⟨k, ⟨hk, hc⟩⟩⟩
    exact hτO δ hδ0 (lt_of_lt_of_le hδlt (min_le_right τI τO)) σ hσ θ φ θ' φ'
      hθ0 hθπ hθ'0 hθ'π hx hy hdist hexc hnin


end SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCaseCombination
