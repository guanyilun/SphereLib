import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound
import SphereLib.Internal.Region.PolygonVertexCellCondition
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellCertificate
import SphereLib.Internal.Region.RegionShellPlungeLaw
open Matrix

/-! leaf PGLAW_whole of blueprint PGLAW -/

namespace SphereLib.Internal.Region.PolygonPlungeLaw.ConvexPolygonCountLaw

theorem perim_pos (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (nx : Fin (n + 3) → Fin (n + 3))
    (hdot : ∀ i : Fin (n + 3), v i ⬝ᵥ v (nx i) < 1) :
    0 < ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (nx i)) := by
  have hnn : ∀ i : Fin (n + 3), 0 ≤ Real.arccos (v i ⬝ᵥ v (nx i)) :=
    fun i => Real.arccos_nonneg _
  have hterm : 0 < Real.arccos (v (0 : Fin (n + 3)) ⬝ᵥ v (nx 0)) :=
    Real.arccos_pos.mpr (hdot 0)
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (0 : Fin (n + 3)))

theorem main :
  ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
  let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
  let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
  (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
  (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
  (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
  (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
  let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
  let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro n v q nx cone hunit hdot hdisj hadj hq crosses Ω P hH ε hε hεhalf
  have hcross : SphereLib.Slepian.crossingBound Ω P :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.main n v q hunit hdot hdisj hadj hq
  have hcells : ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.main n v q hunit hdot hdisj hadj hq
  obtain ⟨τ, C, hτ, hcc⟩ := hcells
  have hmeas : MeasurableSet Ω :=
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellCertificate.pn_meas n v q hunit hdot hdisj hadj hq
  have hPpos : 0 < P := perim_pos n v nx (fun i => (hdot i).2)
  exact SphereLib.Internal.Region.RegionShellPlungeLaw.main Ω P 0 τ C hmeas hPpos hτ hcross hcc hH ε hε hεhalf


end SphereLib.Internal.Region.PolygonPlungeLaw.ConvexPolygonCountLaw
