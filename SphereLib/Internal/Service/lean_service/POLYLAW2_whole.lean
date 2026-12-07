import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pg_glue
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2
import SphereLib.Internal.Service.lean_service.POLYCROSS
import SphereLib.Internal.Service.lean_service.POLYCELLS2
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_mask2
import SphereLib.Internal.Service.lean_service.SHELLLAW3
open Matrix

/-! leaf POLYLAW2_whole of blueprint POLYLAW2 -/

namespace SphereLib.Internal.Service.lean_service.POLYLAW2_whole

-- Assembly of POLYLAW2_whole from three staging nodes:
--   POLYCROSS.main     : crossingBound Ω P
--   POLYCELLS2.main    : ∃ τ C, 0 < τ ∧ cellCondition Ω P 0 τ C
--   SHELLLAW3.main     : crossingBound + cellCondition + measurability + 0 < P ⟹ the counting limit
-- plus two small facts: Ω is measurable (POLYCELLS2_pl_mask2.omega_meas, since pgOmega is this set)
-- and P > 0 (injective vertices give a positive edge length).

theorem polyPerim_pos (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hinj : Function.Injective v)
    (hu : ∀ i, v i ⬝ᵥ v i = 1) :
    0 < ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := by
  have hnn : ∀ i : Fin (n + 3), 0 ≤ Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) :=
    fun i => Real.arccos_nonneg _
  have hrot : finRotate (n + 3) (0 : Fin (n + 3)) ≠ 0 :=
    SphereLib.Internal.Service.lean_service.POLYCELLS2_pg_glue.gl_rot_ne n 0
  have hvne : v (0 : Fin (n + 3)) ≠ v (finRotate (n + 3) 0) :=
    fun h => hrot (hinj h).symm
  have hterm : 0 < Real.arccos (v (0 : Fin (n + 3)) ⬝ᵥ v (finRotate (n + 3) 0)) :=
    SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.arccos_dot_pos (hu 0) (hu _) hvne
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ (0 : Fin (n + 3)))

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
  (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
  (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
  (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
  let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro n v hinj hu hleft hturn hc Ω P hH ε hε hεhalf
  have hcross : SphereLib.Slepian.crossingBound Ω P :=
    SphereLib.Internal.Service.lean_service.POLYCROSS.main n v hu hleft hturn hc
  have hcells : ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C :=
    SphereLib.Internal.Service.lean_service.POLYCELLS2.main n v hinj hu hleft hturn hc
  obtain ⟨τ, C, hτ, hcc⟩ := hcells
  have hmeas : MeasurableSet Ω :=
    SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_mask2.omega_meas n v
  have hPpos : 0 < P := polyPerim_pos n v hinj hu
  exact SphereLib.Internal.Service.lean_service.SHELLLAW3.main Ω P 0 τ C hmeas hPpos hτ hcross hcc hH ε hε hεhalf


end SphereLib.Internal.Service.lean_service.POLYLAW2_whole
