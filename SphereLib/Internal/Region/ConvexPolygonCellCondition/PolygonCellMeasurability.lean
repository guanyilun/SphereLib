import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_meas of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMeasurability

-- ============================================================
-- POLYCELLS2_pl_meas: measurability of the polygon cells
-- `pgCell n v δ R σ i k` and of the vertex exceptions
-- `pgExc n v δ R σ i`, for arbitrary vertices v and arbitrary
-- shifts σ. Each set is built from finitely many inequalities
-- between measurable (continuous, or arctan/arcsin/arccos of
-- continuous) functions of p = (θ, φ), combined with a countable
-- union and a set difference. No hypothesis on the polygon.
-- ============================================================

/-- Each coordinate of `SphereLib.Slepian.toSphere p.1 p.2` is measurable in `p`
(it is continuous as a map `(θ, φ) ↦ toSphere θ φ`, and coordinate projections are
continuous). -/
theorem pl_ts (j : Fin 3) : Measurable (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) j) :=
  ((continuous_apply j).comp SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere).measurable

/-- The j-th coordinate of `M *ᵥ toSphere p.1 p.2` is measurable in `p`, since it is
the fixed linear combination `M j 0 * (toSphere …) 0 + M j 1 * (toSphere …) 1 + M j 2 * (toSphere …) 2`. -/
theorem pl_mv (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    Measurable (fun p : ℝ × ℝ => (M *ᵥ SphereLib.Slepian.toSphere p.1 p.2) j) := by
  have he : (fun p : ℝ × ℝ => (M *ᵥ SphereLib.Slepian.toSphere p.1 p.2) j)
      = fun p => M j 0 * (SphereLib.Slepian.toSphere p.1 p.2) 0
          + M j 1 * (SphereLib.Slepian.toSphere p.1 p.2) 1
          + M j 2 * (SphereLib.Slepian.toSphere p.1 p.2) 2 := by
    funext p
    exact Fin.sum_univ_three (fun r => M j r * (SphereLib.Slepian.toSphere p.1 p.2) r)
  rw [he]
  exact ((measurable_const.mul (pl_ts 0)).add (measurable_const.mul (pl_ts 1))).add
    (measurable_const.mul (pl_ts 2))

/-- The dot product of a fixed vector with `toSphere p.1 p.2` is measurable in `p`. -/
theorem pl_dot (a : Fin 3 → ℝ) :
    Measurable (fun p : ℝ × ℝ => a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2)
      = fun p => a 0 * (SphereLib.Slepian.toSphere p.1 p.2) 0
          + a 1 * (SphereLib.Slepian.toSphere p.1 p.2) 1
          + a 2 * (SphereLib.Slepian.toSphere p.1 p.2) 2 := by
    funext p
    exact Fin.sum_univ_three (fun r => a r * (SphereLib.Slepian.toSphere p.1 p.2) r)
  rw [he]
  exact ((measurable_const.mul (pl_ts 0)).add (measurable_const.mul (pl_ts 1))).add
    (measurable_const.mul (pl_ts 2))

/-- A cell `pgCell n v δ R σ i k` is the intersection of four measurable half-spaces:
`0 < y 0`, `-(δ/2) ≤ arctan (y 1 / y 0)`, `arctan (y 1 / y 0) < δ/2`, `|arcsin (y 2)| < δ`
with `y = (pgFrame …)ᵀ *ᵥ toSphere p.1 p.2` measurable in `p`. -/
theorem pl_cell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) :
    MeasurableSet (pgCell n v δ R σ i k) := by
  set T := (pgFrame n v i (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)).transpose
  have y0 : Measurable fun p : ℝ × ℝ => (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 0 := pl_mv T 0
  have y1 : Measurable fun p : ℝ × ℝ => (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 1 := pl_mv T 1
  have y2 : Measurable fun p : ℝ × ℝ => (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 := pl_mv T 2
  have hrat : Measurable fun p : ℝ × ℝ =>
      Real.arctan ((T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 1
        / (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 0) :=
    Real.continuous_arctan.measurable.comp (y1.div y0)
  have harc : Measurable fun p : ℝ × ℝ =>
      |Real.arcsin ((T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| :=
    (Real.continuous_arcsin.measurable.comp y2).abs
  have h : MeasurableSet ({p : ℝ × ℝ | 0 < (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 0}
      ∩ ({p : ℝ × ℝ | -(δ / 2)
          ≤ Real.arctan ((T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 1
              / (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 0)}
      ∩ ({p : ℝ × ℝ | Real.arctan ((T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 1
              / (T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 0) < δ / 2}
      ∩ {p : ℝ × ℝ | |Real.arcsin ((T *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ}))) :=
    (measurableSet_lt measurable_const y0).inter
      ((measurableSet_le measurable_const hrat).inter
      ((measurableSet_lt hrat measurable_const).inter
      (measurableSet_lt harc measurable_const)))
  exact h

/-- The vertex exception `pgExc n v δ R σ i` is a measurable set (an open arccos ball)
minus the countable union of the measurable cells. -/
theorem pl_exc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) :
    MeasurableSet (pgExc n v δ R σ i) := by
  have hball : MeasurableSet {p : ℝ × ℝ
      | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < R + 2 * δ} :=
    measurableSet_lt (Real.continuous_arccos.measurable.comp (pl_dot (v i))) measurable_const
  have hunion : MeasurableSet
      (⋃ (j : Fin (n + 3)) (kk : ℕ) (_ : kk < pgCount n v δ R j), pgCell n v δ R σ j kk) :=
    MeasurableSet.iUnion (fun j => MeasurableSet.iUnion
      (fun kk => MeasurableSet.iUnion (fun _ => pl_cell n v δ R σ j kk)))
  exact MeasurableSet.diff hball hunion

theorem main (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) :
    MeasurableSet (pgCell n v δ R σ i k) ∧ MeasurableSet (pgExc n v δ R σ i) :=
  ⟨pl_cell n v δ R σ i k, pl_exc n v δ R σ i⟩


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMeasurability
