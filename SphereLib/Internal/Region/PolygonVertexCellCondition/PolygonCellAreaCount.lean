import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.CapSliverCrossingBound
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.Crossing.HemisphereCellCondition
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! leaf PGCELLS_whole_pn_layout_pn_count of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellAreaCount

/-! Proof of PGCELLS_whole_pn_layout_pn_count: the cell/foot counts `plCount` of the polygon layout.
    Copied from `SphereLib/Staging/lean_service/POLYCELLS2_pl_count.lean` (sum_bound, feet_bound and the
    ball-area lemmas); the counts depend only on the edge lengths `pgLen` and on `pgK`, both defined from
    `v` alone, so `plCount n v` needs nothing but `∀ i, v i ⬝ᵥ v i = 1`.  The other hypotheses of the
    statement (cone layout, determinants, crossing parity) are not used. -/
-- POLYCELLS2_pl_count: counts of the polygon layout.
-- (n+3) unit vectors v; K = pgK n v >= 2, edge lengths ell_i = pgLen n v i in [0, pi].
-- For 0 < delta < tau0 <= min 1 (pi/(K+2)) and every admissible shift sigma:
--   |sum_i floor((ell_i - 2 K delta)/delta) - (sum_i ell_i)/delta| <= C      (cell counts)
--   regionArea (pgExc ... i) <= C * delta^2                                  (vertex exceptions)
--   sum_i (count_i + 1) <= C / delta                                         (feet)
-- with C = (n+3)(2K+1) + pi (K+2)^2 + sum ell + (n+3)(2K+2).

-- ===================== measurability helpers (cf. POLYCELLS2_pl_meas) =====================

theorem pl_ts (j : Fin 3) : Measurable (fun p : ℝ × ℝ => (SphereLib.Slepian.toSphere p.1 p.2) j) :=
  ((continuous_apply j).comp SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere).measurable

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

theorem pl_cell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) :
    MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ i k) := by
  set T := (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ R σ i
        + ((k : ℝ) + 1 / 2) * δ)).transpose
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

theorem pl_exc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) :
    MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ R σ i) := by
  have hball : MeasurableSet {p : ℝ × ℝ
      | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < R + 2 * δ} :=
    measurableSet_lt (Real.continuous_arccos.measurable.comp (pl_dot (v i))) measurable_const
  have hunion : MeasurableSet
      (⋃ (j : Fin (n + 3)) (kk : ℕ) (_ : kk < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount
          n v δ R j),
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ j kk) :=
    MeasurableSet.iUnion (fun j => MeasurableSet.iUnion
      (fun kk => MeasurableSet.iUnion (fun _ => pl_cell n v δ R σ j kk)))
  exact MeasurableSet.diff hball hunion

theorem ball_meas_lt (v : Fin 3 → ℝ) (ρ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | Real.arccos (v ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < ρ} :=
  measurableSet_lt (Real.continuous_arccos.measurable.comp (pl_dot v)) measurable_const

theorem ball_meas_le (v : Fin 3 → ℝ) (ρ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | Real.arccos (v ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) ≤ ρ} :=
  measurableSet_le (Real.continuous_arccos.measurable.comp (pl_dot v)) measurable_const

-- ===================== regionArea monotonicity =====================

theorem regionArea_mono {A B : Set (ℝ × ℝ)} (hAB : A ⊆ B) (hA : MeasurableSet A)
    (hB : MeasurableSet B) : SphereLib.Slepian.regionArea A ≤ SphereLib.Slepian.regionArea B := by
  letI : MeasureTheory.IsFiniteMeasure SphereLib.Internal.Region.CapSliverCrossingBound.cs_mu :=
    SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_finite
  rw [SphereLib.Internal.Region.CapSliverCrossingBound.cs_area_measure A hA,
      SphereLib.Internal.Region.CapSliverCrossingBound.cs_area_measure B hB]
  exact MeasureTheory.measureReal_mono hAB
    (μ := SphereLib.Internal.Region.CapSliverCrossingBound.cs_mu)

-- ===================== the radial integral and its bound =====================

theorem sin_int (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ Real.pi) :
    (∫ w in (0:ℝ)..Real.pi, (if w < ρ then (1:ℝ) else 0) * Real.sin w) = 1 - Real.cos ρ := by
  classical
  have h1 : (∫ w in (0:ℝ)..Real.pi, (if w < ρ then (1:ℝ) else 0) * Real.sin w)
      = (∫ w in (0:ℝ)..Real.pi, (if w < ρ then Real.sin w else 0)) := by
    apply intervalIntegral.integral_congr
    intro w _
    by_cases h : w < ρ <;> simp [h]
  have hm2 : Measurable (fun w : ℝ => if w < ρ then Real.sin w else 0) := by
    have h1 : (fun w : ℝ => if w < ρ then Real.sin w else 0)
        = fun w => if w ∈ Set.Iio ρ then Real.sin w else 0 := by
      funext w
      by_cases h : w < ρ <;> simp [h]
    rw [h1]
    exact Measurable.ite measurableSet_Iio Real.continuous_sin.measurable measurable_const
  have hb2 : ∀ w : ℝ, |(if w < ρ then Real.sin w else 0)| ≤ 1 := by
    intro w
    by_cases h : w < ρ
    · simp [h]
      exact Real.abs_sin_le_one w
    · simp [h]
  have hii : IntervalIntegrable (fun w : ℝ => if w < ρ then Real.sin w else 0)
      MeasureTheory.volume 0 ρ :=
    SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hm2 1 hb2 0 ρ
  have hii2 : IntervalIntegrable (fun w : ℝ => if w < ρ then Real.sin w else 0)
      MeasureTheory.volume ρ Real.pi :=
    SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hm2 1 hb2 ρ Real.pi
  have hs2 : (∫ w in (0:ℝ)..Real.pi, (if w < ρ then Real.sin w else 0))
      = (∫ w in (0:ℝ)..ρ, (if w < ρ then Real.sin w else 0))
        + (∫ w in ρ..Real.pi, (if w < ρ then Real.sin w else 0)) :=
    (intervalIntegral.integral_add_adjacent_intervals hii hii2).symm
  have hfi : (∫ w in (0:ℝ)..ρ, (if w < ρ then Real.sin w else 0))
      = ∫ w in (0:ℝ)..ρ, Real.sin w := by
    apply intervalIntegral.integral_congr_uIoo
    intro w hw
    have hw' : w ∈ Set.Ioo (0:ℝ) ρ := by rwa [← Set.uIoo_of_le hρ0]
    have hw2 : w < ρ := hw'.2
    simp [hw2]
  have hse : (∫ w in ρ..Real.pi, (if w < ρ then Real.sin w else 0)) = 0 := by
    have hc : Set.EqOn (fun w : ℝ => if w < ρ then Real.sin w else 0)
        (fun w : ℝ => (0:ℝ)) (Set.uIoo ρ Real.pi) := by
      intro w hw
      have hw' : w ∈ Set.Ioo ρ Real.pi := by rwa [← Set.uIoo_of_le hρπ]
      have hw2 : ρ < w := hw'.1
      have h4 : ¬ w < ρ := by linarith
      simp [h4]
    rw [intervalIntegral.integral_congr_uIoo hc, intervalIntegral.integral_zero]
  rw [h1, hs2, hfi, hse, add_zero, integral_sin, Real.cos_zero]

theorem sin_bound (ρ : ℝ) : 2 * Real.pi * (1 - Real.cos ρ) ≤ Real.pi * ρ ^ 2 := by
  have hcos : 1 - Real.cos ρ = 2 * Real.sin (ρ / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (ρ / 2)
    have key : (2:ℝ) * (ρ / 2) = ρ := by ring
    rw [key] at h
    nlinarith
  have hsin2 : Real.sin (ρ / 2) ^ 2 ≤ (ρ / 2) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := ρ / 2)
    exact sq_le_sq.mpr h
  have hpi : (0:ℝ) ≤ Real.pi := Real.pi_nonneg
  calc 2 * Real.pi * (1 - Real.cos ρ)
      = 4 * Real.pi * Real.sin (ρ / 2) ^ 2 := by rw [hcos]; ring
    _ ≤ 4 * Real.pi * ((ρ:ℝ) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsin2 (mul_nonneg (by norm_num) hpi)
    _ = Real.pi * ρ ^ 2 := by ring

-- ===================== ball area at the pole theta = 0 =====================

theorem ball_pole0 (φ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ Real.pi) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}
      ≤ Real.pi * ρ ^ 2 := by
  classical
  have hsd : ∀ (θ ϕ : ℝ), 0 ≤ θ → θ ≤ Real.pi → SphereLib.Slepian.sphereDist 0 φ θ ϕ = θ := by
    intro θ ϕ h0 h1
    rw [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]
    have hd : (SphereLib.Slepian.toSphere 0 φ) ⬝ᵥ (SphereLib.Slepian.toSphere θ ϕ) = Real.cos θ := by
      rw [SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_dot]
      simp
    rw [hd, Real.arccos_cos h0 h1]
  have hif : ∀ (θ ϕ : ℝ),
      ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}).indicator
        (fun _ => (1:ℝ)) (θ, ϕ) * Real.sin θ
      = (if SphereLib.Slepian.sphereDist 0 φ θ ϕ < ρ then Real.sin θ else 0) := by
    intro θ ϕ
    by_cases h : SphereLib.Slepian.sphereDist 0 φ θ ϕ < ρ
    · have hm : (θ, ϕ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}) := by
        simp [h]
      simp [Set.indicator, hm, h]
    · have hm : ¬ (θ, ϕ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}) := by
        intro hh
        simp at hh
        exact h hh
      simp [Set.indicator, hm, h]
  have hRew : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}
      = (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist 0 φ θ ϕ < ρ then Real.sin θ else 0)) := by
    show SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}
      = _
    unfold SphereLib.Slepian.regionArea
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro ϕ _
    exact hif θ ϕ
  have hconv : (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist 0 φ θ ϕ < ρ then Real.sin θ else 0))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
          (if θ < ρ then Real.sin θ else 0)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro ϕ _
    have hθ' : θ ∈ Set.Icc (0:ℝ) Real.pi := by rwa [← Set.uIcc_of_le Real.pi_pos.le]
    simp only [hsd θ ϕ (Set.mem_Icc.mp hθ').1 (Set.mem_Icc.mp hθ').2]
  have hconst : ∀ θ : ℝ, (∫ ϕ in (0:ℝ)..(2 * Real.pi), (if θ < ρ then Real.sin θ else 0))
      = (2 * Real.pi) * ((if θ < ρ then Real.sin θ else 0)) := by
    intro θ
    rw [intervalIntegral.integral_const]
    simp
  have houter : (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
        (if θ < ρ then Real.sin θ else 0))
      = 2 * Real.pi * ∫ θ in (0:ℝ)..Real.pi, (if θ < ρ then Real.sin θ else 0) := by
    have h : (fun θ : ℝ => ∫ ϕ in (0:ℝ)..(2 * Real.pi), (if θ < ρ then Real.sin θ else 0))
        = fun θ : ℝ => (2 * Real.pi) * ((if θ < ρ then Real.sin θ else 0)) := by
      funext θ
      exact hconst θ
    rw [h]
    exact intervalIntegral.integral_const_mul (2 * Real.pi)
      (fun θ : ℝ => if θ < ρ then Real.sin θ else 0)
  have hval : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist 0 φ p.1 p.2 < ρ}
      = 2 * Real.pi * (1 - Real.cos ρ) := by
    rw [hRew, hconv, houter]
    have hcong : (∫ θ in (0:ℝ)..Real.pi, (if θ < ρ then Real.sin θ else 0))
        = (∫ θ in (0:ℝ)..Real.pi, (if θ < ρ then (1:ℝ) else 0) * Real.sin θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      by_cases h : θ < ρ <;> simp [h]
    rw [hcong, sin_int ρ hρ0 hρπ]
  rw [hval]
  exact sin_bound ρ

-- ===================== ball area at the pole theta = pi =====================

theorem ball_polePi (φ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ Real.pi) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}
      ≤ Real.pi * ρ ^ 2 := by
  classical
  have hsd : ∀ (θ ϕ : ℝ), 0 ≤ θ → θ ≤ Real.pi →
      SphereLib.Slepian.sphereDist Real.pi φ θ ϕ = Real.pi - θ := by
    intro θ ϕ h0 h1
    rw [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]
    have hd : (SphereLib.Slepian.toSphere Real.pi φ) ⬝ᵥ (SphereLib.Slepian.toSphere θ ϕ)
        = -Real.cos θ := by
      rw [SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_dot]
      simp
    rw [hd, Real.arccos_neg, Real.arccos_cos h0 h1]
  have hif : ∀ (θ ϕ : ℝ),
      ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}).indicator
        (fun _ => (1:ℝ)) (θ, ϕ) * Real.sin θ
      = (if SphereLib.Slepian.sphereDist Real.pi φ θ ϕ < ρ then Real.sin θ else 0) := by
    intro θ ϕ
    by_cases h : SphereLib.Slepian.sphereDist Real.pi φ θ ϕ < ρ
    · have hm : (θ, ϕ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}) := by
        simp [h]
      simp [Set.indicator, hm, h]
    · have hm : ¬ (θ, ϕ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}) := by
        intro hh
        simp at hh
        exact h hh
      simp [Set.indicator, hm, h]
  have hRew : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}
      = (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist Real.pi φ θ ϕ < ρ then Real.sin θ else 0)) := by
    show SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ} = _
    unfold SphereLib.Slepian.regionArea
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro ϕ _
    exact hif θ ϕ
  have hconv : (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist Real.pi φ θ ϕ < ρ then Real.sin θ else 0))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
          (if Real.pi - θ < ρ then Real.sin θ else 0)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro ϕ _
    have hθ' : θ ∈ Set.Icc (0:ℝ) Real.pi := by rwa [← Set.uIcc_of_le Real.pi_pos.le]
    simp only [hsd θ ϕ (Set.mem_Icc.mp hθ').1 (Set.mem_Icc.mp hθ').2]
  have houter : (∫ θ in (0:ℝ)..Real.pi, ∫ ϕ in (0:ℝ)..(2 * Real.pi),
        (if Real.pi - θ < ρ then Real.sin θ else 0))
      = 2 * Real.pi * ∫ θ in (0:ℝ)..Real.pi, (if Real.pi - θ < ρ then Real.sin θ else 0) := by
    have hconst : ∀ θ : ℝ,
        (∫ ϕ in (0:ℝ)..(2 * Real.pi), (if Real.pi - θ < ρ then Real.sin θ else 0))
        = (2 * Real.pi) * ((if Real.pi - θ < ρ then Real.sin θ else 0)) := by
      intro θ
      rw [intervalIntegral.integral_const]
      simp
    have h : (fun θ : ℝ => ∫ ϕ in (0:ℝ)..(2 * Real.pi), (if Real.pi - θ < ρ then Real.sin θ else 0))
        = fun θ : ℝ => (2 * Real.pi) * ((if Real.pi - θ < ρ then Real.sin θ else 0)) := by
      funext θ
      exact hconst θ
    rw [h]
    exact intervalIntegral.integral_const_mul (2 * Real.pi)
      (fun θ : ℝ => if Real.pi - θ < ρ then Real.sin θ else 0)
  have hg : (∫ θ in (0:ℝ)..Real.pi, (if Real.pi - θ < ρ then Real.sin θ else 0))
      = (∫ w in (0:ℝ)..Real.pi, (if w < ρ then Real.sin w else 0)) := by
    have hkey : (fun θ : ℝ => (if Real.pi - θ < ρ then Real.sin θ else 0))
        = fun θ : ℝ => (if Real.pi - θ < ρ then Real.sin (Real.pi - θ) else 0) := by
      funext θ
      by_cases h : Real.pi - θ < ρ <;> simp [h, Real.sin_pi_sub]
    rw [hkey]
    have hcmp := intervalIntegral.integral_comp_sub_left
      (fun w : ℝ => if w < ρ then Real.sin w else 0) Real.pi (a := 0) (b := Real.pi)
    rw [sub_self, sub_zero] at hcmp
    exact hcmp
  have hval : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist Real.pi φ p.1 p.2 < ρ}
      = 2 * Real.pi * (1 - Real.cos ρ) := by
    rw [hRew, hconv, houter, hg]
    have hcong : (∫ w in (0:ℝ)..Real.pi, (if w < ρ then Real.sin w else 0))
        = (∫ w in (0:ℝ)..Real.pi, (if w < ρ then (1:ℝ) else 0) * Real.sin w) := by
      apply intervalIntegral.integral_congr
      intro θ _
      by_cases h : θ < ρ <;> simp [h]
    rw [hcong, sin_int ρ hρ0 hρπ]
  rw [hval]
  exact sin_bound ρ


-- ===================== closed ball area (POLYCELLS2 stage-2 ball lemma) =====================

theorem ball_closed (θ₀ φ₀ r : ℝ) (hθ0 : 0 < θ₀) (hθ0π : θ₀ < Real.pi) (hr0 : 0 ≤ r) (hrπ : r ≤ Real.pi) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r} =
      2 * Real.pi * (1 - Real.cos r) ∧
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r} ≤
      Real.pi * r ^ 2 := by
  classical
  have hif : ∀ (θ φ : ℝ),
      ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}).indicator
        (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
      = (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r then Real.sin θ else 0) := by
    intro θ φ
    by_cases h : SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r
    · have hm : (θ, φ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}) := by
        simp [h]
      simp [Set.indicator, hm, h]
    · have hm : ¬ (θ, φ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}) := by
        intro hh
        simp at hh
        exact h hh
      simp [Set.indicator, hm, h]
  have hRew : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r then Real.sin θ else 0)) := by
    show SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}
      = _
    unfold SphereLib.Slepian.regionArea
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    exact hif θ φ
  have hconv : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r then Real.sin θ else 0))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          (if SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r then (1:ℝ) else 0) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    by_cases h : SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ ≤ r <;> simp [h]
  have hm : Measurable (fun w : ℝ => if w ≤ r then (1:ℝ) else 0) := by
    have h1 : (fun w : ℝ => if w ≤ r then (1:ℝ) else 0)
        = fun w => if w ∈ Set.Iic r then (1:ℝ) else 0 := by
      funext w
      by_cases h : w ≤ r <;> simp [h]
    rw [h1]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hmb : ∃ C : ℝ, ∀ w, |(if w ≤ r then (1:ℝ) else 0)| ≤ C := by
    refine ⟨1, fun w => ?_⟩
    by_cases h : w ≤ r <;> simp [h]
  have houter : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      (fun w => if w ≤ r then (1:ℝ) else 0) (SphereLib.Slepian.sphereDist θ₀ φ₀ θ φ)
        * Real.sin θ)
      = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, (if w ≤ r then (1:ℝ) else 0) * Real.sin w :=
    SphereLib.Internal.Crossing.HemisphereCellCondition.master θ₀ φ₀ hθ0 hθ0π
      (fun w => if w ≤ r then (1:ℝ) else 0) hm hmb
  have hm2 : Measurable (fun w : ℝ => if w ≤ r then Real.sin w else 0) := by
    have h1 : (fun w : ℝ => if w ≤ r then Real.sin w else 0)
        = fun w => if w ∈ Set.Iic r then Real.sin w else 0 := by
      funext w
      by_cases h : w ≤ r <;> simp [h]
    rw [h1]
    exact Measurable.ite measurableSet_Iic Real.continuous_sin.measurable measurable_const
  have hb2 : ∀ w : ℝ, |(if w ≤ r then Real.sin w else 0)| ≤ 1 := by
    intro w
    by_cases h : w ≤ r
    · simp [h]
      exact Real.abs_sin_le_one w
    · simp [h]
  have hinner : (∫ w in (0:ℝ)..Real.pi, (if w ≤ r then (1:ℝ) else 0) * Real.sin w)
      = 1 - Real.cos r := by
    have h1 : (∫ w in (0:ℝ)..Real.pi, (if w ≤ r then (1:ℝ) else 0) * Real.sin w)
        = (∫ w in (0:ℝ)..Real.pi, (if w ≤ r then Real.sin w else 0)) := by
      apply intervalIntegral.integral_congr
      intro w _
      by_cases h : w ≤ r <;> simp [h]
    have hii : IntervalIntegrable (fun w : ℝ => if w ≤ r then Real.sin w else 0)
        MeasureTheory.volume 0 r :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hm2 1 hb2 0 r
    have hii2 : IntervalIntegrable (fun w : ℝ => if w ≤ r then Real.sin w else 0)
        MeasureTheory.volume r Real.pi :=
      SphereLib.Internal.Crossing.HemisphereCellCondition.bdd_intervalIntegrable _ hm2 1 hb2 r Real.pi
    have hs2 : (∫ w in (0:ℝ)..Real.pi, (if w ≤ r then Real.sin w else 0))
        = (∫ w in (0:ℝ)..r, (if w ≤ r then Real.sin w else 0))
          + (∫ w in r..Real.pi, (if w ≤ r then Real.sin w else 0)) :=
      (intervalIntegral.integral_add_adjacent_intervals hii hii2).symm
    have hfi : (∫ w in (0:ℝ)..r, (if w ≤ r then Real.sin w else 0))
        = ∫ w in (0:ℝ)..r, Real.sin w := by
      apply intervalIntegral.integral_congr
      intro w hw
      have hw' : w ∈ Set.Icc (0:ℝ) r := by rwa [← Set.uIcc_of_le hr0]
      have hw2 : w ≤ r := hw'.2
      simp [hw2]
    have hse : (∫ w in r..Real.pi, (if w ≤ r then Real.sin w else 0)) = 0 := by
      have hc : Set.EqOn (fun w : ℝ => if w ≤ r then Real.sin w else 0)
          (fun w : ℝ => (0:ℝ)) (Set.uIoo r Real.pi) := by
        intro w hw
        have hw' : w ∈ Set.Ioo r Real.pi := by rwa [← Set.uIoo_of_le hrπ]
        have hw2 : r < w := hw'.1
        have h4 : ¬ w ≤ r := by
          intro hh
          exact lt_irrefl _ (lt_of_lt_of_le hw2 hh)
        simp [h4]
      rw [intervalIntegral.integral_congr_uIoo hc, intervalIntegral.integral_zero]
    rw [h1, hs2, hfi, hse, add_zero, integral_sin, Real.cos_zero]
  have hregion : SphereLib.Slepian.regionArea
      {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ r}
      = 2 * Real.pi * (1 - Real.cos r) := by
    rw [hRew, hconv, houter, hinner]
  have hbound : 2 * Real.pi * (1 - Real.cos r) ≤ Real.pi * r ^ 2 := by
    have hcos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (r / 2)
      have key : (2:ℝ) * (r / 2) = r := by ring
      rw [key] at h
      nlinarith
    have hsin2 : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := r / 2)
      exact sq_le_sq.mpr h
    nlinarith
  exact ⟨hregion, by rw [hregion]; exact hbound⟩

-- ===================== ball area for a general centre =====================

theorem ball_area (θ₀ φ₀ ρ : ℝ) (hθ0 : 0 ≤ θ₀) (hθ0π : θ₀ ≤ Real.pi) (hρ0 : 0 ≤ ρ)
    (hρπ : ρ ≤ Real.pi) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 < ρ}
      ≤ Real.pi * ρ ^ 2 := by
  classical
  by_cases h1 : θ₀ = 0
  · rw [h1]
    exact ball_pole0 φ₀ ρ hρ0 hρπ
  by_cases h2 : θ₀ = Real.pi
  · rw [h2]
    exact ball_polePi φ₀ ρ hρ0 hρπ
  have hθ : 0 < θ₀ := lt_of_le_of_ne hθ0 (Ne.symm h1)
  have hθ' : θ₀ < Real.pi := lt_of_le_of_ne hθ0π h2
  have hopen : {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 < ρ}
      = {p : ℝ × ℝ
          | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
              SphereLib.Slepian.toSphere p.1 p.2) < ρ} := by
    ext p
    simp [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]
  have hclosed : {p : ℝ × ℝ | SphereLib.Slepian.sphereDist θ₀ φ₀ p.1 p.2 ≤ ρ}
      = {p : ℝ × ℝ
          | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
              SphereLib.Slepian.toSphere p.1 p.2) ≤ ρ} := by
    ext p
    simp [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]
  have hsub : {p : ℝ × ℝ
        | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
            SphereLib.Slepian.toSphere p.1 p.2) < ρ}
      ⊆ {p : ℝ × ℝ
        | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
            SphereLib.Slepian.toSphere p.1 p.2) ≤ ρ} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    exact le_of_lt hp
  have hmono : SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
            SphereLib.Slepian.toSphere p.1 p.2) < ρ}
      ≤ SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | Real.arccos (SphereLib.Slepian.toSphere θ₀ φ₀ ⬝ᵥ
            SphereLib.Slepian.toSphere p.1 p.2) ≤ ρ} :=
    regionArea_mono hsub (ball_meas_lt (SphereLib.Slepian.toSphere θ₀ φ₀) ρ)
      (ball_meas_le (SphereLib.Slepian.toSphere θ₀ φ₀) ρ)
  have hball := ball_closed θ₀ φ₀ ρ hθ hθ' hρ0 hρπ
  rw [hopen]
  refine le_trans hmono ?_
  rw [← hclosed]
  exact hball.2

-- ===================== arccos bounds on the edge lengths =====================

theorem pgLen_bounds (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) :
    0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ∧
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem sin_arg_nonneg (t : ℝ) : 0 ≤ Real.sin ((Real.pi - Real.arccos t) / 2) := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · have h1 := Real.arccos_le_pi t
    have h2 := Real.arccos_nonneg t
    positivity
  · have h2 := Real.arccos_nonneg t
    have h1 := Real.arccos_le_pi t
    have hle : (Real.pi - Real.arccos t) / 2 ≤ Real.pi - Real.arccos t := by
      refine div_le_self (sub_nonneg.mpr h1) ?_
      norm_num
    linarith

theorem pgK_nonneg (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) :
    0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v := by
  unfold SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK
  refine add_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => ?_))
  exact div_nonneg zero_le_one (sin_arg_nonneg _)

theorem dot_self_sum (v : Fin 3 → ℝ) (h : v ⬝ᵥ v = 1) : (∑ i : Fin 3, v i ^ 2) = 1 := by
  have h2 : (v ⬝ᵥ v) = ∑ i : Fin 3, v i * v i := rfl
  rw [h2] at h
  have h3 : (∑ i : Fin 3, v i ^ 2) = ∑ i : Fin 3, v i * v i :=
    Finset.sum_congr rfl (fun i _ => by rw [sq])
  rw [h3]
  exact h

theorem ball_area_vec (v : Fin 3 → ℝ) (hv : (∑ i : Fin 3, v i ^ 2) = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρπ : ρ ≤ Real.pi) :
    SphereLib.Slepian.regionArea
        {p : ℝ × ℝ | Real.arccos (v ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < ρ}
      ≤ Real.pi * ρ ^ 2 := by
  classical
  have hchart : SphereLib.Slepian.toSphere
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1
        (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).2 = v :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart_sphere v hv
  have hth0 : 0 ≤ (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1 :=
    Real.arccos_nonneg (v 2)
  have hthπ : (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1 ≤ Real.pi :=
    Real.arccos_le_pi (v 2)
  have hrew : {p : ℝ × ℝ | Real.arccos (v ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < ρ}
      = {p : ℝ × ℝ | Real.arccos
          (SphereLib.Slepian.toSphere
              (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1
              (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).2
            ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < ρ} := by
    rw [hchart]
  have hset : {p : ℝ × ℝ | Real.arccos
        (SphereLib.Slepian.toSphere
            (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1
            (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).2
          ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) < ρ}
      = {p : ℝ × ℝ | SphereLib.Slepian.sphereDist
          (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1
          (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).2 p.1 p.2 < ρ} := by
    ext p
    simp [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot]
  rw [hrew, hset]
  exact ball_area (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).1
    (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart v).2 ρ hth0 hthπ hρ0 hρπ

-- ===================== count arithmetic =====================

theorem count_term (a δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) (ha : 0 ≤ a) :
    |((Nat.floor ((a - 2 * (K * δ)) / δ) : ℕ) : ℝ) - a / δ| ≤ 2 * K + 1 := by
  classical
  have hne : δ ≠ 0 := ne_of_gt hδ
  have hsplit : a / δ = (a - 2 * (K * δ)) / δ + 2 * K := by
    field_simp [hne]
    ring
  by_cases hx : 0 ≤ (a - 2 * (K * δ)) / δ
  · have hmle : (Nat.floor ((a - 2 * (K * δ)) / δ) : ℝ) ≤ (a - 2 * (K * δ)) / δ :=
      Nat.floor_le hx
    have hmlt : (a - 2 * (K * δ)) / δ < (Nat.floor ((a - 2 * (K * δ)) / δ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hup : (Nat.floor ((a - 2 * (K * δ)) / δ) : ℝ) - a / δ ≤ 2 * K := by
      rw [hsplit]
      nlinarith
    have hdn : -(2 * K + 1) ≤ (Nat.floor ((a - 2 * (K * δ)) / δ) : ℝ) - a / δ := by
      rw [hsplit]
      nlinarith
    rw [abs_le]
    exact ⟨hdn, by linarith⟩
  · have hx' : (a - 2 * (K * δ)) / δ < 0 := by linarith
    have hfl0 : Nat.floor ((a - 2 * (K * δ)) / δ) = 0 :=
      Nat.floor_eq_zero.mpr (lt_trans hx' one_pos)
    have hfl : (Nat.floor ((a - 2 * (K * δ)) / δ) : ℝ) = 0 := by
      rw [hfl0]
      simp
    have hnonneg : 0 ≤ a / δ := div_nonneg ha (le_of_lt hδ)
    have hle : a / δ < 2 * K := by
      rw [hsplit]
      nlinarith
    rw [hfl, zero_sub, abs_neg, abs_of_nonneg hnonneg]
    linarith

theorem sum_bound (n : ℕ) (ℓ : Fin (n + 3) → ℝ) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hℓ : ∀ i, 0 ≤ ℓ i) :
    |((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - (∑ i, ℓ i) / δ|
      ≤ (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) := by
  classical
  have hterm : ∀ i : Fin (n + 3),
      |((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - ℓ i / δ| ≤ 2 * K + 1 :=
    fun i => count_term (ℓ i) δ K hδ hK (hℓ i)
  have hcast : ((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ)
      = ∑ i : Fin (n + 3), ((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  have hdiv : (∑ i : Fin (n + 3), ℓ i) / δ = ∑ i : Fin (n + 3), (ℓ i / δ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [div_eq_mul_inv])
  have hsub : (∑ i : Fin (n + 3), ((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ)) -
        ∑ i : Fin (n + 3), (ℓ i / δ)
      = ∑ i : Fin (n + 3), (((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - ℓ i / δ) :=
    (Finset.sum_sub_distrib _ _).symm
  have hconst : (∑ i : Fin (n + 3), (2 * K + 1)) = (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcast, hdiv, hsub]
  calc |∑ i : Fin (n + 3), (((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - ℓ i / δ)|
      ≤ ∑ i : Fin (n + 3), |(((Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - ℓ i / δ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 3), (2 * K + 1) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) := hconst

theorem feet_bound (n : ℕ) (ℓ : Fin (n + 3) → ℝ) (δ K : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 0 ≤ K) (hℓ : ∀ i, 0 ≤ ℓ i) :
    ((∑ i : Fin (n + 3), (Nat.floor ((ℓ i - 2 * (K * δ)) / δ) + 1) : ℕ) : ℝ)
      ≤ ((∑ i, ℓ i) + (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) + (((n + 3 : ℕ)) : ℝ)) / δ := by
  classical
  have h1 : (∑ i : Fin (n + 3), (1 : ℕ)) = n + 3 := by
    simp [Finset.sum_const]
  have hnat : (∑ i : Fin (n + 3), (Nat.floor ((ℓ i - 2 * (K * δ)) / δ) + 1) : ℕ)
      = (∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) + (n + 3) := by
    rw [Finset.sum_add_distrib]
    rw [h1]
  have hcast : ((∑ i : Fin (n + 3), (Nat.floor ((ℓ i - 2 * (K * δ)) / δ) + 1) : ℕ) : ℝ)
      = ((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ)
        + (((n + 3 : ℕ)) : ℝ) := by
    rw [hnat, Nat.cast_add]
  have hcount : |((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) - (∑ i, ℓ i) / δ|
      ≤ (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) :=
    sum_bound n ℓ δ K hδ hK hℓ
  have hup : ((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ)
      ≤ (∑ i, ℓ i) / δ + (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) := by
    rw [abs_le] at hcount
    linarith
  have hC1 : 0 ≤ (((n + 3 : ℕ)) : ℝ) * (2 * K + 1) := by
    apply mul_nonneg
    · exact Nat.cast_nonneg _
    · nlinarith
  have h3 : 0 ≤ (((n + 3 : ℕ)) : ℝ) := Nat.cast_nonneg _
  refine (le_div_iff₀ hδ).mpr ?_
  have hmul : (((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ)
        + (((n + 3 : ℕ)) : ℝ)) * δ
      = ((∑ i : Fin (n + 3), Nat.floor ((ℓ i - 2 * (K * δ)) / δ) : ℕ) : ℝ) * δ
        + (((n + 3 : ℕ)) : ℝ) * δ := by ring
  have hdivmul : ((∑ i, ℓ i) / δ) * δ = ∑ i, ℓ i := div_mul_cancel₀ _ (ne_of_gt hδ)
  rw [hcast, hmul]
  nlinarith [hup, hC1, h3, hδ1, hdivmul]


-- ===================== plCount from unit vectors alone =====================

theorem plCount_of_unit (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCount n v := by
  classical
  have hsum : ∀ i : Fin (n + 3), (∑ j : Fin 3, (v i j) ^ 2) = 1 :=
    fun i => dot_self_sum (v i) (hunit i)
  have hlen0 : ∀ i : Fin (n + 3),
      0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i :=
    fun i => (pgLen_bounds n v i).1
  have hk0 : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v := pgK_nonneg n v
  have hk2 : 0 < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2 := by
    nlinarith [hk0]
  -- constants
  set A0 : ℝ := (((n + 3 : ℕ)) : ℝ) *
      (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 1) with hA0e
  set B0 : ℝ := Real.pi *
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) ^ 2 with hB0e
  set P0 : ℝ := ∑ i : Fin (n + 3),
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i with hP0e
  set D0 : ℝ := (((n + 3 : ℕ)) : ℝ) *
      (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) with hD0e
  have hA0 : 0 ≤ A0 := by
    rw [hA0e]
    apply mul_nonneg
    · exact Nat.cast_nonneg _
    · nlinarith [hk0]
  have hB0 : 0 ≤ B0 := by
    rw [hB0e]
    exact mul_nonneg Real.pi_nonneg (sq_nonneg _)
  have hP0 : 0 ≤ P0 := by
    rw [hP0e]
    exact Finset.sum_nonneg (fun i _ => hlen0 i)
  have hD0 : 0 ≤ D0 := by
    rw [hD0e]
    apply mul_nonneg
    · exact Nat.cast_nonneg _
    · nlinarith [hk0]
  refine ⟨A0 + B0 + P0 + D0,
      min 1 (Real.pi / (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2)), ?_, ?_⟩
  · exact lt_min one_pos (div_pos Real.pi_pos hk2)
  · intro δ hδ0 hδσ
    intro σ _
    have hδ1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδσ (min_le_left _ _))
    have hδr : δ ≤ Real.pi /
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) :=
      le_of_lt (lt_of_lt_of_le hδσ (min_le_right _ _))
    have hρle : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ ≤ Real.pi := by
      have h : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) * δ ≤ Real.pi := by
        have h' := (le_div_iff₀ hk2).mp hδr
        nlinarith
      nlinarith
    have hρ0 : 0 ≤ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ := by
      nlinarith [hk0, hδ0]
    refine ⟨?_, ?_, ?_⟩
    · -- (a) the cell counts
      have ha : |((∑ i : Fin (n + 3),
            SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℕ) : ℝ)
          - (∑ i, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i) / δ|
          ≤ A0 := by
        have hsum_eq : (∑ i : Fin (n + 3),
              SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
                (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i : ℕ)
            = (∑ i : Fin (n + 3),
                Nat.floor ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i
                  - 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ)) / δ) : ℕ) :=
          rfl
        rw [hsum_eq, hA0e]
        exact sum_bound n (fun i => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i) δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v) hδ0 hk0 hlen0
      refine le_trans ha ?_
      show A0 ≤ A0 + B0 + P0 + D0
      linarith [hB0, hP0, hD0]
    · -- (b) the vertex exceptions
      intro i
      have hsub : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i
          ⊆ {p : ℝ × ℝ | Real.arccos (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2)
              < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ} :=
        Set.diff_subset
      have hmeas1 : MeasurableSet
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i) :=
        pl_exc n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i
      have hmeas2 : MeasurableSet {p : ℝ × ℝ | Real.arccos
            (v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2)
            < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ} :=
        ball_meas_lt (v i) _
      have hmono := regionArea_mono hsub hmeas1 hmeas2
      have hball := ball_area_vec (v i) (hsum i)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ) hρ0 hρle
      have hρeq : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ
          = (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) * δ := by ring
      have hstep : Real.pi *
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ + 2 * δ) ^ 2
          = Real.pi * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) ^ 2 * δ ^ 2 := by
        rw [hρeq]
        ring
      refine le_trans hmono (le_trans hball ?_)
      rw [hstep, hB0e]
      exact mul_le_mul_of_nonneg_right
        (by show Real.pi * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2) ^ 2
              ≤ A0 + B0 + P0 + D0
            linarith [hA0, hP0, hD0]) (sq_nonneg δ)
    · -- (c) the feet
      have hc : ((∑ i : Fin (n + 3),
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i + 1) : ℕ) : ℝ)
          ≤ ((∑ i, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i)
              + (((n + 3 : ℕ)) : ℝ)
                * (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 1)
              + (((n + 3 : ℕ)) : ℝ)) / δ := by
        have hsum_eq : (∑ i : Fin (n + 3),
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
                (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i + 1) : ℕ)
            = (∑ i : Fin (n + 3),
                (Nat.floor ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i
                  - 2 * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ)) / δ) + 1)
                : ℕ) :=
          rfl
        rw [hsum_eq]
        exact feet_bound n (fun i => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i) δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v) hδ0 hδ1 hk0 hlen0
      have hnum : (∑ i, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgLen n v i)
          + (((n + 3 : ℕ)) : ℝ)
            * (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 1)
          + (((n + 3 : ℕ)) : ℝ)
          ≤ A0 + B0 + P0 + D0 := by
        rw [hA0e, hB0e, hP0e, hD0e]
        have hD : (((n + 3 : ℕ)) : ℝ)
            * (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 2)
            = (((n + 3 : ℕ)) : ℝ)
                * (2 * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v + 1)
              + (((n + 3 : ℕ)) : ℝ) := by
          ring
        linarith
      refine le_trans hc ?_
      exact div_le_div_of_nonneg_right hnum (le_of_lt hδ0)

-- ===================== main =====================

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
  SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCount n v
    := by
  intro n v q
  intro nx
  intro cone
  intro hunit
  intro _
  intro _
  intro _
  intro _
  intro crosses
  intro Ω
  intro P
  exact plCount_of_unit n v hunit


end SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellAreaCount
