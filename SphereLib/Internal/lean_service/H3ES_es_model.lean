import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3ESDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3ESDefs

/-! leaf H3ES_es_model of blueprint H3ES -/

namespace SphereLib.Internal.lean_service.H3ES_es_model

theorem h3es_q_hasderiv (l m : ℕ) (hm : (m : ℝ) < SphereLib.Internal.lean_service.T3Defs.t3k l) :
    HasDerivAt (SphereLib.Internal.lean_service.T3Defs.t3q l m) 0 (Real.pi / 2) := by
  let t0 : ℝ := Real.pi / 2
  have hk : 0 < SphereLib.Internal.lean_service.T3Defs.t3k l := by
    rw [SphereLib.Internal.lean_service.T3Defs.t3k]
    positivity
  have hrat : (m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l < 1 :=
    (div_lt_one hk).2 hm
  have hrat0 : 0 ≤ (m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hk)
  have hrad : 0 < 1 - ((m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l) ^ 2 := by
    nlinarith
  have hradPoint : 1 - ((m : ℝ) /
      (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t0)) ^ 2 =
      1 - ((m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l) ^ 2 := by
    simp [t0, Real.sin_pi_div_two]
  have hradPointPos : 0 < 1 - ((m : ℝ) /
      (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t0)) ^ 2 := by
    rw [hradPoint]
    exact hrad
  have hsin : HasDerivAt Real.sin 0 t0 := by
    simpa [t0, Real.cos_pi_div_two] using (Real.hasDerivAt_sin t0)
  have hden : HasDerivAt (fun t : ℝ => SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t) 0 t0 := by
    convert hsin.const_mul (SphereLib.Internal.lean_service.T3Defs.t3k l) using 1 <;>
      simp [t0, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hnum : HasDerivAt (fun _ : ℝ => (m : ℝ)) 0 t0 := by
    simpa using (hasDerivAt_const t0 (m : ℝ))
  have hfrac : HasDerivAt (fun t : ℝ => (m : ℝ) /
      (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t)) 0 t0 := by
    have h := hnum.div hden (by simp [t0, Real.sin_pi_div_two]; exact ne_of_gt hk)
    convert h using 1 <;> simp [Pi.div_apply, t0, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hsquare : HasDerivAt (fun t : ℝ =>
      ((m : ℝ) / (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t)) ^ 2) 0 t0 := by
    convert hfrac.pow 2 using 1 <;> simp
  have hradD : HasDerivAt (fun t : ℝ =>
      1 - ((m : ℝ) / (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t)) ^ 2) 0 t0 := by
    convert hsquare.const_sub 1 using 1 <;> simp
  have hqD : HasDerivAt (fun t : ℝ => Real.sqrt
      (1 - ((m : ℝ) / (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t)) ^ 2)) 0 t0 := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hradPointPos)).comp t0 hradD
    simpa [Function.comp_def] using h
  have hqD' : HasDerivAt (SphereLib.Internal.lean_service.T3Defs.t3q l m) 0 t0 := by
    change HasDerivAt (fun t : ℝ => Real.sqrt
      (1 - ((m : ℝ) / (SphereLib.Internal.lean_service.T3Defs.t3k l * Real.sin t)) ^ 2)) 0 t0
    exact hqD
  simpa [t0] using hqD'

theorem h3es_q_deriv (l m : ℕ) (hm : (m : ℝ) < SphereLib.Internal.lean_service.T3Defs.t3k l) :
    deriv (SphereLib.Internal.lean_service.T3Defs.t3q l m) (Real.pi / 2) = 0 := by
  exact (h3es_q_hasderiv l m hm).deriv

theorem h3es_q_positive (l m : ℕ) (hm : (m : ℝ) < SphereLib.Internal.lean_service.T3Defs.t3k l) :
    0 < SphereLib.Internal.lean_service.T3Defs.t3q l m (Real.pi / 2) := by
  have hk : 0 < SphereLib.Internal.lean_service.T3Defs.t3k l := by
    rw [SphereLib.Internal.lean_service.T3Defs.t3k]
    positivity
  have hrat : (m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l < 1 :=
    (div_lt_one hk).2 hm
  have hrat0 : 0 ≤ (m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hk)
  have hrad : 0 < 1 - ((m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k l) ^ 2 := by
    nlinarith
  rw [SphereLib.Internal.lean_service.T3Defs.t3q, Real.sin_pi_div_two]
  exact Real.sqrt_pos.2 (by simpa only [mul_one] using hrad)

theorem h3es_phase_hasderiv (l m : ℕ) (hm : (m : ℝ) < SphereLib.Internal.lean_service.T3Defs.t3k l) :
    HasDerivAt (SphereLib.Internal.lean_service.T3Defs.t3phase l m)
      (SphereLib.Internal.lean_service.T3Defs.t3k l *
        SphereLib.Internal.lean_service.T3Defs.t3q l m (Real.pi / 2)) (Real.pi / 2) := by
  let t0 : ℝ := Real.pi / 2
  have hq := h3es_q_hasderiv l m hm
  have hqc : ContinuousAt (SphereLib.Internal.lean_service.T3Defs.t3q l m) t0 := by
    simpa [t0] using hq.continuousAt
  have hqmeas : Measurable (SphereLib.Internal.lean_service.T3Defs.t3q l m) := by
    fun_prop [SphereLib.Internal.lean_service.T3Defs.t3q,
      SphereLib.Internal.lean_service.T3Defs.t3k]
  have hqsm : StronglyMeasurableAtFilter (SphereLib.Internal.lean_service.T3Defs.t3q l m) (nhds t0) MeasureTheory.volume :=
    hqmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hqint : IntervalIntegrable (SphereLib.Internal.lean_service.T3Defs.t3q l m)
      MeasureTheory.volume t0 t0 := by
    simp [intervalIntegrable_iff]
  have hi := intervalIntegral.integral_hasDerivAt_right hqint hqsm hqc
  change HasDerivAt
    (fun x : ℝ => ((l : ℝ) - m) * Real.pi / 2 +
      SphereLib.Internal.lean_service.T3Defs.t3k l *
        ∫ z in (Real.pi / 2)..x, SphereLib.Internal.lean_service.T3Defs.t3q l m z)
    (SphereLib.Internal.lean_service.T3Defs.t3k l *
      SphereLib.Internal.lean_service.T3Defs.t3q l m t0) t0
  exact (hi.const_mul (SphereLib.Internal.lean_service.T3Defs.t3k l)).const_add
    (((l : ℝ) - m) * Real.pi / 2)

theorem h3es_phase_value (l m : ℕ) :
    SphereLib.Internal.lean_service.T3Defs.t3phase l m (Real.pi / 2) =
      ((l : ℝ) - m) * Real.pi / 2 := by
  simp [SphereLib.Internal.lean_service.T3Defs.t3phase]

theorem h3es_v_deriv (l m : ℕ)
    (hm : (m : ℝ) < SphereLib.Internal.lean_service.T3Defs.t3k l) :
    deriv (SphereLib.Internal.lean_service.T3Defs.t3v l m) (Real.pi / 2) =
      -(Real.sqrt (2 / Real.pi) * SphereLib.Internal.lean_service.T3Defs.t3k l *
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m (Real.pi / 2)) *
        Real.sin (((l : ℝ) - m) * Real.pi / 2)) := by
  let t0 : ℝ := Real.pi / 2
  have hq0pos := h3es_q_positive l m hm
  have hq := h3es_q_hasderiv l m hm
  have hroot : HasDerivAt (fun t : ℝ => Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t)) 0 t0 := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hq0pos)).comp t0 hq
    simpa [Function.comp_def] using h
  have hrootnz : Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hq0pos)
  have hAconst : HasDerivAt (fun _ : ℝ => Real.sqrt (2 / Real.pi)) 0 t0 := by
    simpa using (hasDerivAt_const t0 (Real.sqrt (2 / Real.pi)))
  have hA : HasDerivAt
      (fun t : ℝ => Real.sqrt (2 / Real.pi) /
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t)) 0 t0 := by
    have h := hAconst.div hroot hrootnz
    convert h using 1 <;> simp [Pi.div_apply]
  have hp := h3es_phase_hasderiv l m hm
  have hcos : HasDerivAt
      (fun t : ℝ => Real.cos (SphereLib.Internal.lean_service.T3Defs.t3phase l m t))
      (-Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0) *
        (SphereLib.Internal.lean_service.T3Defs.t3k l *
          SphereLib.Internal.lean_service.T3Defs.t3q l m t0)) t0 := by
    have h := (Real.hasDerivAt_cos (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0)).comp t0 hp
    simpa [Function.comp_def] using h
  let d : ℝ := 0 * Real.cos (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0) +
    (Real.sqrt (2 / Real.pi) /
      Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0)) *
      (-Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0) *
        (SphereLib.Internal.lean_service.T3Defs.t3k l *
          SphereLib.Internal.lean_service.T3Defs.t3q l m t0))
  have hv : HasDerivAt (SphereLib.Internal.lean_service.T3Defs.t3v l m) d t0 := by
    change HasDerivAt
      (fun t : ℝ => Real.sqrt (2 / Real.pi) /
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t) *
        Real.cos (SphereLib.Internal.lean_service.T3Defs.t3phase l m t)) d t0
    exact hA.mul hcos
  have hsqrtSq : Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) ^ 2 =
      SphereLib.Internal.lean_service.T3Defs.t3q l m t0 :=
    Real.sq_sqrt (le_of_lt hq0pos)
  have hqOverRoot : SphereLib.Internal.lean_service.T3Defs.t3q l m t0 /
      Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) =
      Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) := by
    field_simp [hrootnz]
    nlinarith [hsqrtSq]
  have halg : d =
      -(Real.sqrt (2 / Real.pi) * SphereLib.Internal.lean_service.T3Defs.t3k l *
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) *
        Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0)) := by
    dsimp [d]
    rw [zero_mul, zero_add]
    calc
      (Real.sqrt (2 / Real.pi) /
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0)) *
          (-Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0) *
            (SphereLib.Internal.lean_service.T3Defs.t3k l *
              SphereLib.Internal.lean_service.T3Defs.t3q l m t0)) =
        -(Real.sqrt (2 / Real.pi) * SphereLib.Internal.lean_service.T3Defs.t3k l *
          Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0) *
          (SphereLib.Internal.lean_service.T3Defs.t3q l m t0 /
            Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0))) := by
              field_simp [hrootnz]
      _ = -(Real.sqrt (2 / Real.pi) * SphereLib.Internal.lean_service.T3Defs.t3k l *
          Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) *
          Real.sin (SphereLib.Internal.lean_service.T3Defs.t3phase l m t0)) := by
              rw [hqOverRoot]
              ring
  calc
    deriv (SphereLib.Internal.lean_service.T3Defs.t3v l m) t0 = d := hv.deriv
    _ = -(Real.sqrt (2 / Real.pi) * SphereLib.Internal.lean_service.T3Defs.t3k l *
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m t0) *
        Real.sin (((l : ℝ) - m) * Real.pi / 2)) := by
      simp [t0, halg, h3es_phase_value]

theorem h3es_v_value (l m : ℕ) :
    SphereLib.Internal.lean_service.T3Defs.t3v l m (Real.pi / 2) =
      Real.sqrt (2 / Real.pi) /
        Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m (Real.pi / 2)) *
        Real.cos (((l : ℝ) - m) * Real.pi / 2) := by
  change Real.sqrt (2 / Real.pi) /
      Real.sqrt (SphereLib.Internal.lean_service.T3Defs.t3q l m (Real.pi / 2)) *
      Real.cos (SphereLib.Internal.lean_service.T3Defs.t3phase l m (Real.pi / 2)) = _
  rw [h3es_phase_value]

theorem main : SphereLib.Internal.lean_service.H3ESDefs.esModel := by
  intro l m hm
  constructor
  · exact h3es_v_value l m
  · exact h3es_v_deriv l m hm


end SphereLib.Internal.lean_service.H3ES_es_model
