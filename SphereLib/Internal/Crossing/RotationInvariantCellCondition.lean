import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.ComplementCellCondition
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
open Matrix

/-! leaf ROTCELLS_whole of blueprint ROTCELLS -/

namespace SphereLib.Internal.Crossing.RotationInvariantCellCondition

-- ROTCELLS_whole development file (stage 2).  Final: proof.lean with theorem main.
-- Route: transport the cell witnesses through the coordinate rotation
--   tau V p = chart (V^T * toSphere p),  chart a right inverse of toSphere on the unit sphere.
-- Everything is then exact set algebra, and the integrals are unchanged by SPHROT (twice).

noncomputable def rcS (x : Fin 3 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

noncomputable def rcChart (x : Fin 3 → ℝ) : ℝ × ℝ :=
  (Real.arccos (x 2),
    if 0 < x 1 then Real.arccos (x 0 / rcS x)
    else if x 1 < 0 then 2 * Real.pi - Real.arccos (x 0 / rcS x)
    else if x 0 < 0 then Real.pi
    else 2 * Real.pi)

noncomputable def rcTau (V : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  rcChart (V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2)

theorem rcS_nonneg (x : Fin 3 → ℝ) : 0 ≤ rcS x := Real.sqrt_nonneg _

theorem rcS_sq (x : Fin 3 → ℝ) : (rcS x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [rcS, Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]

theorem rcS_pos_of {x : Fin 3 → ℝ} (h : x 1 ≠ 0) : 0 < rcS x := by
  have : 0 < x 0 ^ 2 + x 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero h]
  rw [rcS]; exact Real.sqrt_pos.mpr this

theorem rc_cos_arctan_div (a b : ℝ) (hb : 0 < b) :
    Real.cos (Real.arctan (a / b)) = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hcos : Real.cos (Real.arctan (a / b)) = 1 / Real.sqrt (1 + (a / b) ^ 2) :=
    Real.cos_arctan _
  have hle : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsq : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp [ne_of_gt hb]
    ring
  have hsqrt : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [hsq, Real.sqrt_div hle, Real.sqrt_sq (le_of_lt hb)]
  rw [hcos, hsqrt, one_div_div]

theorem rc_sin_arctan_div (a b : ℝ) (hb : 0 < b) :
    Real.sin (Real.arctan (a / b)) = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsin : Real.sin (Real.arctan (a / b)) = (a / b) / Real.sqrt (1 + (a / b) ^ 2) :=
    Real.sin_arctan _
  have hle : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsq : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp [ne_of_gt hb]
    ring
  have hsqrt : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [hsq, Real.sqrt_div hle, Real.sqrt_sq (le_of_lt hb)]
  have hb2 : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero (ne_of_gt hb)]
  have hne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb2).ne'
  rw [hsin, hsqrt]
  field_simp [ne_of_gt hb, hne]
  try ring

theorem rcChart_sphere (x : Fin 3 → ℝ) (hx : ∑ i : Fin 3, x i ^ 2 = 1) :
    SphereLib.Slepian.toSphere (rcChart x).1 (rcChart x).2 = x := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rwa [Fin.sum_univ_three] at hx
  have h2a : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 2 + 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have h2b : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 2 - 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcosθ : Real.cos (Real.arccos (x 2)) = x 2 := Real.cos_arccos h2a h2b
  have hsinθ : Real.sin (Real.arccos (x 2)) = Real.sqrt (1 - x 2 ^ 2) := Real.sin_arccos (x 2)
  have hs12 : 1 - x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by nlinarith [hsum]
  have hsinθ' : Real.sin (Real.arccos (x 2)) = rcS x := by rw [hsinθ, hs12, rcS]
  set φ₀ : ℝ := (if 0 < x 1 then Real.arccos (x 0 / rcS x)
      else if x 1 < 0 then 2 * Real.pi - Real.arccos (x 0 / rcS x)
      else if x 0 < 0 then Real.pi
      else 2 * Real.pi) with hφ₀
  have hchart : rcChart x = (Real.arccos (x 2), φ₀) := by rw [hφ₀]; rfl
  have hsS : rcS x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl
  have h1cx : x 1 ≠ 0 → 1 - (x 0 / rcS x) ^ 2 = (x 1 / rcS x) ^ 2 := by
    intro hx1
    have hs0 : 0 < rcS x := rcS_pos_of hx1
    have hne : rcS x ≠ 0 := ne_of_gt hs0
    have hs2 : (rcS x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := rcS_sq x
    calc 1 - (x 0 / rcS x) ^ 2 = (rcS x ^ 2 - x 0 ^ 2) / rcS x ^ 2 := by field_simp [hne]; try ring
      _ = x 1 ^ 2 / rcS x ^ 2 := by rw [hs2]; try ring
      _ = (x 1 / rcS x) ^ 2 := by rw [div_pow]
  have hsqc : (x 0 / rcS x) ^ 2 ≤ 1 := by
    rcases eq_or_ne (x 1) 0 with heq | hne1
    · have hs2 : (rcS x) ^ 2 = x 0 ^ 2 := by
        rw [rcS_sq, heq]; try ring
      rw [div_pow, hs2]
      rcases eq_or_ne (x 0) 0 with h0 | h0
      · rw [h0]; simp
      · rw [div_self (pow_ne_zero 2 h0)]; try exact le_rfl
    · have hs0 : 0 < rcS x := rcS_pos_of hne1
      rw [div_pow, div_le_one (by positivity : 0 < (rcS x) ^ 2), rcS_sq]
      nlinarith
  have hcb : x 0 / rcS x ≤ 1 := by nlinarith [sq_nonneg (x 0 / rcS x - 1), hsqc]
  have hca : -1 ≤ x 0 / rcS x := by nlinarith [sq_nonneg (x 0 / rcS x + 1), hsqc]
  have hcoe : Real.cos (Real.arccos (x 0 / rcS x)) = x 0 / rcS x := Real.cos_arccos hca hcb
  have hsinφ : Real.sin (Real.arccos (x 0 / rcS x)) = Real.sqrt (1 - (x 0 / rcS x) ^ 2) :=
    Real.sin_arccos (x 0 / rcS x)
  have hS0abs : x 1 = 0 → rcS x = |x 0| := by
    intro heq
    rw [rcS, heq]
    ring_nf
    exact Real.sqrt_sq_eq_abs (x 0)
  have hA : Real.sin (Real.arccos (x 2)) * Real.cos φ₀ = x 0 := by
    rw [hsinθ']
    rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
    · have hs0 : 0 < rcS x := rcS_pos_of (ne_of_lt hlt)
      have hne : rcS x ≠ 0 := ne_of_gt hs0
      have hφe : φ₀ = 2 * Real.pi - Real.arccos (x 0 / rcS x) := by
        rw [hφ₀, if_neg (by linarith : ¬(0 < x 1)), if_pos hlt]
      rw [hφe, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hcoe]
      field_simp [hne]
      try ring
    · have hφe : φ₀ = (if x 0 < 0 then Real.pi else 2 * Real.pi) := by
        rw [hφ₀, if_neg (by linarith : ¬(0 < x 1)), if_neg (by linarith : ¬(x 1 < 0))]
      rw [hφe, hS0abs heq]
      rcases lt_or_ge (x 0) 0 with h0 | h0
      · rw [if_pos h0, Real.cos_pi, abs_of_neg h0]; try ring
      · rw [if_neg (by linarith : ¬(x 0 < 0)), Real.cos_two_pi, abs_of_nonneg h0]; try ring
    · have hs0 : 0 < rcS x := rcS_pos_of (ne_of_gt hgt)
      have hne : rcS x ≠ 0 := ne_of_gt hs0
      have hφe : φ₀ = Real.arccos (x 0 / rcS x) := by
        rw [hφ₀, if_pos hgt]
      rw [hφe, hcoe]
      field_simp [hne]
      try ring
  have hB : Real.sin (Real.arccos (x 2)) * Real.sin φ₀ = x 1 := by
    rw [hsinθ']
    rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
    · have hs0 : 0 < rcS x := rcS_pos_of (ne_of_lt hlt)
      have hne : rcS x ≠ 0 := ne_of_gt hs0
      have hφe : φ₀ = 2 * Real.pi - Real.arccos (x 0 / rcS x) := by
        rw [hφ₀, if_neg (by linarith : ¬(0 < x 1)), if_pos hlt]
      rw [hφe, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, hsinφ]
      have hsqrt : Real.sqrt (1 - (x 0 / rcS x) ^ 2) = -(x 1 / rcS x) := by
        rw [h1cx (ne_of_lt hlt), Real.sqrt_sq_eq_abs]
        exact abs_of_neg (div_neg_of_neg_of_pos hlt hs0)
      rw [hsqrt]
      field_simp [hne]
      try ring
    · have hφe : φ₀ = (if x 0 < 0 then Real.pi else 2 * Real.pi) := by
        rw [hφ₀, if_neg (by linarith : ¬(0 < x 1)), if_neg (by linarith : ¬(x 1 < 0))]
      rw [hφe]
      rcases lt_or_ge (x 0) 0 with h0 | h0
      · rw [if_pos h0, Real.sin_pi]; rw [heq]; try ring
      · rw [if_neg (by linarith : ¬(x 0 < 0)), Real.sin_two_pi]; rw [heq]; try ring
    · have hs0 : 0 < rcS x := rcS_pos_of (ne_of_gt hgt)
      have hne : rcS x ≠ 0 := ne_of_gt hs0
      have hφe : φ₀ = Real.arccos (x 0 / rcS x) := by
        rw [hφ₀, if_pos hgt]
      rw [hφe, hsinφ]
      have hsqrt : Real.sqrt (1 - (x 0 / rcS x) ^ 2) = x 1 / rcS x := by
        rw [h1cx (ne_of_gt hgt), Real.sqrt_sq_eq_abs]
        exact abs_of_pos (div_pos hgt hs0)
      rw [hsqrt]
      field_simp [hne]
      try ring
  have key : SphereLib.Slepian.toSphere (Real.arccos (x 2)) φ₀ = x := by
    funext i
    fin_cases i <;> simp only [SphereLib.Slepian.toSphere]
    · exact hA
    · exact hB
    · exact hcosθ
  rw [hchart]
  exact key

theorem rcChart_toSphere (θ φ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi) :
    rcChart (SphereLib.Slepian.toSphere θ φ) = (θ, φ) := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have h0x : (SphereLib.Slepian.toSphere θ φ) 0 = Real.sin θ * Real.cos φ := by
    simp [SphereLib.Slepian.toSphere]
  have h1x : (SphereLib.Slepian.toSphere θ φ) 1 = Real.sin θ * Real.sin φ := by
    simp [SphereLib.Slepian.toSphere]
  have h2x : (SphereLib.Slepian.toSphere θ φ) 2 = Real.cos θ := by
    simp [SphereLib.Slepian.toSphere]
  have hS : rcS (SphereLib.Slepian.toSphere θ φ) = Real.sin θ := by
    rw [rcS, h0x, h1x]
    have h : (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2
        = (Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [h, Real.sqrt_sq (le_of_lt hsinθ)]
  have hθeq : Real.arccos (Real.cos θ) = θ := Real.arccos_cos (le_of_lt hθ) (le_of_lt hθ')
  have h1 : (rcChart (SphereLib.Slepian.toSphere θ φ)).1 = θ := by
    show Real.arccos ((SphereLib.Slepian.toSphere θ φ) 2) = θ
    rw [h2x, hθeq]
  have h2 : (rcChart (SphereLib.Slepian.toSphere θ φ)).2 = φ := by
    have hrw : (rcChart (SphereLib.Slepian.toSphere θ φ)).2
        = (if 0 < (SphereLib.Slepian.toSphere θ φ) 1 then
            Real.arccos ((SphereLib.Slepian.toSphere θ φ) 0 / rcS (SphereLib.Slepian.toSphere θ φ))
          else if (SphereLib.Slepian.toSphere θ φ) 1 < 0 then
            2 * Real.pi - Real.arccos ((SphereLib.Slepian.toSphere θ φ) 0 / rcS (SphereLib.Slepian.toSphere θ φ))
          else if (SphereLib.Slepian.toSphere θ φ) 0 < 0 then Real.pi else 2 * Real.pi) := rfl
    rw [hrw]
    have hcos : ((SphereLib.Slepian.toSphere θ φ) 0) / rcS (SphereLib.Slepian.toSphere θ φ)
        = Real.cos φ := by
      rw [h0x, hS]
      field_simp [ne_of_gt hsinθ]
    rcases lt_trichotomy φ Real.pi with hA | hB | hC
    · have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ hA
      have hsx : 0 < (SphereLib.Slepian.toSphere θ φ) 1 := by
        rw [h1x]; exact mul_pos hsinθ hsinφ
      rw [if_pos hsx, hcos]
      have hpe : Real.arccos (Real.cos φ) = φ := Real.arccos_cos (le_of_lt hφ) (le_of_lt hA)
      rw [hpe]
    · have hsx : (SphereLib.Slepian.toSphere θ φ) 1 = 0 := by
        rw [h1x, hB, Real.sin_pi]; ring
      have hsx' : ¬(0 < (SphereLib.Slepian.toSphere θ φ) 1) := by
        rw [hsx]; exact lt_irrefl 0
      have hsx'' : ¬((SphereLib.Slepian.toSphere θ φ) 1 < 0) := by
        rw [hsx]; exact lt_irrefl 0
      have hx0 : (SphereLib.Slepian.toSphere θ φ) 0 < 0 := by
        rw [h0x, hB, Real.cos_pi]; nlinarith [hsinθ]
      rw [if_neg hsx', if_neg hsx'', if_pos hx0, hB]
    · have hcos2 : Real.cos (2 * Real.pi - φ) = Real.cos φ := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      have hpos : 0 < Real.sin (2 * Real.pi - φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg : Real.sin φ = -Real.sin (2 * Real.pi - φ) := by
        rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      have hsinφ : Real.sin φ < 0 := by rw [hneg]; linarith
      have hsx : (SphereLib.Slepian.toSphere θ φ) 1 < 0 := by
        rw [h1x]; exact mul_neg_of_pos_of_neg hsinθ hsinφ
      rw [if_neg (by linarith : ¬(0 < (SphereLib.Slepian.toSphere θ φ) 1)), if_pos hsx]
      have harc : Real.arccos (Real.cos φ) = 2 * Real.pi - φ := by
        rw [← hcos2]
        exact Real.arccos_cos (by linarith : 0 ≤ 2 * Real.pi - φ)
          (by linarith : 2 * Real.pi - φ ≤ Real.pi)
      rw [hcos, harc]
      ring
  exact Prod.ext h1 h2

theorem rcChart_meas : Measurable rcChart := by
  have hfst : Measurable (fun x : Fin 3 → ℝ => Real.arccos (x 2)) :=
    Real.continuous_arccos.measurable.comp (by fun_prop : Measurable (fun x : Fin 3 → ℝ => x 2))
  have hrcS : Measurable (fun x : Fin 3 → ℝ => rcS x) := by
    show Measurable (fun x : Fin 3 → ℝ => Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
    fun_prop
  have hA : Measurable (fun x : Fin 3 → ℝ => Real.arccos (x 0 / rcS x)) :=
    Real.continuous_arccos.measurable.comp
      (by have := hrcS; fun_prop : Measurable (fun x : Fin 3 → ℝ => x 0 / rcS x))
  have hB : Measurable (fun x : Fin 3 → ℝ => 2 * Real.pi - Real.arccos (x 0 / rcS x)) :=
    (measurable_const : Measurable (fun _ : Fin 3 → ℝ => (2 * Real.pi : ℝ))).sub hA
  have hC : Measurable (fun _ : Fin 3 → ℝ => (Real.pi : ℝ)) := measurable_const
  have hD : Measurable (fun _ : Fin 3 → ℝ => (2 * Real.pi : ℝ)) := measurable_const
  have hs1 : MeasurableSet {x : Fin 3 → ℝ | 0 < x 1} :=
    measurableSet_Ioi.preimage (by fun_prop : Measurable (fun x : Fin 3 → ℝ => x 1))
  have hs2 : MeasurableSet {x : Fin 3 → ℝ | x 1 < 0} :=
    measurableSet_Iio.preimage (by fun_prop : Measurable (fun x : Fin 3 → ℝ => x 1))
  have hs3 : MeasurableSet {x : Fin 3 → ℝ | x 0 < 0} :=
    measurableSet_Iio.preimage (by fun_prop : Measurable (fun x : Fin 3 → ℝ => x 0))
  have hite3 : Measurable (fun x : Fin 3 → ℝ => if x 0 < 0 then Real.pi else 2 * Real.pi) :=
    Measurable.ite hs3 hC hD
  have hite2 : Measurable (fun x : Fin 3 → ℝ =>
      if x 1 < 0 then 2 * Real.pi - Real.arccos (x 0 / rcS x)
      else if x 0 < 0 then Real.pi else 2 * Real.pi) :=
    Measurable.ite hs2 hB hite3
  have hite1 : Measurable (fun x : Fin 3 → ℝ =>
      if 0 < x 1 then Real.arccos (x 0 / rcS x)
      else if x 1 < 0 then 2 * Real.pi - Real.arccos (x 0 / rcS x)
      else if x 0 < 0 then Real.pi else 2 * Real.pi) :=
    Measurable.ite hs1 hA hite2
  exact Measurable.prod hfst hite1

theorem rc_sphere_norm (θ φ : ℝ) :
    ∑ i : Fin 3, (SphereLib.Slepian.toSphere θ φ) i ^ 2 = 1 := by
  have h0x : (SphereLib.Slepian.toSphere θ φ) 0 = Real.sin θ * Real.cos φ := by
    simp [SphereLib.Slepian.toSphere]
  have h1x : (SphereLib.Slepian.toSphere θ φ) 1 = Real.sin θ * Real.sin φ := by
    simp [SphereLib.Slepian.toSphere]
  have h2x : (SphereLib.Slepian.toSphere θ φ) 2 = Real.cos θ := by
    simp [SphereLib.Slepian.toSphere]
  rw [Fin.sum_univ_three, h0x, h1x, h2x]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

theorem rc_tau_sphere (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : ℝ × ℝ) :
    SphereLib.Slepian.toSphere (rcTau V p).1 (rcTau V p).2
      = V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2 := by
  have hunit : ∑ i : Fin 3, (V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) i ^ 2 = 1 := by
    have h1 : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff (A := V)).mp hV |>.1
    have h3 : V.transpose.transpose * V.transpose = 1 := by
      rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff (A := V)).mp h1
    have hdot := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_dot V.transpose h3
      (SphereLib.Slepian.toSphere p.1 p.2)
    rw [hdot]
    exact rc_sphere_norm p.1 p.2
  exact rcChart_sphere (V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) hunit

theorem rc_tau_meas (V : Matrix (Fin 3) (Fin 3) ℝ) : Measurable (rcTau V) := by
  have h1 : Measurable (fun p : ℝ × ℝ => V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    ((continuous_const : Continuous (fun _ : ℝ × ℝ => V.transpose)).matrix_mulVec
      SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere).measurable
  have : rcTau V = rcChart ∘ (fun p : ℝ × ℝ => V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    rfl
  rw [this]
  exact rcChart_meas.comp h1

theorem rc_dist_tau (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p q : ℝ × ℝ) :
    SphereLib.Slepian.sphereDist (rcTau V p).1 (rcTau V p).2 (rcTau V q).1 (rcTau V q).2
      = SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 := by
  rw [SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot (rcTau V p).1 (rcTau V p).2
      (rcTau V q).1 (rcTau V q).2,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.sd_dot p.1 p.2 q.1 q.2]
  rw [rc_tau_sphere V hV p, rc_tau_sphere V hV q]
  exact congrArg Real.arccos
    (SphereLib.Internal.Crossing.RotationInvariantCrossingBound.so3_dot V hV
      (SphereLib.Slepian.toSphere p.1 p.2) (SphereLib.Slepian.toSphere q.1 q.2))

theorem rc_uIoc_pi (x : ℝ) (h : x ∈ Set.uIoc 0 Real.pi) : 0 < x ∧ x ≤ Real.pi := by
  have h1 : min (0:ℝ) Real.pi = 0 := min_eq_left (le_of_lt Real.pi_pos)
  have h2 : max (0:ℝ) Real.pi = Real.pi := max_eq_right (le_of_lt Real.pi_pos)
  rw [Set.uIoc, h1, h2, Set.mem_Ioc] at h
  exact h

theorem rc_uIoc_2pi (x : ℝ) (h : x ∈ Set.uIoc 0 (2 * Real.pi)) : 0 < x ∧ x ≤ 2 * Real.pi := by
  have h1 : min (0:ℝ) (2 * Real.pi) = 0 := min_eq_left (by linarith [Real.pi_pos])
  have h2 : max (0:ℝ) (2 * Real.pi) = 2 * Real.pi := max_eq_right (by linarith [Real.pi_pos])
  rw [Set.uIoc, h1, h2, Set.mem_Ioc] at h
  exact h

theorem rcChart_toSphere_2pi (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    rcChart (SphereLib.Slepian.toSphere θ (2 * Real.pi)) = (θ, 2 * Real.pi) := by
  have h0x : (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 0 = Real.sin θ := by
    simp [SphereLib.Slepian.toSphere, Real.cos_two_pi, Real.sin_two_pi]
  have h1x : (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 1 = 0 := by
    simp [SphereLib.Slepian.toSphere, Real.sin_two_pi, Real.cos_two_pi]
  have h2x : (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 2 = Real.cos θ := by
    simp [SphereLib.Slepian.toSphere]
  have hθeq : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ hθ'
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ hθ'
  have h1 : (rcChart (SphereLib.Slepian.toSphere θ (2 * Real.pi))).1 = θ := by
    show Real.arccos ((SphereLib.Slepian.toSphere θ (2 * Real.pi)) 2) = θ
    rw [h2x, hθeq]
  have h2 : (rcChart (SphereLib.Slepian.toSphere θ (2 * Real.pi))).2 = 2 * Real.pi := by
    have hrw : (rcChart (SphereLib.Slepian.toSphere θ (2 * Real.pi))).2
        = (if 0 < (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 1 then
            Real.arccos ((SphereLib.Slepian.toSphere θ (2 * Real.pi)) 0 / rcS (SphereLib.Slepian.toSphere θ (2 * Real.pi)))
          else if (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 1 < 0 then
            2 * Real.pi - Real.arccos ((SphereLib.Slepian.toSphere θ (2 * Real.pi)) 0 / rcS (SphereLib.Slepian.toSphere θ (2 * Real.pi)))
          else if (SphereLib.Slepian.toSphere θ (2 * Real.pi)) 0 < 0 then Real.pi else 2 * Real.pi) := rfl
    rw [hrw, h1x, h0x]
    rw [if_neg (by simp : ¬((0:ℝ) < 0)), if_neg (by simp : ¬((0:ℝ) < 0))]
    rw [if_neg (by linarith [hs] : ¬(Real.sin θ < 0))]
  exact Prod.ext h1 h2

theorem rc_chart_pair (θ φ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi) (hφ : 0 < φ) (hφ' : φ ≤ 2 * Real.pi) :
    rcChart (SphereLib.Slepian.toSphere θ φ) = (θ, φ) := by
  by_cases h : φ = 2 * Real.pi
  · rw [h]
    exact rcChart_toSphere_2pi θ (le_of_lt hθ) (le_of_lt hθ')
  · exact rcChart_toSphere θ φ hθ hθ' hφ (lt_of_le_of_ne hφ' h)

theorem rc_pt_eq (h : ℝ × ℝ → ℝ) (θ φ : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ Real.pi)
    (hφ : 0 < φ) (hφ' : φ ≤ 2 * Real.pi) :
    h (rcChart (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ = h (θ, φ) * Real.sin θ := by
  rcases eq_or_lt_of_le hθ' with hπ | hlt
  · rw [hπ, Real.sin_pi]; ring
  · rw [rc_chart_pair θ φ hθ hlt hφ hφ']

theorem rc_pt_eq2 (F : ℝ × ℝ → ℝ × ℝ → ℝ) (θ φ θ' φ' : ℝ)
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi) (hφ : 0 < φ) (hφ' : φ ≤ 2 * Real.pi)
    (hk : 0 < θ') (hk' : θ' ≤ Real.pi) (hl : 0 < φ') (hl' : φ' ≤ 2 * Real.pi) :
    F (rcChart (SphereLib.Slepian.toSphere θ φ)) (rcChart (SphereLib.Slepian.toSphere θ' φ')) *
        Real.sin θ * Real.sin θ'
      = F (θ, φ) (θ', φ') * Real.sin θ * Real.sin θ' := by
  rcases eq_or_lt_of_le hθ' with hπ | hlt
  · rw [hπ, Real.sin_pi]; ring
  · rcases eq_or_lt_of_le hk' with hπ' | hlt'
    · rw [hπ', Real.sin_pi]; ring
    · rw [rc_chart_pair θ φ hθ hlt hφ hφ', rc_chart_pair θ' φ' hk hlt' hl hl']

-- one-point master change of variables (SPHROT)
theorem rc_master (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h : ℝ × ℝ → ℝ) (hm : Measurable h) (B : ℝ) (hB : ∀ p, |h p| ≤ B) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (rcTau V (θ, φ)) * Real.sin θ) =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (θ, φ) * Real.sin θ) := by
  have hGm : Measurable (fun x : Fin 3 → ℝ => h (rcChart x)) := hm.comp rcChart_meas
  have hGb : ∃ C, ∀ x : Fin 3 → ℝ, |h (rcChart x)| ≤ C := ⟨B, fun x => hB (rcChart x)⟩
  have hsp := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.main V.transpose
    (fun x : Fin 3 → ℝ => h (rcChart x))
    (SphereLib.Internal.Crossing.RotationInvariantCrossingBound.so3_transpose V hV) hGm hGb
  have hL : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (rcChart (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ)) * Real.sin θ)
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (rcTau V (θ, φ)) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    rfl
  have hR : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (rcChart (SphereLib.Slepian.toSphere θ φ)) * Real.sin θ)
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        h (θ, φ) * Real.sin θ) := by
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro θ hθ
    obtain ⟨hθ1, hθ2⟩ := rc_uIoc_pi θ hθ
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro φ hφ
    obtain ⟨hφ1, hφ2⟩ := rc_uIoc_2pi φ hφ
    exact rc_pt_eq h θ φ hθ1 hθ2 hφ1 hφ2
  exact hL.symm.trans (hsp.trans hR)

-- two-point master change of variables (ROTCROSS int4_rot)
theorem rc_master2 (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : ℝ × ℝ → ℝ × ℝ → ℝ)
    (hFm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2))
    (M : ℝ) (hFM : ∀ p q, |F p q| ≤ M) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        F (rcTau V (θ, φ)) (rcTau V (θ', φ')) * Real.sin θ * Real.sin θ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        F (θ, φ) (θ', φ') * Real.sin θ * Real.sin θ') := by
  have hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => F (rcChart w.1) (rcChart w.2)) := by
    have h1 : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (rcChart w.1, rcChart w.2)) :=
      Measurable.prod (rcChart_meas.comp measurable_fst) (rcChart_meas.comp measurable_snd)
    have h2 : (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => F (rcChart w.1) (rcChart w.2))
        = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1 w.2) ∘
          (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (rcChart w.1, rcChart w.2)) := rfl
    rw [h2]
    exact hFm.comp h1
  have hKb : ∃ B, ∀ x y : Fin 3 → ℝ, |F (rcChart x) (rcChart y)| ≤ B :=
    ⟨M, fun x y => hFM (rcChart x) (rcChart y)⟩
  have hsp := SphereLib.Internal.Crossing.RotationInvariantCrossingBound.int4_rot V hV
    (fun x y => F (rcChart x) (rcChart y)) hKm hKb
  have hL : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          F (rcChart (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ))
            (rcChart (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ')) *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          F (rcTau V (θ, φ)) (rcTau V (θ', φ')) * Real.sin θ * Real.sin θ') := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ' _
    apply intervalIntegral.integral_congr
    intro φ' _
    rfl
  have hR : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          F (rcChart (SphereLib.Slepian.toSphere θ φ))
            (rcChart (SphereLib.Slepian.toSphere θ' φ')) * Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          F (θ, φ) (θ', φ') * Real.sin θ * Real.sin θ') := by
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro θ hθ
    obtain ⟨hθ1, hθ2⟩ := rc_uIoc_pi θ hθ
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro φ hφ
    obtain ⟨hφ1, hφ2⟩ := rc_uIoc_2pi φ hφ
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro θ' hθ'
    obtain ⟨hθ1', hθ2'⟩ := rc_uIoc_pi θ' hθ'
    apply intervalIntegral.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro φ' hφ'
    obtain ⟨hφ1', hφ2'⟩ := rc_uIoc_2pi φ' hφ'
    exact rc_pt_eq2 F θ φ θ' φ' hθ1 hθ2 hφ1 hφ2 hθ1' hθ2' hφ1' hφ2'
  exact hL.symm.trans (hsp.trans hR)

noncomputable def rcPre (E : Set (Fin 3 → ℝ)) : Set (ℝ × ℝ) :=
  {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}

theorem rc_toSphere_meas : Measurable (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
  SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere.measurable

theorem rc_pre_meas (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) : MeasurableSet (rcPre E) :=
  hE.preimage rc_toSphere_meas

theorem rc_pre_compl (E : Set (Fin 3 → ℝ)) : rcPre (Eᶜ) = (rcPre E)ᶜ := by
  ext p
  simp only [rcPre, Set.mem_setOf_eq, Set.mem_compl_iff]

theorem rc_tau_pre (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) :
    rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E} = (rcTau V) ⁻¹' (rcPre E) := by
  ext p
  show (V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) ∈ E ↔
    SphereLib.Slepian.toSphere (rcTau V p).1 (rcTau V p).2 ∈ E
  rw [rc_tau_sphere V hV p]

theorem rc_refCell_meas (δ s : ℝ) : MeasurableSet (SphereLib.Slepian.refCell δ s) := by
  have h1 : Measurable (fun x : Fin 3 → ℝ => |Real.arctan (x 1 / x 0)|) := by fun_prop
  have h2 : Measurable (fun x : Fin 3 → ℝ => x 0) := by fun_prop
  have h3 : Measurable (fun x : Fin 3 → ℝ => s * Real.arcsin (x 2)) := by fun_prop
  show MeasurableSet {x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧
    0 < s * Real.arcsin (x 2) ∧ s * Real.arcsin (x 2) < δ}
  have e : {x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2 ∧ 0 < x 0 ∧
      0 < s * Real.arcsin (x 2) ∧ s * Real.arcsin (x 2) < δ}
      = ({x : Fin 3 → ℝ | |Real.arctan (x 1 / x 0)| < δ / 2} ∩ {x : Fin 3 → ℝ | 0 < x 0})
        ∩ ({x : Fin 3 → ℝ | 0 < s * Real.arcsin (x 2)} ∩ {x : Fin 3 → ℝ | s * Real.arcsin (x 2) < δ}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, c, d⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, b, c, d⟩
  rw [e]
  exact ((measurableSet_Iio.preimage h1).inter (measurableSet_Ioi.preimage h2)).inter
    ((measurableSet_Ioi.preimage h3).inter (measurableSet_Iio.preimage h3))

theorem rc_rotCell_meas {U : Matrix (Fin 3) (Fin 3) ℝ} (δ s : ℝ) :
    MeasurableSet (SphereLib.Slepian.rotCell δ s U) := by
  have h1 : Measurable (fun p : ℝ × ℝ => U.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    ((continuous_const : Continuous (fun _ : ℝ × ℝ => U.transpose)).matrix_mulVec
      SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere).measurable
  exact (rc_refCell_meas δ s).preimage h1

theorem rc_rotCell_tau (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (δ s : ℝ) :
    SphereLib.Slepian.rotCell δ s (V * U) = (rcTau V) ⁻¹' (SphereLib.Slepian.rotCell δ s U) := by
  ext p
  show ((V * U).transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) ∈ SphereLib.Slepian.refCell δ s ↔
    (U.transpose *ᵥ SphereLib.Slepian.toSphere (rcTau V p).1 (rcTau V p).2)
      ∈ SphereLib.Slepian.refCell δ s
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, rc_tau_sphere V hV p]

theorem rc_regionArea (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    SphereLib.Slepian.regionArea ((rcTau V) ⁻¹' A) = SphereLib.Slepian.regionArea A := by
  have hind : ∀ θ φ : ℝ,
      ((rcTau V) ⁻¹' A).indicator (fun _ => (1 : ℝ)) (θ, φ)
        = A.indicator (fun _ => (1 : ℝ)) (rcTau V (θ, φ)) := by
    intro θ φ
    by_cases h : (θ, φ) ∈ (rcTau V) ⁻¹' A
    · have ha : (θ, φ) ∈ (rcTau V) ⁻¹' A := h
      have hb : rcTau V (θ, φ) ∈ A := h
      rw [Set.indicator_of_mem ha (fun _ => (1 : ℝ)),
        Set.indicator_of_mem hb (fun _ => (1 : ℝ))]
    · have ha : (θ, φ) ∉ (rcTau V) ⁻¹' A := h
      have hb : rcTau V (θ, φ) ∉ A := fun hh => h hh
      rw [Set.indicator_of_notMem ha (fun _ => (1 : ℝ)),
        Set.indicator_of_notMem hb (fun _ => (1 : ℝ))]
  have hmb : Measurable (A.indicator (fun _ => (1 : ℝ))) :=
    Measurable.indicator (f := fun _ : ℝ × ℝ => (1 : ℝ)) (s := A) measurable_const hA
  have hmaster := rc_master V hV (A.indicator (fun _ => (1 : ℝ))) hmb 1
    (fun p => (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound A p).1)
  show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((rcTau V) ⁻¹' A).indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ)
    = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ)
  have hL : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((rcTau V) ⁻¹' A).indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ)
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        A.indicator (fun _ => (1 : ℝ)) (rcTau V (θ, φ)) * Real.sin θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    show ((rcTau V) ⁻¹' A).indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ
      = A.indicator (fun _ => (1 : ℝ)) (rcTau V (θ, φ)) * Real.sin θ
    rw [hind θ φ]
  exact hL.trans hmaster

theorem rc_pre_inter (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Set (Fin 3 → ℝ))
    (S : Set (ℝ × ℝ)) :
    (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ A}) ∩ ((rcTau V) ⁻¹' S)
      = (rcTau V) ⁻¹' (rcPre A ∩ S) := by
  rw [Set.preimage_inter, rc_tau_pre V hV A]

theorem rc_pre_compl_rot (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Set (Fin 3 → ℝ)) :
    (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ A})ᶜ = (rcTau V) ⁻¹' ((rcPre A)ᶜ) := by
  rw [rc_tau_pre V hV A, Set.preimage_compl]

theorem rc_symm_trans (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Set (Fin 3 → ℝ))
    (S : Set (ℝ × ℝ)) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ s : ℝ) :
    symmDiff ((rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ A}) ∩ ((rcTau V) ⁻¹' S))
        (SphereLib.Slepian.rotCell δ s (V * U))
      = (rcTau V) ⁻¹' (symmDiff (rcPre A ∩ S) (SphereLib.Slepian.rotCell δ s U)) := by
  rw [rc_pre_inter V hV A S, rc_rotCell_tau V hV U δ s, ← Set.preimage_symmDiff]

theorem rc_symm_trans_compl (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (A : Set (Fin 3 → ℝ))
    (S : Set (ℝ × ℝ)) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ s : ℝ) :
    symmDiff ((rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ A})ᶜ ∩ ((rcTau V) ⁻¹' S))
        (SphereLib.Slepian.rotCell δ s (V * U))
      = (rcTau V) ⁻¹' (symmDiff ((rcPre A)ᶜ ∩ S) (SphereLib.Slepian.rotCell δ s U)) := by
  rw [rc_pre_compl_rot V hV A, ← Set.preimage_inter, rc_rotCell_tau V hV U δ s,
    ← Set.preimage_symmDiff]

theorem rc_symmMeas (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (U : Matrix (Fin 3) (Fin 3) ℝ) (δ s : ℝ) :
    MeasurableSet (symmDiff (A ∩ S) (SphereLib.Slepian.rotCell δ s U)) :=
  (hA.inter hS).symmDiff (rc_rotCell_meas δ s)

noncomputable def rcCore {m e : ℕ} (Ω : Set (ℝ × ℝ)) (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  Ω.indicator (fun _ => (1 : ℝ)) p * (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
    SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2 *
    g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)

theorem rc_ccInt (Ω : Set (ℝ × ℝ)) {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (p q : ℝ × ℝ) :
    SphereLib.Internal.Crossing.ComplementCellCondition.ccInt Ω cell exc g p.1 p.2 q.1 q.2
      = rcCore Ω cell exc g p q * Real.sin p.1 * Real.sin q.1 := by
  rfl

theorem rc_core_meas (Ω : Set (ℝ × ℝ)) {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (hΩ : MeasurableSet Ω)
    (hg : Measurable g) (hcm : ∀ i, MeasurableSet (cell i)) (hem : ∀ i, MeasurableSet (exc i)) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => rcCore Ω cell exc g w.1 w.2) := by
  have hchi : Measurable (Ω.indicator (fun _ => (1 : ℝ))) :=
    Measurable.indicator (f := fun _ : ℝ × ℝ => (1 : ℝ)) (s := Ω) measurable_const hΩ
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2)) :=
    hchi.comp measurable_fst
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2))) :=
    measurable_const.sub (hchi.comp measurable_snd)
  have h3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal_meas cell exc hcm hem
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
    hg.comp SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => rcCore Ω cell exc g w.1 w.2)
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
          (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
          SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc w.1.1 w.1.2 w.2.1 w.2.2 *
          g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) := by
    funext w; rfl
  rw [this]
  exact (((h1.mul h2).mul h3).mul h4)

theorem rc_core_bound (Ω : Set (ℝ × ℝ)) {m e : ℕ} (cell : Fin m → Set (ℝ × ℝ))
    (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (B : ℝ) (hB : ∀ u, |g u| ≤ B) (hB0 : 0 ≤ B)
    (p q : ℝ × ℝ) : |rcCore Ω cell exc g p q| ≤ B := by
  have ia : |Ω.indicator (fun _ => (1 : ℝ)) p| ≤ 1 :=
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω p).1
  have ib : |1 - Ω.indicator (fun _ => (1 : ℝ)) q| ≤ 1 :=
    (SphereLib.Internal.Crossing.ComplementCrossingBound.comp_ind_bound Ω q).2
  have ic : |SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2| ≤ 1 :=
    SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal_bound cell exc p.1 p.2 q.1 q.2
  have h3 : |Ω.indicator (fun _ => (1 : ℝ)) p *
      (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2| ≤ 1 :=
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.abs3_le ia ib ic (by norm_num)
  have idd : |g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)| ≤ B := hB _
  show |Ω.indicator (fun _ => (1 : ℝ)) p * (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2 *
      g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)| ≤ B
  have habs : |Ω.indicator (fun _ => (1 : ℝ)) p * (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2 *
      g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)|
      = |Ω.indicator (fun _ => (1 : ℝ)) p * (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
        SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2| *
        |g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)| := by
    rw [abs_mul]
  rw [habs]
  have hmul : |Ω.indicator (fun _ => (1 : ℝ)) p * (1 - Ω.indicator (fun _ => (1 : ℝ)) q) *
      SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc p.1 p.2 q.1 q.2| *
      |g (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2)| ≤ 1 * B :=
    mul_le_mul h3 idd (abs_nonneg _) (le_trans (abs_nonneg _) h3)
  simpa using hmul

theorem rc_mask_tau (V : Matrix (Fin 3) (Fin 3) ℝ) {m e : ℕ}
    (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal
        (fun i => (rcTau V) ⁻¹' cell i) (fun j => (rcTau V) ⁻¹' exc j) p.1 p.2 q.1 q.2
      = SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal cell exc
          (rcTau V p).1 (rcTau V p).2 (rcTau V q).1 (rcTau V q).2 := by
  simp only [SphereLib.Internal.Crossing.ComplementCellCondition.ccMaskVal]
  by_cases h : ((∃ i, (p.1, p.2) ∈ (rcTau V) ⁻¹' cell i ∧ (q.1, q.2) ∈ (rcTau V) ⁻¹' cell i) ∨
      (∃ i, (p.1, p.2) ∈ (rcTau V) ⁻¹' exc i ∧ (q.1, q.2) ∈ (rcTau V) ⁻¹' exc i))
  · have h' : ((∃ i, ((rcTau V p).1, (rcTau V p).2) ∈ cell i ∧ ((rcTau V q).1, (rcTau V q).2) ∈ cell i) ∨
        (∃ i, ((rcTau V p).1, (rcTau V p).2) ∈ exc i ∧ ((rcTau V q).1, (rcTau V q).2) ∈ exc i)) := by
      rcases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact Or.inl ⟨i, h1, h2⟩
      · exact Or.inr ⟨i, h1, h2⟩
    simp [h, h']
  · have h' : ¬ ((∃ i, ((rcTau V p).1, (rcTau V p).2) ∈ cell i ∧ ((rcTau V q).1, (rcTau V q).2) ∈ cell i) ∨
        (∃ i, ((rcTau V p).1, (rcTau V p).2) ∈ exc i ∧ ((rcTau V q).1, (rcTau V q).2) ∈ exc i)) := by
      intro hh
      rcases hh with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
      · exact h (Or.inl ⟨i, h1, h2⟩)
      · exact h (Or.inr ⟨i, h1, h2⟩)
    simp [h, h']

theorem rc_ind_tau (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) (p : ℝ × ℝ) :
    (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}).indicator (fun _ => (1 : ℝ)) p
      = (rcPre E).indicator (fun _ => (1 : ℝ)) (rcTau V p) := by
  have key : (p ∈ rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}) ↔ (rcTau V p ∈ rcPre E) := by
    rw [rc_tau_pre V hV E]
    rfl
  by_cases h : p ∈ (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})
  · rw [Set.indicator_of_mem h (fun _ => (1 : ℝ)),
      Set.indicator_of_mem (key.mp h) (fun _ => (1 : ℝ))]
  · rw [Set.indicator_of_notMem h (fun _ => (1 : ℝ)),
      Set.indicator_of_notMem (fun hh => h (key.mpr hh)) (fun _ => (1 : ℝ))]

theorem rc_core_tau (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) {m e : ℕ}
    (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (p q : ℝ × ℝ) :
    rcCore (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}) (fun i => (rcTau V) ⁻¹' cell i)
        (fun j => (rcTau V) ⁻¹' exc j) g p q
      = rcCore (rcPre E) cell exc g (rcTau V p) (rcTau V q) := by
  simp only [rcCore, rc_ind_tau V hV E p, rc_ind_tau V hV E q, rc_mask_tau V cell exc p q,
    rc_dist_tau V hV p q]

theorem rc_SO_mul {V U : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    V * U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hV hU ⊢
  obtain ⟨hV1, hV2⟩ := hV
  obtain ⟨hU1, hU2⟩ := hU
  have hUU : U * U.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (A := U)).mp hU1
  have key : (V * U) * (V * U).transpose = 1 := by
    rw [Matrix.transpose_mul]
    calc V * U * (U.transpose * V.transpose) = V * (U * (U.transpose * V.transpose)) := by rw [mul_assoc]
      _ = V * ((U * U.transpose) * V.transpose) := by rw [mul_assoc]
      _ = V * (1 * V.transpose) := by rw [hUU]
      _ = V * V.transpose := by rw [one_mul]
      _ = 1 := (Matrix.mem_orthogonalGroup_iff (A := V)).mp hV1
  have hdet : (V * U).det = 1 := by
    rw [Matrix.det_mul, hV2, hU2, mul_one]
  exact ⟨(Matrix.mem_orthogonalGroup_iff (A := V * U)).mpr key, hdet⟩

theorem rc_ccInt_tau (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) {m e : ℕ}
    (cell : Fin m → Set (ℝ × ℝ)) (exc : Fin e → Set (ℝ × ℝ)) (g : ℝ → ℝ) (p q : ℝ × ℝ) :
    SphereLib.Internal.Crossing.ComplementCellCondition.ccInt
        (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})
        (fun i => (rcTau V) ⁻¹' cell i) (fun j => (rcTau V) ⁻¹' exc j) g p.1 p.2 q.1 q.2
      = rcCore (rcPre E) cell exc g (rcTau V p) (rcTau V q) * Real.sin p.1 * Real.sin q.1 := by
  rw [rc_ccInt (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}) (fun i => (rcTau V) ⁻¹' cell i)
      (fun j => (rcTau V) ⁻¹' exc j) g p q, rc_core_tau V hV E cell exc g p q]

theorem main : ∀ (E : Set (Fin 3 → ℝ)) (V : Matrix (Fin 3) (Fin 3) ℝ) (P κ τ C : ℝ),
    MeasurableSet E →
    V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    (let pre : Set (Fin 3 → ℝ) → Set (ℝ × ℝ) := fun E => {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}
     let rot : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun E => {x | V.transpose *ᵥ x ∈ E}
     SphereLib.Slepian.cellCondition (pre E) P κ τ C →
       SphereLib.Slepian.cellCondition (pre (rot E)) P κ τ C) := by
  intro E V P κ τC C hE hV pre rot hcell
  intro δ hδ0 hδτ g hgM hg0 hgB
  obtain ⟨m, e, cell, U, exc, hcm, hem, hcp, hep, hdisj, hSO, hcnt, hexcN, hexcA, hmask, hint⟩ :=
    hcell δ hδ0 hδτ g hgM hg0 hgB
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  refine ⟨m, e, (fun i => (rcTau V) ⁻¹' cell i), (fun i => V * U i), (fun j => (rcTau V) ⁻¹' exc j),
    ?_, ?_, ?_, ?_, ?_, ?_, hcnt, hexcN, ?_, ?_, ?_⟩
  · intro i
    show MeasurableSet ((rcTau V) ⁻¹' cell i)
    exact (hcm i).preimage (rc_tau_meas V)
  · intro i
    show MeasurableSet ((rcTau V) ⁻¹' exc i)
    exact (hem i).preimage (rc_tau_meas V)
  · intro i j hij
    show Disjoint ((rcTau V) ⁻¹' cell i) ((rcTau V) ⁻¹' cell j)
    exact Disjoint.preimage (rcTau V) (hcp hij)
  · intro i j hij
    show Disjoint ((rcTau V) ⁻¹' exc i) ((rcTau V) ⁻¹' exc j)
    exact Disjoint.preimage (rcTau V) (hep hij)
  · intro i j
    show Disjoint ((rcTau V) ⁻¹' cell i) ((rcTau V) ⁻¹' exc j)
    exact Disjoint.preimage (rcTau V) (hdisj i j)
  · intro i
    show V * U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
    exact rc_SO_mul hV (hSO i)
  · intro i
    show SphereLib.Slepian.regionArea ((rcTau V) ⁻¹' exc i) ≤ C * δ ^ 2
    rw [rc_regionArea V hV (hem i)]
    exact hexcA i
  · intro i
    have h1 := rc_symm_trans V hV E (cell i) (U i) δ 1
    have h2 := rc_symm_trans_compl V hV E (cell i) (U i) δ (-1)
    show SphereLib.Slepian.regionArea (symmDiff (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E} ∩ ((rcTau V) ⁻¹' cell i))
          (SphereLib.Slepian.rotCell δ 1 (V * U i))) +
        SphereLib.Slepian.regionArea (symmDiff ((rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})ᶜ ∩ ((rcTau V) ⁻¹' cell i))
          (SphereLib.Slepian.rotCell δ (-1) (V * U i))) ≤ C * κ * δ ^ 3
    rw [h1, h2,
      rc_regionArea V hV (rc_symmMeas (rcPre E) (rc_pre_meas E hE) (cell i) (hcm i) (U i) δ 1),
      rc_regionArea V hV (rc_symmMeas ((rcPre E)ᶜ) ((rc_pre_meas E hE).compl) (cell i) (hcm i) (U i) δ (-1))]
    exact hmask i
  · show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Internal.Crossing.ComplementCellCondition.ccInt
            (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})
            (fun i => (rcTau V) ⁻¹' cell i) (fun j => (rcTau V) ⁻¹' exc j) g θ φ θ' φ') ≤
      C * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u
    have hint' : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          SphereLib.Internal.Crossing.ComplementCellCondition.ccInt (rcPre E) cell exc g θ φ θ' φ') ≤
        C * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := hint
    have hpt : ∀ θ φ θ' φ',
        SphereLib.Internal.Crossing.ComplementCellCondition.ccInt (rcPre E) cell exc g θ φ θ' φ'
          = rcCore (rcPre E) cell exc g (θ, φ) (θ', φ') * Real.sin θ * Real.sin θ' :=
      fun θ φ θ' φ' => rc_ccInt (rcPre E) cell exc g (θ, φ) (θ', φ')
    have hpt' : ∀ θ φ θ' φ',
        SphereLib.Internal.Crossing.ComplementCellCondition.ccInt
            (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})
            (fun i => (rcTau V) ⁻¹' cell i) (fun j => (rcTau V) ⁻¹' exc j) g θ φ θ' φ'
          = rcCore (rcPre E) cell exc g (rcTau V (θ, φ)) (rcTau V (θ', φ'))
              * Real.sin θ * Real.sin θ' :=
      fun θ φ θ' φ' => rc_ccInt_tau V hV E cell exc g (θ, φ) (θ', φ')
    have hFm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => rcCore (rcPre E) cell exc g w.1 w.2) :=
      rc_core_meas (rcPre E) cell exc g (rc_pre_meas E hE) hgM hcm hem
    have hFM : ∀ p q : ℝ × ℝ, |rcCore (rcPre E) cell exc g p q| ≤ B :=
      fun p q => rc_core_bound (rcPre E) cell exc g B
        (fun u => by rw [abs_of_nonneg (hg0 u)]; exact hBg u) hBpos p q
    have hm2 := rc_master2 V hV (rcCore (rcPre E) cell exc g) hFm B hFM
    calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            SphereLib.Internal.Crossing.ComplementCellCondition.ccInt
              (rcPre {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E})
              (fun i => (rcTau V) ⁻¹' cell i) (fun j => (rcTau V) ⁻¹' exc j) g θ φ θ' φ')
        = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            rcCore (rcPre E) cell exc g (rcTau V (θ, φ)) (rcTau V (θ', φ')) *
              Real.sin θ * Real.sin θ') :=
          SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr hpt'
      _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            rcCore (rcPre E) cell exc g (θ, φ) (θ', φ') * Real.sin θ * Real.sin θ') := hm2
      _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            SphereLib.Internal.Crossing.ComplementCellCondition.ccInt (rcPre E) cell exc g θ φ θ' φ') :=
          (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr hpt).symm
      _ ≤ C * P / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := hint'



end SphereLib.Internal.Crossing.RotationInvariantCellCondition
