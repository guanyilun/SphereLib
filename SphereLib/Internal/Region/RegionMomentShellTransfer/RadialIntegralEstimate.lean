import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Crossing.NorthPoleDiagonalLimit
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_radial of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RadialIntegralEstimate

theorem main : ∀ (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L j : ℕ) (b e : ℝ → ℝ) (w : ℝ), 0 < w →
4 * (2:ℕ) ^ j ≤ L + 1 → Continuous b → Continuous e → (∀ u, (1 - Real.cos u) * b u = e u) →
(∫ u in (0:ℝ)..Real.pi, b u ^ 2 * Real.sin u) ≤ C₁ * ((L:ℝ) + 1) * w →
(∫ u in (0:ℝ)..Real.pi, e u ^ 2 * Real.sin u) ≤ C₂ * ((L:ℝ) + 1) / w ^ 3 →
(∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * b u| * u * Real.sin u) ≤ K * ((L:ℝ) + 1) * 2 ^ j / w := by
  intro C₁ C₂ hC₁ hC₂
  refine ⟨8 * Real.sqrt (2*(2*C₁ + 128*C₂)), ?_⟩
  constructor
  · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · intro L j b e w hw hj hbc hec hlap hbE hdE
    let N : ℝ := (L:ℝ)+1
    let a := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j)
    let F := fun u : ℝ => |b u| * Real.sqrt (Real.sin u) * (1+(w*u)^2)
    let G := fun u : ℝ => u/(1+(w*u)^2)
    let A := 2*C₁ + 128*C₂
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hπ := Real.pi_pos.le
    have ha : Continuous a := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_cont L (SphereLib.Slepian.shellWeight L j)
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hG : Continuous G := by
      unfold G
      exact continuous_id.div (by fun_prop) (fun u => by positivity)
    have hcos (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) Real.pi) : u^2 ≤ 8*(1-Real.cos u) := by
      have h := Real.mul_le_sin (x := u/2) (by linarith [hu.1]) (by linarith [hu.2])
      have h' : u/4 ≤ Real.sin (u/2) := by
        apply le_trans _ h
        have h4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hp := mul_le_mul_of_nonneg_left h4 hu.1
        field_simp [Real.pi_pos.ne']
        linarith
      have hs := pow_le_pow_left₀ (by linarith [hu.1] : 0 ≤ u/4) h' 2
      have htr := SphereLib.Internal.Crossing.NorthPoleDiagonalLimit.ntd_cos u
      nlinarith
    have hFE : (∫ u in (0:ℝ)..Real.pi, F u^2) ≤ A*N*w := by
      have hpt (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) Real.pi) :
          F u^2 ≤ 2*(b u^2*Real.sin u) + 128*w^4*(e u^2*Real.sin u) := by
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
        have hcos' := mul_le_mul_of_nonneg_left (hcos u hu) (sq_nonneg w)
        have h0 : (w*u)^2 ≤ 8*w^2*(1-Real.cos u) := by nlinarith only [hcos']
        have hpow := pow_le_pow_left₀ (sq_nonneg (w*u)) h0 2
        have hbr : (1+(w*u)^2)^2 ≤ 2 + 128*w^4*(1-Real.cos u)^2 := by
          nlinarith only [hpow, sq_nonneg (1-(w*u)^2)]
        have h := mul_le_mul_of_nonneg_left hbr (mul_nonneg (sq_nonneg (b u)) hs)
        rw [← hlap]
        dsimp [F]
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hs]
        nlinarith only [h]
      have hb' : Continuous (fun u => b u^2*Real.sin u) := by fun_prop
      have hd' : Continuous (fun u => e u^2*Real.sin u) := by fun_prop
      have hc : Continuous (fun u => 2*(b u^2*Real.sin u) + 128*w^4*(e u^2*Real.sin u)) := by fun_prop
      calc
        _ ≤ ∫ u in (0:ℝ)..Real.pi, 2*(b u^2*Real.sin u) + 128*w^4*(e u^2*Real.sin u) :=
          intervalIntegral.integral_mono_on hπ ((hF.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _) hpt
        _ = 2*(∫ u in (0:ℝ)..Real.pi, b u^2*Real.sin u) +
            128*w^4*(∫ u in (0:ℝ)..Real.pi, e u^2*Real.sin u) := by
          rw [intervalIntegral.integral_add ((hb'.const_mul 2).intervalIntegrable _ _)
            ((hd'.const_mul (128*w^4)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ 2*(C₁*N*w) + 128*w^4*(C₂*N/w^3) :=
          add_le_add (mul_le_mul_of_nonneg_left hbE (by norm_num))
            (mul_le_mul_of_nonneg_left hdE (by exact mul_nonneg (by norm_num) (pow_nonneg hw.le 4)))
        _ = A*N*w := by
          have hstep : 128*w^4*(C₂*N/w^3) = 128*C₂*N*w := by
            field_simp [hw.ne']
          rw [hstep]
          dsimp [A]
          ring
    have hGE : (∫ u in (0:ℝ)..Real.pi, G u^2) ≤ 2/w^3 := by
      have hg (u : ℝ) : G u^2 ≤ (1/w^2)*(1/(1+(w*u)^2)) := by
        unfold G
        have hpos : 0 < 1+(w*u)^2 := by positivity
        rw [div_pow]
        have he : (1/w^2)*(1/(1+(w*u)^2)) = (1/w^2)/(1+(w*u)^2) := by ring
        rw [he]
        apply (div_le_iff₀ (by positivity)).2
        field_simp [hw.ne', hpos.ne']
        nlinarith
      have hc : Continuous (fun u : ℝ => (1/w^2)*(1/(1+(w*u)^2))) := by
        exact continuous_const.mul (continuous_const.div (by fun_prop) (fun _ => by positivity))
      calc
        _ ≤ ∫ u in (0:ℝ)..Real.pi, (1/w^2)*(1/(1+(w*u)^2)) :=
          intervalIntegral.integral_mono_on hπ ((hG.pow 2).intervalIntegrable _ _)
            (hc.intervalIntegrable _ _) (fun u _ => hg u)
        _ = Real.arctan (w*Real.pi) / w^3 := by
          rw [intervalIntegral.integral_const_mul]
          have h := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => 1/(1+u^2))
            (a := 0) (b := Real.pi) (c := w) hw.ne'
          simp only [mul_zero, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul] at h
          rw [h]
          field_simp [hw.ne']
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by exact pow_nonneg hw.le 3)
          linarith [Real.arctan_lt_pi_div_two (w*Real.pi), Real.pi_lt_four]
    have hprod (u : ℝ) : F u*G u = |b u| *Real.sqrt (Real.sin u)*u := by
      unfold F G
      field_simp
    have hmain : (∫ u in (0:ℝ)..Real.pi, |a u*b u| *u*Real.sin u) ≤
        (8*(2:ℝ)^j*Real.sqrt N) * (∫ u in (0:ℝ)..Real.pi, F u*G u) := by
      rw [← intervalIntegral.integral_const_mul]
      have hl : Continuous (fun u => |a u*b u| *u*Real.sin u) := by fun_prop
      have hr : Continuous (fun u => (8*(2:ℝ)^j*Real.sqrt N)*(F u*G u)) := by fun_prop
      apply intervalIntegral.integral_mono_on_of_le_Ioo hπ (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _)
      intro u hu
      rw [hprod, abs_mul]
      calc
        _ = (|a u| *Real.sqrt (Real.sin u)) * (|b u| *Real.sqrt (Real.sin u)*u) := by
          have hs := Real.mul_self_sqrt (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).le
          ring_nf
          rw [Real.sq_sqrt (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_pointwise L j hj u hu.1 hu.2)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hu.1.le)
    have hA : 0 ≤ A := by dsimp [A]; nlinarith [hC₁, hC₂]
    calc
      _ ≤ (8*(2:ℝ)^j*Real.sqrt N) * (∫ u in (0:ℝ)..Real.pi, F u*G u) := hmain
      _ ≤ (8*(2:ℝ)^j*Real.sqrt N) * (Real.sqrt (A*N*w)*Real.sqrt (2/w^3)) := by
        refine mul_le_mul_of_nonneg_left ((SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_integral_cs F G hF.continuousOn hG.continuousOn).trans ?_)
          (by exact mul_nonneg (by exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)) (Real.sqrt_nonneg _))
        exact mul_le_mul (Real.sqrt_le_sqrt hFE) (Real.sqrt_le_sqrt hGE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        have hh : A*N*w*(2/w^3) = (2*A)*N/w^2 := by field_simp [hw.ne']
        rw [← Real.sqrt_mul (show 0 ≤ A*N*w by exact mul_nonneg (mul_nonneg hA hN) hw.le), hh,
          Real.sqrt_div (show 0 ≤ (2*A)*N by exact mul_nonneg (mul_nonneg (by norm_num) hA) hN),
          Real.sqrt_mul (show 0 ≤ (2*A) by exact mul_nonneg (by norm_num) hA),
          Real.sqrt_sq hw.le]
        change _ = 8*Real.sqrt (2*A)*N*(2:ℝ)^j/w
        have hS := Real.mul_self_sqrt hN
        calc
          _ = 8*Real.sqrt (2*A)*(Real.sqrt N*Real.sqrt N)*(2:ℝ)^j/w := by ring
          _ = _ := by rw [hS]


end SphereLib.Internal.Region.RegionMomentShellTransfer.RadialIntegralEstimate
