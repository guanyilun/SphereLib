import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Crossing.LegendreKernelEnvelope
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.CapMoments.RegionPatchGramMatrix
import SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
import SphereLib.Internal.Crossing.RowTailBound
import SphereLib.Internal.Crossing.RowIntegralBound
import SphereLib.Internal.Crossing.NorthPoleDiagonalLimit
open Matrix

/-! leaf COUPLE_whole of blueprint COUPLE -/

namespace SphereLib.Internal.Crossing.CrossingMatrixCouplingBound

noncomputable abbrev cqP (l : ℕ) (x : ℝ) := (SphereLib.Slepian.legendrePoly l).eval x
noncomputable abbrev cqK := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK

theorem cq_bernstein (l : ℕ) (u : ℝ) (hu : 0 < u) (hpi : u < Real.pi) :
    ((l : ℝ) + 1) * cqP l (Real.cos u)^2 * Real.sin u ≤ 2 := by
  let s := Real.sin (u/2)
  let c := Real.cos (u/2)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo (by constructor  <;> linarith [Real.pi_pos])
  have hsc : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq _
  have hsin : Real.sin u = 2*s*c := by convert Real.sin_two_mul (u/2) using 1  <;> ring_nf
  let a := cqP l (Real.cos u)
  let b := cqP (l+1) (Real.cos u)
  have hd : ((l : ℝ)+1)*(a-b)^2*c ≤ 2*s :=
    SphereLib.Internal.Crossing.LegendreKernelEnvelope.core_of_main
      SphereLib.Internal.Crossing.LegendreKernelEnvelope.main l u hu hpi
  have hr := SphereLib.Internal.Crossing.LegendreKernelEnvelope.core_of_main
      SphereLib.Internal.Crossing.LegendreKernelEnvelope.main l (Real.pi-u) (by linarith) (by linarith)
  have hpar := SphereLib.Slepian.Internal.AdditionTheorem.Proof.my_legendre_neg
  have hc' : Real.cos ((Real.pi-u)/2) = s := by
    rw [show (Real.pi-u)/2 = Real.pi/2-u/2 by ring, Real.cos_pi_div_two_sub]
  have hs' : Real.sin ((Real.pi-u)/2) = c := by
    rw [show (Real.pi-u)/2 = Real.pi/2-u/2 by ring, Real.sin_pi_div_two_sub]
  rw [Real.cos_pi_sub, hpar l, hpar (l+1), pow_succ, hc', hs'] at hr
  change ((l : ℝ)+1)*((-1:ℝ)^l * a - ((-1:ℝ)^l * (-1)) * b)^2*s ≤ 2*c at hr
  have hsign : ((-1:ℝ)^l)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have heq : ((-1:ℝ)^l*a-((-1:ℝ)^l*(-1))*b)^2 = (a+b)^2 := by
    calc
      _ = ((-1:ℝ)^l * (a+b))^2 := by ring
      _ = _ := by rw [mul_pow, hsign, one_mul]
  rw [heq] at hr
  have H := add_le_add (mul_le_mul_of_nonneg_right hd hs.le) (mul_le_mul_of_nonneg_right hr hc.le)
  have H' : ((l : ℝ)+1)*s*c*((a-b)^2+(a+b)^2) ≤ 2 := by
    calc
      _ = ((l : ℝ)+1)*(a-b)^2*c*s + ((l : ℝ)+1)*(a+b)^2*s*c := by ring
      _ ≤ 2*s*s+2*c*c := H
      _ = 2 := by linarith
  change ((l : ℝ)+1)*a^2*Real.sin u ≤ 2
  rw [hsin]
  calc
    _ ≤ ((l : ℝ)+1)*s*c*((a-b)^2+(a+b)^2) := by
      have h : 0 ≤ ((l : ℝ)+1)*s*c*b^2 := by positivity
      linarith only [h]
    _ ≤ _ := H'

noncomputable def cqProfile (x : ℝ) : ℝ :=
  if 0 < x then Real.smoothTransition (1 + Real.logb 2 x) - Real.smoothTransition (Real.logb 2 x) else 0

theorem cq_profile_zero (x : ℝ) (hx : x ≤ 1/2 ∨ 2 ≤ x) : cqProfile x = 0 := by
  unfold cqProfile
  split_ifs with hp
  · rcases hx with hx | hx
    · have hh : Real.logb 2 x ≤ -1 := calc
        _ ≤ Real.logb 2 (1/2) := (Real.strictMonoOn_logb (by norm_num : (1:ℝ)<2)).monotoneOn hp (by norm_num) hx
        _ = _ := by rw [one_div, Real.logb_inv]; simp [Real.logb, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
    · have hh : 1 ≤ Real.logb 2 x := calc
        _ = Real.logb 2 2 := by simp [Real.logb, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
        _ ≤ _ := (Real.strictMonoOn_logb (by norm_num : (1:ℝ)<2)).monotoneOn (by norm_num) hp hx
      rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le hh, sub_self]
  · rfl

theorem cq_profile_smooth : ContDiff ℝ 2 cqProfile := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hl : ContDiffAt ℝ 2 (Real.logb 2) x := by
      unfold Real.logb
      exact (Real.contDiffAt_log.mpr hx.ne').div_const _
    have h : ContDiffAt ℝ 2 (fun y => Real.smoothTransition (1 + Real.logb 2 y) - Real.smoothTransition (Real.logb 2 y)) x := (Real.smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const (c := (1:ℝ))).add hl)).sub
      (Real.smoothTransition.contDiff.contDiffAt.comp x hl)
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact if_pos hy
  · have h : ContDiffAt ℝ 2 (fun _ : ℝ => (0 : ℝ)) x := contDiffAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show x < 1/2 by linarith)] with y hy
    exact cq_profile_zero y (Or.inl hy.le)


theorem cq_weight_profile (L i l : ℕ) (hi : 4 * (2:ℕ)^i ≤ L+1) :
    SphereLib.Slepian.shellWeight L i l = cqProfile (((L:ℝ)+1-l)/((2:ℝ)^i)) := by
  have hip : (2:ℕ)^(i+2) ≤ L+1 := by simpa [pow_add, mul_comm] using hi
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hip
  have ha : i+1 ≠ SphereLib.Slepian.shellCount L := by unfold SphereLib.Slepian.shellCount; omega
  have hb : ¬ SphereLib.Slepian.shellCount L ≤ i := by unfold SphereLib.Slepian.shellCount; omega
  have hpos : (0:ℝ) < 2^i := by positivity
  by_cases hl : L < l
  · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L i l hl]
    symm
    apply cq_profile_zero _ (Or.inl _)
    have hc : ((L:ℕ):ℝ)+1 ≤ l := by exact_mod_cast (show L+1 ≤ l by omega)
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le).trans (by norm_num)
  · have hc : (l:ℝ) ≤ L := by exact_mod_cast (show l ≤ L by omega)
    unfold SphereLib.Slepian.shellWeight cqProfile
    rw [if_neg hl, if_pos (div_pos (by linarith) hpos), if_neg ha, if_neg hb]

theorem cq_weight_bounds (L i l : ℕ) :
    0 ≤ SphereLib.Slepian.shellWeight L i l ∧ SphereLib.Slepian.shellWeight L i l ≤ 1 := by
  by_cases h : l ≤ L
  · exact SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L l i h
  · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L i l (by omega)]
    norm_num

theorem cq_deriv_bounds : ∃ M : ℝ, 0 ≤ M ∧
    (∀ x, |deriv cqProfile x| ≤ M) ∧ (∀ x, |deriv (deriv cqProfile) x| ≤ M) := by
  have h₁ : ContDiff ℝ 1 (deriv cqProfile) := cq_profile_smooth.deriv'
  have h₂ : Continuous (deriv (deriv cqProfile)) := h₁.continuous_deriv_one
  obtain ⟨M₁,hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 3) h₁.continuous.continuousOn
  obtain ⟨M₂,hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 3) h₂.continuousOn
  have hz (x : ℝ) (hx : x < 1/2 ∨ 2 < x) : cqProfile =ᶠ[nhds x] fun _ => (0:ℝ) := by
    rcases hx with hx | hx
    · filter_upwards [gt_mem_nhds hx] with y hy using cq_profile_zero y (Or.inl hy.le)
    · filter_upwards [lt_mem_nhds hx] with y hy using cq_profile_zero y (Or.inr hy.le)
  have hd (x : ℝ) (hx : x < 1/2 ∨ 2 < x) : deriv cqProfile x = 0 := by
    rw [(hz x hx).deriv_eq]; simp
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 3
    · rw [← Real.norm_eq_abs]
      exact (hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rw [hd x (hx.imp (fun h => by linarith) (fun h => by linarith)), abs_zero]
      exact le_max_left _ _
  · intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 3
    · rw [← Real.norm_eq_abs]
      exact (hM₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have he : deriv cqProfile =ᶠ[nhds x] fun _ => (0:ℝ) := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · filter_upwards [gt_mem_nhds (show x < 1/2 by linarith)] with y hy using hd y (Or.inl hy)
        · filter_upwards [lt_mem_nhds (show 2 < x by linarith)] with y hy using hd y (Or.inr hy)
      rw [he.deriv_eq, deriv_const, abs_zero]
      exact le_max_left _ _

theorem cq_mvt (f : ℝ → ℝ) (M : ℝ) (hf : Differentiable ℝ f)
    (hb : ∀ x, |deriv f x| ≤ M) (x y : ℝ) : |f y - f x| ≤ M * |y-x| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun x _ => hf x)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hb x) (convex_univ : Convex ℝ Set.univ)
      (Set.mem_univ x) (Set.mem_univ y))

theorem cq_diff (M : ℝ) (h₁ : ∀ x, |deriv cqProfile x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv cqProfile) x| ≤ M) (x h : ℝ) :
    |cqProfile (x+h) - cqProfile x| ≤ M * |h| ∧
    |(cqProfile (x+h+h) - cqProfile (x+h)) - (cqProfile (x+h) - cqProfile x)| ≤ M * |h|^2 := by
  have hd : Differentiable ℝ cqProfile := cq_profile_smooth.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv cqProfile) := cq_profile_smooth.differentiable_deriv_two
  have ha := cq_mvt cqProfile M hd h₁ x (x+h)
  rw [add_sub_cancel_left] at ha
  refine ⟨ha, ?_⟩
  let g := fun t => cqProfile (t+h) - cqProfile t
  have hg (t : ℝ) : HasDerivAt g (deriv cqProfile (t+h) - deriv cqProfile t) t := by
    have hc := (hd (t+h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)
    change HasDerivAt ((fun y => cqProfile (y+h)) - cqProfile) _ _
    simpa only [Function.comp_def, id_eq, one_mul, mul_one] using (hc.sub (hd t).hasDerivAt)
  have H := cq_mvt g (M * |h|) (fun t => (hg t).differentiableAt) (fun t => by
    rw [(hg t).deriv]
    simpa only [add_sub_cancel_left] using cq_mvt (deriv cqProfile) M hd' h₂ t (t+h)) x (x+h)
  rw [add_sub_cancel_left, mul_assoc, ← pow_two] at H
  exact H

abbrev CqPt := ℝ × ℝ
noncomputable abbrev cqD := SphereLib.Slepian.degreeMultiplier
noncomputable abbrev cqG := SphereLib.Slepian.regionGram
noncomputable abbrev cqW := SphereLib.Slepian.shellWeight
noncomputable abbrev cqB := SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox
noncomputable abbrev cqB4 := SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4
noncomputable abbrev cqχ := SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgChi
noncomputable abbrev cqDist := SphereLib.Slepian.sphereDist

theorem cq_matrix (Ω : Set CqPt) (L j k : ℕ) (hΩ : MeasurableSet Ω) (hjk : j+2 ≤ k) :
    (∑ a, ∑ b, ‖(cqD L (cqW L j) * cqG Ω L * cqD L (cqW L k)) a b‖^2) ≤
      ‖(cqD L (cqW L j) * cqG Ωᶜ L * cqD L (cqW L k) * cqG Ω L).trace‖ := by
  classical
  have hj := fun l => (cq_weight_bounds L j l).1
  have hk := fun l => (cq_weight_bounds L k l).1
  have h := SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.main Ω L (cqW L j) (cqW L k)
    hΩ hj hk (fun l => SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j k l hjk)
  dsimp only at h
  rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    simp only [SphereLib.Slepian.degreeMultiplier, Matrix.mul_diagonal, Matrix.diagonal_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hj _),
      abs_of_nonneg (hk _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hj _), Real.sq_sqrt (hk _)]
    rw [show cqW L j ↑a.1 ^ 2 * ‖cqG Ω L a b‖ ^ 2 * cqW L k ↑b.1 ^ 2 =
      (cqW L j ↑a.1 * ‖cqG Ω L a b‖ ^ 2 * cqW L k ↑b.1) * (cqW L j ↑a.1 * cqW L k ↑b.1) by ring]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hj _) (sq_nonneg _)) (hk _)) (mul_le_one₀ (cq_weight_bounds L j _).2 (hk _) (cq_weight_bounds L k _).2)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

noncomputable def cqF (Ω : Set CqPt) (g : ℝ → ℝ) (z : CqPt × CqPt) : ℝ :=
  cqχ Ω z.1.1 z.1.2 * (1 - cqχ Ω z.2.1 z.2.2) * g (cqDist z.1.1 z.1.2 z.2.1 z.2.2) *
    Real.sin z.1.1 * Real.sin z.2.1

theorem cq_dist_cont : Continuous (fun z : CqPt × CqPt => cqDist z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold cqDist SphereLib.Slepian.sphereDist
  fun_prop

theorem cq_F_int {Ω : Set CqPt} (hΩ : MeasurableSet Ω) {g : ℝ → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    MeasureTheory.Integrable (cqF Ω g) cqB4 ∧
    ∀ p, MeasureTheory.Integrable (fun q => cqF Ω g (p,q)) cqB := by
  have hχ : Measurable (fun p : CqPt => cqχ Ω p.1 p.2) :=
    measurable_const.indicator hΩ
  have hm : Measurable (cqF Ω g) := by
    unfold cqF
    exact ((((hχ.comp measurable_fst).mul (measurable_const.sub (hχ.comp measurable_snd))).mul
      (hg.comp cq_dist_cont.measurable)).mul (Real.continuous_sin.measurable.comp
        (measurable_fst.comp measurable_fst))).mul
          (Real.continuous_sin.measurable.comp (measurable_fst.comp measurable_snd))
  classical
  have hh (z : CqPt × CqPt) : ‖(cqF Ω g z : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold cqF
    rw [show cqχ Ω z.1.1 z.1.2 = if z.1 ∈ Ω then 1 else 0 from rfl,
      show cqχ Ω z.2.1 z.2.2 = if z.2 ∈ Ω then 1 else 0 from rfl]
    split_ifs <;> simp only [sub_self, sub_zero, zero_mul, mul_zero, one_mul, abs_zero]
    all_goals first | exact (abs_nonneg _).trans (hM 0) | skip
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hM _))
  have hc : Measurable (fun z => (cqF Ω g z : ℂ)) := Complex.continuous_ofReal.measurable.comp hm
  constructor
  · exact (SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pg_integrable_box4 hc hh).re
  · intro p
    exact (SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pg_integrable_box
      (hc.comp (measurable_const.prodMk measurable_id)) (fun q => hh (p,q))).re

theorem cq_F_eq {Ω : Set CqPt} (hΩ : MeasurableSet Ω) {g : ℝ → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) :
    (∫ z, cqF Ω g z ∂cqB4) = SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4R
      (fun θ φ θ' φ' => cqF Ω g ((θ,φ),(θ',φ'))) := by
  obtain ⟨ha,hb⟩ := cq_F_int hΩ hg hM
  have h := SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4_eq
    (fun θ φ θ' φ' => (cqF Ω g ((θ,φ),(θ',φ')) : ℂ)) ha.ofReal (fun θ φ => (hb (θ,φ)).ofReal)
  rw [← SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgI4_ofReal,
    integral_complex_ofReal] at h
  exact (Complex.ofReal_injective h).symm

noncomputable def cqH (f : ℕ → ℝ) (l : ℕ) := ((l:ℝ)+1)*(f l-f (l+1))
noncomputable def cqLap (f : ℕ → ℝ) (l : ℕ) :=
  (cqH f l - (if l = 0 then 0 else cqH f (l-1))) / (2*(l:ℝ)+1)

theorem cq_lap_kernel (L : ℕ) (f : ℕ → ℝ) (h₁ : f (L+1) = 0)
    (h₂ : f (L+2) = 0) (t : ℝ) : (1-t)*cqK L f t = cqK (L+1) (cqLap f) t := by
  let B := fun l : ℕ => (2*(l:ℝ)+1)*cqP l t
  have ha := SphereLib.Internal.Crossing.RowTailBound.rowe_abel L B f
  simp only [h₁, sub_zero] at ha
  have hk (n : ℕ) (g : ℕ → ℝ) : cqK n g t = (1/(4*Real.pi)) * ∑ l ∈ Finset.range (n+1), B l*g l := by
    unfold cqK SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by dsimp [B]; ring)
  rw [hk, hk, ← mul_assoc, mul_comm (1-t), mul_assoc]
  apply congrArg (fun x : ℝ => 1/(4*Real.pi)*x)
  rw [← ha, Finset.mul_sum]
  have hh : cqH f (L+1) = 0 := by simp [cqH, h₁,h₂]
  have hcd (l : ℕ) : (1-t)*(∑ k ∈ Finset.range (l+1), B k) =
      ((l:ℝ)+1)*(cqP l t-cqP (l+1) t) :=
    SphereLib.Slepian.Internal.KernelMoment.Proof.MOMID_sum_recurrence l t
  have ht (l : ℕ) : B l*cqLap f l = (cqH f l-(if l=0 then 0 else cqH f (l-1)))*cqP l t := by
    have hne : 2*(l:ℝ)+1 ≠ 0 := by positivity
    dsimp [B, cqLap]
    field_simp
  calc
    _ = ∑ l ∈ Finset.range (L+1), (cqH f l*cqP l t - cqH f l*cqP (l+1) t) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_left_comm, hcd]
      unfold cqH
      ring
    _ = _ := by
      simp_rw [ht, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ (n := L+1) (f := fun l => cqH f l*cqP l t), hh, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (f := fun l => (if l=0 then 0 else cqH f (l-1))*cqP l t)]
      simp

noncomputable def cqT (Ω : Set CqPt) (L : ℕ) (f g : ℕ → ℝ) : ℂ :=
    (cqD L f * cqG Ωᶜ L * cqD L g * cqG Ω L).trace
noncomputable def cqZ (L : ℕ) (f : ℕ → ℝ) (u : ℝ) := cqK L f (Real.cos u)
theorem cq_Z_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (cqZ L f) :=
  (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK_cont L f).comp Real.continuous_cos
theorem cq_Z_bound (L : ℕ) (f : ℕ → ℝ) : ∃ M : ℝ, ∀ u, |cqZ L f u| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1:ℝ) 1)
    (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK_cont L f).continuousOn
  exact ⟨M, fun u => by simpa only [cqZ, Real.norm_eq_abs] using (hM (Real.cos u) ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩)⟩

theorem cq_self (Ω : Set CqPt) (L : ℕ) (f : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    (cqT Ω L f f).re = ∫ z, cqF Ω (fun u => cqZ L f u ^ 2) z ∂cqB4 := by
  obtain ⟨M,hM⟩ := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_K_bounded L f
  rw [cq_F_eq (g := fun u => cqZ L f u ^ 2) hΩ ((cq_Z_cont L f).pow 2).measurable
    (fun u => (abs_of_nonneg (sq_nonneg (cqZ L f u))).trans_le (hM u))]
  unfold cqT
  rw [SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_trace_re Ω L f hΩ]
  exact SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr (fun θ φ θ' φ' => by
    simp only [cqF, cqZ, cqDist, Prod.fst, Prod.snd]
    rw [SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_cos_sphereDist]
    rfl)

theorem cq_mix (Ω : Set CqPt) (L : ℕ) (f g : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    (cqT Ω L f g).re = ∫ z, cqF Ω (fun u => cqZ L f u * cqZ L g u) z ∂cqB4 := by
  have hG : cqG Ωᶜ L = 1-cqG Ω L := eq_sub_iff_add_eq.mpr
    ((add_comm _ _).trans (SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_gram_add Ω L hΩ))
  have hx (f g : ℕ → ℝ) : cqT Ω L f g =
      (cqD L f * cqD L g * cqG Ω L).trace - ((cqD L f * cqG Ω L) * (cqD L g * cqG Ω L)).trace := by
    unfold cqT
    rw [hG, mul_sub, mul_one, sub_mul, sub_mul, Matrix.trace_sub, mul_assoc (cqD L f * cqG Ω L)]
  have hcomm : cqD L f * cqD L g = cqD L g * cqD L f := by
    rw [SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_dmul,
        SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_dmul]
    simp only [mul_comm (f _) (g _)]
  have hsym : cqT Ω L f g = cqT Ω L g f := by
    rw [hx, hx, hcomm, Matrix.trace_mul_comm (cqD L f * cqG Ω L)]
  have hD : cqD L (fun n => f n + g n) = cqD L f + cqD L g := by
    unfold cqD SphereLib.Slepian.degreeMultiplier
    simp only [Complex.ofReal_add, Matrix.diagonal_add]
  have ha : (cqT Ω L (fun n => f n+g n) (fun n => f n+g n)).re =
      (cqT Ω L f f).re + (cqT Ω L g g).re + 2*(cqT Ω L f g).re := by
    have hsum : cqT Ω L (fun n => f n+g n) (fun n => f n+g n) =
        cqT Ω L f f + cqT Ω L f g + cqT Ω L g f + cqT Ω L g g := by
      simp only [cqT, hD, add_mul, mul_add, Matrix.trace_add]
      abel
    rw [hsum, ← hsym]
    simp only [Complex.add_re]
    ring
  have hZ (u : ℝ) : cqZ L (fun n => f n+g n) u = cqZ L f u + cqZ L g u := by
    unfold cqZ cqK SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  obtain ⟨A,hA⟩ := cq_Z_bound L f
  obtain ⟨B,hB⟩ := cq_Z_bound L g
  have hi (f : ℕ → ℝ) : MeasureTheory.Integrable (cqF Ω (fun u => cqZ L f u^2)) cqB4 := by
    obtain ⟨M,hM⟩ := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_K_bounded L f
    exact (cq_F_int hΩ ((cq_Z_cont L f).pow 2).measurable
      (fun u => (abs_of_nonneg (sq_nonneg (cqZ L f u))).trans_le (hM u))).1
  have hi' : MeasureTheory.Integrable (cqF Ω (fun u => cqZ L f u * cqZ L g u)) cqB4 :=
    (cq_F_int (g := fun u => cqZ L f u * cqZ L g u) hΩ
      ((cq_Z_cont L f).mul (cq_Z_cont L g)).measurable (M := A*B)
      (fun u => by
        rw [abs_mul]
        exact mul_le_mul (hA u) (hB u) (abs_nonneg _) ((abs_nonneg _).trans (hA u)))).1
  have hfun : cqF Ω (fun u => cqZ L (fun n => f n+g n) u ^ 2) =
      fun z => (cqF Ω (fun u => cqZ L f u^2) z + cqF Ω (fun u => cqZ L g u^2) z) +
        2 * cqF Ω (fun u => cqZ L f u*cqZ L g u) z := by
    funext z
    simp only [cqF, hZ]
    ring
  rw [cq_self Ω L _ hΩ, hfun] at ha
  change (∫ z, ((cqF Ω (fun u => cqZ L f u^2) + cqF Ω (fun u => cqZ L g u^2)) z) +
    2 * cqF Ω (fun u => cqZ L f u * cqZ L g u) z ∂cqB4) = _ at ha
  rw [MeasureTheory.integral_add ((hi f).add (hi g)) (hi'.const_mul 2)] at ha
  simp only [Pi.add_apply] at ha
  rw [MeasureTheory.integral_add (hi f) (hi g), MeasureTheory.integral_const_mul,
    ← cq_self Ω L f hΩ, ← cq_self Ω L g hΩ] at ha
  linarith

theorem cq_trace_bound (Ω : Set CqPt) (P : ℝ) (L : ℕ) (f g : ℕ → ℝ)
    (hΩ : MeasurableSet Ω) (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hf : ∀ l, 0 ≤ f l) (hg : ∀ l, 0 ≤ g l) (hd : ∀ l, f l * g l = 0) :
    ‖cqT Ω L f g‖ ≤ 4*P * ∫ u in (0:ℝ)..Real.pi, |cqZ L f u * cqZ L g u| * u * Real.sin u := by
  have hsign := SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.main Ω L f g hΩ hf hg hd
  have hreal : ‖cqT Ω L f g‖ = |(cqT Ω L f g).re| := by
    unfold cqT
    dsimp only at hsign
    rw [hsign, norm_neg, Complex.norm_real, Complex.neg_re, Complex.ofReal_re, abs_neg, Real.norm_eq_abs]
  let b := fun u => cqZ L f u * cqZ L g u
  have hb : Continuous b := (cq_Z_cont L f).mul (cq_Z_cont L g)
  obtain ⟨A,hA⟩ := cq_Z_bound L f
  obtain ⟨B,hB⟩ := cq_Z_bound L g
  have hAB : ∀ u, |b u| ≤ A*B := fun u => by
    dsimp [b]
    rw [abs_mul]
    exact mul_le_mul (hA u) (hB u) (abs_nonneg _) ((abs_nonneg _).trans (hA u))
  have hcb' := hcb (fun u => |b u|) hb.abs.measurable (fun _ => abs_nonneg _) ⟨A*B,hAB⟩
  rw [hreal, cq_mix Ω L f g hΩ]
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  have he : (fun z => |cqF Ω b z|) =ᵐ[cqB4] cqF Ω (fun u => |b u|) := by
    have hx : ∀ᵐ z ∂cqB4, z ∈
        (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc 0 (2*Real.pi)) ×ˢ
        (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc 0 (2*Real.pi)) := by
      have hbox : cqB4 = MeasureTheory.volume.restrict
          ((Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc 0 (2*Real.pi)) ×ˢ
           (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc 0 (2*Real.pi))) := by
        rw [cqB4, SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4,
          SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox,
          SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgM,
          SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgN,
          MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      rw [hbox]
      exact MeasureTheory.ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
        (measurableSet_Ioc.prod measurableSet_Ioc))
    filter_upwards [hx] with z hz
    unfold cqF
    have ha : 0 ≤ cqχ Ω z.1.1 z.1.2 := by
      classical
      change 0 ≤ if z.1 ∈ Ω then (1:ℝ) else 0
      split_ifs <;> norm_num
    have hc : 0 ≤ 1-cqχ Ω z.2.1 z.2.2 := by
      classical
      change 0 ≤ 1 - (if z.2 ∈ Ω then (1:ℝ) else 0)
      split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ha hc),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1.1.le hz.1.1.2),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1.1.le hz.2.1.2)]
  rw [MeasureTheory.integral_congr_ae he, cq_F_eq hΩ hb.abs.measurable
    (fun u => by rw [abs_abs]; exact hAB u)]
  exact hcb'

theorem cq_sum_window (L W n : ℕ) (hn : n ≤ L+1) (h : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l < L+1-2*W-1, h l = 0) (hbd : ∀ l ≤ n, h l ≤ B) :
    ∑ l ∈ Finset.range (n+1), h l ≤ (2*(W:ℝ)+2)*B := by
  classical
  let m := L+1-2*W-1
  let s := (Finset.range (n+1)).filter (fun l => m ≤ l)
  have hsub : s ⊆ Finset.Icc m (L+1) := by
    intro l hl
    have hh := Finset.mem_filter.mp hl
    exact Finset.mem_Icc.mpr ⟨hh.2,by have := Finset.mem_range.mp hh.1; omega⟩
  have hcard : (s.card : ℝ) ≤ 2*(W:ℝ)+2 := by
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show s.card ≤ 2*W+2 by dsimp [m] at hh; omega)
  calc
    _ = ∑ l ∈ s, h l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : m ≤ l
      · simp [hl]
      · rw [if_neg hl, hz l (lt_of_not_ge hl)]
    _ ≤ ∑ _l ∈ s, B := Finset.sum_le_sum (fun l hl => hbd l (by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega))
    _ = (s.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

theorem cq_zero_deep (L i l : ℕ) (hi : 4*(2:ℕ)^i ≤ L+1)
    (hl : l+2*(2:ℕ)^i ≤ L+1) : cqW L i l = 0 := by
  unfold cqW
  rw [cq_weight_profile L i l hi]
  apply cq_profile_zero _ (Or.inr _)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^i)).2
  have hr : (l:ℝ)+2*(2:ℝ)^i ≤ (L:ℝ)+1 := by exact_mod_cast hl
  linarith

theorem cq_lap_weight (M : ℝ) (hM : 0 ≤ M) (h₁ : ∀ x, |deriv cqProfile x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv cqProfile) x| ≤ M) (L i : ℕ) (hi : 4*(2:ℕ)^i ≤ L+1) (l : ℕ) :
    |cqLap (cqW L i) l| ≤ 2*M/((2:ℝ)^i)^2 := by
  let W : ℕ := 2^i
  have hW : 0 < W := by dsimp [W]; positivity
  change 4*W ≤ L+1 at hi
  have hr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hcast : (W:ℝ) = (2:ℝ)^i := by dsimp [W]; norm_cast
  rw [← hcast]
  by_cases hl : W ≤ l
  · have h0 : l ≠ 0 := by omega
    have hpr : ((l-1 : ℕ):ℝ) + 1 = l := by exact_mod_cast (show l-1+1 = l by omega)
    have hpr' : l-1+1 = l := by omega
    let x := ((L:ℝ)+1-(l-1 : ℕ))/(W:ℝ)
    have hx₁ : x + (-1/(W:ℝ)) = ((L:ℝ)+1-l)/(W:ℝ) := by dsimp [x]; rw [← add_div]; congr 1; linarith
    have hx₂ : x + (-1/(W:ℝ)) + (-1/(W:ℝ)) = ((L:ℝ)+1-(l+1:ℕ))/(W:ℝ) := by rw [hx₁, ← add_div]; push_cast; congr 1; ring
    obtain ⟨ha,hb⟩ := cq_diff M h₁ h₂ x (-1/(W:ℝ))
    rw [hx₂, hx₁] at hb
    dsimp only [x] at hb
    rw [hcast, ← cq_weight_profile L i l hi, ← cq_weight_profile L i (l+1) hi,
      ← cq_weight_profile L i (l-1) hi, ← hcast, abs_div, abs_neg, abs_one, abs_of_pos hr] at hb
    have hc := (cq_diff M h₁ h₂ (x+(-1/(W:ℝ))) (-1/(W:ℝ))).1
    rw [hx₂, hx₁, hcast, ← cq_weight_profile L i (l+1) hi, ← cq_weight_profile L i l hi,
      ← hcast, abs_div, abs_neg, abs_one, abs_of_pos hr] at hc
    unfold cqLap cqH
    rw [if_neg h0, hpr, hpr', abs_div, abs_of_pos (by positivity : 0 < 2*(l:ℝ)+1)]
    let a := cqW L i l
    let b := cqW L i (l+1)
    let c := cqW L i (l-1)
    change |((l:ℝ)+1)*(a-b)-(l:ℝ)*(c-a)| / (2*(l:ℝ)+1) ≤ _
    rw [show ((l:ℝ)+1)*(a-b)-(l:ℝ)*(c-a) = -(l:ℝ)*((b-a)-(a-c))-(b-a) by ring]
    have hrl : (W:ℝ) ≤ l := by exact_mod_cast hl
    have hW2 : (1 / (W:ℝ)) ^ 2 = 1 / (W:ℝ)^2 := by rw [div_pow, one_pow]
    rw [hW2, mul_one_div] at hb
    rw [mul_one_div] at hc
    apply (div_le_iff₀ (by positivity : 0 < 2*(l:ℝ)+1)).2
    calc
      _ ≤ |-(l:ℝ)*((b-a)-(a-c))| + |b-a| := abs_sub _ _
      _ = (l:ℝ)*|(b-a)-(a-c)| + |b-a| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)]
      _ ≤ (l:ℝ)*(M/(W:ℝ)^2) + M/(W:ℝ) := add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg l)) hc
      _ ≤ _ := by
        have hp : 0 ≤ M*((l:ℝ)-(W:ℝ)) := mul_nonneg hM (sub_nonneg.mpr hrl)
        have hq : 0 ≤ M*(l:ℝ) := by positivity
        field_simp
        nlinarith
  · have hz (m : ℕ) (hm : m ≤ l+1) : cqW L i m = 0 := cq_zero_deep L i m hi (by omega)
    unfold cqLap cqH
    rw [hz l (by omega), hz (l+1) (by omega), hz (l-1) (by omega), hz (l-1+1) (by omega)]
    simp only [sub_self, mul_zero, ite_self, zero_div, abs_zero]
    positivity

theorem cq_lap_deep (L i l : ℕ) (hi : 4*(2:ℕ)^i ≤ L+1)
    (hl : l < L+1-2*(2:ℕ)^i-1) : cqLap (cqW L i) l = 0 := by
  have hz (m : ℕ) (hm : m ≤ l+1) : cqW L i m = 0 := cq_zero_deep L i m hi (by omega)
  simp only [cqLap, cqH, hz l (by omega), hz (l+1) (by omega), hz (l-1) (by omega),
    hz (l-1+1) (by omega), sub_self, mul_zero, ite_self, zero_div]

theorem cq_z_sq_subst (L : ℕ) (f : ℕ → ℝ) :
    (∫ u in (0:ℝ)..Real.pi, cqZ L f u^2 * Real.sin u) = ∫ t in (-1:ℝ)..1, cqK L f t^2 := by
  have h := SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst
    (fun t => cqK L f t^2) Real.pi ((SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK_cont L f).pow 2)
  rw [Real.cos_pi] at h
  exact h

theorem cq_energy (L W n : ℕ) (hn : n ≤ L+1) (hW : 1 ≤ W) (f : ℕ → ℝ)
    (B : ℝ) (hz : ∀ l < L+1-2*W-1, f l = 0) (hf : ∀ l, |f l| ≤ B) :
    (∫ u in (0:ℝ)..Real.pi, cqZ n f u^2 * Real.sin u) ≤ 12*((L:ℝ)+1)*(W:ℝ)*B^2 := by
  rw [cq_z_sq_subst]
  have hpos : 0 ≤ (∫ t in (-1:ℝ)..1, cqK n f t^2) :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : 2*Real.pi*(∫ t in (-1:ℝ)..1, cqK n f t^2) =
      (∑ l ∈ Finset.range (n+1), (2*(l:ℝ)+1)*f l^2)/(4*Real.pi) :=
    SphereLib.Internal.Crossing.RowIntegralBound.main n f
  have hE := cq_sum_window L W n hn (fun l => (2*(l:ℝ)+1)*f l^2)
    (3*((L:ℝ)+1)*B^2) (by positivity) (fun l hl => by rw [hz l hl]; ring) (fun l hl => by
      have hl' : (l:ℝ) ≤ (L:ℝ)+1 := by exact_mod_cast (hl.trans hn)
      have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg L
      have hh : f l^2 ≤ B^2 := by rw [← sq_abs (f l)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf l) _
      exact mul_le_mul (by linarith) hh (sq_nonneg _) (by positivity))
  have hW' : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hE' : (∑ l ∈ Finset.range (n+1), (2*(l:ℝ)+1)*f l^2) ≤
      12*((L:ℝ)+1)*(W:ℝ)*B^2 := hE.trans (by
    have h := mul_le_mul_of_nonneg_right (show 2*(W:ℝ)+2 ≤ 4*W by linarith) (show 0 ≤ 3*((L:ℝ)+1)*B^2 by positivity)
    linarith)
  calc
    _ ≤ 2*Real.pi*(∫ t in (-1:ℝ)..1, cqK n f t^2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 2*Real.pi by linarith) hpos
    _ ≤ _ := by
      rw [he]
      apply (div_le_iff₀ (by positivity)).2
      refine hE'.trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem cq_pointwise (L i : ℕ) (hi : 4*(2:ℕ)^i ≤ L+1)
    (u : ℝ) (hu : 0 < u) (hπ : u < Real.pi) :
    |cqZ L (cqW L i) u| * Real.sqrt (Real.sin u) ≤ 8*(2:ℝ)^i*Real.sqrt ((L:ℝ)+1) := by
  let W : ℕ := 2^i
  have hcast : (W:ℝ) = (2:ℝ)^i := by dsimp [W]; norm_cast
  have hW : (1:ℝ) ≤ W := by rw [hcast]; exact one_le_pow₀ (by norm_num)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu hπ
  have hsq := Real.sq_sqrt hsin.le
  have hN := Real.sq_sqrt (show 0 ≤ (L:ℝ)+1 by positivity)
  let T := fun l : ℕ => (2*(l:ℝ)+1)/(4*Real.pi)*cqW L i l*cqP l (Real.cos u)
  have hT (l : ℕ) (hl : l ≤ L) : |T l| * Real.sqrt (Real.sin u) ≤ 2*Real.sqrt ((L:ℝ)+1) := by
    have hw := cq_weight_bounds L i l
    have hp : (2*(l:ℝ)+1)/(4*Real.pi) ≤ (l:ℝ)+1 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ 4*Real.pi by linarith [Real.pi_gt_three])
        (show 0 ≤ (l:ℝ)+1 by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) l]
    have hB := cq_bernstein l u hu hπ
    have hL : (l:ℝ) ≤ L := by exact_mod_cast hl
    have hterm : (((l:ℝ)+1)* |cqP l (Real.cos u)| * Real.sqrt (Real.sin u))^2 ≤
        (2*Real.sqrt ((L:ℝ)+1))^2 := by
      rw [mul_pow, mul_pow, sq_abs, hsq, mul_pow, hN]
      calc
        _ = ((l:ℝ)+1)*(((l:ℝ)+1)*cqP l (Real.cos u)^2*Real.sin u) := by ring
        _ ≤ ((l:ℝ)+1)*2 := mul_le_mul_of_nonneg_left hB (by positivity)
        _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hterm' := le_of_sq_le_sq hterm (by positivity)
    dsimp [T]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*(l:ℝ)+1)/(4*Real.pi)), abs_of_nonneg hw.1]
    calc
      _ ≤ ((2*(l:ℝ)+1)/(4*Real.pi))*|cqP l (Real.cos u)| * Real.sqrt (Real.sin u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) hw.2) (abs_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
        (Real.sqrt_nonneg _)).trans hterm'
  have hs := cq_sum_window L W L (by omega) (fun l => |T l| *Real.sqrt (Real.sin u))
    (2*Real.sqrt ((L:ℝ)+1)) (by positivity)
    (fun l hl => by
      have h := cq_zero_deep L i l hi (by change l+2*W ≤ L+1; omega)
      simp [T, h, cqW]) hT
  calc
    _ = |∑ l ∈ Finset.range (L+1), T l| * Real.sqrt (Real.sin u) := rfl
    _ ≤ (∑ l ∈ Finset.range (L+1), |T l|) * Real.sqrt (Real.sin u) :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [Finset.sum_mul]; exact hs.trans (by
      rw [← hcast]
      have h := mul_le_mul_of_nonneg_right (show 2*(W:ℝ)+2 ≤ 4*W by linarith)
        (show 0 ≤ 2*Real.sqrt ((L:ℝ)+1) by positivity)
      linarith)

theorem cq_integral_cs (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 Real.pi)) (hg : ContinuousOn g (Set.Icc 0 Real.pi)) :
    (∫ u in (0:ℝ)..Real.pi, f u*g u) ≤
      Real.sqrt (∫ u in (0:ℝ)..Real.pi, f u^2) * Real.sqrt (∫ u in (0:ℝ)..Real.pi, g u^2) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)
  have hm (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) : MeasureTheory.MemLp f 2 μ := by
    have h1 := hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) Real.pi_pos.le
    have h2 := (hf.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) Real.pi_pos.le
    exact (MeasureTheory.memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).mpr h2.1
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact (le_abs_self _).trans
    (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_cs_measure μ f g (hm f hf) (hm g hg))

theorem cq_radial (M : ℝ) (hM : 0 ≤ M) (h₁ : ∀ x, |deriv cqProfile x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv cqProfile) x| ≤ M) (L j k : ℕ)
    (hj : 4*(2:ℕ)^j ≤ L+1) (hk : 4*(2:ℕ)^k ≤ L+1) :
    (∫ u in (0:ℝ)..Real.pi, |cqZ L (cqW L j) u * cqZ L (cqW L k) u| * u * Real.sin u) ≤
      8 * Real.sqrt (2*(24+6144*M^2)) * ((L:ℝ)+1) * (2:ℝ)^j/(2:ℝ)^k := by
  let w : ℝ := 2^k
  let N : ℝ := (L:ℝ)+1
  let a := cqZ L (cqW L j)
  let b := cqZ L (cqW L k)
  let d := cqZ (L+1) (cqLap (cqW L k))
  let F := fun u : ℝ => |b u| * Real.sqrt (Real.sin u) * (1+(w*u)^2)
  let G := fun u : ℝ => u/(1+(w*u)^2)
  have hw : 0 < w := by dsimp [w]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hπ := Real.pi_pos.le
  have hI (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
      IntervalIntegrable f MeasureTheory.volume 0 Real.pi := hf.intervalIntegrable_of_Icc hπ
  have ha : Continuous a := cq_Z_cont _ _
  have hb : Continuous b := cq_Z_cont _ _
  have hd : Continuous d := cq_Z_cont _ _
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hG : Continuous G := by
    unfold G
    exact continuous_id.div (by fun_prop) (fun u => by positivity)
  have hW : (1:ℕ) ≤ 2^k := Nat.succ_le_of_lt (by positivity)
  have hcast : ((2^k:ℕ):ℝ) = w := by dsimp [w]; norm_cast
  have hbE : (∫ u in (0:ℝ)..Real.pi, b u^2*Real.sin u) ≤ 12*N*w := by
    have h := cq_energy L (2^k) L (by omega) hW (cqW L k) 1
      (fun l hl => cq_zero_deep L k l hk (by omega)) (fun l => by
        rw [abs_of_nonneg (cq_weight_bounds L k l).1]
        exact (cq_weight_bounds L k l).2)
    rw [hcast, one_pow, mul_one] at h
    exact h
  have hdE : (∫ u in (0:ℝ)..Real.pi, d u^2*Real.sin u) ≤ 12*N*w*(2*M/w^2)^2 := by
    have h := cq_energy L (2^k) (L+1) (le_refl _) hW (cqLap (cqW L k)) (2*M/w^2)
      (fun l hl => cq_lap_deep L k l hk hl) (cq_lap_weight M hM h₁ h₂ L k hk)
    rw [hcast] at h
    exact h
  have hlap (u : ℝ) : (1-Real.cos u)*b u = d u := by
    exact cq_lap_kernel L (cqW L k)
      (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L k _ (by omega))
      (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L k _ (by omega)) (Real.cos u)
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
  have hFE : (∫ u in (0:ℝ)..Real.pi, F u^2) ≤ (24+6144*M^2)*N*w := by
    have hpt (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) Real.pi) :
        F u^2 ≤ 2*(b u^2*Real.sin u) + 128*w^4*(d u^2*Real.sin u) := by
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
    have hd' : Continuous (fun u => d u^2*Real.sin u) := by fun_prop
    have hc : Continuous (fun u => 2*(b u^2*Real.sin u) + 128*w^4*(d u^2*Real.sin u)) := by fun_prop
    calc
      _ ≤ ∫ u in (0:ℝ)..Real.pi, 2*(b u^2*Real.sin u) + 128*w^4*(d u^2*Real.sin u) :=
        intervalIntegral.integral_mono_on hπ ((hF.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _) hpt
      _ = 2*(∫ u in (0:ℝ)..Real.pi, b u^2*Real.sin u) +
          128*w^4*(∫ u in (0:ℝ)..Real.pi, d u^2*Real.sin u) := by
        rw [intervalIntegral.integral_add ((hb'.const_mul 2).intervalIntegrable _ _)
          ((hd'.const_mul (128*w^4)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2*(12*N*w) + 128*w^4*(12*N*w*(2*M/w^2)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hbE (by norm_num))
          (mul_le_mul_of_nonneg_left hdE (by positivity))
      _ = _ := by field_simp [hw.ne'] <;> ring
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
        apply div_le_div_of_nonneg_right _ (by positivity)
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
      _ ≤ _ := mul_le_mul_of_nonneg_right (cq_pointwise L j hj u hu.1 hu.2)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hu.1.le)
  let A := 24+6144*M^2
  calc
    _ ≤ (8*(2:ℝ)^j*Real.sqrt N) * (∫ u in (0:ℝ)..Real.pi, F u*G u) := hmain
    _ ≤ (8*(2:ℝ)^j*Real.sqrt N) * (Real.sqrt (A*N*w)*Real.sqrt (2/w^3)) := by
      refine mul_le_mul_of_nonneg_left ((cq_integral_cs F G hF.continuousOn hG.continuousOn).trans ?_) (by positivity)
      exact mul_le_mul (Real.sqrt_le_sqrt hFE) (Real.sqrt_le_sqrt hGE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hh : A*N*w*(2/w^3) = (2*A)*N/w^2 := by field_simp [hw.ne'] <;> ring
      rw [← Real.sqrt_mul (show 0 ≤ A*N*w by positivity), hh,
        Real.sqrt_div (show 0 ≤ (2*A)*N by positivity), Real.sqrt_mul (show 0 ≤ 2*A by positivity),
        Real.sqrt_sq hw.le]
      change _ = 8*Real.sqrt (2*A)*N*(2:ℝ)^j/w
      have hS := Real.mul_self_sqrt hN
      calc
        _ = 8*Real.sqrt (2*A)*(Real.sqrt N*Real.sqrt N)*(2:ℝ)^j/w := by ring
        _ = _ := by rw [hS]

theorem main : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k → (2 : ℝ) ^ k ≤ ((L : ℝ) + 1) / 4 →
    let F : ℕ → Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
      fun i => SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L i)
    let G := SphereLib.Slepian.regionGram Ω L
    ‖(F j * SphereLib.Slepian.regionGram Ωᶜ L * F k * G).trace‖ ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k ∧
    (∑ a, ∑ b, ‖(F j * G * F k) a b‖ ^ 2) ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by
  obtain ⟨M,hM,h₁,h₂⟩ := cq_deriv_bounds
  refine ⟨32 * Real.sqrt (2*(24+6144*M^2)), ?_⟩
  intro Ω P L j k hΩ hP hcb hjk hk
  dsimp only
  have hk' : 4 * (2:ℕ)^k ≤ L+1 := by
    exact_mod_cast (show 4*(2:ℝ)^k ≤ (L:ℝ)+1 by linarith)
  have hj' : 4 * (2:ℕ)^j ≤ L+1 :=
    (Nat.mul_le_mul_left 4 (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (show j ≤ k by omega))).trans hk'
  have htrace := cq_trace_bound Ω P L (cqW L j) (cqW L k) hΩ hcb
    (fun l => (cq_weight_bounds L j l).1) (fun l => (cq_weight_bounds L k l).1)
    (fun l => SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j k l hjk)
  have hrad := cq_radial M hM h₁ h₂ L j k hj' hk'
  have h := htrace.trans (mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ 4*P))
  have heq : 4*P*(8*Real.sqrt (2*(24+6144*M^2))*((L:ℝ)+1)*2^j/2^k) =
      (32*Real.sqrt (2*(24+6144*M^2)))*P*((L:ℝ)+1)*2^j/2^k := by ring
  rw [heq] at h
  exact ⟨h, (cq_matrix Ω L j k hΩ hjk).trans h⟩


end SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
