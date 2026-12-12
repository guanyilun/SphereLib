import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
open Matrix

/-! leaf SHELLMASS_whole of blueprint SHELLMASS -/

namespace SphereLib.Internal.Crossing.ShellMomentMassBound

theorem sm_deriv_outside (x : ℝ) (hx : x < 0) : deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
    have hmem : Set.Iio (0:ℝ) ∈ nhds x := Iio_mem_nhds hx
    filter_upwards [hmem] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  have h := Filter.EventuallyEq.deriv_eq heq
  rw [h]
  simp

theorem sm_deriv_outside2 (x : ℝ) (hx : 1 < x) : deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
    have hmem : Set.Ioi (1:ℝ) ∈ nhds x := Ioi_mem_nhds hx
    filter_upwards [hmem] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  have h := Filter.EventuallyEq.deriv_eq heq
  rw [h]
  simp

theorem sm_deriv_bdd : ∃ C : ℝ, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2:ℕ∞))).continuous_deriv (by norm_num)
  have habs : ContinuousOn (fun x : ℝ => |deriv Real.smoothTransition x|) (Set.Icc (0:ℝ) 1) :=
    hcont.abs.continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) habs
  refine ⟨|deriv Real.smoothTransition x₀|, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · exact hmax hx
  · have : x < 0 ∨ (1:ℝ) < x := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      exact hx
    rcases this with h | h
    · rw [sm_deriv_outside x h, abs_zero]; exact abs_nonneg _
    · rw [sm_deriv_outside2 x h, abs_zero]; exact abs_nonneg _

theorem sm_lipschitz : ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ M * |a - b| := by
  obtain ⟨C, hC⟩ := sm_deriv_bdd
  refine ⟨max C 1, lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _), ?_⟩
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ Real.smoothTransition x := fun x =>
    (Real.smoothTransition.contDiff.differentiable (n := (1:ℕ∞)) one_ne_zero).differentiableAt
  have hkey : ∀ a b : ℝ, |Real.smoothTransition b - Real.smoothTransition a| ≤ C * |b - a| := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition)
      (s := Set.univ) (x := a) (y := b) (fun x _ => hdiff x) (fun x _ => hC x) convex_univ
      (trivial : a ∈ Set.univ) (trivial : b ∈ Set.univ)
    simpa [Real.norm_eq_abs] using h
  intro a b
  have h1 : |Real.smoothTransition a - Real.smoothTransition b| ≤ C * |a - b| := by
    have e1 : |Real.smoothTransition a - Real.smoothTransition b|
        = |Real.smoothTransition b - Real.smoothTransition a| := abs_sub_comm _ _
    have e2 : |a - b| = |b - a| := abs_sub_comm _ _
    rw [e1, e2]
    exact hkey a b
  have h2 : C * |a - b| ≤ max C 1 * |a - b| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  exact le_trans h1 h2
theorem sm_logb_le (W v : ℝ) (hW : 0 < W) (hv : 2 ≤ v) (hvb : W / 2 ≤ v - 1) :
    Real.logb 2 (v / (v - 1)) ≤ 3 / W := by
  have hv1 : 0 < v - 1 := by linarith
  have hWv : W ≤ 2 * (v - 1) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at hvb
    linarith
  have hnum : 0 < v / (v - 1) := div_pos (by linarith) hv1
  have hz : v / (v - 1) ≤ 1 + 2 / W := by
    have hiv : 1 / (v - 1) ≤ 2 / W := by
      rw [div_le_div_iff₀ hv1 hW]
      nlinarith
    have hcalc : v / (v - 1) = 1 + 1 / (v - 1) := by field_simp; ring
    rw [hcalc]; linarith
  have hmono : Real.logb 2 (v / (v - 1)) ≤ Real.logb 2 (1 + 2 / W) :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hnum (by positivity)).mpr hz
  have hlog1 : Real.log (1 + 2 / W) ≤ 2 / W := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 2 / W)
    linarith
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hmul : Real.log (1 + 2 / W) * W ≤ 2 := by
    have e : (2 / W) * W = (2:ℝ) := div_mul_cancel₀ 2 (ne_of_gt hW)
    have := mul_le_mul_of_nonneg_right hlog1 (le_of_lt hW)
    nlinarith
  have h2 : Real.log (1 + 2 / W) / Real.log 2 ≤ 3 / W := by
    rw [div_le_div_iff₀ hlog2pos hW]
    nlinarith
  have e1 : Real.logb 2 (v / (v - 1)) = Real.log (v / (v - 1)) / Real.log 2 :=
    Real.log_div_log
  have e2 : Real.logb 2 (1 + 2 / W) = Real.log (1 + 2 / W) / Real.log 2 :=
    Real.log_div_log
  rw [e1, e2] at hmono
  rw [e1]
  exact le_trans hmono h2
theorem sm_x_eq (L j l : ℕ) : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l
    = Real.logb 2 (((L : ℝ) + 1 - l) / (2:ℝ) ^ j) := rfl

theorem sm_x_le_neg_nat (L j l : ℕ) (hl : l ≤ L) (h : 2 * (L + 1 - l) ≤ 2 ^ j) :
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l ≤ -1 := by
  rw [sm_x_eq]
  have hcast : (2 * ((L + 1 - l : ℕ) : ℝ)) ≤ (2:ℝ) ^ j := by
    have h1 : ((2 * (L + 1 - l) : ℕ) : ℝ) = 2 * ((L + 1 - l : ℕ) : ℝ) := Nat.cast_mul 2 (L + 1 - l)
    have h2 : ((2 ^ j : ℕ) : ℝ) = (2:ℝ) ^ j := Nat.cast_pow 2 j
    rw [← h1, ← h2]
    exact Nat.cast_le.mpr h
  have hsub : ((L + 1 - l : ℕ) : ℝ) = (L : ℝ) + 1 - l := by
    rw [Nat.cast_sub (by omega : l ≤ L + 1)]
    push_cast
    ring
  have hv : 2 * ((L : ℝ) + 1 - l) ≤ (2:ℝ) ^ j := by rw [← hsub]; exact hcast
  have hvpos : 0 < (L : ℝ) + 1 - l := by
    rw [← hsub]; exact Nat.cast_pos.mpr (by omega)
  have hWpos : 0 < (2:ℝ) ^ j := by positivity
  have hle : ((L : ℝ) + 1 - l) / (2:ℝ) ^ j ≤ 2⁻¹ := by
    rw [div_le_iff₀ hWpos]
    nlinarith
  have hmono : Real.logb 2 (((L : ℝ) + 1 - l) / (2:ℝ) ^ j) ≤ Real.logb 2 (2⁻¹:ℝ) :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (div_pos hvpos hWpos) (by norm_num)).mpr hle
  have hval : Real.logb 2 (2⁻¹:ℝ) = -1 := by
    rw [Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  linarith

theorem sm_one_le_x_nat (L j l : ℕ) (hl : l ≤ L) (h : 2 ^ (j + 1) ≤ L + 1 - l) :
    1 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := by
  rw [sm_x_eq]
  have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((L + 1 - l : ℕ) : ℝ) := Nat.cast_le.mpr h
  have hpow : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2:ℝ) ^ j := by
    rw [Nat.cast_pow, pow_succ']
    ring
  have hsub : ((L + 1 - l : ℕ) : ℝ) = (L : ℝ) + 1 - l := by
    rw [Nat.cast_sub (by omega : l ≤ L + 1)]
    push_cast
    ring
  have hv : 2 * (2:ℝ) ^ j ≤ (L : ℝ) + 1 - l := by rw [← hpow, ← hsub]; exact hcast
  have hvpos : 0 < (L : ℝ) + 1 - l := by
    rw [← hsub]; exact Nat.cast_pos.mpr (by omega)
  have hWpos : 0 < (2:ℝ) ^ j := by positivity
  have hle : 2 ≤ ((L : ℝ) + 1 - l) / (2:ℝ) ^ j := by
    rw [le_div_iff₀ hWpos]
    nlinarith
  have hmono : Real.logb 2 (2:ℝ) ≤ Real.logb 2 (((L : ℝ) + 1 - l) / (2:ℝ) ^ j) :=
    (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (div_pos hvpos hWpos)).mpr hle
  have hval : Real.logb 2 (2:ℝ) = 1 := Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)
  rw [hval] at hmono
  exact hmono

theorem sm_vcast_succ (L l : ℕ) :
    (L : ℝ) + 1 - ((l + 1 : ℕ) : ℝ) = (L : ℝ) + 1 - (l : ℝ) - 1 := by
  push_cast
  ring

theorem sm_v_pos (L j l : ℕ) (hl : l < L) : (0:ℝ) < (L : ℝ) + 1 - (l : ℝ) := by
  have h : ((l:ℕ):ℝ) < ((L:ℕ):ℝ) := Nat.cast_lt.mpr hl
  push_cast at h
  linarith

theorem sm_v1_pos (L j l : ℕ) (hl : l < L) : (0:ℝ) < (L : ℝ) + 1 - (l : ℝ) - 1 := by
  have h : ((l:ℕ):ℝ) < ((L:ℕ):ℝ) := Nat.cast_lt.mpr hl
  push_cast at h
  linarith

theorem sm_shV_succ (L l : ℕ) : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L (l + 1)
    = SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1 := by
  change (L : ℝ) + 1 - ((l + 1 : ℕ) : ℝ) = ((L : ℝ) + 1 - (l : ℝ)) - 1
  exact sm_vcast_succ L l

theorem sm_x_mono (L j l : ℕ) (hl : l < L) :
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) ≤
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := by
  rw [sm_x_eq, sm_x_eq]
  have hv2 : 0 < (L : ℝ) + 1 - ((l + 1 : ℕ) : ℝ) := by
    rw [sm_vcast_succ]; exact sm_v1_pos L j l hl
  have hv1 : 0 < (L : ℝ) + 1 - (l : ℝ) := sm_v_pos L j l hl
  have hW : 0 < (2:ℝ) ^ j := by positivity
  have hle : ((L : ℝ) + 1 - ((l + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j
      ≤ ((L : ℝ) + 1 - (l : ℝ)) / (2:ℝ) ^ j := by
    have h : (L : ℝ) + 1 - ((l + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 - (l : ℝ) := by
      rw [sm_vcast_succ]; linarith
    exact div_le_div_of_nonneg_right h (le_of_lt hW)
  exact (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (div_pos hv2 hW) (div_pos hv1 hW)).mpr hle

theorem sm_shX_diff (L j l : ℕ) (hl : l < L) :
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l -
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)
      = Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) := by
  have h1 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l
      = Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) - j :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX_eq L l j (le_of_lt hl)
  have h2 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)
      = Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L (l + 1)) - j :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX_eq L (l + 1) j hl
  have hv1 : 0 < SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l :=
    sm_v_pos L j l hl
  have hv2 : 0 < SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1 :=
    sm_v1_pos L j l hl
  rw [h1, h2, sm_shV_succ]
  rw [Real.logb_div hv1.ne' hv2.ne']
  ring

theorem sm_half_le (L j l : ℕ) (hl : l < L) (h : 2 ^ j < 2 * (L + 1 - l)) :
    (2:ℝ) ^ j / 2 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1 := by
  have hv : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1 = ((L - l : ℕ) : ℝ) := by
    change ((L : ℝ) + 1 - (l : ℝ)) - 1 = ((L - l : ℕ) : ℝ)
    rw [Nat.cast_sub (le_of_lt hl)]
    push_cast
    ring
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [hv]
    have h3 : 1 ≤ L - l := by omega
    have h4 : ((1:ℕ) : ℝ) ≤ ((L - l : ℕ) : ℝ) := Nat.cast_le.mpr h3
    norm_num
    push_cast at h4
    linarith
  · have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj]
      rw [Nat.pow_succ]
      ring
    have h2 : 2 ^ (j - 1) < L + 1 - l := by
      rw [hpow] at h
      omega
    have h3 : 2 ^ (j - 1) ≤ L - l := by omega
    have h4 : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ ((L - l : ℕ) : ℝ) := Nat.cast_le.mpr h3
    have h5 : (2:ℝ) ^ j / 2 = ((2 ^ (j - 1) : ℕ) : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj]
      push_cast
      rw [pow_succ']
      ring
    rw [h5, hv]
    exact h4

theorem sm_shellw_diff (M : ℝ) (hM : 0 < M)
    (hlip : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ M * |a - b|) :
    ∀ (L j l : ℕ), l < L →
      |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|
        ≤ 6 * M / (2:ℝ) ^ j := by
  intro L j l hl
  have hl0 : l ≤ L := le_of_lt hl
  have hl1 : l + 1 ≤ L := hl
  have hv : 2 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l := by
    change (2:ℝ) ≤ (L : ℝ) + 1 - (l : ℝ)
    have h : ((l + 1 : ℕ) : ℝ) ≤ ((L:ℕ):ℝ) := Nat.cast_le.mpr hl
    push_cast at h
    linarith
  have hW : 0 < (2:ℝ) ^ j := by positivity
  have hxmono : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) ≤
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := sm_x_mono L j l hl
  have hxd : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l -
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)
      = Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) :=
    sm_shX_diff L j l hl
  have habsx : |SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) -
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l|
      = Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) := by
    have e1 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) -
        SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l
        = -(SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l -
            SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)) := by ring
    rw [e1, hxd, abs_neg]
    have hle1 : (1:ℝ) ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
        (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1) := by
      have h1 : 0 < SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1 :=
        sm_v1_pos L j l hl
      have h2 : 0 < SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l := sm_v_pos L j l hl
      rw [le_div_iff₀ h1]
      nlinarith
    exact abs_of_nonneg (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hle1)
  by_cases hx : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l ≤ -1
  · have hz : SphereLib.Slepian.shellWeight L j l = 0 :=
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_x_le_neg L j l hl0 hx
    have hx2 : SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) ≤ -1 :=
      le_trans hxmono hx
    have hz2 : SphereLib.Slepian.shellWeight L j (l + 1) = 0 :=
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_x_le_neg L j (l + 1) hl1 hx2
    rw [hz2, hz, sub_self, abs_zero]
    positivity
  · have hx' : -1 < SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := by linarith
    have hgt : 2 ^ j < 2 * (L + 1 - l) := by
      by_contra hc
      exact absurd (sm_x_le_neg_nat L j l hl0 (Nat.not_lt.mp hc)) (by linarith)
    have hlogb : Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
        (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) ≤ 3 / (2:ℝ) ^ j :=
      sm_logb_le ((2:ℝ) ^ j) (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l) hW hv
        (sm_half_le L j l hl hgt)
    have hlogm : Real.logb 2 (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
        (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) * (2:ℝ) ^ j ≤ 3 := by
      rw [le_div_iff₀ hW] at hlogb
      nlinarith
    by_cases hJ : j + 1 = SphereLib.Slepian.shellCount L
    · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j (l + 1) hl1,
        SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l hl0, if_pos hJ, if_pos hJ]
      have hA := hlip (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
        (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
      have hcalc : |(1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)) -
          (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)|
          = |SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) -
            SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l| := by
        congr 1; ring
      rw [hcalc, habsx] at hA
      have h6 : (M:ℝ) * Real.logb 2
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
            (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1))
          ≤ 6 * M / (2:ℝ) ^ j := by
        rw [le_div_iff₀ hW]
        nlinarith [hlogm]
      exact le_trans hA h6
    · by_cases hJ2 : SphereLib.Slepian.shellCount L ≤ j
      · have ne1 : j + 1 ≠ SphereLib.Slepian.shellCount L := by omega
        rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j (l + 1) hl1,
          SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l hl0,
          if_neg ne1, if_pos hJ2, if_neg ne1, if_pos hJ2, sub_self, abs_zero]
        positivity
      · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j (l + 1) hl1,
          SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l hl0,
          if_neg hJ, if_neg hJ2, if_neg hJ, if_neg hJ2]
        have hA := hlip (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
          (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
        have hB := hlip (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
          (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
        have hcalc : |(1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)) -
            (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)|
            = |SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) -
              SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l| := by
          congr 1; ring
        rw [hcalc, habsx] at hA
        rw [habsx] at hB
        have htri : |(Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
              - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)))
            - (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
              - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))|
            ≤ |Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
                - Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)|
              + |Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
                - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)| := by
          have e1 : (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
                - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)))
              - (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
                - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))
              = (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
                  - Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))
                - (Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
                  - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)) := by
            ring
          rw [e1]
          have h2 := abs_sub_le
            (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
              - Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))
            0
            (Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
              - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))
          simpa only [sub_zero, zero_sub, abs_neg] using h2
        have hfin : |(Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1))
              - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1)))
            - (Real.smoothTransition (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l)
              - Real.smoothTransition (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l))|
            ≤ (2:ℝ) * M * Real.logb 2
              (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
                (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1)) := by
          nlinarith [htri, hA, hB, hM]
        have h6 : (2:ℝ) * M * Real.logb 2
            (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l /
              (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shV L l - 1))
            ≤ 6 * M / (2:ℝ) ^ j := by
          rw [le_div_iff₀ hW]
          nlinarith [hlogm, hM]
        exact le_trans hfin h6

theorem sm_shellw_interior_lt (L j l : ℕ) (hl : l ≤ L)
    (hj : j + 1 ≠ SphereLib.Slepian.shellCount L)
    (hne : SphereLib.Slepian.shellWeight L j l ≠ 0) : L + 1 - l < 2 ^ (j + 1) := by
  by_contra hc
  apply hne
  exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_one_le_x L j l hl hj
    (sm_one_le_x_nat L j l hl (Nat.not_lt.mp hc))

theorem sm_shellw_last_eq_one (L j l : ℕ) (hl : l ≤ L)
    (hj : j + 1 = SphereLib.Slepian.shellCount L) (hx : 0 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l) :
    SphereLib.Slepian.shellWeight L j l = 1 := by
  rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L j l hl, if_pos hj]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem sm_shellw_card (L j : ℕ) :
    ((Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card
      ≤ 2 ^ (j + 1) := by
  by_cases hJ : j + 1 = SphereLib.Slepian.shellCount L
  · have hcard : ((Finset.range (L + 1)).filter
        (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)).card ≤ (Finset.range (L + 1)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.range (L + 1)).card = L + 1 := Finset.card_range _
    have hj : j = Nat.log 2 (L + 1) := by
      have hJ' : j + 1 = 1 + Nat.log 2 (L + 1) := by
        simpa [SphereLib.Slepian.shellCount] using hJ
      omega
    have hlt : L + 1 < 2 ^ (j + 1) := by
      rw [hj]
      have h : (Nat.log 2 (L + 1) + 1 : ℕ) = (Nat.log 2 (L + 1)).succ := rfl
      rw [h]
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (L + 1)
    omega
  · by_cases hJ2 : SphereLib.Slepian.shellCount L ≤ j
    · have hz : ∀ l ∈ Finset.range (L + 1), SphereLib.Slepian.shellWeight L j l = 0 := by
        intro l hl
        have hle : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_shellCount_le L j l hle hJ2
      have hfe : (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)
          = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l hl
        exact fun h => h (hz l hl)
      rw [hfe]
      simp
    · have hsub : (Finset.range (L + 1)).filter (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)
          ⊆ Finset.Ico (L + 2 - 2 ^ (j + 1)) (L + 1) := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hl ⊢
        have hle : l ≤ L := Nat.lt_succ_iff.mp hl.1
        have hlt2 : L + 1 - l < 2 ^ (j + 1) :=
          sm_shellw_interior_lt L j l hle hJ hl.2
        omega
      have hIco : (Finset.Ico (L + 2 - 2 ^ (j + 1)) (L + 1)).card ≤ 2 ^ (j + 1) := by
        simp only [Nat.card_Ico]
        have hgen : ∀ (a b : ℕ), (b + 1) - (b + 2 - a) ≤ a := by omega
        exact hgen _ L
      exact le_trans (Finset.card_le_card hsub) hIco

theorem sm_sum_bound {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℝ) (N : ℕ) (s : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hzero : ∀ l ∈ s, ¬ P l → F l = 0) (hb : ∀ l ∈ s, P l → F l ≤ C)
    (hcard : (s.filter P).card ≤ N) : (∑ l ∈ s, F l) ≤ (N:ℝ) * C := by
  have h1 : (∑ l ∈ s, F l) = ∑ l ∈ s.filter P, F l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro l hl
    by_cases h : P l
    · rw [if_pos h]
    · rw [if_neg h, hzero l hl h]
  have h2 : (∑ l ∈ s.filter P, F l) ≤ ((s.filter P).card : ℝ) * C := by
    have hsum := Finset.sum_le_card_nsmul (s.filter P) F C
      (fun l hl => hb l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2)
    rw [nsmul_eq_mul] at hsum
    exact hsum
  have h3 : ((s.filter P).card : ℝ) * C ≤ (N:ℝ) * C :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC
  linarith

theorem sm_shellw_squares (L j : ℕ) : (∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j l) ^ 2) ≤ (2 * (L : ℝ) + 1) * (2:ℝ)^(j+1) := by
  have hC : (0:ℝ) ≤ 2 * (L : ℝ) + 1 := by positivity
  have hzero : ∀ l ∈ Finset.range (L + 1), ¬ (SphereLib.Slepian.shellWeight L j l ≠ 0) →
      (2 * (l : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j l) ^ 2 = 0 := by
    intro l hl h
    have : SphereLib.Slepian.shellWeight L j l = 0 := by
      by_contra hc; exact h hc
    rw [this]; ring
  have hb : ∀ l ∈ Finset.range (L + 1), (SphereLib.Slepian.shellWeight L j l ≠ 0) →
      (2 * (l : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j l) ^ 2 ≤ 2 * (L : ℝ) + 1 := by
    intro l hl hne
    have hle : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hbb := SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L l j hle
    have h2l : (2 * (l : ℝ) + 1) ≤ 2 * (L : ℝ) + 1 := by
      have : (l:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr hle
      linarith
    have hs : (SphereLib.Slepian.shellWeight L j l) ^ 2 ≤ 1 := by nlinarith [hbb.1, hbb.2]
    have hpos : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hpos]
  have h1 := sm_sum_bound hC
    (fun l => (2 * (l : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j l) ^ 2)
    (2 ^ (j + 1)) (Finset.range (L + 1)) (fun l => SphereLib.Slepian.shellWeight L j l ≠ 0)
    hzero hb (sm_shellw_card L j)
  have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = (2:ℝ)^(j+1) := Nat.cast_pow 2 (j + 1)
  rw [hcast] at h1
  linarith

theorem sm_zero_le_x_nat (L j l : ℕ) (hl : l ≤ L) (h : 2 ^ j ≤ L + 1 - l) :
    0 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l := by
  rw [sm_x_eq]
  have hcast : ((2 ^ j : ℕ) : ℝ) ≤ ((L + 1 - l : ℕ) : ℝ) := Nat.cast_le.mpr h
  have hpow : ((2 ^ j : ℕ) : ℝ) = (2:ℝ) ^ j := Nat.cast_pow 2 j
  have hsub : ((L + 1 - l : ℕ) : ℝ) = (L : ℝ) + 1 - (l : ℝ) := by
    rw [Nat.cast_sub (by omega : l ≤ L + 1)]
    push_cast
    ring
  have hv : (2:ℝ) ^ j ≤ (L : ℝ) + 1 - (l : ℝ) := by rw [← hpow, ← hsub]; exact hcast
  have hvpos : 0 < (L : ℝ) + 1 - (l : ℝ) := by
    have hh : ((l : ℕ) : ℝ) ≤ ((L:ℕ):ℝ) := Nat.cast_le.mpr hl
    push_cast at hh
    linarith
  have hW : 0 < (2:ℝ) ^ j := by positivity
  have hle : 1 ≤ ((L : ℝ) + 1 - (l : ℝ)) / (2:ℝ) ^ j := by
    rw [le_div_iff₀ hW]
    nlinarith
  have hmono : (0:ℝ) ≤ Real.logb 2 (((L : ℝ) + 1 - (l : ℝ)) / (2:ℝ) ^ j) := by
    have h1 : Real.logb 2 (1:ℝ) ≤ Real.logb 2 (((L : ℝ) + 1 - (l : ℝ)) / (2:ℝ) ^ j) :=
      (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1)
        (div_pos hvpos hW)).mpr hle
    rw [Real.logb_one] at h1
    exact h1
  exact hmono

theorem sm_shellw_L_zero (L j : ℕ) (hj : 1 ≤ j) : SphereLib.Slepian.shellWeight L j L = 0 := by
  have hp : (2:ℕ) ≤ 2 ^ j := by
    have h : (2:ℕ) ^ 1 ≤ 2 ^ j := pow_le_pow_right' (by norm_num : (1:ℕ) ≤ 2) hj
    simpa using h
  have h : 2 * (L + 1 - L) ≤ 2 ^ j := by
    have e : L + 1 - L = 1 := by omega
    rw [e]
    omega
  exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_x_le_neg L j L le_rfl
    (sm_x_le_neg_nat L j L le_rfl h)

theorem sm_shellw_diff_card (L j : ℕ) : ((Finset.range L).filter
    (fun l => SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l ≠ 0)).card
    ≤ 2 ^ (j + 2) := by
  have hsub0 : ∀ (a : ℕ), a ≤ 2 ^ (j + 2) → (Finset.range L).filter
      (fun l => SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l ≠ 0)
      ⊆ Finset.Ico (L + 1 - a) L → ((Finset.range L).filter
      (fun l => SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l ≠ 0)).card
      ≤ 2 ^ (j + 2) := by
    intro a hle2 hs
    have h1 : (Finset.Ico (L + 1 - a) L).card ≤ a := by
      simp only [Nat.card_Ico]
      omega
    have h2 := Finset.card_le_card hs
    omega
  by_cases hJ : j + 1 = SphereLib.Slepian.shellCount L
  · apply hsub0 (2 ^ j) (pow_le_pow_right' (by norm_num : (1:ℕ) ≤ 2) (by omega : j ≤ j + 2))
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl
    have hlt : l < L := hl.1
    have hne : SphereLib.Slepian.shellWeight L j (l + 1)
        - SphereLib.Slepian.shellWeight L j l ≠ 0 := hl.2
    refine Finset.mem_Ico.2 ⟨?_, hlt⟩
    by_contra hc
    have hc' : l < L + 1 - 2 ^ j := Nat.not_le.mp hc
    have hx2 : 0 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j (l + 1) := by
      apply sm_zero_le_x_nat L j (l + 1) (Nat.succ_le_of_lt hlt)
      omega
    have hx1 : 0 ≤ SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L j l :=
      le_trans hx2 (sm_x_mono L j l hlt)
    have hz1 : SphereLib.Slepian.shellWeight L j (l + 1) = 1 :=
      sm_shellw_last_eq_one L j (l + 1) (Nat.succ_le_of_lt hlt) hJ hx2
    have hz2 : SphereLib.Slepian.shellWeight L j l = 1 :=
      sm_shellw_last_eq_one L j l (le_of_lt hlt) hJ hx1
    exact hne (by simp [hz1, hz2])
  · by_cases hJ2 : SphereLib.Slepian.shellCount L ≤ j
    · have hz : ∀ l ≤ L, SphereLib.Slepian.shellWeight L j l = 0 := fun l hl =>
        SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_shellCount_le L j l hl hJ2
      have hfe : (Finset.range L).filter
          (fun l => SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l ≠ 0)
          = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro l hl
        have hlt : l < L := Finset.mem_range.mp hl
        have e1 : SphereLib.Slepian.shellWeight L j (l + 1) = 0 :=
          hz (l + 1) (Nat.succ_le_of_lt hlt)
        have e2 : SphereLib.Slepian.shellWeight L j l = 0 := hz l (le_of_lt hlt)
        intro hc
        rw [e1, e2] at hc
        exact hc (by ring)
      rw [hfe]
      simp
    · apply hsub0 (2 ^ (j + 1))
        (pow_le_pow_right' (by norm_num : (1:ℕ) ≤ 2) (by omega : j + 1 ≤ j + 2))
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      have hlt : l < L := hl.1
      have hne : SphereLib.Slepian.shellWeight L j (l + 1)
          - SphereLib.Slepian.shellWeight L j l ≠ 0 := hl.2
      refine Finset.mem_Ico.2 ⟨?_, hlt⟩
      by_contra hc
      have hc' : l < L + 1 - 2 ^ (j + 1) := Nat.not_le.mp hc
      have h1 : L + 1 - l < 2 ^ (j + 1) ∨ L + 1 - (l + 1) < 2 ^ (j + 1) := by
        by_cases h : SphereLib.Slepian.shellWeight L j l = 0
        · exact Or.inr (sm_shellw_interior_lt L j (l + 1) (Nat.succ_le_of_lt hlt) hJ (by
            intro hc2
            rw [hc2, h] at hne
            exact hne (by ring)))
        · exact Or.inl (sm_shellw_interior_lt L j l (le_of_lt hlt) hJ h)
      omega

theorem sm_shellw_diffsq (M : ℝ) (hM : 0 < M)
    (hlip : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ M * |a - b|)
    (L j : ℕ) : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      ≤ ((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) := by
  set D : ℕ → ℝ := fun l => SphereLib.Slepian.shellWeight L j (l + 1)
      - SphereLib.Slepian.shellWeight L j l with hD
  have hC : (0:ℝ) ≤ ((L : ℝ) + 1) * (6 * M / (2:ℝ) ^ j) ^ 2 := by positivity
  have hzero : ∀ l ∈ Finset.range L, ¬ (D l ≠ 0) → ((l : ℝ) + 1) * D l ^ 2 = 0 := by
    intro l hl h
    have : D l = 0 := by by_contra hc; exact h hc
    rw [this]; ring
  have hb : ∀ l ∈ Finset.range L, (D l ≠ 0) →
      ((l : ℝ) + 1) * D l ^ 2 ≤ ((L : ℝ) + 1) * (6 * M / (2:ℝ) ^ j) ^ 2 := by
    intro l hl hne
    have hlt : l < L := Finset.mem_range.mp hl
    have hld : ((l : ℝ) + 1) ≤ (L : ℝ) + 1 := by
      have : (l:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
      linarith
    have hdl : |D l| ≤ 6 * M / (2:ℝ) ^ j := by
      show |SphereLib.Slepian.shellWeight L j (l + 1)
          - SphereLib.Slepian.shellWeight L j l| ≤ 6 * M / (2:ℝ) ^ j
      exact sm_shellw_diff M hM hlip L j l hlt
    have hsq : D l ^ 2 ≤ (6 * M / (2:ℝ) ^ j) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by positivity : (0:ℝ) ≤ 6 * M / (2:ℝ) ^ j)]
      exact hdl
    have hD0 : 0 ≤ D l ^ 2 := sq_nonneg _
    have h1 : ((l : ℝ) + 1) * D l ^ 2 ≤ ((L : ℝ) + 1) * D l ^ 2 :=
      mul_le_mul_of_nonneg_right hld hD0
    have h2 : ((L : ℝ) + 1) * D l ^ 2 ≤ ((L : ℝ) + 1) * (6 * M / (2:ℝ) ^ j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact le_trans h1 h2
  have h1 := sm_sum_bound hC (fun l => ((l : ℝ) + 1) * D l ^ 2) (2 ^ (j + 2))
    (Finset.range L) (fun l => D l ≠ 0) hzero hb (sm_shellw_diff_card L j)
  have hcast : ((2 ^ (j + 2) : ℕ) : ℝ) = (2:ℝ) ^ (j + 2) := Nat.cast_pow 2 (j + 2)
  rw [hcast] at h1
  have hsq : ((2:ℝ) ^ j) ^ 2 = (4:ℝ) ^ j := by
    have h2 : ((2:ℝ) ^ 2) = (4:ℝ) := by norm_num
    have e1 : ((2:ℝ) ^ j) ^ 2 = (2:ℝ) ^ (j * 2) := (pow_mul (2:ℝ) j 2).symm
    have e2 : (2:ℝ) ^ (j * 2) = (2:ℝ) ^ (2 * j) := by ring_nf
    have e3 : (2:ℝ) ^ (2 * j) = ((2:ℝ) ^ 2) ^ j := pow_mul (2:ℝ) 2 j
    rw [e1, e2, e3, h2]
  have heq1 : (6 * M / (2:ℝ) ^ j) ^ 2 = 36 * M ^ 2 / (4:ℝ) ^ j := by
    rw [div_pow, mul_pow, hsq]
    norm_num
  have heq : (2:ℝ) ^ (j + 2) * (((L : ℝ) + 1) * (6 * M / (2:ℝ) ^ j) ^ 2)
      = ((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) := by
    rw [heq1]
    have h4 : (4:ℝ) ^ j ≠ 0 := by positivity
    field_simp [h4] <;> ring
  have h1' : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) * D l ^ 2)
      ≤ (2:ℝ) ^ (j + 2) * (((L : ℝ) + 1) * (6 * M / (2:ℝ) ^ j) ^ 2) := h1
  rw [heq] at h1'
  change (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) ≤ _
  exact h1'

theorem sm_cmg_eq (L j l : ℕ) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L (SphereLib.Slepian.shellWeight L j) l
      = SphereLib.Slepian.shellWeight L j l := by
  by_cases h : l ≤ L
  · show (if l ≤ L then SphereLib.Slepian.shellWeight L j l else 0)
      = SphereLib.Slepian.shellWeight L j l
    rw [if_pos h]
  · have hlt : L < l := Nat.not_le.mp h
    show (if l ≤ L then SphereLib.Slepian.shellWeight L j l else 0)
      = SphereLib.Slepian.shellWeight L j l
    rw [if_neg h, SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l hlt]

theorem sm_E1_eq (L j : ℕ) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j)
      = ((∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j L) ^ 2) / (4 * Real.pi) := by
  have hz : SphereLib.Slepian.shellWeight L j (L + 1) = 0 :=
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j (L + 1) (by omega)
  show (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) *
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L (SphereLib.Slepian.shellWeight L j) (l + 1)
        - SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L (SphereLib.Slepian.shellWeight L j) l) ^ 2)
      / (4 * Real.pi) = _
  have hsplit : (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) *
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L (SphereLib.Slepian.shellWeight L j) (l + 1)
        - SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmg L (SphereLib.Slepian.shellWeight L j) l) ^ 2)
      = (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        + ((L : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (L + 1) - SphereLib.Slepian.shellWeight L j L) ^ 2 := by
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro l hl
      rw [sm_cmg_eq, sm_cmg_eq]
    · rw [sm_cmg_eq, sm_cmg_eq]
  rw [hsplit, hz]
  ring

theorem sm_E0_le (L j : ℕ) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L (SphereLib.Slepian.shellWeight L j)
      ≤ ((2 * (L : ℝ) + 1) * (2:ℝ) ^ (j + 1)) / (4 * Real.pi) := by
  show (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j l) ^ 2) / (4 * Real.pi) ≤ _
  exact div_le_div_of_nonneg_right (sm_shellw_squares L j) (by positivity)

theorem sm_prod_le (M : ℝ) (hM : 0 < M)
    (hlip : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ M * |a - b|)
    (L j : ℕ) :
    SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L (SphereLib.Slepian.shellWeight L j) *
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j)
      ≤ ((864 * M ^ 2 + 6) / (16 * Real.pi ^ 2)) * ((L : ℝ) + 1) ^ 2 := by
  have hA : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j l) ^ 2) ≤ (2 * (L : ℝ) + 1) * (2:ℝ) ^ (j + 1) :=
    sm_shellw_squares L j
  have hB : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      ≤ ((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) :=
    sm_shellw_diffsq M hM hlip L j
  have hbnd : (SphereLib.Slepian.shellWeight L j L) ^ 2 ≤ 1 := by
    have h := SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L L j le_rfl
    nlinarith [h.1, h.2]
  have hA0 : (0:ℝ) ≤ (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j l) ^ 2) := by positivity
  have hB0 : (0:ℝ) ≤ (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
    positivity
  have hmain : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j l) ^ 2) *
      ((∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j L) ^ 2)
      ≤ (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have hA1 : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L 0 l) ^ 2) ≤ 2 * (2 * (L : ℝ) + 1) := by
        have := hA
        rw [show (2:ℝ) ^ (0 + 1) = 2 from by norm_num] at this
        linarith
      have hB1 : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L 0 (l + 1) - SphereLib.Slepian.shellWeight L 0 l) ^ 2)
          ≤ ((L : ℝ) + 1) * (144 * M ^ 2) := by
        have := hB
        rw [show (2:ℝ) ^ (0 + 2) = 4 from by norm_num,
            show (4:ℝ) ^ (0:ℕ) = 1 from by norm_num] at this
        nlinarith
      have hsum : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L 0 (l + 1) - SphereLib.Slepian.shellWeight L 0 l) ^ 2)
          + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L 0 L) ^ 2
          ≤ ((L : ℝ) + 1) * (144 * M ^ 2 + 1) := by
        have h1 : ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L 0 L) ^ 2
            ≤ ((L : ℝ) + 1) * 1 :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
        nlinarith [hB1]
      have hprod1 : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L 0 l) ^ 2) *
          ((∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
              (SphereLib.Slepian.shellWeight L 0 (l + 1) - SphereLib.Slepian.shellWeight L 0 l) ^ 2)
            + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L 0 L) ^ 2)
          ≤ (2 * (2 * (L : ℝ) + 1)) * (((L : ℝ) + 1) * (144 * M ^ 2 + 1)) :=
        mul_le_mul hA1 hsum (by positivity) (by positivity)
      have huv : (2 * (L : ℝ) + 1) * ((L : ℝ) + 1) ≤ 3 * ((L : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((L : ℝ) + 1), sq_nonneg (L : ℝ)]
      have hcalc : (2 * (2 * (L : ℝ) + 1)) * (((L : ℝ) + 1) * (144 * M ^ 2 + 1))
          = (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 * (((2 * (L : ℝ) + 1) * ((L : ℝ) + 1))
              / (3 * ((L : ℝ) + 1) ^ 2)) := by
        have h3 : (0:ℝ) < 3 * ((L : ℝ) + 1) ^ 2 := by positivity
        field_simp [h3]
        ring
      have hfrac : ((2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) / (3 * ((L : ℝ) + 1) ^ 2) ≤ 1 := by
        have h3 : (0:ℝ) < 3 * ((L : ℝ) + 1) ^ 2 := by positivity
        rw [div_le_one h3]
        exact huv
      have hfin : (2 * (2 * (L : ℝ) + 1)) * (((L : ℝ) + 1) * (144 * M ^ 2 + 1))
          ≤ (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 := by
        rw [hcalc]
        have hle : (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 *
            (((2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) / (3 * ((L : ℝ) + 1) ^ 2))
            ≤ (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        nlinarith [hle]
      exact le_trans hprod1 hfin
    · have hLz : SphereLib.Slepian.shellWeight L j L = 0 :=
        sm_shellw_L_zero L j hj
      have hsum : (∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
          + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j L) ^ 2
          ≤ ((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) := by
        rw [hLz]
        nlinarith [hB]
      have hscal : (2:ℝ) ^ (j + 1) * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j) = 8 := by
        have h4 : (4:ℝ) ^ j ≠ 0 := by positivity
        have e1 : (2:ℝ) ^ (j + 1) * (2:ℝ) ^ (j + 2) = (2:ℝ) ^ (2 * j + 3) := by
          rw [← pow_add]
          congr 1
          ring
        have e2 : (2:ℝ) ^ (2 * j + 3) = 8 * (4:ℝ) ^ j := by
          rw [pow_add, pow_mul, show (2:ℝ) ^ 2 = (4:ℝ) from by norm_num,
            show (2:ℝ) ^ 3 = (8:ℝ) from by norm_num]
          ring
        field_simp [h4]
        rw [e1, e2]
        ring
      have hprod1 : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
            (SphereLib.Slepian.shellWeight L j l) ^ 2) *
          ((∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
              (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
            + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j L) ^ 2)
          ≤ ((2 * (L : ℝ) + 1) * (2:ℝ) ^ (j + 1)) *
            (((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j))) :=
        mul_le_mul hA hsum (by positivity) (by positivity)
      have hcalc : ((2 * (L : ℝ) + 1) * (2:ℝ) ^ (j + 1)) *
          (((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)))
          = 288 * M ^ 2 * ((2 * (L : ℝ) + 1) * ((L : ℝ) + 1)) := by
        have e1 : ((2 * (L : ℝ) + 1) * (2:ℝ) ^ (j + 1)) *
            (((L : ℝ) + 1) * (36 * M ^ 2 * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)))
            = 36 * M ^ 2 * (2 * (L : ℝ) + 1) * ((L : ℝ) + 1) *
              ((2:ℝ) ^ (j + 1) * ((2:ℝ) ^ (j + 2) / (4:ℝ) ^ j)) := by ring
        rw [e1, hscal]
        ring
      have huv : (2 * (L : ℝ) + 1) * ((L : ℝ) + 1) ≤ 3 * ((L : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((L : ℝ) + 1), sq_nonneg (L : ℝ)]
      have hfin : 288 * M ^ 2 * ((2 * (L : ℝ) + 1) * ((L : ℝ) + 1))
          ≤ (864 * M ^ 2 + 6) * ((L : ℝ) + 1) ^ 2 := by
        have hM2 : 0 ≤ M ^ 2 := sq_nonneg _
        nlinarith [huv, sq_nonneg ((L : ℝ) + 1)]
      exact le_trans (le_trans hprod1 (le_of_eq hcalc)) hfin
  have hE1 : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j)
      = ((∑ l ∈ Finset.range L, ((l : ℝ) + 1) *
          (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        + ((L : ℝ) + 1) * (SphereLib.Slepian.shellWeight L j L) ^ 2) / (4 * Real.pi) :=
    sm_E1_eq L j
  have hE0 : SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L (SphereLib.Slepian.shellWeight L j)
      = (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
        (SphereLib.Slepian.shellWeight L j l) ^ 2) / (4 * Real.pi) := rfl
  rw [hE0, hE1]
  rw [div_mul_div_comm]
  have hpi : (4 * Real.pi) * (4 * Real.pi) = 16 * Real.pi ^ 2 := by ring
  rw [hpi]
  have hden : (0:ℝ) < 16 * Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div]
  rw [div_le_div_iff_of_pos_right hden]
  exact hmain

theorem main : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    (SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Slepian.regionGram Ω L).trace.re
      ≤ C * P * ((L : ℝ) + 1) := by
  obtain ⟨M, hMpos, hMlip⟩ := sm_lipschitz
  set K : ℝ := (864 * M ^ 2 + 6) / (16 * Real.pi ^ 2) with hKeq
  refine ⟨Real.sqrt 2 * Real.sqrt K, ?_⟩
  intro Ω P L j hΩ hP hcb
  have hcm := SphereLib.Internal.Crossing.CrossingWeightedMassBound.main Ω P L
    (SphereLib.Slepian.shellWeight L j) hΩ hP hcb
  have hprod := sm_prod_le M hMpos hMlip L j
  have hKpos : 0 ≤ K := by
    rw [hKeq]
    positivity
  have hEpos : 0 ≤ SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L
        (SphereLib.Slepian.shellWeight L j) *
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j) :=
    mul_nonneg (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0_nonneg L _)
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1_nonneg L _)
  have hsqrt : Real.sqrt (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L
        (SphereLib.Slepian.shellWeight L j) *
      SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j))
      ≤ Real.sqrt K * ((L : ℝ) + 1) := by
    have h1 := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul hKpos, Real.sqrt_sq (by positivity : (0:ℝ) ≤ (L : ℝ) + 1)] at h1
    exact h1
  have hfin : Real.sqrt 2 * P * Real.sqrt
      (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE1 L (SphereLib.Slepian.shellWeight L j))
      ≤ (Real.sqrt 2 * Real.sqrt K) * P * ((L : ℝ) + 1) := by
    have hP0 : 0 ≤ Real.sqrt 2 * P := by positivity
    have h2 := mul_le_mul_of_nonneg_left hsqrt hP0
    have e1 : Real.sqrt 2 * P * (Real.sqrt K * ((L : ℝ) + 1))
        = (Real.sqrt 2 * Real.sqrt K) * P * ((L : ℝ) + 1) := by ring
    rw [e1] at h2
    exact h2
  exact le_trans hcm hfin


end SphereLib.Internal.Crossing.ShellMomentMassBound
