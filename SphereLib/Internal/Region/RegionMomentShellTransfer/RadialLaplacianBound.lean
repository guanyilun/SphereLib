import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Region.TopShellTraceBound
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_lap of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RadialLaplacianBound

-- Stage A1: Real.smoothTransition derivative facts.

theorem my_st_deriv_zero (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · rcases hx.lt_or_eq with hlt | heq
    · have e : (fun y : ℝ => Real.smoothTransition y) =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [Filter.EventuallyEq.deriv_eq e, deriv_const]
    · have hmin : IsLocalMin Real.smoothTransition x := by
        rw [heq]
        exact Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.zero]
          exact Real.smoothTransition.nonneg y
      exact hmin.deriv_eq_zero
  · rcases hx.lt_or_eq with hlt | heq
    · have e : (fun y : ℝ => Real.smoothTransition y) =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
        filter_upwards [Ioi_mem_nhds hlt] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [Filter.EventuallyEq.deriv_eq e, deriv_const]
    · have hmax : IsLocalMax Real.smoothTransition x := by
        rw [← heq]
        exact Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.one]
          exact Real.smoothTransition.le_one y
      exact hmax.deriv_eq_zero

theorem my_st_dd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv (deriv Real.smoothTransition) x| ≤ M := by
  have hcd3 : ContDiff ℝ (2 + 1) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd2 : ContDiff ℝ 2 (deriv Real.smoothTransition) := ContDiff.deriv' hcd3
  have hc : Continuous (deriv (deriv Real.smoothTransition)) :=
    ContDiff.continuous_deriv hd2 (by norm_num)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 2) hc.continuousOn
  refine ⟨max 0 |M₀|, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
  · rw [← Real.norm_eq_abs]
    exact (hM₀ x hx).trans (le_trans (le_abs_self M₀) (le_max_right _ _))
  · simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have he : deriv Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      rcases hx with hx | hx
      · filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy
        exact my_st_deriv_zero y (Or.inl (le_of_lt hy))
      · filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < x by linarith)] with y hy
        exact my_st_deriv_zero y (Or.inr (le_of_lt hy))
    rw [Filter.EventuallyEq.deriv_eq he, deriv_const, abs_zero]
    exact le_max_left _ _
-- Stage A2: the profile p(x) = smoothTransition(1 + log x / log 2) for x > 0, 0 else.

noncomputable def myG (x : ℝ) : ℝ := 1 + Real.log x / Real.log 2

noncomputable def myP (x : ℝ) : ℝ :=
  if 0 < x then Real.smoothTransition (myG x) else 0

theorem myP_eq (x : ℝ) (hx : 0 < x) : myP x = Real.smoothTransition (myG x) := by
  show (if 0 < x then Real.smoothTransition (myG x) else 0) = _
  rw [if_pos hx]

theorem myP_zero (x : ℝ) (hx : x ≤ 1 / 2) : myP x = 0 := by
  by_cases h : 0 < x
  · rw [myP_eq x h]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log x ≤ -(Real.log 2) := by
      have h1a : Real.log x ≤ Real.log (1 / 2) := Real.log_le_log h hx
      have h1b : Real.log (1 / 2) = -(Real.log 2) := by
        rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
        ring
      rwa [h1b] at h1a
    have h3 : Real.log x / Real.log 2 ≤ -1 := by
      rw [div_le_iff₀ h2]
      linarith
    exact Real.smoothTransition.zero_of_nonpos (by dsimp [myG]; linarith)
  · show (if 0 < x then Real.smoothTransition (myG x) else 0) = 0
    rw [if_neg h]

theorem myP_one (x : ℝ) (hx : 1 ≤ x) : myP x = 1 := by
  have h : 0 < x := by linarith
  rw [myP_eq x h]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx
  refine Real.smoothTransition.one_of_one_le ?_
  have : 0 ≤ Real.log x / Real.log 2 := div_nonneg h1 (le_of_lt h2)
  dsimp [myG]
  linarith

theorem myP_nonneg (x : ℝ) : 0 ≤ myP x := by
  by_cases h : 0 < x
  · rw [myP_eq x h]
    exact Real.smoothTransition.nonneg _
  · show (if 0 < x then Real.smoothTransition (myG x) else 0) ≥ 0
    rw [if_neg h]

theorem myP_le_one (x : ℝ) : myP x ≤ 1 := by
  by_cases h : 0 < x
  · rw [myP_eq x h]
    exact Real.smoothTransition.le_one _
  · show (if 0 < x then Real.smoothTransition (myG x) else 0) ≤ 1
    rw [if_neg h]
    norm_num

theorem myG_deriv (x : ℝ) (hx : 0 < x) : deriv myG x = (x * Real.log 2)⁻¹ := by
  have h1 : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun y : ℝ => 1 + (Real.log 2)⁻¹ * Real.log y)
      ((Real.log 2)⁻¹ * x⁻¹) x :=
    (h1.const_mul ((Real.log 2)⁻¹)).const_add 1
  have heq : (fun y : ℝ => 1 + (Real.log 2)⁻¹ * Real.log y) = myG := by
    funext y
    dsimp [myG]
    rw [div_eq_mul_inv, mul_comm]
  have key : ((Real.log 2)⁻¹ * x⁻¹) = (x * Real.log 2)⁻¹ := (mul_inv_rev x (Real.log 2)).symm
  rw [← heq]
  rw [key] at h2
  exact h2.deriv

theorem myG_diff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ myG x := by
  have h : DifferentiableAt ℝ (fun y : ℝ => 1 + (Real.log 2)⁻¹ * Real.log y) x :=
    ((Real.hasDerivAt_log hx.ne').differentiableAt.const_mul ((Real.log 2)⁻¹)).const_add 1
  have heq : (fun y : ℝ => 1 + (Real.log 2)⁻¹ * Real.log y) = myG := by
    funext y
    dsimp [myG]
    rw [div_eq_mul_inv, mul_comm]
  rw [← heq]
  exact h

theorem myG_deriv2 (x : ℝ) (hx : 0 < x) :
    deriv (fun y : ℝ => (y * Real.log 2)⁻¹) x = -((x ^ 2 * Real.log 2)⁻¹) := by
  have hbase : HasDerivAt (fun y : ℝ => y * Real.log 2) ((1 : ℝ) * Real.log 2) x :=
    (hasDerivAt_id x).mul_const (Real.log 2)
  have h1 : HasDerivAt (fun y : ℝ => (y * Real.log 2)⁻¹)
      (-((1 : ℝ) * Real.log 2) / ((x * Real.log 2) ^ 2)) x :=
    hbase.inv (by positivity : (x * Real.log 2) ≠ 0)
  rw [h1.deriv]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [show x ≠ 0 by linarith, h2]

theorem myP_deriv (x : ℝ) (hx : 0 < x) :
    deriv myP x = deriv Real.smoothTransition (myG x) * ((x * Real.log 2)⁻¹) := by
  have he : myP =ᶠ[nhds x] (fun y => Real.smoothTransition (myG y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact myP_eq y hy
  rw [Filter.EventuallyEq.deriv_eq he]
  have hst : DifferentiableAt ℝ Real.smoothTransition (myG x) :=
    ContDiff.differentiable (Real.smoothTransition.contDiff (n := 1)) (by norm_num) (myG x)
  have hgo : HasDerivAt myG (deriv myG x) x := DifferentiableAt.hasDerivAt (myG_diff x hx)
  have hcomp : HasDerivAt (fun y => Real.smoothTransition (myG y))
      (deriv Real.smoothTransition (myG x) * deriv myG x) x :=
    (DifferentiableAt.hasDerivAt hst).comp x hgo
  rw [HasDerivAt.deriv hcomp, myG_deriv x hx]

theorem myP_diffderiv : Differentiable ℝ (deriv myP) := by
  intro x
  by_cases hx : x ≤ 0
  · have he2 : deriv myP =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      have h1 : myP =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds (show y < 1 / 2 by linarith)] with z hz
        exact myP_zero z (le_of_lt hz)
      rw [Filter.EventuallyEq.deriv_eq h1, deriv_const]
    exact (Filter.EventuallyEq.differentiableAt_iff he2).2
      (hasDerivAt_const x (0 : ℝ)).differentiableAt
  · have hx' : 0 < x := by linarith
    have he : deriv myP =ᶠ[nhds x]
        (fun y => deriv Real.smoothTransition (myG y) * ((y * Real.log 2)⁻¹)) := by
      filter_upwards [lt_mem_nhds hx'] with y hy using myP_deriv y hy
    refine (Filter.EventuallyEq.differentiableAt_iff he).2 ?_
    have hst2 : DifferentiableAt ℝ (deriv Real.smoothTransition) (myG x) :=
      ContDiff.differentiable_deriv_two (Real.smoothTransition.contDiff (n := 2)) (myG x)
    have hA : DifferentiableAt ℝ
        (fun y => deriv Real.smoothTransition (myG y)) x := by
      have h1 : (fun y => deriv Real.smoothTransition (myG y))
          = deriv Real.smoothTransition ∘ myG := rfl
      rw [h1]
      exact DifferentiableAt.comp x hst2 (myG_diff x hx')
    have hB : DifferentiableAt ℝ (fun y : ℝ => (y * Real.log 2)⁻¹) x :=
      (hasDerivAt_id x).mul_const (Real.log 2) |>.inv
        (by positivity : x * Real.log 2 ≠ 0) |>.differentiableAt
    exact DifferentiableAt.mul hA hB

theorem myP_deriv2 (x : ℝ) (hx : 0 < x) :
    deriv (deriv myP) x =
      deriv (deriv Real.smoothTransition) (myG x) * ((x * Real.log 2)⁻¹) ^ 2
        - deriv Real.smoothTransition (myG x) * ((x ^ 2 * Real.log 2)⁻¹) := by
  have hg : DifferentiableAt ℝ myG x := myG_diff x hx
  have hst2 : DifferentiableAt ℝ (deriv Real.smoothTransition) (myG x) :=
    ContDiff.differentiable_deriv_two (Real.smoothTransition.contDiff (n := 2)) (myG x)
  have he : deriv myP =ᶠ[nhds x]
      (fun y => deriv Real.smoothTransition (myG y) * ((y * Real.log 2)⁻¹)) := by
    filter_upwards [lt_mem_nhds hx] with y hy using myP_deriv y hy
  rw [Filter.EventuallyEq.deriv_eq he]
  have hA : DifferentiableAt ℝ
      (fun y => deriv Real.smoothTransition (myG y)) x := by
    have h1 : (fun y => deriv Real.smoothTransition (myG y))
        = deriv Real.smoothTransition ∘ myG := rfl
    rw [h1]
    exact DifferentiableAt.comp x hst2 hg
  have hB : DifferentiableAt ℝ (fun y : ℝ => (y * Real.log 2)⁻¹) x :=
    (hasDerivAt_id x).mul_const (Real.log 2) |>.inv
      (by positivity : x * Real.log 2 ≠ 0) |>.differentiableAt
  have hprod : deriv (fun y => deriv Real.smoothTransition (myG y) * ((y * Real.log 2)⁻¹)) x
      = deriv (fun y => deriv Real.smoothTransition (myG y)) x * ((x * Real.log 2)⁻¹)
        + deriv Real.smoothTransition (myG x) * deriv (fun y : ℝ => (y * Real.log 2)⁻¹) x :=
    deriv_mul hA hB
  rw [hprod]
  have hchain : deriv (fun y => deriv Real.smoothTransition (myG y)) x
      = deriv (deriv Real.smoothTransition) (myG x) * deriv myG x := by
    have h1 : (fun y => deriv Real.smoothTransition (myG y))
        = deriv Real.smoothTransition ∘ myG := rfl
    rw [h1]
    have h2 : HasDerivAt (fun y => deriv Real.smoothTransition (myG y))
        (deriv (deriv Real.smoothTransition) (myG x) * deriv myG x) x :=
      (DifferentiableAt.hasDerivAt hst2).comp x (DifferentiableAt.hasDerivAt hg)
    exact HasDerivAt.deriv h2
  rw [hchain, myG_deriv x hx, myG_deriv2 x hx]
  ring
-- Stage B: telescoping identity for the sum of the two top shell weights.
-- J := shellCount L ≥ 2:  shellWeight L (J-2) l + shellWeight L (J-1) l = myP((L+1-l)/2^(J-2)).

theorem myP_eq_st (z : ℝ) (hz : 0 < z) :
    myP z = Real.smoothTransition (1 + Real.logb 2 z) := by
  rw [myP_eq z hz]
  dsimp [myG]
  rfl

theorem top_shX_succ (L l : ℕ) (hl : l ≤ L) (hJ : 2 ≤ SphereLib.Slepian.shellCount L) :
    SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (SphereLib.Slepian.shellCount L - 1) l
      = SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (SphereLib.Slepian.shellCount L - 2) l - 1 := by
  have h1 : SphereLib.Slepian.shellCount L - 1 = (SphereLib.Slepian.shellCount L - 2) + 1 := by
    omega
  have h2 : (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 1)
      = 2 * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
    rw [h1, pow_succ]
    ring
  rw [SphereLib.Internal.Crossing.ShellMomentMassBound.sm_x_eq,
    SphereLib.Internal.Crossing.ShellMomentMassBound.sm_x_eq, h2]
  have h3 : (0:ℝ) < (L : ℝ) + 1 - l := by
    have h3a : l < L + 1 := by omega
    have h3b : (l:ℝ) < (L:ℝ) + 1 := by exact_mod_cast h3a
    linarith
  have hpow : (0:ℝ) < 2 ^ (SphereLib.Slepian.shellCount L - 2) := by positivity
  have hpos : (0:ℝ) < ((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
    positivity
  have h4 : ((L : ℝ) + 1 - l) / (2 * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2))
      = (((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) / 2 := by
    field_simp
  rw [h4]
  rw [Real.logb_div hpos.ne' (by norm_num : (2:ℝ) ≠ 0),
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]

theorem top_sum_eq (L l : ℕ) (hJ : 2 ≤ SphereLib.Slepian.shellCount L) :
    SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
      + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l
      = myP (((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) := by
  by_cases hn : L < l
  · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L
        (SphereLib.Slepian.shellCount L - 2) l hn,
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L
        (SphereLib.Slepian.shellCount L - 1) l hn,
      zero_add]
    have hle : ((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) ≤ 0 := by
      have h1 : (l:ℝ) ≥ (L:ℝ) + 1 := by
        have h1a : L + 1 ≤ l := by omega
        exact_mod_cast h1a
      have h2 : (L : ℝ) + 1 - l ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg h2 (by positivity)
    exact (myP_zero _ (le_trans hle (by norm_num : (0:ℝ) ≤ 1 / 2))).symm
  · have hln : l ≤ L := by omega
    have hk1 : SphereLib.Slepian.shellCount L - 1 + 1 = SphereLib.Slepian.shellCount L := by omega
    have hk2 : ¬ (SphereLib.Slepian.shellCount L - 2 + 1 = SphereLib.Slepian.shellCount L) := by
      omega
    have hk3 : ¬ (SphereLib.Slepian.shellCount L ≤ SphereLib.Slepian.shellCount L - 2) := by
      omega
    rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L
          (SphereLib.Slepian.shellCount L - 2) l hln,
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_eq L
          (SphereLib.Slepian.shellCount L - 1) l hln]
    rw [if_neg hk2, if_neg hk3, if_pos hk1]
    have hpos : (0:ℝ) < ((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
      have h1 : (0:ℝ) < (L : ℝ) + 1 - l := by
        have h1a : l < L + 1 := by omega
        have h1b : (l:ℝ) < (L:ℝ) + 1 := by exact_mod_cast h1a
        linarith
      positivity
    have hmain : Real.smoothTransition
        (1 + SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (SphereLib.Slepian.shellCount L - 1) l)
        = Real.smoothTransition
            (SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (SphereLib.Slepian.shellCount L - 2) l) := by
      rw [top_shX_succ L l hln hJ]
      ring_nf
    rw [hmain]
    rw [myP_eq_st _ hpos]
    have heq : Real.logb 2 (((L : ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2))
        = SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shX L (SphereLib.Slepian.shellCount L - 2) l :=
      (SphereLib.Internal.Crossing.ShellMomentMassBound.sm_x_eq L
        (SphereLib.Slepian.shellCount L - 2) l).symm
    rw [← heq]
    ring
-- Stage C: derivative bounds and mean-value estimates for myP.

theorem myP_diff : Differentiable ℝ myP := by
  intro x
  by_cases hx : x ≤ 0
  · have he : myP =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      exact myP_zero y (le_of_lt hy)
    exact (Filter.EventuallyEq.differentiableAt_iff he).2
      (hasDerivAt_const x (0 : ℝ)).differentiableAt
  · have hx' : 0 < x := by linarith
    have he : myP =ᶠ[nhds x] (fun y => Real.smoothTransition (myG y)) := by
      filter_upwards [lt_mem_nhds hx'] with y hy
      exact myP_eq y hy
    refine (Filter.EventuallyEq.differentiableAt_iff he).2 ?_
    have hst : DifferentiableAt ℝ Real.smoothTransition (myG x) :=
      ContDiff.differentiable (Real.smoothTransition.contDiff (n := 1)) (by norm_num) (myG x)
    exact DifferentiableAt.comp x hst (myG_diff x hx')

theorem my_st_dd_zero (y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) :
    deriv (deriv Real.smoothTransition) y = 0 := by
  have hd2 : Differentiable ℝ (deriv Real.smoothTransition) :=
    ContDiff.differentiable_deriv_two (Real.smoothTransition.contDiff (n := 2))
  have hnn : ∀ z : ℝ, 0 ≤ deriv Real.smoothTransition z := by
    intro z
    have hmono : Monotone Real.smoothTransition := Real.smoothTransition.monotone
    exact Monotone.deriv_nonneg hmono
  have hkey : IsLocalMin (deriv Real.smoothTransition) y →
      deriv (deriv Real.smoothTransition) y = 0 := fun hmin => hmin.deriv_eq_zero
  rcases hy with hy | hy
  · rcases hy.lt_or_eq with hlt | heq
    · have he : deriv Real.smoothTransition =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        exact my_st_deriv_zero z (Or.inl (le_of_lt hz))
      rw [Filter.EventuallyEq.deriv_eq he, deriv_const]
    · have hval : deriv Real.smoothTransition y = 0 := my_st_deriv_zero y (Or.inl hy)
      refine hkey ?_
      refine Filter.Eventually.of_forall ?_
      intro z
      rw [hval]
      exact hnn z
  · rcases hy.lt_or_eq with hlt | heq
    · have he : deriv Real.smoothTransition =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hlt] with z hz
        exact my_st_deriv_zero z (Or.inr (le_of_lt hz))
      rw [Filter.EventuallyEq.deriv_eq he, deriv_const]
    · have hval : deriv Real.smoothTransition y = 0 := my_st_deriv_zero y (Or.inr hy)
      refine hkey ?_
      refine Filter.Eventually.of_forall ?_
      intro z
      rw [hval]
      exact hnn z

theorem myP_d1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv myP x| ≤ M := by
  refine ⟨20 / Real.log 2, by positivity, ?_⟩
  intro x
  by_cases hx : x ≤ 0
  · have he : myP =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      exact myP_zero y (le_of_lt hy)
    rw [Filter.EventuallyEq.deriv_eq he, deriv_const, abs_zero]
    positivity
  · have hx' : 0 < x := by linarith
    rw [myP_deriv x hx', abs_mul]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h12 : x ≤ 1 / 2
    · have hg : myG x ≤ 0 := by
        have h1 : Real.log x ≤ -(Real.log 2) := by
          have h1a : Real.log x ≤ Real.log (1 / 2) := Real.log_le_log hx' h12
          have h1b : Real.log (1 / 2) = -(Real.log 2) := by
            rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
            ring
          rwa [h1b] at h1a
        have h2 : Real.log x / Real.log 2 ≤ -1 := by
          rw [div_le_iff₀ hlog]
          linarith
        dsimp [myG]
        linarith
      rw [my_st_deriv_zero (myG x) (Or.inl hg), abs_zero, zero_mul]
      positivity
    · by_cases h1 : 1 ≤ x
      · have hg : (1:ℝ) ≤ myG x := by
          have h2 : 0 ≤ Real.log x := Real.log_nonneg h1
          have h3 : 0 ≤ Real.log x / Real.log 2 := div_nonneg h2 (le_of_lt hlog)
          dsimp [myG]
          linarith
        rw [my_st_deriv_zero (myG x) (Or.inr hg), abs_zero, zero_mul]
        positivity
      · have hx12 : 1 / 2 < x := by linarith
        have hst : |deriv Real.smoothTransition (myG x)| ≤ 10 :=
          SphereLib.Internal.Region.TopShellTraceBound.p466_st_deriv_le (myG x)
        have hinv : |((x * Real.log 2)⁻¹)| ≤ 2 / Real.log 2 := by
          rw [abs_of_pos (inv_pos.mpr (mul_pos hx' hlog))]
          have hle : (Real.log 2) / 2 ≤ x * Real.log 2 := by nlinarith
          have h1 : ((x * Real.log 2)⁻¹) ≤ ((Real.log 2) / 2)⁻¹ :=
            inv_anti₀ (by positivity) hle
          have h2 : (((Real.log 2) / 2)⁻¹) = 2 / Real.log 2 := by
            field_simp
          rw [h2] at h1
          exact h1
        calc
          |deriv Real.smoothTransition (myG x)| * |((x * Real.log 2)⁻¹)|
              ≤ 10 * (2 / Real.log 2) := mul_le_mul hst hinv (abs_nonneg _) (by norm_num)
          _ = 20 / Real.log 2 := by ring

theorem myP_d2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv (deriv myP) x| ≤ M := by
  obtain ⟨M0, hM0, hdd⟩ := my_st_dd
  refine ⟨4 * M0 / (Real.log 2) ^ 2 + 40 / Real.log 2, by positivity, ?_⟩
  intro x
  by_cases hx : x ≤ 0
  · have he : myP =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      exact myP_zero y (le_of_lt hy)
    have he2 : deriv myP =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (show x < 1 / 2 by linarith)] with y hy
      have h1 : myP =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds (show y < 1 / 2 by linarith)] with z hz
        exact myP_zero z (le_of_lt hz)
      rw [Filter.EventuallyEq.deriv_eq h1, deriv_const]
    rw [Filter.EventuallyEq.deriv_eq he2, deriv_const, abs_zero]
    positivity
  · have hx' : 0 < x := by linarith
    rw [myP_deriv2 x hx']
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsub := abs_sub
      (deriv (deriv Real.smoothTransition) (myG x) * ((x * Real.log 2)⁻¹) ^ 2)
      (deriv Real.smoothTransition (myG x) * ((x ^ 2 * Real.log 2)⁻¹))
    refine le_trans hsub ?_
    by_cases h12 : x ≤ 1 / 2
    · have hg : myG x ≤ 0 := by
        have h1 : Real.log x ≤ -(Real.log 2) := by
          have h1a : Real.log x ≤ Real.log (1 / 2) := Real.log_le_log hx' h12
          have h1b : Real.log (1 / 2) = -(Real.log 2) := by
            rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
            ring
          rwa [h1b] at h1a
        have h2 : Real.log x / Real.log 2 ≤ -1 := by
          rw [div_le_iff₀ hlog]
          linarith
        dsimp [myG]
        linarith
      rw [my_st_dd_zero (myG x) (Or.inl hg), my_st_deriv_zero (myG x) (Or.inl hg),
        zero_mul, zero_mul, abs_zero, add_zero]
      positivity
    · by_cases h1 : 1 ≤ x
      · have hg : (1:ℝ) ≤ myG x := by
          have h2 : 0 ≤ Real.log x := Real.log_nonneg h1
          have h3 : 0 ≤ Real.log x / Real.log 2 := div_nonneg h2 (le_of_lt hlog)
          dsimp [myG]
          linarith
        rw [my_st_dd_zero (myG x) (Or.inr hg), my_st_deriv_zero (myG x) (Or.inr hg),
          zero_mul, zero_mul, abs_zero, add_zero]
        positivity
      · have hx12 : 1 / 2 < x := by linarith
        have hst1 : |deriv Real.smoothTransition (myG x)| ≤ 10 :=
          SphereLib.Internal.Region.TopShellTraceBound.p466_st_deriv_le (myG x)
        have hst2 : |deriv (deriv Real.smoothTransition) (myG x)| ≤ M0 := hdd (myG x)
        have hinv : |((x * Real.log 2)⁻¹)| ≤ 2 / Real.log 2 := by
          rw [abs_of_pos (inv_pos.mpr (mul_pos hx' hlog))]
          have hle : (Real.log 2) / 2 ≤ x * Real.log 2 := by nlinarith
          have h1 : ((x * Real.log 2)⁻¹) ≤ ((Real.log 2) / 2)⁻¹ :=
            inv_anti₀ (by positivity) hle
          have h2 : (((Real.log 2) / 2)⁻¹) = 2 / Real.log 2 := by
            field_simp
          rw [h2] at h1
          exact h1
        have hinv2 : |((x * Real.log 2)⁻¹) ^ 2| ≤ (2 / Real.log 2) ^ 2 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hinv 2
        have hinv3 : |((x ^ 2 * Real.log 2)⁻¹)| ≤ 4 / Real.log 2 := by
          rw [abs_of_pos (inv_pos.mpr (mul_pos (by positivity : (0:ℝ) < x ^ 2) hlog))]
          have hle : (Real.log 2) / 4 ≤ x ^ 2 * Real.log 2 := by
            have : (1:ℝ) / 4 < x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
            nlinarith
          have h1 : ((x ^ 2 * Real.log 2)⁻¹) ≤ ((Real.log 2) / 4)⁻¹ := inv_anti₀ (by positivity) hle
          have h2 : (((Real.log 2) / 4)⁻¹) = 4 / Real.log 2 := by
            field_simp
          rw [h2] at h1
          exact h1
        have ha : |deriv (deriv Real.smoothTransition) (myG x) * ((x * Real.log 2)⁻¹) ^ 2|
            ≤ M0 * (2 / Real.log 2) ^ 2 := by
          rw [abs_mul]
          exact mul_le_mul hst2 hinv2 (abs_nonneg _) hM0
        have hb : |deriv Real.smoothTransition (myG x) * ((x ^ 2 * Real.log 2)⁻¹)|
            ≤ 10 * (4 / Real.log 2) := by
          rw [abs_mul]
          exact mul_le_mul hst1 hinv3 (abs_nonneg _) (by norm_num)
        have htot := add_le_add ha hb
        refine le_trans htot ?_
        have hle1 : M0 * (2 / Real.log 2) ^ 2 ≤ 4 * M0 / (Real.log 2) ^ 2 := by
          rw [div_pow, show (2:ℝ) ^ 2 = 4 by norm_num]
          field_simp [ne_of_gt hlog]
          nlinarith
        have hle2 : (10:ℝ) * (4 / Real.log 2) ≤ 40 / Real.log 2 := by
          rw [← mul_div_assoc]
          norm_num
        linarith

theorem mc_mvt {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc a b) hd
      (fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx) (convex_Icc a b)
      (Set.mem_Icc.mpr ⟨le_rfl, hab⟩) (Set.mem_Icc.mpr ⟨hab, le_rfl⟩)
  simp only [Real.norm_eq_abs] at h
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem mc_second_pos {p : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : Differentiable ℝ p) (hdd : Differentiable ℝ (deriv p)) (h2 : ∀ x, |deriv (deriv p) x| ≤ M)
    (s h : ℝ) (hh : 0 ≤ h) :
    |(p (s + h) - p s) - (p s - p (s - h))| ≤ M * h ^ 2 := by
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p (t + h) - p t) (deriv p (t + h) - deriv p t) t := by
    intro t
    have hc := (hd (t + h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)
    change HasDerivAt ((fun y => p (y + h)) - p) _ _
    simpa only [Function.comp_def, id_eq, one_mul, mul_one] using (hc.sub (hd t).hasDerivAt)
  have hb : ∀ x ∈ Set.Icc (s - h) s, |deriv (fun t : ℝ => p (t + h) - p t) x| ≤ M * h := by
    intro x hx
    rw [(hg x).deriv]
    have hmv := mc_mvt (a := x) (b := x + h) (by linarith) (fun y _ => hdd y) (fun y _ => h2 y)
    rwa [add_sub_cancel_left] at hmv
  have hmv : |(fun t : ℝ => p (t + h) - p t) s - (fun t : ℝ => p (t + h) - p t) (s - h)|
      ≤ (M * h) * (s - (s - h)) :=
    mc_mvt (a := s - h) (b := s) (by linarith) (fun x _ => (hg x).differentiableAt) hb
  have hkey : (fun t : ℝ => p (t + h) - p t) s - (fun t : ℝ => p (t + h) - p t) (s - h)
      = (p (s + h) - p s) - (p s - p (s - h)) := by ring
  have hst : s - (s - h) = h := by ring
  rw [hkey, hst] at hmv
  have hre : (M * h) * h = M * h ^ 2 := by rw [pow_two, ← mul_assoc]
  rwa [hre] at hmv

theorem mc_second {p : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd : Differentiable ℝ p) (hdd : Differentiable ℝ (deriv p)) (h2 : ∀ x, |deriv (deriv p) x| ≤ M)
    (s h : ℝ) :
    |(p (s + h) - p s) - (p s - p (s - h))| ≤ M * h ^ 2 := by
  by_cases hh : 0 ≤ h
  · exact mc_second_pos hM hd hdd h2 s h hh
  · have h2' : (p (s + h) - p s) - (p s - p (s - h))
        = (p (s + (-h)) - p s) - (p s - p (s - (-h))) := by ring
    have h3 := mc_second_pos hM hd hdd h2 s (-h) (by linarith)
    rw [← h2'] at h3
    rwa [neg_sq] at h3

theorem gp1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ s h : ℝ, 0 ≤ h → |myP s - myP (s - h)| ≤ M * h := by
  obtain ⟨M1, hM1, hd1⟩ := myP_d1
  refine ⟨M1, hM1, ?_⟩
  intro s h hh
  have hmv := mc_mvt (a := s - h) (b := s) (by linarith)
    (fun x _ => myP_diff x) (fun x _ => hd1 x)
  have hst : s - (s - h) = h := by ring
  rw [hst] at hmv
  exact hmv

theorem gp2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ s h : ℝ,
    |(myP (s + h) - myP s) - (myP s - myP (s - h))| ≤ M * h ^ 2 := by
  obtain ⟨M2, hM2, hd2⟩ := myP_d2
  refine ⟨M2, hM2, ?_⟩
  intro s h
  exact mc_second hM2 myP_diff myP_diffderiv hd2 s h

theorem myP_one_of_one_le (s h : ℝ) (hh : 0 ≤ h) (hs : 1 + h ≤ s) :
    myP s = 1 ∧ myP (s - h) = 1 := by
  have h1 : 1 ≤ s := by linarith
  have h2 : 1 ≤ s - h := by linarith
  exact ⟨myP_one s h1, myP_one (s - h) h2⟩

-- ============ Section D: sr_lap (cqLap of the two top shells) ============
-- U l = shellWeight L (J-2) l + shellWeight L (J-1) l = myP((L+1-l)/2^(J-2)),
-- J = shellCount L, W = 2^(J-2).

noncomputable def swt (L : ℕ) : ℕ → ℝ :=
  fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
        + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l

theorem cqLap_two (f : ℕ → ℝ) (d e : ℝ) (l : ℕ)
    (hd : f l - f (l + 1) = d) (he : 1 ≤ l → f (l - 1) - f l = e) :
    SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap f l
      = (d + (l:ℝ) * (d - e)) / (2 * (l:ℝ) + 1) := by
  simp only [SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap,
    SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqH]
  rw [hd]
  by_cases hl : l = 0
  · subst hl
    simp only [if_true]
    norm_num
  · have hl1 : 1 ≤ l := by omega
    have hsub : (l - 1) + 1 = l := by omega
    have hcast : (((l - 1 : ℕ) : ℝ) + 1) = (l:ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ l by omega)]
      push_cast
      ring
    have hB : (((l - 1 : ℕ) : ℝ) + 1) * (f (l - 1) - f ((l - 1) + 1))
        = (l:ℝ) * (f (l - 1) - f l) := by
      rw [hsub, hcast]
    rw [if_neg hl, hB, he hl1]
    have hnum : ((l:ℝ) + 1) * d - (l:ℝ) * e = d + (l:ℝ) * (d - e) := by ring
    rw [hnum]

theorem sl_jval (L : ℕ) :
    SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) :=
  SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L

theorem sl_pow_nat (L : ℕ) (h4 : 4 ≤ SphereLib.Slepian.shellCount L) :
    2 * (2 ^ (SphereLib.Slepian.shellCount L - 2)) ≤ L + 1 ∧
    L + 1 < 4 * (2 ^ (SphereLib.Slepian.shellCount L - 2)) := by
  have hJval := sl_jval L
  have hp : 3 ≤ Nat.log 2 (L + 1) := by omega
  have hple : 2 ^ Nat.log 2 (L + 1) ≤ L + 1 :=
    Nat.pow_log_le_self 2 (show L + 1 ≠ 0 by omega)
  have hplt : L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) := by
    rw [← Nat.succ_eq_add_one]
    exact Nat.lt_pow_succ_log_self (show (1:ℕ) < 2 by norm_num) (L + 1)
  have hK : SphereLib.Slepian.shellCount L - 2 = Nat.log 2 (L + 1) - 1 := by omega
  have hsp : (Nat.log 2 (L + 1) - 1).succ = Nat.log 2 (L + 1) := by omega
  have htwo : 2 * 2 ^ (SphereLib.Slepian.shellCount L - 2) = 2 ^ Nat.log 2 (L + 1) := by
    rw [Nat.mul_comm, hK, ← Nat.pow_succ, hsp]
  have hfour : 4 * 2 ^ (SphereLib.Slepian.shellCount L - 2) = 2 ^ (Nat.log 2 (L + 1) + 1) := by
    have h1 : (4:ℕ) = 2 ^ 2 := by norm_num
    have h2 : 2 + (Nat.log 2 (L + 1) - 1) = Nat.log 2 (L + 1) + 1 := by omega
    rw [h1, hK, ← Nat.pow_add, h2]
  refine ⟨?_, ?_⟩
  · rw [htwo]; exact hple
  · rw [hfour]; exact hplt

theorem sl_pow_real (L : ℕ) (h4 : 4 ≤ SphereLib.Slepian.shellCount L) :
    2 * ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ≤ (L:ℝ) + 1 ∧
    (L:ℝ) + 1 < 4 * ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) := by
  obtain ⟨h1, h2⟩ := sl_pow_nat L h4
  have e : ((2 ^ (SphereLib.Slepian.shellCount L - 2) : ℕ) : ℝ)
      = (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := Nat.cast_pow 2 _
  refine ⟨?_, ?_⟩
  · rw [← e]; exact_mod_cast h1
  · rw [← e]; exact_mod_cast h2

theorem sl_swt (L l : ℕ) (h2 : 2 ≤ SphereLib.Slepian.shellCount L) :
    swt L l = myP (((L:ℝ) + 1 - l) / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) :=
  top_sum_eq L l h2

theorem sl_swt_one (L m : ℕ) (h4 : 4 ≤ SphereLib.Slepian.shellCount L)
    (hm : m + 2 * (2 ^ (SphereLib.Slepian.shellCount L - 2)) + 1 ≤ L + 1) :
    swt L m = 1 := by
  have h2 : 2 ≤ SphereLib.Slepian.shellCount L := by omega
  rw [sl_swt L m h2]
  refine myP_one _ ?_
  have e : ((2 ^ (SphereLib.Slepian.shellCount L - 2) : ℕ) : ℝ)
      = (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := Nat.cast_pow 2 _
  have hW0 : (0:ℝ) < (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by positivity
  have hm' : (m:ℝ) + 2 * ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) + 1 ≤ (L:ℝ) + 1 := by
    rw [← e]; exact_mod_cast hm
  have hnum : ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ≤ (L:ℝ) + 1 - m := by linarith
  rw [le_div_iff₀ hW0]
  linarith

theorem sl_lap_zero (L l : ℕ) (h4 : 4 ≤ SphereLib.Slepian.shellCount L)
    (hz : l < L + 1 - 2 * (2 ^ (SphereLib.Slepian.shellCount L - 2)) - 1) :
    SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (swt L) l = 0 := by
  have hall : ∀ m : ℕ, m ≤ l + 1 → swt L m = 1 := by
    intro m hm
    apply sl_swt_one L m h4
    have hA : 2 * (2 ^ (SphereLib.Slepian.shellCount L - 2)) ≤ L + 1 :=
      (sl_pow_nat L h4).1
    omega
  have hd : swt L l - swt L (l + 1) = 0 := by
    rw [hall l (by omega), hall (l + 1) (by omega)]
    ring
  have he : 1 ≤ l → swt L (l - 1) - swt L l = 0 := by
    intro hl
    rw [hall (l - 1) (by omega), hall l (by omega)]
    ring
  rw [cqLap_two (swt L) 0 0 l hd he]
  simp only [sub_self, mul_zero, add_zero, zero_div]

theorem sl_lap_bound (M1 M2 : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hg1 : ∀ s h : ℝ, 0 ≤ h → |myP s - myP (s - h)| ≤ M1 * h)
    (hg2 : ∀ s h : ℝ, |(myP (s + h) - myP s) - (myP s - myP (s - h))| ≤ M2 * h ^ 2)
    (L l : ℕ) (h4 : 4 ≤ SphereLib.Slepian.shellCount L) :
    |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (swt L) l|
      ≤ (M1 + M2) / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2 := by
  have h2 : 2 ≤ SphereLib.Slepian.shellCount L := by omega
  obtain ⟨hAr, hBr⟩ := sl_pow_real L h4
  have hW0 : (0:ℝ) < (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by positivity
  have hWsq : (0:ℝ) < ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2 := by positivity
  set W := (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) with hW
  set s : ℝ := ((L:ℝ) + 1 - l) / W with hs
  set h : ℝ := 1 / W with hh
  have hWne : W ≠ 0 := by positivity
  have hpos_h : 0 ≤ h := by positivity
  -- profile values
  have hE1 : swt L l = myP s := by
    rw [hs, hW]; exact sl_swt L l h2
  have hE2 : swt L (l + 1) = myP (s - h) := by
    have key : ((L:ℝ) + 1 - ((l + 1 : ℕ) : ℝ))
        / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) = s - h := by
      rw [← hW, hs, hh]
      have h1 : (((l + 1 : ℕ) : ℝ)) = (l:ℝ) + 1 := Nat.cast_add_one l
      rw [h1]
      have h2' : ((L:ℝ) + 1 - ((l:ℝ) + 1)) = ((L:ℝ) + 1 - l) - 1 := by ring
      rw [h2', sub_div]
    rw [sl_swt L (l + 1) h2, key]
  have hE3 : 1 ≤ l → swt L (l - 1) = myP (s + h) := by
    intro hl
    have key : ((L:ℝ) + 1 - ((l - 1 : ℕ) : ℝ))
        / (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) = s + h := by
      rw [← hW, hs, hh]
      have hpred : (((l - 1 : ℕ) : ℝ)) = (l:ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ l by omega)]
        push_cast
        ring
      rw [hpred]
      have h1 : ((L:ℝ) + 1 - ((l:ℝ) - 1)) = ((L:ℝ) + 1 - l) + 1 := by ring
      rw [h1, add_div]
    rw [sl_swt L (l - 1) h2, key]
  -- first- and second-difference bounds
  have hd : |myP s - myP (s - h)| ≤ M1 * h := hg1 s h hpos_h
  have he : |myP (s + h) - myP s| ≤ M1 * h := by
    have h' := hg1 (s + h) h hpos_h
    have hs' : (s + h) - h = s := by ring
    rwa [hs'] at h'
  have hde : |(myP s - myP (s - h)) - (myP (s + h) - myP s)| ≤ M2 * h ^ 2 := by
    have h' := hg2 s h
    rw [abs_sub_comm] at h'
    exact h'
  have hnum0 : swt L l - swt L (l + 1) = myP s - myP (s - h) := by rw [hE1, hE2]
  have hnum1 : 1 ≤ l → swt L (l - 1) - swt L l = myP (s + h) - myP s := by
    intro hl
    rw [hE3 hl, hE1]
  have hcl : SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (swt L) l
      = ((myP s - myP (s - h)) + (l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s)))
          / (2 * (l:ℝ) + 1) :=
    cqLap_two (swt L) (myP s - myP (s - h)) (myP (s + h) - myP s) l hnum0 hnum1
  rw [hcl]
  by_cases hcase : 1 + h ≤ s
  · obtain ⟨h1, h2'⟩ := myP_one_of_one_le s h hpos_h hcase
    have h3 : myP (s + h) = 1 := by
      apply myP_one
      linarith
    rw [h1, h2', h3]
    simp only [sub_self, mul_zero, add_zero, zero_div, abs_zero]
    positivity
  · have hN : ((L:ℝ) + 1 - l) = s * W := by
      rw [hs, div_mul_cancel₀ _ hWne]
    have hR : W ≤ 2 * (l:ℝ) + 1 := by
      have h1 : s < 1 + h := by linarith
      have h2' : s * W < (1 + h) * W := mul_lt_mul_of_pos_right h1 hW0
      have h3 : (1 + h) * W = W + 1 := by
        rw [hh, add_mul, one_mul, div_mul_cancel₀ (1:ℝ) hWne]
      rw [h3] at h2'
      nlinarith
    have hstep : |(myP s - myP (s - h)) + (l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s))|
        ≤ M1 * h + (l:ℝ) * (M2 * h ^ 2) := by
      have t1 := abs_add_le (myP s - myP (s - h))
        ((l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s)))
      have t2 : |(l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s))|
          = (l:ℝ) * |(myP s - myP (s - h)) - (myP (s + h) - myP s)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
      rw [t2] at t1
      have t4 : (l:ℝ) * |(myP s - myP (s - h)) - (myP (s + h) - myP s)|
          ≤ (l:ℝ) * (M2 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hde (Nat.cast_nonneg l)
      have t5 : |myP s - myP (s - h)| + (l:ℝ) * |(myP s - myP (s - h)) - (myP (s + h) - myP s)|
          ≤ M1 * h + (l:ℝ) * (M2 * h ^ 2) := add_le_add hd t4
      exact le_trans t1 t5
    have hden : (0:ℝ) < 2 * (l:ℝ) + 1 := by positivity
    have hsplit : |((myP s - myP (s - h)) + (l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s)))
          / (2 * (l:ℝ) + 1)|
        = |(myP s - myP (s - h)) + (l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s))|
            / (2 * (l:ℝ) + 1) := by
      rw [abs_div, abs_of_pos hden]
    rw [hsplit]
    have e0 : h * W = 1 := by rw [hh, div_mul_cancel₀ _ hWne]
    have e1 : h * W ^ 2 = W := by rw [pow_two, ← mul_assoc, e0, one_mul]
    have e2 : h ^ 2 * W ^ 2 = 1 := by rw [← mul_pow, e0, one_pow]
    have hcal : (M1 * h + (l:ℝ) * (M2 * h ^ 2)) * W ^ 2 = M1 * W + (l:ℝ) * M2 := by
      have : (M1 * h + (l:ℝ) * (M2 * h ^ 2)) * W ^ 2
          = M1 * (h * W ^ 2) + ((l:ℝ) * M2) * (h ^ 2 * W ^ 2) := by ring
      rw [this, e1, e2, mul_one]
    have hkey : |(myP s - myP (s - h)) + (l:ℝ) * ((myP s - myP (s - h)) - (myP (s + h) - myP s))|
        * W ^ 2 ≤ M1 * W + (l:ℝ) * M2 := by
      have := mul_le_mul_of_nonneg_right hstep (sq_nonneg W)
      rw [hcal] at this
      exact this
    have hsum : M1 * W + (l:ℝ) * M2 ≤ (M1 + M2) * (2 * (l:ℝ) + 1) := by
      have t1 : M1 * W ≤ M1 * (2 * (l:ℝ) + 1) := mul_le_mul_of_nonneg_left hR hM1
      have t2 : (l:ℝ) * M2 ≤ M2 * (2 * (l:ℝ) + 1) := by
        have : (l:ℝ) ≤ 2 * (l:ℝ) + 1 := by linarith
        have h' := mul_le_mul_of_nonneg_left this hM2
        nlinarith
      have hring : M1 * (2 * (l:ℝ) + 1) + M2 * (2 * (l:ℝ) + 1)
          = (M1 + M2) * (2 * (l:ℝ) + 1) := by ring
      rw [← hring]
      exact add_le_add t1 t2
    rw [div_le_div_iff₀ hden hWsq]
    exact le_trans hkey hsum

theorem main :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ), 4 ≤ SphereLib.Slepian.shellCount L →
(∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l| ≤ M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) ∧ (∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 → SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0) := by
  obtain ⟨M1, hM1, hg1⟩ := gp1
  obtain ⟨M2, hM2, hg2⟩ := gp2
  refine ⟨M1 + M2, add_nonneg hM1 hM2, ?_⟩
  intro L h4
  constructor
  · intro l
    exact sl_lap_bound M1 M2 hM1 hM2 hg1 hg2 L l h4
  · intro l hz
    exact sl_lap_zero L l h4 hz


end SphereLib.Internal.Region.RegionMomentShellTransfer.RadialLaplacianBound
