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
import SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.Profile`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Profile

noncomputable def t2ProfileNum (p : ℝ × ℝ) : ℝ :=
  ((1 - p.2) / 2) * Real.sinc (p.1 * (1 - p.2) / 2)

noncomputable def t2ProfileDen (p : ℝ × ℝ) : ℝ :=
  (1 - p.2 / 2) * Real.sinc (p.1 * (1 - p.2 / 2)) * Real.sinc (p.1 * p.2 / 2)

noncomputable def t2Profile (p : ℝ × ℝ) : ℝ :=
  t2ProfileNum p / Real.sqrt (t2ProfileDen p)

noncomputable def t2ProfileOpen : Set (ℝ × ℝ) :=
  Set.Ioo (-1 / 10 : ℝ) (11 / 10) ×ˢ Set.Ioo (-1 / 10 : ℝ) (11 / 10)

noncomputable def t2ProfileCompact : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

noncomputable def t2ProfileDeriv (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ t2Profile p (0, 1)

lemma t2sinc_contDiff : ContDiff ℝ ⊤ Real.sinc := by
  apply contDiff_iff_contDiffAt.2
  intro x
  rw [Real.sinc_eq_dslope]
  exact (Real.analyticAt_sin.dslope 0).contDiffAt

lemma t2ProfileNum_contDiff : ContDiff ℝ ⊤ t2ProfileNum := by
  unfold t2ProfileNum
  have harg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1 * (1 - p.2) / 2) := by fun_prop
  have hfac : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (1 - p.2) / 2) := by fun_prop
  have hsarg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sinc (p.1 * (1 - p.2) / 2)) :=
    t2sinc_contDiff.comp harg
  exact hfac.mul hsarg

lemma t2ProfileDen_contDiff : ContDiff ℝ ⊤ t2ProfileDen := by
  unfold t2ProfileDen
  have harg₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1 * (1 - p.2 / 2)) := by fun_prop
  have harg₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1 * p.2 / 2) := by fun_prop
  have hsarg₁ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sinc (p.1 * (1 - p.2 / 2))) :=
    t2sinc_contDiff.comp harg₁
  have hsarg₂ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sinc (p.1 * p.2 / 2)) :=
    t2sinc_contDiff.comp harg₂
  have hfac : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => 1 - p.2 / 2) := by fun_prop
  exact (hfac.mul hsarg₁).mul hsarg₂

lemma t2ProfileDen_pos {p : ℝ × ℝ} (hp : p ∈ t2ProfileOpen) : 0 < t2ProfileDen p := by
  simp only [t2ProfileOpen, Set.mem_prod, Set.mem_Ioo] at hp
  rcases hp with ⟨⟨hrlo, hrhi⟩, ⟨hvlo, hvhi⟩⟩
  have hfacpos : 0 < 1 - p.2 / 2 := by linarith
  have hrabs : |p.1| < 11 / 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hvabs : |p.2| < 11 / 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfacabs : |1 - p.2 / 2| < 21 / 20 := by
    rw [abs_of_pos hfacpos]
    linarith
  have hyabs : |p.1 * (1 - p.2 / 2)| < 2 := by
    calc
      |p.1 * (1 - p.2 / 2)| = |p.1| * |1 - p.2 / 2| := abs_mul _ _
      _ ≤ (11 / 10) * |1 - p.2 / 2| := mul_le_mul_of_nonneg_right (le_of_lt hrabs) (abs_nonneg _)
      _ ≤ (11 / 10) * (21 / 20) := mul_le_mul_of_nonneg_left (le_of_lt hfacabs) (by norm_num)
      _ < 2 := by norm_num
  have hzabs : |p.1 * p.2 / 2| < 2 := by
    have hprod : |p.1| * |p.2| ≤ (11 / 10) * (11 / 10) := by
      calc
        |p.1| * |p.2| ≤ (11 / 10) * |p.2| := mul_le_mul_of_nonneg_right (le_of_lt hrabs) (abs_nonneg _)
        _ ≤ (11 / 10) * (11 / 10) := mul_le_mul_of_nonneg_left (le_of_lt hvabs) (by norm_num)
    calc
      |p.1 * p.2 / 2| = |p.1| * |p.2| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      _ ≤ ((11 / 10) * (11 / 10)) / 2 := div_le_div_of_nonneg_right hprod (by norm_num)
      _ < 2 := by norm_num
  have hylt : |p.1 * (1 - p.2 / 2)| < Real.pi := lt_trans hyabs (lt_trans (by norm_num) Real.pi_gt_three)
  have hzlt : |p.1 * p.2 / 2| < Real.pi := lt_trans hzabs (lt_trans (by norm_num) Real.pi_gt_three)
  have hs1 : 0 < Real.sinc (p.1 * (1 - p.2 / 2)) := Real.sinc_pos hylt
  have hs2 : 0 < Real.sinc (p.1 * p.2 / 2) := Real.sinc_pos hzlt
  unfold t2ProfileDen
  exact mul_pos (mul_pos hfacpos hs1) hs2

lemma t2Profile_contDiffOn : ContDiffOn ℝ ⊤ t2Profile t2ProfileOpen := by
  have hnum : ContDiffOn ℝ ⊤ t2ProfileNum t2ProfileOpen := t2ProfileNum_contDiff.contDiffOn
  have hden : ContDiffOn ℝ ⊤ (fun p => Real.sqrt (t2ProfileDen p)) t2ProfileOpen :=
    t2ProfileDen_contDiff.contDiffOn.sqrt (fun p hp => ne_of_gt (t2ProfileDen_pos hp))
  have hden0 : ∀ p ∈ t2ProfileOpen, Real.sqrt (t2ProfileDen p) ≠ 0 := by
    intro p hp
    exact ne_of_gt (Real.sqrt_pos.2 (t2ProfileDen_pos hp))
  change ContDiffOn ℝ ⊤ (t2ProfileNum / fun p => Real.sqrt (t2ProfileDen p)) t2ProfileOpen
  exact hnum.div hden hden0

lemma t2ProfileDeriv_continuousOn : ContinuousOn t2ProfileDeriv t2ProfileOpen := by
  have hU : IsOpen t2ProfileOpen := IsOpen.prod isOpen_Ioo isOpen_Ioo
  have hdf : ContinuousOn (fderiv ℝ t2Profile) t2ProfileOpen :=
    t2Profile_contDiffOn.continuousOn_fderiv_of_isOpen hU (by simp)
  have hc : ContinuousOn (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ))) t2ProfileOpen := continuousOn_const
  change ContinuousOn (fun p => (fderiv ℝ t2Profile p) (0, 1)) t2ProfileOpen
  exact hdf.clm_apply hc

lemma t2ProfileCompact_isCompact : IsCompact t2ProfileCompact := isCompact_Icc.prod isCompact_Icc

lemma t2ProfileCompact_subset_open : t2ProfileCompact ⊆ t2ProfileOpen := by
  intro p hp
  simp only [t2ProfileCompact, Set.mem_prod, Set.mem_Icc] at hp
  rcases hp with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  simp only [t2ProfileOpen, Set.mem_prod, Set.mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma t2H_eq_profile (r v : ℝ) (hr : 0 < r) : t2H r v = t2Profile (r, v) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hsincForm (a : ℝ) : Real.sin (r * a) / r = a * Real.sinc (r * a) := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hr0 ha)]
      field_simp
  have harg : r * ((1 - v) / 2) = r * (1 - v) / 2 := by ring
  have hnum : Real.sin (r * (1 - v) / 2) / r = ((1 - v) / 2) * Real.sinc (r * (1 - v) / 2) := by
    rw [← harg]
    exact hsincForm ((1 - v) / 2)
  have hden : Real.sin (r * (1 - v / 2)) / r = (1 - v / 2) * Real.sinc (r * (1 - v / 2)) :=
    hsincForm (1 - v / 2)
  change (Real.sin (r * (1 - v) / 2) / r) /
      Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2)) =
    (((1 - v) / 2) * Real.sinc (r * (1 - v) / 2)) /
      Real.sqrt ((1 - v / 2) * Real.sinc (r * (1 - v / 2)) * Real.sinc (r * v / 2))
  rw [hnum, hden]

lemma t2H_zero_helper (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    t2H r 0 = Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r)) := by
  have hpi : r < Real.pi := lt_of_le_of_lt hr1 (lt_trans (by norm_num) Real.pi_gt_three)
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr hpi
  simp only [t2H, mul_zero, zero_div, sub_zero, mul_one, Real.sinc_zero]
  have hsqrt : Real.sqrt (Real.sin r / r) * Real.sqrt r = Real.sqrt (Real.sin r) := by
    rw [← Real.sqrt_mul (div_nonneg hs.le hr.le)]
    congr 1
    field_simp
  have hrS : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hr)
  have hden : Real.sqrt (Real.sin r / r) = Real.sqrt (Real.sin r) / Real.sqrt r := by
    apply (eq_div_iff hrS).2
    nlinarith [hsqrt]
  rw [hden]
  have hsS : Real.sqrt (Real.sin r) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

lemma t2Profile_compact_bounds : ∃ M > 0, ∀ p ∈ t2ProfileCompact,
    |t2Profile p| ≤ M ∧ |t2ProfileDeriv p| ≤ M := by
  have hFcont : ContinuousOn t2Profile t2ProfileCompact :=
    t2Profile_contDiffOn.continuousOn.mono t2ProfileCompact_subset_open
  have hDcont : ContinuousOn t2ProfileDeriv t2ProfileCompact :=
    t2ProfileDeriv_continuousOn.mono t2ProfileCompact_subset_open
  obtain ⟨CF, hCF⟩ := t2ProfileCompact_isCompact.exists_bound_of_continuousOn hFcont
  obtain ⟨CD, hCD⟩ := t2ProfileCompact_isCompact.exists_bound_of_continuousOn hDcont
  let M : ℝ := max (|CF| + 1) (|CD| + 1)
  have hM : 0 < M := by
    dsimp [M]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCFM : CF ≤ M := by
    dsimp [M]
    calc
      CF ≤ |CF| := le_abs_self CF
      _ ≤ |CF| + 1 := le_add_of_nonneg_right (by norm_num)
      _ ≤ max (|CF| + 1) (|CD| + 1) := le_max_left _ _
  have hCDM : CD ≤ M := by
    dsimp [M]
    calc
      CD ≤ |CD| := le_abs_self CD
      _ ≤ |CD| + 1 := le_add_of_nonneg_right (by norm_num)
      _ ≤ max (|CF| + 1) (|CD| + 1) := le_max_right _ _
  refine ⟨M, hM, ?_⟩
  intro p hp
  have hF := hCF p hp
  have hD := hCD p hp
  simp only [Real.norm_eq_abs] at hF hD
  exact ⟨(le_trans hF hCFM), (le_trans hD hCDM)⟩

lemma t2Profile_deriv_hasDeriv (r v : ℝ) (hp : (r, v) ∈ t2ProfileOpen) :
    HasDerivAt (fun x => t2Profile (r, x)) (t2ProfileDeriv (r, v)) v := by
  have hU : IsOpen t2ProfileOpen := IsOpen.prod isOpen_Ioo isOpen_Ioo
  have hAtW : ContDiffWithinAt ℝ ⊤ t2Profile t2ProfileOpen (r, v) := t2Profile_contDiffOn (r, v) hp
  have hAt : ContDiffAt ℝ ⊤ t2Profile (r, v) := hAtW.contDiffAt (hU.mem_nhds hp)
  have hline : HasDerivAt (fun x : ℝ => (r, x)) ((0 : ℝ), (1 : ℝ)) v := by
    simpa using (hasDerivAt_const v r).prodMk (hasDerivAt_id v)
  have hF : HasFDerivAt t2Profile (fderiv ℝ t2Profile (r, v)) (r, v) :=
    (hAt.differentiableAt (by simp)).hasFDerivAt
  have hc := HasFDerivAt.comp_hasDerivAt v hF hline
  simpa [Function.comp_def, t2ProfileDeriv] using hc

lemma integral_identity (n r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    t2I n r = r * t2Osc (t2H r) (n * r) := by
  let f : ℝ → ℝ := fun t => Real.sin (n * t) * Real.sin (t / 2) / Real.sqrt (Real.cos t - Real.cos r)
  have hchange : r * (∫ v in (0 : ℝ)..1, f (r - r * v)) = t2I n r := by
    have hh := intervalIntegral.smul_integral_comp_sub_mul (f := f) (a := (0 : ℝ)) (b := 1) r r
    simpa [f, t2I] using hh
  have hsinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx]
      field_simp
  have hpoint (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      f (r - r * v) = Real.sin (n * r * (1 - v)) * t2H r v / Real.sqrt v := by
    have hv0 : 0 ≤ v := hv.1
    have hratio : Real.sin (r * (1 - v / 2)) / r = (1 - v / 2) * Real.sinc (r * (1 - v / 2)) := by
      rw [hsinc]
      field_simp [ne_of_gt hr]
      <;> ring
    have hfac : 0 < 1 - v / 2 := by linarith [hv.2]
    have halpha : 0 < r * (1 - v / 2) := mul_pos hr hfac
    have halpha_le : r * (1 - v / 2) ≤ r := by nlinarith [hv0, hr.le]
    have halpha_pi : r * (1 - v / 2) < Real.pi := by
      have hr3 : r < 3 := lt_of_le_of_lt hr1 (by norm_num)
      exact lt_trans (lt_of_le_of_lt halpha_le hr3) Real.pi_gt_three
    have hrv : r * v ≤ 1 := by
      calc
        r * v ≤ 1 * v := mul_le_mul_of_nonneg_right (by linarith : r ≤ 1) hv0
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hv.2 (by norm_num)
        _ = 1 := by norm_num
    have hbeta0 : 0 ≤ r * v / 2 := by positivity
    have hbeta_pi : |r * v / 2| < Real.pi := by
      rw [abs_of_nonneg hbeta0]
      have : r * v / 2 ≤ (1:ℝ) / 2 := by nlinarith [hrv]
      linarith [Real.pi_gt_three]
    have hBpos : 0 < (Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2) :=
      mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi halpha halpha_pi) hr) (Real.sinc_pos hbeta_pi)
    have hcos : Real.cos (r * (1 - v)) - Real.cos r =
        r ^ 2 * (v * ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2))) := by
      have hc := Real.cos_sub_cos (r * (1 - v)) r
      have heq : (r * (1 - v) + r) / 2 = r * (1 - v / 2) := by ring
      have hdif : (r * (1 - v) - r) / 2 = -(r * v / 2) := by ring
      have hc' : Real.cos (r * (1 - v)) - Real.cos r = 2 * Real.sin (r * (1 - v / 2)) * Real.sin (r * v / 2) := by
        calc
          _ = -2 * Real.sin ((r * (1 - v) + r) / 2) * Real.sin ((r * (1 - v) - r) / 2) := hc
          _ = 2 * Real.sin (r * (1 - v / 2)) * Real.sin (r * v / 2) := by rw [heq, hdif, Real.sin_neg]; ring
      rw [hc', hsinc (r * v / 2)]
      field_simp [ne_of_gt hr]
      <;> ring
    have hsqrt : Real.sqrt (Real.cos (r * (1 - v)) - Real.cos r) =
        r * Real.sqrt v * Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2)) := by
      rw [hcos, Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul hv0, Real.sqrt_sq hr.le]
      ring
    by_cases hvz : v = 0
    · subst v
      simp [f]
    · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      have hrootv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hvpos)
      have hrootB : Real.sqrt ((Real.sin (r * (1 - v / 2)) / r) * Real.sinc (r * v / 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hBpos)
      dsimp [f]
      rw [show r - r * v = r * (1 - v) by ring, hsqrt]
      rw [show n * (r * (1 - v)) = n * r * (1 - v) by ring]
      simp only [t2H]
      field_simp [ne_of_gt hr, hrootv, hrootB]
      <;> ring
  calc
    t2I n r = r * (∫ v in (0 : ℝ)..1, f (r - r * v)) := hchange.symm
    _ = r * t2Osc (t2H r) (n * r) := by
      congr 1
      simp only [t2Osc]
      exact intervalIntegral.integral_congr (fun v hv => hpoint v (by simpa [Set.uIcc_of_lt (by norm_num : (0 : ℝ) < 1)] using hv))

theorem main : ∃ M > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |t2H r v| ≤ M ∧
        ∃ d : ℝ, HasDerivAt (t2H r) d v ∧ |d| ≤ M) ∧
      t2H r 0 = Real.sin (r/2) / (Real.sqrt r * Real.sqrt (Real.sin r)) ∧
      ∀ n : ℝ, t2I n r = r * t2Osc (t2H r) (n * r) := by
  obtain ⟨M, hM, hbound⟩ := t2Profile_compact_bounds
  refine ⟨M, hM, ?_⟩
  intro r hr
  have hrp : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2
  constructor
  · intro v hv
    let p : ℝ × ℝ := (r, v)
    have hpK : p ∈ t2ProfileCompact := by
      simp [t2ProfileCompact, p, hrp.le, hr1, hv.1, hv.2]
    have hpU : p ∈ t2ProfileOpen := t2ProfileCompact_subset_open hpK
    have hEq := t2H_eq_profile r v hrp
    constructor
    · rw [hEq]
      exact (hbound p hpK).1
    · refine ⟨t2ProfileDeriv p, ?_, ?_⟩
      · have hProf := t2Profile_deriv_hasDeriv r v hpU
        have hEqFun : (fun x => t2H r x) =ᶠ[nhds v] (fun x => t2Profile (r, x)) :=
          Filter.Eventually.of_forall fun x => t2H_eq_profile r x hrp
        have hDer := hProf.congr_of_eventuallyEq hEqFun
        simpa [p] using hDer
      · exact (hbound p hpK).2
  · constructor
    · exact t2H_zero_helper r hrp hr1
    · intro n
      exact integral_identity n r hrp hr1


end SphereLib.Slepian.Internal.TotalVariance.Profile
