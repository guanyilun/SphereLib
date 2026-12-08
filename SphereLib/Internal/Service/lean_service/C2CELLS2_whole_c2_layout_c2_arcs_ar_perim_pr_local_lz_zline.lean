import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline

theorem st_deriv_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem st_deriv_eq_zero_left (x : ℝ) (hx : x < 0) : deriv Real.smoothTransition x = 0 := by
  have h : (fun _ : ℝ => (0:ℝ)) =ᶠ[nhds x] Real.smoothTransition := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (Real.smoothTransition.zero_of_nonpos (le_of_lt hy)).symm
  rw [← h.deriv_eq]
  exact deriv_const x 0

theorem st_deriv_eq_zero_right (x : ℝ) (hx : 1 < x) : deriv Real.smoothTransition x = 0 := by
  have h : (fun _ : ℝ => (1:ℝ)) =ᶠ[nhds x] Real.smoothTransition := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (Real.smoothTransition.one_of_one_le (le_of_lt hy)).symm
  rw [← h.deriv_eq]
  exact deriv_const x 1

theorem st_deriv_continuous : Continuous (deriv Real.smoothTransition) :=
  (show ContDiff ℝ ((1:ℕ∞) + (1:ℕ∞)) Real.smoothTransition from
    Real.smoothTransition.contDiff).deriv'.continuous

theorem chain_rule {F F' : ℝ → ℝ} {x ε : ℝ} (h : HasDerivAt F (F' x) x) :
    HasDerivAt (fun u => Real.smoothTransition (F u / ε + 1 / 2))
      (deriv Real.smoothTransition (F x / ε + 1 / 2) * (F' x / ε)) x := by
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (F x / ε + 1 / 2)) (F x / ε + 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  exact hd.comp x ((h.div_const ε).add_const (1 / 2))

theorem integrand_eq {F F' h : ℝ → ℝ} {u ε : ℝ} (hε : ε ≠ 0) (hd : F' u ≠ 0) :
    deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u =
      (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u) := by
  field_simp [hε, hd]

theorem ftc_sub {f f' : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hder : ∀ x ∈ Set.Icc c d, HasDerivAt f (f' x) x) (hcont : ContinuousOn f' (Set.Icc c d)) :
    ∫ y in c..d, f' y = f d - f c :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hder x (by rwa [Set.uIcc_of_le hcd] at hx)) (hcont.intervalIntegrable_of_Icc hcd)

theorem slope_right {F F' : ℝ → ℝ} {a b u0 m : ℝ} (hau : a ≤ u0) (_hub : u0 ≤ b)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hF0 : F u0 = 0)
    {u : ℝ} (hu : u0 ≤ u) (hu' : u ≤ b) : m * (u - u0) ≤ F u := by
  have hsub : Set.uIcc u0 u ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hu]
    exact Set.Icc_subset_Icc hau hu'
  have hint : IntervalIntegrable F' MeasureTheory.volume u0 u :=
    (hF'c.mono hsub).intervalIntegrable
  have hder : ∀ x ∈ Set.uIcc u0 u, HasDerivAt F (F' x) x := fun x hx => hFD x (hsub hx)
  have hftc : ∫ y in u0..u, F' y = F u - F u0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hmono : (∫ y in u0..u, (m:ℝ)) ≤ ∫ y in u0..u, F' y := by
    refine intervalIntegral.integral_mono_on hu ?_ ?_ ?_
    · exact intervalIntegrable_const
    · exact hint
    · intro y hy
      refine hF'm y (hsub ?_)
      rw [Set.uIcc_of_le hu]
      exact hy
  have hconst : ∫ y in u0..u, (m:ℝ) = (u - u0) * m := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_comm]
  linarith

theorem slope_left {F F' : ℝ → ℝ} {a b u0 m : ℝ} (_hau : a ≤ u0) (hub : u0 ≤ b)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hF0 : F u0 = 0)
    {u : ℝ} (hu : a ≤ u) (hu' : u ≤ u0) : F u ≤ m * (u - u0) := by
  have hsub : Set.uIcc u u0 ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hu']
    exact Set.Icc_subset_Icc hu hub
  have hint : IntervalIntegrable F' MeasureTheory.volume u u0 :=
    (hF'c.mono hsub).intervalIntegrable
  have hder : ∀ x ∈ Set.uIcc u u0, HasDerivAt F (F' x) x := fun x hx => hFD x (hsub hx)
  have hftc : ∫ y in u..u0, F' y = F u0 - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hmono : (∫ y in u..u0, (m:ℝ)) ≤ ∫ y in u..u0, F' y := by
    refine intervalIntegral.integral_mono_on hu' ?_ ?_ ?_
    · exact intervalIntegrable_const
    · exact hint
    · intro y hy
      refine hF'm y (hsub ?_)
      rw [Set.uIcc_of_le hu']
      exact hy
  have hconst : ∫ y in u..u0, (m:ℝ) = (u0 - u) * m := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_comm]
  linarith

theorem deriv_eq_zero_far {F F' : ℝ → ℝ} {a b u0 m ε δ : ℝ} (hau : a ≤ u0) (hub : u0 ≤ b) (hm : 0 < m)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hF0 : F u0 = 0) {u : ℝ} (hu : u ∈ Set.Icc a b)
    (hε : 0 < ε) (hεδ : ε < 2 * m * δ) (hfar : δ ≤ |u - u0|) :
    deriv Real.smoothTransition (F u / ε + 1 / 2) = 0 := by
  have hε2 : ε / 2 < m * δ := by linarith
  rcases le_total u0 u with h | h
  · have hF : m * (u - u0) ≤ F u := slope_right hau hub hFD hF'c hF'm hF0 h hu.2
    have hd : δ ≤ u - u0 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hfar
      exact hfar
    have h2 : m * δ ≤ F u := le_trans (mul_le_mul_of_nonneg_left hd (le_of_lt hm)) hF
    have h3 : ε / 2 < F u := by linarith
    have h4 : 1 / 2 < F u / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith
    exact st_deriv_eq_zero_right _ (by linarith)
  · have hF : F u ≤ m * (u - u0) := slope_left hau hub hFD hF'c hF'm hF0 hu.1 h
    have hd : δ ≤ u0 - u := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hfar
      linarith
    have h2 : F u ≤ - (m * δ) := by
      have h3 : m * δ ≤ m * (u0 - u) := mul_le_mul_of_nonneg_left hd (le_of_lt hm)
      nlinarith
    have h3 : F u < - (ε / 2) := by linarith
    have h4 : F u / ε < - (1 / 2) := by
      rw [div_lt_iff₀ hε]
      nlinarith
    exact st_deriv_eq_zero_left _ (by linarith)

theorem W'_cont {F F' : ℝ → ℝ} {a b ε : ℝ} (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hF'c : ContinuousOn F' (Set.Icc a b)) :
    ContinuousOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
      (Set.Icc a b) := by
  have hF : ContinuousOn F (Set.Icc a b) := fun u hu => (hFD u hu).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun u => F u / ε + 1 / 2) (Set.Icc a b) :=
    (hF.div_const ε).add continuousOn_const
  exact (st_deriv_continuous.comp_continuousOn' hg).mul (hF'c.div_const ε)

theorem H_bound {h F' : ℝ → ℝ} {m M u : ℝ} (hm : 0 < m) (hle : m ≤ F' u) (hh : |h u| ≤ M) :
    |h u / F' u| ≤ M / m := by
  have hpos : 0 < F' u := lt_of_lt_of_le hm hle
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (h u)) hh
  calc |h u / F' u| = |h u| / |F' u| := abs_div _ _
    _ = |h u| / F' u := by rw [abs_of_pos hpos]
    _ ≤ M / F' u := div_le_div_of_nonneg_right hh (le_of_lt hpos)
    _ ≤ M / m := div_le_div_of_nonneg_left hM0 hm hle

theorem integral_W'_one {F F' : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hε : 0 < ε) (hgb : 1 ≤ F b / ε + 1 / 2) (hga : F a / ε + 1 / 2 ≤ 0) :
    (∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) = 1 := by
  have hW' : ContinuousOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
      (Set.Icc a b) := W'_cont hFD hF'c
  have h := ftc_sub hab (fun x hx => chain_rule (hFD x hx)) hW'
  rw [h, Real.smoothTransition.one_of_one_le hgb, Real.smoothTransition.zero_of_nonpos hga]
  ring

theorem bound_core {F F' h : ℝ → ℝ} {a b m M ε : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hhc : ContinuousOn h (Set.Icc a b)) (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u)
    (hM : ∀ u ∈ Set.Icc a b, |h u| ≤ M) (hε : 0 < ε) :
    |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u|
      ≤ (M / m) * (Real.smoothTransition (F b / ε + 1 / 2) - Real.smoothTransition (F a / ε + 1 / 2)) := by
  have hF'ne : ∀ u ∈ Set.Icc a b, F' u ≠ 0 := fun u hu => (lt_of_lt_of_le hm (hF'm u hu)).ne'
  have hW' : ContinuousOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
      (Set.Icc a b) := W'_cont hFD hF'c
  have hH : ContinuousOn (fun u => h u / F' u) (Set.Icc a b) := hhc.div hF'c hF'ne
  have hprod : ContinuousOn
      (fun u => (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u))
      (Set.Icc a b) := hW'.mul hH
  have hi2 : IntervalIntegrable
      (fun u => |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)|)
      MeasureTheory.volume a b := hprod.abs.intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable
      (fun u => (M / m) * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)))
      MeasureTheory.volume a b :=
    (continuousOn_const.mul hW').intervalIntegrable_of_Icc hab
  have hW'nonneg : ∀ u ∈ Set.Icc a b, 0 ≤ deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε) :=
    fun u hu => mul_nonneg (st_deriv_nonneg _) (div_nonneg (le_trans hm.le (hF'm u hu)) hε.le)
  have hpoint : ∀ u ∈ Set.Icc a b,
      |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)|
        ≤ (M / m) * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by
    intro u hu
    have hwn := hW'nonneg u hu
    have hhb := H_bound hm (hF'm u hu) (hM u hu)
    calc |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)|
        = |deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)| * |h u / F' u| := abs_mul _ _
      _ = (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * |h u / F' u| := by
          rw [abs_of_nonneg hwn]
      _ ≤ (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (M / m) :=
          mul_le_mul_of_nonneg_left hhb hwn
      _ = (M / m) * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by ring
  have heq : Set.EqOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
      (fun u => (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u))
      (Set.uIcc a b) := by
    intro u hu
    exact integrand_eq hε.ne' (hF'ne u (by rwa [Set.uIcc_of_le hab] at hu))
  have hW'eq : (∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
      = Real.smoothTransition (F b / ε + 1 / 2) - Real.smoothTransition (F a / ε + 1 / 2) :=
    ftc_sub hab (fun x hx => chain_rule (hFD x hx)) hW'
  calc |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u|
      = |∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)| := by
          rw [intervalIntegral.integral_congr heq]
    _ ≤ ∫ u in a..b, |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ u in a..b, (M / m) * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) :=
        intervalIntegral.integral_mono_on hab hi2 hi3 (fun u hu => hpoint u hu)
    _ = (M / m) * ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε) :=
        intervalIntegral.integral_const_mul (M / m) _
    _ = (M / m) * (Real.smoothTransition (F b / ε + 1 / 2) - Real.smoothTransition (F a / ε + 1 / 2)) := by
          rw [hW'eq]

theorem key_bound {F F' h : ℝ → ℝ} {a b u0 m M ε : ℝ} (hau : a ≤ u0) (hub : u0 ≤ b) (hm : 0 < m)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hhc : ContinuousOn h (Set.Icc a b)) (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u)
    (hM : ∀ u ∈ Set.Icc a b, |h u| ≤ M) (hε : 0 < ε) :
    |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m := by
  have hab : a ≤ b := le_trans hau hub
  have hcore := bound_core hab hm hFD hF'c hhc hF'm hM hε
  have hst : Real.smoothTransition (F b / ε + 1 / 2) - Real.smoothTransition (F a / ε + 1 / 2) ≤ 1 := by
    have h1 := Real.smoothTransition.le_one (F b / ε + 1 / 2)
    have h2 := Real.smoothTransition.nonneg (F a / ε + 1 / 2)
    linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (h u0)) (hM u0 ⟨hau, hub⟩)
  have hMm : 0 ≤ M / m := div_nonneg hM0 (le_of_lt hm)
  have hmul : (M / m) * (Real.smoothTransition (F b / ε + 1 / 2) - Real.smoothTransition (F a / ε + 1 / 2))
      ≤ M / m := by
    have := mul_le_mul_of_nonneg_left hst hMm
    rwa [mul_one] at this
  linarith [hcore, hmul]

theorem shift_identity {F F' h : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hhc : ContinuousOn h (Set.Icc a b)) (hF'ne : ∀ u ∈ Set.Icc a b, F' u ≠ 0) (hε : 0 < ε)
    (hgb : 1 ≤ F b / ε + 1 / 2) (hga : F a / ε + 1 / 2 ≤ 0) (c : ℝ) :
    (∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u) - c
      = ∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - c) := by
  have hW' : ContinuousOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
      (Set.Icc a b) := W'_cont hFD hF'c
  have hH : ContinuousOn (fun u => h u / F' u) (Set.Icc a b) := hhc.div hF'c hF'ne
  have hprodint : IntervalIntegrable
      (fun u => (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u))
      MeasureTheory.volume a b := (hW'.mul hH).intervalIntegrable_of_Icc hab
  have hconstint : IntervalIntegrable
      (fun u => c * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)))
      MeasureTheory.volume a b := (continuousOn_const.mul hW').intervalIntegrable_of_Icc hab
  have hW'one : (∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) = 1 :=
    integral_W'_one hab hFD hF'c hε hgb hga
  have h1 : ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u
      = ∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u) := by
    refine intervalIntegral.integral_congr ?_
    intro u hu
    exact integrand_eq hε.ne' (hF'ne u (by rwa [Set.uIcc_of_le hab] at hu))
  have haux : c * ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)
      = ∫ u in a..b, c * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) :=
    (intervalIntegral.integral_const_mul c (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))).symm
  calc (∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u) - c
      = (∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)) - c := by
          rw [h1]
    _ = (∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)) - c * 1 := by
          ring
    _ = (∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u))
          - c * ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε) := by
          rw [hW'one]
    _ = (∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u))
          - ∫ u in a..b, c * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by
          rw [haux]
    _ = ∫ u in a..b, ((deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u)
          - c * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))) :=
        (intervalIntegral.integral_sub hprodint hconstint).symm
    _ = ∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - c) :=
        intervalIntegral.integral_congr (fun u _ => by ring)

theorem limit_core {F F' h : ℝ → ℝ} {a b u0 m : ℝ} (hau : a < u0) (hub : u0 < b) (hm : 0 < m)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hF0 : F u0 = 0) (hhc : ContinuousOn h (Set.Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 →
      |(∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u) - h u0 / F' u0| ≤ η := by
  have hab : a ≤ b := le_of_lt (hau.trans hub)
  have hF'ne : ∀ u ∈ Set.Icc a b, F' u ≠ 0 := fun u hu => (lt_of_lt_of_le hm (hF'm u hu)).ne'
  have hHcont : ContinuousAt (fun u => h u / F' u) u0 :=
    (hhc.div hF'c hF'ne).continuousAt (Icc_mem_nhds hau hub)
  obtain ⟨δ, hδ, hHδ⟩ : ∃ δ > 0, ∀ u, dist u u0 < δ → dist (h u / F' u) (h u0 / F' u0) < η :=
    Metric.continuousAt_iff.mp hHcont η hη
  have hFb : 0 < F b := by
    have h1 := slope_right (le_of_lt hau) (le_of_lt hub) hFD hF'c hF'm hF0 (le_of_lt hub) le_rfl
    have h2 : 0 < m * (b - u0) := mul_pos hm (by linarith)
    linarith
  have hFa : F a < 0 := by
    have h1 := slope_left (le_of_lt hau) (le_of_lt hub) hFD hF'c hF'm hF0 le_rfl (le_of_lt hau)
    have h2 : m * (a - u0) < 0 := mul_neg_of_pos_of_neg hm (by linarith)
    linarith
  refine ⟨min (2 * F b) (min (-2 * F a) (2 * m * δ)), ?_, ?_⟩
  · refine lt_min ?_ (lt_min ?_ ?_)
    · nlinarith
    · nlinarith
    · nlinarith
  · intro ε hε hεlt
    have hεb : ε < 2 * F b := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hεa : ε < -2 * F a := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hεd : ε < 2 * m * δ := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hgb : 1 ≤ F b / ε + 1 / 2 := by
      have h1 : 1 / 2 ≤ F b / ε := by
        rw [le_div_iff₀ hε]
        nlinarith
      linarith
    have hga : F a / ε + 1 / 2 ≤ 0 := by
      have h1 : F a / ε ≤ -1 / 2 := by
        rw [div_le_iff₀ hε]
        nlinarith
      linarith
    have hid := shift_identity hab hFD hF'c hhc hF'ne hε hgb hga (h u0 / F' u0)
    have hW' : ContinuousOn (fun u => deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε))
        (Set.Icc a b) := W'_cont hFD hF'c
    have hH : ContinuousOn (fun u => h u / F' u - h u0 / F' u0) (Set.Icc a b) :=
      (hhc.div hF'c hF'ne).sub continuousOn_const
    have hfar : ∀ u ∈ Set.Icc a b, δ ≤ |u - u0| → deriv Real.smoothTransition (F u / ε + 1 / 2) = 0 :=
      fun u hu hf => deriv_eq_zero_far (le_of_lt hau) (le_of_lt hub) hm hFD hF'c hF'm hF0 hu hε hεd hf
    have hpoint : ∀ u ∈ Set.Icc a b,
        |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|
          ≤ η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by
      intro u hu
      rcases lt_or_ge |u - u0| δ with hn | hn
      · have hHn : |h u / F' u - h u0 / F' u0| < η := by
          have h1 := hHδ u (by rwa [Real.dist_eq])
          rwa [Real.dist_eq] at h1
        have hwn : 0 ≤ deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε) :=
          mul_nonneg (st_deriv_nonneg _) (div_nonneg (le_trans hm.le (hF'm u hu)) hε.le)
        calc |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|
            = (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * |h u / F' u - h u0 / F' u0| := by
                rw [abs_mul, abs_of_nonneg hwn]
          _ ≤ (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * η :=
              mul_le_mul_of_nonneg_left hHn.le hwn
          _ = η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by ring
      · have hz : deriv Real.smoothTransition (F u / ε + 1 / 2) = 0 := hfar u hu hn
        calc |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|
            = 0 := by rw [hz, zero_mul, zero_mul, abs_zero]
          _ = η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := by
              rw [hz, zero_mul, mul_zero]
          _ ≤ η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) := le_rfl
    have hi2 : IntervalIntegrable
        (fun u => |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|)
        MeasureTheory.volume a b := (hW'.mul hH).abs.intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable
        (fun u => η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)))
        MeasureTheory.volume a b := (continuousOn_const.mul hW').intervalIntegrable_of_Icc hab
    rw [hid]
    have hbound : |∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|
        ≤ η := by
      calc |∫ u in a..b, (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)|
          ≤ ∫ u in a..b, |(deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) * (h u / F' u - h u0 / F' u0)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ u in a..b, η * (deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε)) :=
            intervalIntegral.integral_mono_on hab hi2 hi3 (fun u hu => hpoint u hu)
        _ = η * ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) * (F' u / ε) :=
            intervalIntegral.integral_const_mul η _
        _ = η * 1 := by rw [integral_W'_one hab hFD hF'c hε hgb hga]
        _ = η := by ring
    exact hbound

theorem key_limit {F F' h : ℝ → ℝ} {a b u0 m : ℝ} (hau : a < u0) (hub : u0 < b) (hm : 0 < m)
    (hFD : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) (hF'c : ContinuousOn F' (Set.Icc a b))
    (hF'm : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hF0 : F u0 = 0) (hhc : ContinuousOn h (Set.Icc a b)) :
    Filter.Tendsto (fun ε : ℝ => ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε0, hε0, hgood⟩ := limit_core hau hub hm hFD hF'c hF'm hF0 hhc (half_pos hη)
  have hev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < ε0 := by
    have hIoo : ∀ᶠ x in nhds 0, x ∈ Set.Ioo (-ε0) ε0 := Ioo_mem_nhds (neg_lt_zero.2 hε0) hε0
    have hIoo' : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioo (-ε0) ε0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hIoo
    filter_upwards [self_mem_nhdsWithin, hIoo'] with ε hp hq
    exact ⟨hp, hq.2⟩
  filter_upwards [hev] with ε hε
  have h1 := hgood ε hε.1 hε.2
  rw [Real.dist_eq]
  linarith

theorem main : ∀ (F F' h : ℝ → ℝ) (a b u0 m : ℝ), a < u0 → u0 < b → 0 < m →
    (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) →
    (∀ u ∈ Set.Icc a b, m ≤ F' u) → F u0 = 0 → ContinuousOn h (Set.Icc a b) →
    Filter.Tendsto (fun ε : ℝ => ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
    ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
      |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m := by
  intro F F' h a b u0 m hau hub hm hFD hF'c hF'm hF0 hhc
  constructor
  · exact key_limit hau hub hm hFD hF'c hF'm hF0 hhc
  · intro M hM ε hε
    exact key_bound (le_of_lt hau) (le_of_lt hub) hm hFD hF'c hhc hF'm hM hε


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline
