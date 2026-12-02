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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs

/-! The proof of `BulkVariance.WkbResidual.Amp`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Amp

theorem wrAmp_deriv_formula (c : ℝ) (q : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqt : 0 < q t) :
    deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q) t =
      (-c / 2) * deriv q t * (Real.sqrt (q t) ^ 3)⁻¹ := by
  have hs : HasDerivAt (fun z : ℝ => Real.sqrt (q z))
      (deriv q t / (2 * Real.sqrt (q t))) t :=
    hq.hasDerivAt.sqrt (ne_of_gt hqt)
  have hi : HasDerivAt (fun z : ℝ => (Real.sqrt (q z))⁻¹)
      (-(deriv q t / (2 * Real.sqrt (q t))) / (Real.sqrt (q t)) ^ 2) t :=
    hs.inv (ne_of_gt (Real.sqrt_pos.2 hqt))
  have hm : HasDerivAt (fun z : ℝ => c * (Real.sqrt (q z))⁻¹)
      (c * (-(deriv q t / (2 * Real.sqrt (q t))) / (Real.sqrt (q t)) ^ 2)) t := by
    convert (hasDerivAt_const t c).mul hi using 1 <;> simp
  have hm' := hm.deriv
  have heq : (fun z : ℝ => SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q z) =
      (fun z : ℝ => c * (Real.sqrt (q z))⁻¹) := by
    funext z
    simp [SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA, div_eq_mul_inv]
  have hder := congrArg (fun f : ℝ → ℝ => deriv f t) heq
  rw [hder, hm']
  have hr : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqt)
  field_simp
  <;> ring

theorem wrAmp_second_formula (c : ℝ) (q : ℝ → ℝ) (t : ℝ)
    (hq : ContDiffAt ℝ 2 q t) (hqt : 0 < q t) :
    deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q)) t =
      (3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5 -
        (c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3 := by
  have hqdiff : DifferentiableAt ℝ q t := hq.differentiableAt (by norm_num)
  have hq'cd : ContDiffAt ℝ 1 (deriv q) t := hq.derivWithin (by norm_num)
  have hq'diff : DifferentiableAt ℝ (deriv q) t := hq'cd.differentiableAt (by norm_num)
  have hroot : HasDerivAt (fun z : ℝ => Real.sqrt (q z))
      (deriv q t / (2 * Real.sqrt (q t))) t :=
    hqdiff.hasDerivAt.sqrt (ne_of_gt hqt)
  have hroot3 : HasDerivAt (fun z : ℝ => (Real.sqrt (q z)) ^ 3)
      (3 * (Real.sqrt (q t)) ^ 2 * (deriv q t / (2 * Real.sqrt (q t)))) t :=
    hroot.pow 3
  have hinv : HasDerivAt (fun z : ℝ => ((Real.sqrt (q z)) ^ 3)⁻¹)
      (-(3 * (Real.sqrt (q t)) ^ 2 * (deriv q t / (2 * Real.sqrt (q t)))) /
        ((Real.sqrt (q t)) ^ 3) ^ 2) t :=
    hroot3.inv (pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.2 hqt)))
  have hprod := hq'diff.hasDerivAt.mul hinv
  have hscaled : HasDerivAt
      (fun z : ℝ => (-c / 2) * (deriv q z * ((Real.sqrt (q z)) ^ 3)⁻¹))
      ((-c / 2) * (deriv (deriv q) t * ((Real.sqrt (q t)) ^ 3)⁻¹ +
        deriv q t * (-(3 * (Real.sqrt (q t)) ^ 2 *
          (deriv q t / (2 * Real.sqrt (q t)))) / ((Real.sqrt (q t)) ^ 3) ^ 2))) t := by
    convert (hasDerivAt_const t (-c / 2)).mul hprod using 1 <;> simp
  have hposEv : ∀ᶠ z : ℝ in nhds t, 0 < q z := by
    filter_upwards [hq.continuousAt.eventually (Ioi_mem_nhds hqt)] with z hz
    exact hz
  rcases hq.contDiffOn (m := (1 : WithTop ℕ∞)) (by norm_num) (by simp) with ⟨u, hu, huq⟩
  rcases mem_nhds_iff.mp hu with ⟨s, hsu, hsopen, hts⟩
  have hdiffOn : DifferentiableOn ℝ q s :=
    (huq.mono hsu).differentiableOn (by norm_num)
  have hdiffEv : ∀ᶠ z : ℝ in nhds t, DifferentiableAt ℝ q z :=
    hdiffOn.eventually_differentiableAt (hsopen.mem_nhds hts)
  have hderivEq : deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q) =ᶠ[nhds t]
      (fun z : ℝ => (-c / 2) * (deriv q z * ((Real.sqrt (q z)) ^ 3)⁻¹)) := by
    filter_upwards [hposEv, hdiffEv] with z hzp hzd
    have hform := wrAmp_deriv_formula c q z hzd hzp
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hform
  have hscaled' : HasDerivAt (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q))
      ((-c / 2) * (deriv (deriv q) t * ((Real.sqrt (q t)) ^ 3)⁻¹ +
        deriv q t * (-(3 * (Real.sqrt (q t)) ^ 2 *
          (deriv q t / (2 * Real.sqrt (q t)))) / ((Real.sqrt (q t)) ^ 3) ^ 2))) t :=
    hscaled.congr_of_eventuallyEq hderivEq
  have hsecond := hscaled'.deriv
  have hr : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqt)
  rw [hsecond]
  field_simp
  <;> ring

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrAmp := by
  intro c B hB
  let C : ℝ := |c| * ((B + 1) + B * (B + 1) ^ 3 + B ^ 2 * (B + 1) ^ 5 + 1) + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro q t hq hqlo hqhi hq' hq''
    have hqt : 0 < q t := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / B) hqlo
    have hrpos : 0 < Real.sqrt (q t) := Real.sqrt_pos.2 hqt
    have hsqrtHi : Real.sqrt (q t) ≤ Real.sqrt B := Real.sqrt_le_sqrt hqhi
    have hBplus : 0 < B + 1 := by linarith
    have hsqrtLo : 1 / (B + 1) ≤ Real.sqrt (q t) := by
      apply Real.le_sqrt_of_sq_le
      have haux : (1 / (B + 1)) ^ 2 ≤ 1 / B := by
        rw [div_pow]
        field_simp
        nlinarith [sq_nonneg B]
      exact le_trans haux hqlo
    have hinv : (Real.sqrt (q t))⁻¹ ≤ B + 1 := by
      have h := (inv_le_inv₀ hrpos (by positivity : (0 : ℝ) < 1 / (B + 1))).2 hsqrtLo
      simpa [one_div] using h
    have hinv3 : (Real.sqrt (q t) ^ 3)⁻¹ ≤ (B + 1) ^ 3 := by
      have hpow : (1 / (B + 1)) ^ 3 ≤ Real.sqrt (q t) ^ 3 := by
        exact pow_le_pow_left₀ (by positivity) hsqrtLo 3
      have hrec : (Real.sqrt (q t) ^ 3)⁻¹ ≤ ((1 / (B + 1)) ^ 3)⁻¹ :=
        (inv_le_inv₀ (pow_pos hrpos 3) (by positivity)).2 hpow
      simpa [one_div, div_pow] using hrec
    have hinv5 : (Real.sqrt (q t) ^ 5)⁻¹ ≤ (B + 1) ^ 5 := by
      have hpow : (1 / (B + 1)) ^ 5 ≤ Real.sqrt (q t) ^ 5 := by
        exact pow_le_pow_left₀ (by positivity) hsqrtLo 5
      have hrec : (Real.sqrt (q t) ^ 5)⁻¹ ≤ ((1 / (B + 1)) ^ 5)⁻¹ :=
        (inv_le_inv₀ (pow_pos hrpos 5) (by positivity)).2 hpow
      simpa [one_div, div_pow] using hrec
    have hC1 : |SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q t| ≤ C := by
      change |c / Real.sqrt (q t)| ≤ C
      rw [abs_div, abs_of_pos hrpos, div_eq_mul_inv]
      dsimp [C]
      have hmain : |c| * (Real.sqrt (q t))⁻¹ ≤ |c| * (B + 1) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
      have hx : 0 ≤ B * (B + 1) ^ 3 + B ^ 2 * (B + 1) ^ 5 + 1 := by positivity
      nlinarith [abs_nonneg c]
    have hA' : |deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q) t| ≤ C := by
      rw [wrAmp_deriv_formula c q t (hq.differentiableAt (by norm_num)) hqt]
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_inv, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (q t)) ^ 3)]
      dsimp [C]
      have hbound : |c| / 2 * |deriv q t| * (Real.sqrt (q t) ^ 3)⁻¹ ≤
          |c| * (B * (B + 1) ^ 3) := by
        calc
          |c| / 2 * |deriv q t| * (Real.sqrt (q t) ^ 3)⁻¹ ≤
              |c| / 2 * B * (B + 1) ^ 3 := by gcongr
          _ ≤ |c| * (B * (B + 1) ^ 3) := by
            have hn : 0 ≤ |c| * B * (B + 1) ^ 3 := by positivity
            nlinarith
      have hx : 0 ≤ (B + 1) + B ^ 2 * (B + 1) ^ 5 + 1 := by positivity
      nlinarith [abs_nonneg c, hbound]
    have hA'' : |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q)) t| ≤ C := by
      rw [wrAmp_second_formula c q t hq hqt]
      have hterm1 : |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5| ≤
          |c| * (B ^ 2 * (B + 1) ^ 5) := by
        have hrewrite : |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5| =
            |3 * c / 4| * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5 := by
          simp [abs_div, abs_mul, abs_pow, abs_of_pos hrpos, abs_sq]
        rw [hrewrite, div_eq_mul_inv]
        have hp : (deriv q t) ^ 2 ≤ B ^ 2 := by
          have hd := abs_le.mp hq'
          have h1 : 0 ≤ B - deriv q t := by linarith [hd.2]
          have h2 : 0 ≤ B + deriv q t := by linarith [hd.1, hB]
          nlinarith [mul_nonneg h1 h2]
        have hcoef : |3 * c / 4| ≤ |c| := by
          rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          nlinarith [abs_nonneg c]
        calc
          |3 * c / 4| * (deriv q t) ^ 2 * (Real.sqrt (q t) ^ 5)⁻¹ ≤
              |c| * B ^ 2 * (B + 1) ^ 5 := by gcongr
          _ = |c| * (B ^ 2 * (B + 1) ^ 5) := by ring
      have hterm2 : |(c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3| ≤
          |c| * (B * (B + 1) ^ 3) := by
        have hrewrite : |(c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3| =
            |c / 2| * |deriv (deriv q) t| / (Real.sqrt (q t)) ^ 3 := by
          simp [abs_div, abs_mul, abs_pow, abs_of_pos hrpos]
        rw [hrewrite, div_eq_mul_inv]
        have hq''abs : |deriv (deriv q) t| ≤ B := hq''
        have hcoef : |c / 2| ≤ |c| := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
          nlinarith [abs_nonneg c]
        calc
          |c / 2| * |deriv (deriv q) t| * (Real.sqrt (q t) ^ 3)⁻¹ ≤
              |c| * B * (B + 1) ^ 3 := by gcongr
          _ = |c| * (B * (B + 1) ^ 3) := by ring
      calc
        |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5 -
            (c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3| ≤
          |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5| +
            |(c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3| := by
              rw [sub_eq_add_neg]
              calc
                |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5 +
                    -((c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3)| ≤
                  |(3 * c / 4) * (deriv q t) ^ 2 / (Real.sqrt (q t)) ^ 5| +
                    |-((c / 2) * deriv (deriv q) t / (Real.sqrt (q t)) ^ 3)| := abs_add_le _ _
                _ = _ := by rw [abs_neg]
        _ ≤ |c| * ((B + 1) + B * (B + 1) ^ 3 + B ^ 2 * (B + 1) ^ 5 + 1) + 1 := by
          nlinarith [abs_nonneg c, hterm1, hterm2]
    exact ⟨hC1, ⟨hA', hA''⟩⟩


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Amp
