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

/-! The proof of `BulkVariance.WkbResidual.Identity`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Identity

lemma wrSecondProduct (f g : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hdf : DifferentiableAt ℝ (deriv f) t) (hdg : DifferentiableAt ℝ (deriv g) t)
    (hnear : ∀ᶠ z in nhds t, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z) :
    deriv (deriv (fun z => f z * g z)) t =
      deriv (deriv f) t * g t + deriv f t * deriv g t +
        deriv f t * deriv g t + f t * deriv (deriv g) t := by
  let A : ℝ → ℝ := fun z => deriv f z * g z
  let B : ℝ → ℝ := fun z => f z * deriv g z
  have hEq : deriv (fun z => f z * g z) =ᶠ[nhds t] (A + B) := by
    filter_upwards [hnear] with z hz
    change deriv ((fun z => f z) * (fun z => g z)) z = _
    rw [deriv_mul hz.1 hz.2]
    rfl
  rw [hEq.deriv_eq]
  dsimp only [A, B]
  change deriv (fun z => (deriv f * g) z + (f * deriv g) z) t = _
  rw [deriv_fun_add (hdf.mul hg) (hf.mul hdg)]
  change deriv (fun z => deriv f z * g z) t +
      deriv (fun z => f z * deriv g z) t = _
  rw [deriv_fun_mul hdf hg, deriv_fun_mul hf hdg]
  ring

theorem wrA_deriv_formula (c : ℝ) (q : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hqt : 0 < q t) :
    deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q) t =
      (-c / 2) * deriv q t * (Real.sqrt (q t) ^ 3)⁻¹ := by
  have hs : HasDerivAt (fun z : ℝ => Real.sqrt (q z))
      (deriv q t / (2 * Real.sqrt (q t))) t :=
    hq.hasDerivAt.sqrt (ne_of_gt hqt)
  have hi : HasDerivAt (fun z : ℝ => (Real.sqrt (q z))⁻¹)
      (-(deriv q t / (2 * Real.sqrt (q t))) / (Real.sqrt (q t)) ^ 2) t :=
    hs.inv (ne_of_gt (Real.sqrt_pos.2 hqt))
  have hm := (hasDerivAt_const t c).mul hi
  have hm' := hm.deriv
  have heq : SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q =
      ((fun _ : ℝ => c) * (fun z : ℝ => (Real.sqrt (q z))⁻¹)) := by
    funext z
    simp [SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA, div_eq_mul_inv]
  have hr : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqt)
  rw [heq, hm']
  field_simp
  <;> ring

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrIdentity := by
  intro c k q φ t hq hqt hphi
  let A : ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q
  let G : ℝ → ℝ := fun z => Real.cos (φ z)
  have hqC1 : ContDiffAt ℝ 1 q t := hq.of_le (by norm_num)
  have hqDiff : DifferentiableAt ℝ q t := hq.differentiableAt (by norm_num)
  have hphiCD : ContDiffAt ℝ 2 φ t := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
    let D : ℝ → ℝ →L[ℝ] ℝ := fun z => ContinuousLinearMap.toSpanSingleton ℝ (k * q z)
    have hcoeff : ContDiffAt ℝ 1 (fun z : ℝ => k * q z) t :=
      contDiffAt_const.mul hqC1
    have hDcont : ContDiff ℝ 1 (fun y : ℝ => ContinuousLinearMap.toSpanSingleton ℝ y) := by
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff
    refine ⟨D, ?_, ?_⟩
    · refine ⟨{z | HasDerivAt φ (k * q z) z}, hphi, ?_⟩
      intro z hz
      simpa [D] using hz.hasFDerivAt
    · dsimp [D]
      exact hDcont.contDiffAt.comp t hcoeff
  have hAcd : ContDiffAt ℝ 2 A t := by
    change ContDiffAt ℝ 2 (fun z => c / Real.sqrt (q z)) t
    have hsqrt : ContDiffAt ℝ 2 (fun z : ℝ => Real.sqrt (q z)) t :=
      (Real.contDiffAt_sqrt (ne_of_gt hqt)).comp t hq
    have hinv := hsqrt.inv (ne_of_gt (Real.sqrt_pos.2 hqt))
    simpa [div_eq_mul_inv] using contDiffAt_const.mul hinv
  have hGcd : ContDiffAt ℝ 2 G t := by
    change ContDiffAt ℝ 2 ((fun x : ℝ => Real.cos x) ∘ φ) t
    exact Real.contDiff_cos.contDiffAt.comp t hphiCD
  have hAdiff : DifferentiableAt ℝ A t := hAcd.differentiableAt (by norm_num)
  have hGdiff : DifferentiableAt ℝ G t := hGcd.differentiableAt (by norm_num)
  have hAderivDiff : DifferentiableAt ℝ (deriv A) t :=
    (hAcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hGderivDiff : DifferentiableAt ℝ (deriv G) t :=
    (hGcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hVcd : ContDiffAt ℝ 2 (fun z => A z * G z) t := hAcd.mul hGcd
  have hnear : ∀ᶠ z in nhds t, DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ G z := by
    filter_upwards [hAcd.eventually (by norm_num), hGcd.eventually (by norm_num)] with z hAz hGz
    exact ⟨hAz.differentiableAt (by norm_num), hGz.differentiableAt (by norm_num)⟩
  have hphiAt := hphi.self_of_nhds
  have hphiDiff : DifferentiableAt ℝ φ t := hphiAt.differentiableAt
  have hphiDeriv : deriv φ t = k * q t := hphiAt.deriv
  have hGderiv : deriv G t = -(k * q t) * Real.sin (φ t) := by
    change deriv ((fun x : ℝ => Real.cos x) ∘ φ) t = _
    rw [deriv_comp t Real.differentiableAt_cos hphiDiff]
    simp [hphiDeriv]
    ring
  have hFirst : deriv (fun z => A z * G z) t =
      deriv A t * G t + A t * deriv G t := by
    rw [deriv_fun_mul hAdiff hGdiff]
  have hGderivNear : deriv G =ᶠ[nhds t]
      (fun z => -(k * q z) * Real.sin (φ z)) := by
    filter_upwards [hphi] with z hz
    change deriv ((fun x : ℝ => Real.cos x) ∘ φ) z = _
    rw [deriv_comp z Real.differentiableAt_cos hz.differentiableAt]
    simp only [Real.deriv_cos]
    rw [hz.deriv]
    ring
  have hleftDiff : DifferentiableAt ℝ (fun z : ℝ => -(k * q z)) t :=
    (hqDiff.const_mul k).neg
  have hsinDiff : DifferentiableAt ℝ (fun z : ℝ => Real.sin (φ z)) t :=
    Real.differentiableAt_sin.comp t hphiDiff
  have hleftDeriv : deriv (fun z : ℝ => -(k * q z)) t = -(k * deriv q t) := by
    exact (hqDiff.hasDerivAt.const_mul k).neg.deriv
  have hsinDeriv : deriv (fun z : ℝ => Real.sin (φ z)) t =
      Real.cos (φ t) * (k * q t) := by
    change deriv ((fun x : ℝ => Real.sin x) ∘ φ) t = _
    rw [deriv_comp t Real.differentiableAt_sin hphiDiff]
    simp [hphiDeriv]
  have hGsecond : deriv (deriv G) t =
      -(k * deriv q t) * Real.sin (φ t) -
        (k * q t) * (Real.cos (φ t) * (k * q t)) := by
    rw [hGderivNear.deriv_eq, deriv_fun_mul hleftDiff hsinDiff, hleftDeriv, hsinDeriv]
    ring
  have hcancel : 2 * deriv A t * q t + A t * deriv q t = 0 := by
    change 2 * deriv (SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q) t * q t +
      SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA c q t * deriv q t = 0
    rw [wrA_deriv_formula c q t hqDiff hqt,
      SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Defs.wrA]
    have hs : Real.sqrt (q t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hqt)
    have hs2 : Real.sqrt (q t) ^ 2 = q t := Real.sq_sqrt hqt.le
    field_simp [hs]
    rw [hs2]
    <;> ring
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · change ContDiffAt ℝ 2 (fun z => A z * G z) t
    exact hVcd
  · change deriv (fun z => A z * G z) t =
      deriv A t * G t - A t * (k * q t) * Real.sin (φ t)
    rw [hFirst, hGderiv]
    ring
  · change deriv (deriv (fun z => A z * G z)) t +
      k ^ 2 * q t ^ 2 * (A t * G t) = deriv (deriv A) t * G t
    rw [wrSecondProduct A G t hAdiff hGdiff hAderivDiff hGderivDiff hnear,
      hGsecond, hGderiv]
    calc
      _ = deriv (deriv A) t * G t -
          (k * Real.sin (φ t)) * (2 * deriv A t * q t + A t * deriv q t) := by ring
      _ = deriv (deriv A) t * G t := by rw [hcancel]; ring


end SphereLib.Slepian.Internal.BulkVariance.WkbResidual.Identity
