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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel

/-! The proof of `OscillatoryBound`. -/

namespace SphereLib.Analysis.Internal.OscillatoryBound.Proof

theorem oscWeightedBound
    (R u v : ℝ) (hR : 1 ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (F f : ℝ → ℝ)
    (hFcont : ContinuousOn F (Set.uIcc 1 R))
    (hfcont : ContinuousOn f (Set.uIcc 1 R))
    (hFderiv : ∀ x ∈ Set.uIcc 1 R, HasDerivAt F (f x) x)
    (hFbound : ∀ x ∈ Set.uIcc 1 R, |F x| ≤ 1 / 2) :
    |∫ w in (1 : ℝ)..R, f w / ((u + w) * (w + v))| ≤
      1 / ((1 + u) * (1 + v)) := by
  let q : ℝ → ℝ := fun x => 1 / ((u + x) * (x + v))
  let q' : ℝ → ℝ := fun x => -((u + x) + (x + v)) / ((u + x) ^ 2 * (x + v) ^ 2)
  have hxIcc : ∀ x ∈ Set.uIcc (1 : ℝ) R, x ∈ Set.Icc (1 : ℝ) R := by
    intro x hx
    simpa [Set.uIcc_of_le hR] using hx
  have hApos : ∀ x ∈ Set.uIcc (1 : ℝ) R, 0 < u + x := by
    intro x hx
    have := (hxIcc x hx).1
    linarith
  have hBpos : ∀ x ∈ Set.uIcc (1 : ℝ) R, 0 < x + v := by
    intro x hx
    have := (hxIcc x hx).1
    linarith
  have hdenpos : ∀ x ∈ Set.uIcc (1 : ℝ) R, 0 < (u + x) * (x + v) := by
    intro x hx
    exact mul_pos (hApos x hx) (hBpos x hx)
  have hdencont : ContinuousOn (fun x : ℝ => (u + x) * (x + v)) (Set.uIcc 1 R) := by
    fun_prop
  have hqcont : ContinuousOn q (Set.uIcc 1 R) := by
    dsimp [q]
    exact continuousOn_const.div hdencont (by
      intro x hx
      exact ne_of_gt (hdenpos x hx))
  have hq'cont : ContinuousOn q' (Set.uIcc 1 R) := by
    dsimp [q']
    apply (by fun_prop : ContinuousOn (fun x : ℝ => -((u + x) + (x + v))) (Set.uIcc 1 R)).div
    · fun_prop
    · intro x hx
      exact ne_of_gt (mul_pos (pow_pos (hApos x hx) 2) (pow_pos (hBpos x hx) 2))
  have hqI : IntervalIntegrable q MeasureTheory.volume 1 R := hqcont.intervalIntegrable
  have hq'I : IntervalIntegrable q' MeasureTheory.volume 1 R := hq'cont.intervalIntegrable
  have hfI : IntervalIntegrable f MeasureTheory.volume 1 R := hfcont.intervalIntegrable
  have hFq'I : IntervalIntegrable (fun x => F x * q' x) MeasureTheory.volume 1 R :=
    (hFcont.mul hq'cont).intervalIntegrable
  have hfqI : IntervalIntegrable (fun x => f x * q x) MeasureTheory.volume 1 R :=
    (hfcont.mul hqcont).intervalIntegrable
  have hqDeriv : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt q (q' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => u + y) 1 x := by
      simpa [add_comm] using (hasDerivAt_id x).const_add u
    have h2 : HasDerivAt (fun y : ℝ => y + v) 1 x := by
      simpa using (hasDerivAt_id x).add_const v
    have hdenD : HasDerivAt (fun y : ℝ => (u + y) * (y + v)) ((x + v) + (u + x)) x := by
      convert h1.mul h2 using 1 <;> simp
    have hi := (hasDerivAt_inv (ne_of_gt (hdenpos x hx))).comp x hdenD
    have hqD : HasDerivAt q (q' x) x := by
      dsimp [q, q']
      convert hi using 1
      · funext y
        simp [one_div]
      · field_simp [ne_of_gt (hdenpos x hx)]
        <;> ring
    exact hqD
  have hq'nonpos : ∀ x ∈ Set.uIcc (1 : ℝ) R, q' x ≤ 0 := by
    intro x hx
    dsimp [q']
    have hA := hApos x hx
    have hB := hBpos x hx
    have hnum : 0 ≤ (u + x) + (x + v) := by linarith
    have hden : 0 < (u + x) ^ 2 * (x + v) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
  have hqnonneg : ∀ x ∈ Set.uIcc (1 : ℝ) R, 0 ≤ q x := by
    intro x hx
    dsimp [q]
    exact div_nonneg (by norm_num) (le_of_lt (hdenpos x hx))
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (u := F) (u' := f) (v := q) (v' := q') hFderiv hqDeriv hfI hq'I
  rw [intervalIntegral.integral_add hfqI hFq'I] at hparts
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hqDeriv hq'I
  have hzeroI : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 1 R :=
    intervalIntegrable_const
  have hqIntNonpos : (∫ x in (1 : ℝ)..R, q' x) ≤ 0 := by
    calc
      (∫ x in (1 : ℝ)..R, q' x) ≤ ∫ x in (1 : ℝ)..R, (0 : ℝ) :=
        intervalIntegral.integral_mono_on hR hq'I hzeroI (by
          intro x hx
          have hx' : x ∈ Set.uIcc (1 : ℝ) R := by
            simpa [Set.uIcc_of_le hR] using hx
          exact hq'nonpos x hx')
      _ = 0 := by simp
  have hD : (∫ x in (1 : ℝ)..R, -q' x) = q 1 - q R := by
    rw [intervalIntegral.integral_neg, hFTC]
    ring
  have hDnonneg : 0 ≤ q 1 - q R := by
    rw [← hD]
    calc
      0 = ∫ x in (1 : ℝ)..R, (0 : ℝ) := by simp
      _ ≤ ∫ x in (1 : ℝ)..R, -q' x :=
        intervalIntegral.integral_mono_on hR hzeroI hq'I.neg (by
          intro x hx
          have hx' : x ∈ Set.uIcc (1 : ℝ) R := by
            simpa [Set.uIcc_of_le hR] using hx
          exact neg_nonneg.mpr (hq'nonpos x hx'))
  let G : ℝ := ∫ x in (1 : ℝ)..R, F x * q' x
  have hhalfI : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (-q' x)) MeasureTheory.volume 1 R :=
    hq'I.neg.const_mul (1 / 2 : ℝ)
  have hhalf : (∫ x in (1 : ℝ)..R, (1 / 2 : ℝ) * (-q' x)) = (1 / 2 : ℝ) * (q 1 - q R) := by
    rw [intervalIntegral.integral_const_mul, hD]
  have hGupper : G ≤ ∫ x in (1 : ℝ)..R, (1 / 2 : ℝ) * (-q' x) := by
    dsimp [G]
    apply intervalIntegral.integral_mono_on hR hFq'I hhalfI
    intro x hx
    have hx' : x ∈ Set.uIcc (1 : ℝ) R := by
      simpa [Set.uIcc_of_le hR] using hx
    have hprod : |F x * q' x| ≤ (1 / 2 : ℝ) * (-q' x) := by
      rw [abs_mul, abs_of_nonpos (hq'nonpos x hx')]
      have hn : 0 ≤ -q' x := neg_nonneg.mpr (hq'nonpos x hx')
      nlinarith [hFbound x hx']
    exact (abs_le.mp hprod).2
  have hGlow : -((1 / 2 : ℝ) * (q 1 - q R)) ≤ G := by
    have hlow : (∫ x in (1 : ℝ)..R, -((1 / 2 : ℝ) * (-q' x))) ≤ G := by
      dsimp [G]
      apply intervalIntegral.integral_mono_on hR hhalfI.neg hFq'I
      intro x hx
      have hx' : x ∈ Set.uIcc (1 : ℝ) R := by
        simpa [Set.uIcc_of_le hR] using hx
      have hprod : |F x * q' x| ≤ (1 / 2 : ℝ) * (-q' x) := by
        rw [abs_mul, abs_of_nonpos (hq'nonpos x hx')]
        have hn : 0 ≤ -q' x := neg_nonneg.mpr (hq'nonpos x hx')
        nlinarith [hFbound x hx']
      exact (abs_le.mp hprod).1
    rw [intervalIntegral.integral_neg, hhalf] at hlow
    exact hlow
  have hGabs : |G| ≤ (1 / 2 : ℝ) * (q 1 - q R) := by
    rw [abs_le]
    constructor
    · linarith [hGupper, hhalf]
    · linarith [hGlow]
  have hmem1 : (1 : ℝ) ∈ Set.uIcc 1 R := by
    simpa [Set.uIcc_of_le hR] using (show (1 : ℝ) ∈ Set.Icc 1 R by constructor <;> linarith)
  have hmemR : R ∈ Set.uIcc 1 R := by
    simpa [Set.uIcc_of_le hR] using (show R ∈ Set.Icc (1 : ℝ) R by constructor <;> linarith)
  have hboundary : |F R * q R - F 1 * q 1| ≤ (1 / 2 : ℝ) * q R + (1 / 2 : ℝ) * q 1 := by
    calc
      |F R * q R - F 1 * q 1| ≤ |F R * q R| + |F 1 * q 1| := abs_sub _ _
      _ = |F R| * q R + |F 1| * q 1 := by
        rw [abs_mul, abs_of_nonneg (hqnonneg R hmemR), abs_mul, abs_of_nonneg (hqnonneg 1 hmem1)]
      _ ≤ (1 / 2 : ℝ) * q R + (1 / 2 : ℝ) * q 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hFbound R hmemR) (hqnonneg R hmemR))
          (mul_le_mul_of_nonneg_right (hFbound 1 hmem1) (hqnonneg 1 hmem1))
  have hAeq : (∫ x in (1 : ℝ)..R, f x * q x) = F R * q R - F 1 * q 1 - G := by
    linarith [hparts]
  have hAabs : |∫ x in (1 : ℝ)..R, f x * q x| ≤ q 1 := by
    rw [hAeq]
    calc
      |F R * q R - F 1 * q 1 - G| ≤ |F R * q R - F 1 * q 1| + |G| := abs_sub _ _
      _ ≤ ((1 / 2 : ℝ) * q R + (1 / 2 : ℝ) * q 1) + (1 / 2 : ℝ) * (q 1 - q R) :=
        add_le_add hboundary hGabs
      _ = q 1 := by ring
  have hIntegrand : (∫ w in (1 : ℝ)..R, f w / ((u + w) * (w + v))) =
      ∫ w in (1 : ℝ)..R, f w * q w := by
    apply intervalIntegral.integral_congr
    intro w hw
    simp [q, div_eq_mul_inv]
  have hq1 : q 1 = 1 / ((1 + u) * (1 + v)) := by
    dsimp [q]
    congr 1 <;> ring
  rw [← hIntegrand, hq1] at hAabs
  exact hAabs

theorem main : ∀ R u v : ℝ, 1 ≤ R → 0 ≤ u → 0 ≤ v →
    |∫ w in (1 : ℝ)..R, Real.cos (2 * w) / ((u + w) * (w + v))| ≤ 1 / ((1 + u) * (1 + v)) ∧
    |∫ w in (1 : ℝ)..R, Real.sin (2 * w) / ((u + w) * (w + v))| ≤ 1 / ((1 + u) * (1 + v)) := by
  intro R u v hR hu hv
  constructor
  · apply oscWeightedBound R u v hR hu hv
      (fun x : ℝ => Real.sin (2 * x) / 2) (fun x : ℝ => Real.cos (2 * x))
    · fun_prop
    · fun_prop
    · intro x hx
      have hi : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa [mul_comm] using (hasDerivAt_id x).mul_const 2
      have hs := (Real.hasDerivAt_sin (2 * x)).comp x hi
      have hd : HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (Real.cos (2 * x) * 2) x := by
        simpa [Function.comp_def, mul_comm] using hs
      convert hd.div_const 2 using 1 <;> norm_num <;> ring
    · intro x hx
      rw [abs_div]
      norm_num
      nlinarith [Real.abs_sin_le_one (2 * x)]
  · apply oscWeightedBound R u v hR hu hv
      (fun x : ℝ => -(Real.cos (2 * x) / 2)) (fun x : ℝ => Real.sin (2 * x))
    · fun_prop
    · fun_prop
    · intro x hx
      have hi : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa [mul_comm] using (hasDerivAt_id x).mul_const 2
      have hc := (Real.hasDerivAt_cos (2 * x)).comp x hi
      have hd : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-Real.sin (2 * x) * 2) x := by
        simpa [Function.comp_def, mul_comm] using hc
      have hh := (hd.div_const 2).neg
      convert hh using 1 <;> norm_num <;> ring
    · intro x hx
      rw [abs_neg, abs_div]
      norm_num
      nlinarith [Real.abs_cos_le_one (2 * x)]


end SphereLib.Analysis.Internal.OscillatoryBound.Proof
