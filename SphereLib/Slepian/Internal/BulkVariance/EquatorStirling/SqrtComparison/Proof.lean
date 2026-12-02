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
import SphereLib.Slepian.Internal.BulkVariance.BinomialRate

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! The proof of `BulkVariance.EquatorStirling.SqrtComparison`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.SqrtComparison.Proof

theorem main : ∀ (p n : ℕ), 1 ≤ n → n ≤ p →
  SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate →
  ∀ (k δ q qmin : ℝ),
    1 / 2 ≤ k → 0 < δ → 0 < qmin → qmin ≤ q → 0 < q → q ≤ 1 →
    δ * k / 4 ≤ (n : ℝ) →
    (k * q) ^ 2 = 4 * (p : ℝ) * n + k - 1 / 4 →
    |Real.sqrt (k * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n) -
      Real.sqrt (2 / (Real.pi * q))| ≤
      (1 / Real.sqrt (2 / Real.pi)) *
        (17 / (4 * Real.pi * δ ^ 2) + 8 / (Real.pi * qmin * δ ^ 2)) / k := by
  intro p n hn hnp hrate k δ q qmin hk hδ hqmin hqle hq hqone hnlo hrel
  let pr : ℝ := (p : ℝ)
  let nr : ℝ := (n : ℝ)
  let bp : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p
  let bn : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n
  let rp : ℝ := Real.sqrt (Real.pi * pr) * bp
  let rn : ℝ := Real.sqrt (Real.pi * nr) * bn
  let w : ℝ := Real.sqrt (pr * nr)
  let D : ℝ := k / w
  let A : ℝ := k * bp * bn
  let B : ℝ := 2 / (Real.pi * q)
  let C : ℝ := 17 / (4 * Real.pi * δ ^ 2) + 8 / (Real.pi * qmin * δ ^ 2)
  have hnR : 0 < nr := by
    dsimp [nr]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hn)
  have hnRone : 1 ≤ nr := by
    dsimp [nr]
    exact_mod_cast hn
  have hpR : nr ≤ pr := by
    dsimp [nr, pr]
    exact_mod_cast hnp
  have hpRpos : 0 < pr := lt_of_lt_of_le hnR hpR
  have hkpos : 0 < k := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqminpos : 0 < qmin := hqmin
  have hpNat : 1 ≤ p := le_trans hn hnp
  have hbp : 0 < bp := by
    dsimp [bp]
    exact SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test p
  have hbn : 0 < bn := by
    dsimp [bn]
    exact SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test n
  have hrp : |rp - 1| ≤ 1 / (8 * pr) := by
    have h := hrate p (by exact_mod_cast hpNat)
    simpa [rp, bp, pr] using h
  have hrn : |rn - 1| ≤ 1 / (8 * nr) := by
    have h := hrate n (by exact_mod_cast hn)
    simpa [rn, bn, nr] using h
  have hpRateN : |rp - 1| ≤ 1 / (8 * nr) := by
    calc
      |rp - 1| ≤ 1 / (8 * pr) := hrp
      _ ≤ 1 / (8 * nr) := by
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * pr)
          (by positivity : (0 : ℝ) < 8 * nr)).2
        nlinarith
  have hrnabs : |rn| ≤ 9 / 8 := by
    have htri : |rn| ≤ |rn - 1| + 1 := by
      calc
        |rn| = |(rn - 1) + 1| := by congr 1 <;> ring
        _ ≤ |rn - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ = |rn - 1| + 1 := by norm_num
    have hsmall : 1 / (8 * nr) ≤ 1 / 8 := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * nr)
        (by norm_num : (0 : ℝ) < 8)).2
      nlinarith only [hnRone]
    linarith
  have hfac : |rp * rn - 1| ≤ 17 / (64 * nr) := by
    have hsplit : rp * rn - 1 = (rp - 1) * rn + (rn - 1) := by ring
    calc
      |rp * rn - 1| = |(rp - 1) * rn + (rn - 1)| := by rw [hsplit]
      _ ≤ |(rp - 1) * rn| + |rn - 1| := abs_add_le _ _
      _ = |rp - 1| * |rn| + |rn - 1| := by rw [abs_mul]
      _ ≤ (1 / (8 * nr)) * (9 / 8) + 1 / (8 * nr) := by
        apply add_le_add
        · exact mul_le_mul hpRateN hrnabs (abs_nonneg _) (by positivity)
        · exact hrn
      _ = 17 / (64 * nr) := by ring
  have hwpos : 0 < w := by
    dsimp [w]
    positivity
  have hwroot : Real.sqrt (Real.pi * pr) * Real.sqrt (Real.pi * nr) = Real.pi * w := by
    calc
      Real.sqrt (Real.pi * pr) * Real.sqrt (Real.pi * nr) =
          (Real.sqrt Real.pi * Real.sqrt pr) * (Real.sqrt Real.pi * Real.sqrt nr) := by
            rw [Real.sqrt_mul (le_of_lt hpi), Real.sqrt_mul (le_of_lt hpi)]
      _ = Real.pi * w := by
            rw [show w = Real.sqrt pr * Real.sqrt nr by
              dsimp [w]; rw [Real.sqrt_mul (by positivity : 0 ≤ pr)]]
            calc
              Real.sqrt Real.pi * Real.sqrt pr * (Real.sqrt Real.pi * Real.sqrt nr) =
                  (Real.sqrt Real.pi) ^ 2 * (Real.sqrt pr * Real.sqrt nr) := by ring
              _ = Real.pi * (Real.sqrt pr * Real.sqrt nr) := by
                  rw [Real.sq_sqrt (le_of_lt hpi)]
  have hrootfac : rp * rn = (Real.pi * w) * (bp * bn) := by
    dsimp [rp, rn]
    calc
      (Real.sqrt (Real.pi * pr) * bp) * (Real.sqrt (Real.pi * nr) * bn) =
          (Real.sqrt (Real.pi * pr) * Real.sqrt (Real.pi * nr)) * (bp * bn) := by ring
      _ = (Real.pi * w) * (bp * bn) := by rw [hwroot]
  have hAform : A = (D / Real.pi) * (rp * rn) := by
    dsimp [A, D]
    rw [hrootfac]
    field_simp [ne_of_gt hpi, ne_of_gt hwpos]
  have hDpos : 0 < D := by
    dsimp [D]
    exact div_pos hkpos hwpos
  have hDupper : D ≤ 4 / δ := by
    have hrootlo : nr ≤ w := by
      have hsq : nr ^ 2 ≤ pr * nr := by
        have h := mul_nonneg hnR.le (sub_nonneg.mpr hpR)
        nlinarith only [h]
      calc
        nr = Real.sqrt (nr ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnR.le]
        _ ≤ Real.sqrt (pr * nr) := Real.sqrt_le_sqrt hsq
    dsimp [D]
    apply (div_le_div_iff₀ hwpos (by positivity : (0 : ℝ) < δ)).2
    nlinarith only [hnlo, hrootlo]
  let s : ℝ := 2 * w
  let x : ℝ := k * q
  have hspos : 0 < s := by dsimp [s]; positivity
  have hsSq : s ^ 2 = 4 * pr * nr := by
    dsimp [s, w]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ pr * nr)]
    ring
  have hrel' : (k * q) ^ 2 = 4 * pr * nr + k - 1 / 4 := by
    simpa [pr, nr] using hrel
  have hxSq : x ^ 2 = s ^ 2 + k - 1 / 4 := by
    change (k * q) ^ 2 = (2 * w) ^ 2 + k - 1 / 4
    rw [hrel', hsSq]
  have hxpos : 0 < x := by dsimp [x]; exact mul_pos hkpos hq
  have hdenpos : 0 < s * (x + s) := by positivity
  have hsEq : s = 2 * w := by rfl
  have hkw : k / w = 2 * k / s := by
    rw [hsEq]
    field_simp [ne_of_gt hwpos]
  have hdiff : D - 2 / q = (2 / q) * (k - 1 / 4) / (s * (x + s)) := by
    rw [show D = k / w by rfl, hkw]
    field_simp [ne_of_gt hq, ne_of_gt hspos, ne_of_gt hdenpos]
    dsimp [x]
    nlinarith [hxSq]
  have hdiffnonneg : 0 ≤ D - 2 / q := by
    rw [hdiff]
    have hkquarter : 0 ≤ k - 1 / 4 := by linarith
    positivity
  have hdenlow : 4 * nr ^ 2 ≤ s * (x + s) := by
    have hpx : 0 ≤ pr - nr := sub_nonneg.mpr hpR
    have hsnr : nr ≤ w := by
      have hsq : nr ^ 2 ≤ pr * nr := by
        have h := mul_nonneg hnR.le (sub_nonneg.mpr hpR)
        nlinarith only [h]
      calc
        nr = Real.sqrt (nr ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnR.le]
        _ ≤ Real.sqrt (pr * nr) := Real.sqrt_le_sqrt hsq
    have hsxn : 0 ≤ s * x := mul_nonneg hspos.le hxpos.le
    have hwsq : w ^ 2 = pr * nr := by
      change (Real.sqrt (pr * nr)) ^ 2 = pr * nr
      exact Real.sq_sqrt (by positivity)
    have hnrw : nr ^ 2 ≤ w ^ 2 := by
      have h := mul_nonneg (sub_nonneg.mpr hsnr) (by positivity : 0 ≤ w + nr)
      nlinarith only [h]
    have hsw : 4 * nr ^ 2 ≤ s ^ 2 := by
      change 4 * nr ^ 2 ≤ (2 * w) ^ 2
      nlinarith only [hnrw]
    rw [show s * (x + s) = s * x + s ^ 2 by ring]
    exact le_trans hsw (by nlinarith only [hsxn])
  have hfrac1 :
      (2 / q) * (k - 1 / 4) / (s * (x + s)) ≤ k / (2 * q * nr ^ 2) := by
    have hkq : 0 ≤ k - 1 / 4 := by linarith
    apply (div_le_div_iff₀ hdenpos (by positivity : (0 : ℝ) < 2 * q * nr ^ 2)).2
    field_simp [ne_of_gt hq, ne_of_gt hnR]
    have hden : 0 ≤ s * (x + s) - 4 * nr ^ 2 := sub_nonneg.mpr hdenlow
    nlinarith only [mul_nonneg hkpos.le hden, sq_nonneg nr]
  have hnDelta : δ * k ≤ 4 * nr := by nlinarith only [hnlo]
  have hsquareDelta : (δ * k) ^ 2 ≤ (4 * nr) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hnDelta)
      (by positivity : 0 ≤ 4 * nr + δ * k)
    nlinarith only [h]
  have hfrac2 : k / (2 * q * nr ^ 2) ≤ 8 / (qmin * δ ^ 2 * k) := by
    have hcross : qmin * (δ * k) ^ 2 ≤ q * (4 * nr) ^ 2 := by
      calc
        qmin * (δ * k) ^ 2 ≤ q * (δ * k) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hqle (sq_nonneg (δ * k))
        _ ≤ q * (4 * nr) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hsquareDelta hq.le
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * q * nr ^ 2)
      (by positivity : (0 : ℝ) < qmin * δ ^ 2 * k)).2
    nlinarith only [hcross]
  have hbaseerr : |D / Real.pi - B| ≤ 8 / (Real.pi * qmin * δ ^ 2 * k) := by
    have hexact : D / Real.pi - B =
        ((2 / q) * (k - 1 / 4) / (s * (x + s))) / Real.pi := by
      dsimp [B]
      calc
        D / Real.pi - 2 / (Real.pi * q) = (D - 2 / q) / Real.pi := by ring
        _ = ((2 / q) * (k - 1 / 4) / (s * (x + s))) / Real.pi := by rw [hdiff]
    have hbaseD_nonneg : 0 ≤ D / Real.pi - B := by
      have heq : D / Real.pi - B = (D - 2 / q) / Real.pi := by
        dsimp [B]
        ring
      rw [heq]
      exact div_nonneg hdiffnonneg hpi.le
    have hbase_nonneg : 0 ≤
        ((2 / q) * (k - 1 / 4) / (s * (x + s))) / Real.pi := by
      rw [← hexact]
      exact hbaseD_nonneg
    rw [hexact, abs_of_nonneg hbase_nonneg]
    · calc
        ((2 / q) * (k - 1 / 4) / (s * (x + s))) / Real.pi ≤
            (k / (2 * q * nr ^ 2)) / Real.pi := by
              exact div_le_div_of_nonneg_right hfrac1 (le_of_lt hpi)
        _ ≤ (8 / (qmin * δ ^ 2 * k)) / Real.pi := by
              exact div_le_div_of_nonneg_right hfrac2 (by positivity)
        _ = 8 / (Real.pi * qmin * δ ^ 2 * k) := by field_simp <;> ring
  have hterm1 : |D / Real.pi| * |rp * rn - 1| ≤
      17 / (4 * Real.pi * δ ^ 2 * k) := by
    have hDpi : |D / Real.pi| ≤ 4 / (Real.pi * δ) := by
      rw [abs_of_nonneg (div_nonneg hDpos.le hpi.le)]
      calc
        D / Real.pi ≤ (4 / δ) / Real.pi := div_le_div_of_nonneg_right hDupper hpi.le
        _ = 4 / (Real.pi * δ) := by field_simp <;> ring
    have hprod : |D / Real.pi| * |rp * rn - 1| ≤
        (4 / (Real.pi * δ)) * (17 / (64 * nr)) :=
      mul_le_mul hDpi hfac (abs_nonneg _) (by positivity)
    calc
      |D / Real.pi| * |rp * rn - 1| ≤
          (4 / (Real.pi * δ)) * (17 / (64 * nr)) := hprod
      _ ≤ 17 / (4 * Real.pi * δ ^ 2 * k) := by
        rw [show (4 / (Real.pi * δ)) * (17 / (64 * nr)) =
          17 / (16 * Real.pi * δ * nr) by field_simp <;> ring]
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.pi * δ * nr)
          (by positivity : (0 : ℝ) < 4 * Real.pi * δ ^ 2 * k)).2
        have hmul := mul_le_mul_of_nonneg_left hnDelta
          (by positivity : (0 : ℝ) ≤ 68 * Real.pi * δ)
        nlinarith only [hmul]
  have hAbound : |A - B| ≤ C / k := by
    rw [hAform]
    have hsplit : (D / Real.pi) * (rp * rn) - B =
        (D / Real.pi) * (rp * rn - 1) + (D / Real.pi - B) := by ring
    calc
      |(D / Real.pi) * (rp * rn) - B| =
          |(D / Real.pi) * (rp * rn - 1) + (D / Real.pi - B)| := by rw [hsplit]
      _ ≤ |(D / Real.pi) * (rp * rn - 1)| + |D / Real.pi - B| := abs_add_le _ _
      _ = |D / Real.pi| * |rp * rn - 1| + |D / Real.pi - B| := by rw [abs_mul]
      _ ≤ 17 / (4 * Real.pi * δ ^ 2 * k) +
          8 / (Real.pi * qmin * δ ^ 2 * k) := add_le_add hterm1 hbaseerr
      _ = C / k := by dsimp [C]; field_simp <;> ring
  have hApos : 0 < A := by dsimp [A, bp, bn]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBfloor : 2 / Real.pi ≤ B := by
    dsimp [B]
    apply (div_le_div_iff₀ hpi (by positivity : (0 : ℝ) < Real.pi * q)).2
    have h := mul_nonneg hpi.le (sub_nonneg.mpr (by linarith : q ≤ 1))
    nlinarith only [h]
  have hrootfloor : Real.sqrt (2 / Real.pi) ≤ Real.sqrt B := Real.sqrt_le_sqrt hBfloor
  have hrootBpos : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  have hrootfloorpos : 0 < Real.sqrt (2 / Real.pi) := by positivity
  have hrootsum : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  have hrootprod :
      |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) = |A - B| := by
    have hAsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hApos)
    have hBsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hBpos)
    have hsquares : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
      nlinarith only [hAsq, hBsq]
    calc
      |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) =
          |Real.sqrt A - Real.sqrt B| * |Real.sqrt A + Real.sqrt B| := by
            rw [abs_of_nonneg hrootsum]
      _ = |(Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B)| := by rw [abs_mul]
      _ = |A - B| := by rw [hsquares]
  have hsqrtbound : |Real.sqrt A - Real.sqrt B| ≤ |A - B| / Real.sqrt B := by
    apply (le_div_iff₀ hrootBpos).2
    calc
      |Real.sqrt A - Real.sqrt B| * Real.sqrt B ≤
          |Real.sqrt A - Real.sqrt B| * (Real.sqrt A + Real.sqrt B) :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.sqrt_nonneg A]) (abs_nonneg _)
      _ = |A - B| := hrootprod
  have hnumNonneg : 0 ≤ C / k := by
    dsimp [C]
    positivity
  have hlast : (C / k) / Real.sqrt B ≤ (C / k) / Real.sqrt (2 / Real.pi) := by
    apply (div_le_div_iff₀ hrootBpos hrootfloorpos).2
    exact mul_le_mul_of_nonneg_left hrootfloor hnumNonneg
  have hsqrtfinal : |Real.sqrt A - Real.sqrt B| ≤ (1 / Real.sqrt (2 / Real.pi)) * (C / k) := by
    calc
      |Real.sqrt A - Real.sqrt B| ≤ |A - B| / Real.sqrt B := hsqrtbound
      _ ≤ (C / k) / Real.sqrt B := div_le_div_of_nonneg_right hAbound hrootBpos.le
      _ ≤ (C / k) / Real.sqrt (2 / Real.pi) := hlast
      _ = (1 / Real.sqrt (2 / Real.pi)) * (C / k) := by ring
  have hfinal : |Real.sqrt A - Real.sqrt B| ≤
      (1 / Real.sqrt (2 / Real.pi)) * C / k := by
    calc
      |Real.sqrt A - Real.sqrt B| ≤
          (1 / Real.sqrt (2 / Real.pi)) * (C / k) := hsqrtfinal
      _ = (1 / Real.sqrt (2 / Real.pi)) * C / k := by
          field_simp [ne_of_gt hkpos] <;> ring
  simpa [A, B, C, bp, bn] using hfinal


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.SqrtComparison.Proof
