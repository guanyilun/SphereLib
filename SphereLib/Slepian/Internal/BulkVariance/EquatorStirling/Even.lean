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
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs
import SphereLib.Slepian.Internal.BulkVariance.BinomialRate
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.SqrtComparison.Proof

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs

/-! The proof of `BulkVariance.EquatorStirling.Even`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even

theorem even_halves (l m : ℕ) (hml : m ≤ l) (he : Even (l - m)) :
    2 * ((l - m) / 2) = l - m ∧ 2 * ((l + m) / 2) = l + m := by
  rcases he with ⟨r, hr⟩
  omega

theorem even_halves_real (l m : ℕ) (hml : m ≤ l) (he : Even (l - m)) :
    2 * (((l - m) / 2 : ℕ) : ℝ) = (l : ℝ) - m ∧
    2 * (((l + m) / 2 : ℕ) : ℝ) = (l : ℝ) + m := by
  have hh := even_halves l m hml he
  constructor
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2

theorem equator_q_bounds (ρ : ℝ) (l m : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmρ : (m : ℝ) ≤ ρ * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) :
    Real.sqrt (1 - ρ ^ 2) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) ∧
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) ≤ 1 := by
  let k := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
  have hk : 0 < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; positivity
  have hr : 0 ≤ (m : ℝ) / k := div_nonneg (Nat.cast_nonneg m) (le_of_lt hk)
  have hrle : (m : ℝ) / k ≤ ρ := (div_le_iff₀ hk).2 (by simpa [k] using hmρ)
  have hradρ : 0 < 1 - ρ ^ 2 := by
    calc
      0 < (1 - ρ) * (1 + ρ) := mul_pos (sub_pos.mpr hρ1) (by linarith)
      _ = 1 - ρ ^ 2 := by ring
  have hrad : 0 ≤ 1 - ((m : ℝ) / k) ^ 2 := by nlinarith
  have hcomp : 1 - ρ ^ 2 ≤ 1 - ((m : ℝ) / k) ^ 2 := by
    nlinarith [sq_nonneg (ρ - (m : ℝ) / k)]
  have hform : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) =
      Real.sqrt (1 - ((m : ℝ) / k) ^ 2) := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    simp [Real.sin_pi_div_two]
  constructor
  · rw [hform]
    exact Real.sqrt_le_sqrt hcomp
  · rw [hform]
    calc
      Real.sqrt (1 - ((m : ℝ) / k) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((m : ℝ) / k)])
      _ = 1 := by norm_num

theorem equator_even_relation (l m : ℕ) (hml : m ≤ l) (he : Even (l - m)) :
    let p := (l + m) / 2
    let n := (l - m) / 2
    let k := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
    let q := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2)
    (k * q) ^ 2 = 4 * (p : ℝ) * n + k - 1 / 4 := by
  dsimp
  set p : ℕ := (l + m) / 2
  set n : ℕ := (l - m) / 2
  set k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
  set q : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2)
  have hhalves := even_halves_real l m hml he
  have hp2 : 2 * (p : ℝ) = (l : ℝ) + m := by simpa [p] using hhalves.2
  have hn2 : 2 * (n : ℝ) = (l : ℝ) - m := by simpa [n] using hhalves.1
  have hprod : 4 * (p : ℝ) * n = (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    calc
      4 * (p : ℝ) * n = (2 * (p : ℝ)) * (2 * (n : ℝ)) := by ring
      _ = ((l : ℝ) + m) * ((l : ℝ) - m) := by rw [hp2, hn2]
      _ = (l : ℝ) ^ 2 - (m : ℝ) ^ 2 := by ring
  have hkpos : 0 < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; positivity
  have hmlR : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
  have hmk : (m : ℝ) < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; linarith
  have hr : 0 ≤ (m : ℝ) / k := div_nonneg (Nat.cast_nonneg m) (le_of_lt hkpos)
  have hrlt : (m : ℝ) / k < 1 := (div_lt_one₀ hkpos).2 hmk
  have hrad : 0 ≤ 1 - ((m : ℝ) / k) ^ 2 := by nlinarith
  have hqform : q = Real.sqrt (1 - ((m : ℝ) / k) ^ 2) := by
    dsimp [q, k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    simp [Real.sin_pi_div_two]
  have hq2 : q ^ 2 = 1 - ((m : ℝ) / k) ^ 2 := by rw [hqform, Real.sq_sqrt hrad]
  have hbase : (k * q) ^ 2 = k ^ 2 - (m : ℝ) ^ 2 := by
    rw [mul_pow, hq2]
    field_simp [ne_of_gt hkpos]
  dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] at hbase ⊢
  rw [hbase, hprod]
  ring

theorem binom_le_nine_eighths (hrate : SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate) (n : ℕ) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ≤ 9 / 8 := by
  by_cases hn : n = 0
  · rw [hn]
    norm_num [SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom]
  · have hnpos : 1 ≤ n := by omega
    have hr := hrate n hnpos
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
    have hfrac : 1 / (8 * (n : ℝ)) ≤ 1 / 8 := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 8 * (n:ℝ)) (by norm_num : (0:ℝ) < 8)).2
      nlinarith
    have hprod : Real.sqrt (Real.pi * (n : ℝ)) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ≤ 9 / 8 := by
      have hh := abs_le.mp hr
      nlinarith [hh.2, hfrac]
    have hroot : 1 ≤ Real.sqrt (Real.pi * (n : ℝ)) := by
      have hp : 1 ≤ Real.pi * (n : ℝ) := by nlinarith [Real.pi_gt_three]
      simpa using Real.sqrt_le_sqrt hp
    have hbnonneg : 0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n := by
      dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom]
      positivity
    calc
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ≤ Real.sqrt (Real.pi * (n : ℝ)) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n := by
        nlinarith [mul_le_mul_of_nonneg_right hroot hbnonneg]
      _ ≤ 9 / 8 := hprod

theorem real_mul_three_nonneg (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (x * y) * z := by
  exact mul_nonneg (mul_nonneg hx hy) hz

theorem t3binom_nonneg (n : ℕ) : (0 : ℝ) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n :=
  le_of_lt (SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test n)

theorem main : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esEven := by
  unfold SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esEven
  intro hrate ρ hρ0 hρ1
  let δ : ℝ := 1 - ρ
  let qmin : ℝ := Real.sqrt (1 - ρ ^ 2)
  let K : ℝ := 4 / δ
  let S : ℝ := (9 / 8) * (1 + K) + 1 / Real.sqrt qmin
  let D : ℝ := (1 / Real.sqrt (2 / Real.pi)) *
    (17 / (4 * Real.pi * δ ^ 2) + 8 / (Real.pi * qmin * δ ^ 2))
  let C : ℝ := K * S + D + 1
  have hδ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hδle : δ ≤ 1 := by change 1 - ρ ≤ 1; linarith only [hρ0]
  have hrad : 0 < 1 - ρ ^ 2 := by
    calc
      0 < (1 - ρ) * (1 + ρ) := mul_pos (sub_pos.mpr hρ1) (by linarith)
      _ = 1 - ρ ^ 2 := by ring
  have hqmin : 0 < qmin := by simpa [qmin] using Real.sqrt_pos.2 hrad
  have hqminle : qmin ≤ 1 := by
    dsimp [qmin]
    calc
      Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ρ])
      _ = 1 := by norm_num
  have hK : 0 < K := by dsimp [K]; exact div_pos (by norm_num) (by simpa [δ] using hδ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmallcore : K * S ≤ C := by dsimp [C]; linarith [hD]
  have hDcore : D ≤ C := by
    dsimp [C]
    have hKS : 0 ≤ K * S := mul_nonneg hK.le hS
    linarith [hKS]
  have hsmallbound : S ≤ C / K := by
    apply (le_div_iff₀ hK).2
    calc
      S * K ≤ K * S := by rw [mul_comm]
      _ ≤ C := hsmallcore
  refine ⟨C, hC, ?_⟩
  intro l m hml he hmρ
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
  let p : ℕ := (l + m) / 2
  let n : ℕ := (l - m) / 2
  let bp : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p
  let bn : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n
  let q : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2)
  let A : ℝ := Real.sqrt (k * bp * bn)
  let B : ℝ := Real.sqrt (2 / (Real.pi * q))
  have hk : 0 < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; positivity
  have hkhalf : 1 / 2 ≤ k := by
    change (1 / 2 : ℝ) ≤ (l : ℝ) + 1 / 2
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith only [hl0]
  have hmρ' : (m : ℝ) ≤ ρ * ((l : ℝ) + 1 / 2) := by simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] using hmρ
  have hqb := equator_q_bounds ρ l m hρ0 hρ1 hmρ
  have hqlo : qmin ≤ q := by
    change Real.sqrt (1 - ρ ^ 2) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2)
    exact hqb.1
  have hqhi : q ≤ 1 := by
    change SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) ≤ 1
    exact hqb.2
  have hqpos : 0 < q := lt_of_lt_of_le hqmin hqlo
  have hbp0 := (SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test p).le
  have hbn0 := (SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test n).le
  have hbpup : bp ≤ 9 / 8 := by simpa [bp] using binom_le_nine_eighths hrate p
  have hbnup : bn ≤ 9 / 8 := by simpa [bn] using binom_le_nine_eighths hrate n
  have hAprod0 := real_mul_three_nonneg k bp bn (le_of_lt hk) hbp0 hbn0
  have hA2 : A ^ 2 = k * bp * bn := by
    change (Real.sqrt (k * bp * bn)) ^ 2 = k * bp * bn
    exact Real.sq_sqrt (by simpa [mul_assoc] using hAprod0)
  have hBform : B = Real.sqrt (2 / Real.pi) / Real.sqrt q := by
    dsimp [B]
    have harg : 2 / (Real.pi * q) = (2 / Real.pi) / q := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hqpos]
    rw [harg, Real.sqrt_div (by positivity)]
  have hBsmallBase : B ≤ 1 / Real.sqrt qmin := by
    rw [hBform]
    have harg : 2 / Real.pi ≤ 1 := by
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.pi_gt_three]
    have hnumle : Real.sqrt (2 / Real.pi) ≤ 1 := by
      calc
        Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt harg
        _ = 1 := by norm_num
    have hrootcomp : Real.sqrt qmin ≤ Real.sqrt q := Real.sqrt_le_sqrt hqlo
    have hrecip : 1 / Real.sqrt q ≤ 1 / Real.sqrt qmin := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.2 hqpos) (Real.sqrt_pos.2 hqmin)).2
      simpa using hrootcomp
    have hrecip0 : 0 ≤ 1 / Real.sqrt q := by positivity
    calc
      Real.sqrt (2 / Real.pi) / Real.sqrt q = Real.sqrt (2 / Real.pi) * (1 / Real.sqrt q) := by ring
      _ ≤ 1 * (1 / Real.sqrt q) := mul_le_mul_of_nonneg_right hnumle hrecip0
      _ ≤ 1 / Real.sqrt qmin := by simpa using hrecip
  have htarget : |A - B| ≤ C / k := by
    by_cases hlarge : K ≤ k
    · have hlarge' : 4 / δ ≤ k := by simpa [K] using hlarge
      have hthresh : 4 ≤ δ * k := by simpa [mul_comm] using (div_le_iff₀ (by simpa [δ] using hδ)).mp hlarge'
      have hhalf := even_halves_real l m hml he
      have hp2 : 2 * (p : ℝ) = (l : ℝ) + m := by simpa [p] using hhalf.2
      have hn2 : 2 * (n : ℝ) = (l : ℝ) - m := by simpa [n] using hhalf.1
      have hlow : δ * k / 2 - 1 / 4 ≤ (n : ℝ) := by
        dsimp [δ, k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
        nlinarith [hmρ', hn2]
      have hbulk : δ * k / 4 ≤ (n : ℝ) := by nlinarith [hlow, hthresh]
      have hnNat : 0 < n := by
        have hnR : 1 ≤ (n : ℝ) := by nlinarith [hbulk, hthresh]
        exact_mod_cast hnR
      have hpn : n ≤ p := by dsimp [n, p]; omega
      have hrel0 := equator_even_relation l m hml he
      have hrel : (k * q) ^ 2 = 4 * (p : ℝ) * n + k - 1 / 4 := by
        simpa [k, p, n, q] using hrel0
      have hP054 := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.SqrtComparison.Proof.main p n hnNat hpn hrate
        k δ q qmin hkhalf (by simpa [δ] using hδ) hqmin hqlo hqpos hqhi hbulk hrel
      have hP054' : |A - B| ≤ D / k := by
        dsimp [A, B, bp, bn, D]
        exact hP054
      calc
        |A - B| ≤ D / k := hP054'
        _ ≤ C / k := div_le_div_of_nonneg_right hDcore (le_of_lt hk)
    · have hsmall : k ≤ K := le_of_not_ge hlarge
      have hA2bound : A ^ 2 ≤ K * (9 / 8) ^ 2 := by
        rw [hA2]
        have hprod : bp * bn ≤ (9 / 8) ^ 2 := by
          calc
            bp * bn ≤ bp * (9 / 8) := mul_le_mul_of_nonneg_left hbnup hbp0
            _ ≤ (9 / 8) * (9 / 8) := mul_le_mul_of_nonneg_right hbpup (by norm_num)
            _ = (9 / 8) ^ 2 := by ring
        calc
          k * bp * bn = k * (bp * bn) := by ring
          _ ≤ K * (bp * bn) := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hbp0 hbn0)
          _ ≤ K * (9 / 8) ^ 2 := mul_le_mul_of_nonneg_left hprod (le_of_lt hK)
      have hAsmall : A ≤ (9 / 8) * (1 + K) := by
        have hR : 0 ≤ (9 / 8) * (1 + K) := by positivity
        apply Real.sqrt_le_iff.mpr
        constructor
        · exact hR
        · calc
            k * bp * bn = A ^ 2 := hA2.symm
            _ ≤ K * (9 / 8) ^ 2 := hA2bound
            _ ≤ ((9 / 8) * (1 + K)) ^ 2 := by nlinarith only [hK.le, sq_nonneg K]
      have hsum : |A - B| ≤ S := by
        dsimp [S]
        calc
          |A - B| ≤ |A| + |B| := by
            calc
              |A - B| ≤ |A - 0| + |0 - B| := abs_sub_le A 0 B
              _ = |A| + |B| := by simp
          _ = A + B := by
            change |Real.sqrt (k * bp * bn)| + |Real.sqrt (2 / (Real.pi * q))| =
              Real.sqrt (k * bp * bn) + Real.sqrt (2 / (Real.pi * q))
            rw [abs_of_nonneg (Real.sqrt_nonneg (k * bp * bn)), abs_of_nonneg (Real.sqrt_nonneg (2 / (Real.pi * q)))]
          _ ≤ (9 / 8) * (1 + K) + 1 / Real.sqrt qmin := add_le_add hAsmall hBsmallBase
      have hmul1 : k * |A - B| ≤ k * S := mul_le_mul_of_nonneg_left hsum (le_of_lt hk)
      have hmul2 : k * S ≤ K * S := mul_le_mul_of_nonneg_right hsmall hS
      have hmul : k * |A - B| ≤ C := le_trans hmul1 (le_trans hmul2 hsmallcore)
      exact (le_div_iff₀ hk).2 (by simpa [mul_comm] using hmul)
  rw [hBform] at htarget
  simpa [A, k, bp, bn, q] using htarget


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even
