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
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs
set_option maxHeartbeats 1000000

/-! The proof of `BulkVariance.EquatorStirling.Odd`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Odd

lemma h3es_odd_parity_decomp (l m : ℕ) (hml : m < l) (hodd : ¬ Even (l - m)) :
    ∃ p n : ℕ, p = (l - 1 + m) / 2 ∧ n = (l - 1 - m) / 2 ∧
      p + n = l - 1 ∧ p = n + m ∧ l - m = 2 * n + 1 := by
  obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨(l - 1 + m) / 2, n, rfl, ?_, ?_, ?_, hn⟩
  · omega
  · omega
  · omega

lemma h3es_odd_n_lower_bound (ρ : ℝ) (l m n : ℕ)
    (hρlt : ρ < 1) (hbound : (m : ℝ) ≤ ρ * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l)
    (hml : m < l) (hdiff : l - m = 2 * n + 1) :
    (1 - ρ) * (l : ℝ) / 2 - 3 / 4 ≤ (n : ℝ) := by
  have hcast : (l : ℝ) - (m : ℝ) = 2 * (n : ℝ) + 1 := by
    have hh := congrArg (fun x : ℕ => (x : ℝ)) hdiff
    rw [Nat.cast_sub (Nat.le_of_lt hml)] at hh
    norm_num at hh
    exact hh
  have hb : (m : ℝ) ≤ ρ * ((l : ℝ) + 1 / 2) := by
    simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] using hbound
  nlinarith

lemma h3es_odd_n_linear_bound (ρ : ℝ) (l m n : ℕ)
    (hρ : 0 ≤ ρ) (hρlt : ρ < 1)
    (hbound : (m : ℝ) ≤ ρ * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l)
    (hml : m < l) (hdiff : l - m = 2 * n + 1)
    (hlarge : 4 / (1 - ρ) ≤ (l : ℝ)) :
    (1 - ρ) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l / 6 ≤ (n : ℝ) := by
  have hδ : 0 < 1 - ρ := by linarith
  have hδle : 1 - ρ ≤ 1 := by linarith
  have hfour : 4 ≤ 4 / (1 - ρ) := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hl4 : 4 ≤ (l : ℝ) := le_trans hfour hlarge
  have hprod : 4 ≤ (1 - ρ) * (l : ℝ) := by
    rw [div_le_iff₀ hδ] at hlarge
    nlinarith [hlarge]
  have hLB := h3es_odd_n_lower_bound ρ l m n hρlt hbound hml hdiff
  have hhalf : (1 - ρ) * (l : ℝ) / 4 ≤ (n : ℝ) := by
    nlinarith
  have hmul : 0 ≤ (1 - ρ) * ((l : ℝ) - 1) :=
    mul_nonneg (le_of_lt hδ) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ (l : ℝ)))
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3k
  nlinarith

lemma h3es_odd_binom_bound (hrate : SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate)
    (n : ℕ) : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ∧
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ≤ 9 / 8 := by
  have hpos := SphereLib.Slepian.Internal.BulkVariance.BinomialRate.t3binom_pos_test n
  refine ⟨hpos, ?_⟩
  by_cases hn : n = 0
  · subst n
    norm_num [SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom]
  · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hs : 1 ≤ Real.sqrt (Real.pi * (n : ℝ)) := by
      calc
        1 = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (Real.pi * (n : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    have hr := hrate n hn'
    have hupper : Real.sqrt (Real.pi * (n : ℝ)) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n ≤ 9 / 8 := by
      have hright := (abs_le.mp hr).2
      have hsmall : (1 : ℝ) / (8 * (n : ℝ)) ≤ 1 / 8 := by
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ)) (by norm_num : (0 : ℝ) < 8)).2
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hs hpos.le
    nlinarith

lemma h3es_odd_A_bound (L M K A : ℝ)
    (hL1 : 1 ≤ L) (hM0 : 0 ≤ M) (hML : M ≤ L) (hK : K = L + 1 / 2)
    (hA : A = Real.sqrt (((2 * L + 1) / (2 * L - 1)) * (L ^ 2 - M ^ 2))) :
    A ≤ 2 * K := by
  have hKpos : 0 < K := by rw [hK]; linarith
  have hden : 0 < 2 * L - 1 := by linarith
  have hratio : (2 * L + 1) / (2 * L - 1) ≤ 3 := by
    apply (div_le_iff₀ hden).2
    nlinarith [hL1]
  have hdiff : 0 ≤ L ^ 2 - M ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hML) (add_nonneg (by linarith : 0 ≤ L) hM0)
    nlinarith [hmul]
  have hLsq : L ^ 2 ≤ K ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr (by rw [hK]; linarith : L ≤ K))
      (add_nonneg (by linarith [hL1] : 0 ≤ L) (le_of_lt hKpos))
    nlinarith [hmul]
  have hrad : ((2 * L + 1) / (2 * L - 1)) * (L ^ 2 - M ^ 2) ≤ (2 * K) ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_right hratio hdiff
    nlinarith [hprod, hLsq]
  calc
    A = Real.sqrt (((2 * L + 1) / (2 * L - 1)) * (L ^ 2 - M ^ 2)) := hA
    _ ≤ Real.sqrt ((2 * K) ^ 2) := Real.sqrt_le_sqrt hrad
    _ = 2 * K := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

lemma h3es_odd_geom_D (k K L M δ x y : ℝ)
    (hk : 1 / 2 ≤ k) (hK : K = k + 1) (hL : L = k + 1 / 2)
    (hδ : 0 < δ) (hxpos : 0 < x) (hypos : 0 < y)
    (hxSq : x ^ 2 = k ^ 2 - M ^ 2) (hySq : y ^ 2 = K ^ 2 - M ^ 2)
    (hxlow : k * δ / 4 ≤ x) :
    |(L ^ 2 - M ^ 2) / x - y| ≤ 16 / δ := by
  have hxy : x ≤ y := by
    by_contra hn
    have hlt : y < x := lt_of_not_ge hn
    have hprod := mul_pos (sub_pos.mpr hlt) (add_pos hxpos hypos)
    rw [hK] at hySq
    nlinarith [hprod, hxSq, hySq]
  have hLsq : L ^ 2 - M ^ 2 = x ^ 2 + k + 1 / 4 := by
    rw [hL, hxSq]
    ring
  have hySq' : y ^ 2 = x ^ 2 + 2 * k + 1 := by
    rw [hK] at hySq
    rw [hxSq]
    nlinarith [hySq]
  have hysub : y - x = (2 * k + 1) / (y + x) := by
    have hsumpos : 0 < y + x := add_pos hypos hxpos
    have hdiff : (y - x) * (y + x) = 2 * k + 1 := by nlinarith [hySq']
    field_simp [ne_of_gt hsumpos]
    nlinarith [hdiff]
  have hDident : (L ^ 2 - M ^ 2) / x - y =
      (k + 1 / 4) / x - (y - x) := by
    have hxne : x ≠ 0 := by linarith [hxpos]
    field_simp [hxne]
    nlinarith [hLsq]
  have hupperdiff : y - x ≤ (2 * k + 1) / (2 * x) := by
    rw [hysub]
    have hx2 : 0 < 2 * x := by positivity
    have hxyden : 0 < y + x := add_pos hypos hxpos
    have hnum : 0 ≤ 2 * k + 1 := by linarith
    apply (div_le_div_iff₀ hxyden hx2).2
    have hden : 2 * x ≤ y + x := by linarith [hxy]
    exact mul_le_mul_of_nonneg_left hden hnum
  have habs : |(k + 1 / 4) / x - (y - x)| ≤
      (k + 1 / 4) / x + (y - x) := by
    have ha : 0 ≤ (k + 1 / 4) / x := by positivity
    have hb : 0 ≤ y - x := sub_nonneg.mpr hxy
    rw [abs_le]
    constructor <;> nlinarith [ha, hb]
  rw [hDident]
  calc
    |(k + 1 / 4) / x - (y - x)| ≤ (k + 1 / 4) / x + (y - x) := habs
    _ ≤ (k + 1 / 4) / x + (2 * k + 1) / (2 * x) := by nlinarith [hupperdiff]
    _ = (2 * k + 3 / 4) / x := by field_simp [ne_of_gt hxpos]; ring
    _ ≤ 16 / δ := by
      apply (div_le_div_iff₀ hxpos hδ).2
      have hkn : 0 ≤ 2 * k - 3 / 4 := by linarith [hk]
      have hprod := mul_nonneg hkn hδ.le
      nlinarith [hxlow, hprod]

lemma h3es_odd_geom_abs (K δ X Y D : ℝ)
    (hK : 0 < K) (hδ : 0 < δ)
    (hden : K * δ ≤ X + Y) (hD : |D| ≤ 16 / δ)
    (hsq : X ^ 2 - Y ^ 2 = K * D) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |X - Y| ≤ 16 / δ ^ 2 := by
  have hsqbound : |X ^ 2 - Y ^ 2| ≤ K * (16 / δ) := by
    rw [hsq, abs_mul, abs_of_nonneg hK.le]
    exact mul_le_mul_of_nonneg_left hD hK.le
  have hfactor : |X ^ 2 - Y ^ 2| = |X - Y| * (X + Y) := by
    rw [show X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hX hY)]
  have hratio : |X - Y| ≤ (K * (16 / δ)) / (K * δ) := by
    apply (le_div_iff₀ (mul_pos hK hδ)).2
    calc
      |X - Y| * (K * δ) ≤ |X - Y| * (X + Y) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      _ = |X ^ 2 - Y ^ 2| := hfactor.symm
      _ ≤ K * (16 / δ) := hsqbound
  calc
    |X - Y| ≤ (K * (16 / δ)) / (K * δ) := hratio
    _ = 16 / δ ^ 2 := by field_simp [ne_of_gt hK, ne_of_gt hδ]

lemma h3es_odd_geom_data (k K L M δ q q0 A x y : ℝ)
    (hk : 1 / 2 ≤ k) (hK : K = k + 1) (hL : L = k + 1 / 2)
    (hM0 : 0 ≤ M) (hML : M ≤ L)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbulk : M ≤ (1 - δ) * K)
    (hq : q = Real.sqrt (1 - (M / k) ^ 2))
    (hq0 : q0 = Real.sqrt (1 - (M / K) ^ 2))
    (hqmin : δ / 4 ≤ q)
    (hA : A = Real.sqrt ((K / k) * (L ^ 2 - M ^ 2)))
    (hxdef : x = k * q) (hydef : y = K * q0) :
    0 < k ∧ 0 < K ∧ 0 < q ∧ 0 < q0 ∧ δ ≤ q0 ∧
    δ ≤ Real.sqrt δ ∧ Real.sqrt δ ≤ Real.sqrt q0 ∧
    0 ≤ A ∧ A ^ 2 = (K / k) * (L ^ 2 - M ^ 2) ∧
    0 < x ∧ 0 < y ∧ x ^ 2 = k ^ 2 - M ^ 2 ∧
    y ^ 2 = K ^ 2 - M ^ 2 ∧ k * δ / 4 ≤ x := by
  have hkpos : 0 < k := by linarith
  have hKpos : 0 < K := by rw [hK]; linarith
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hqmin
  have hradqpos : 0 < 1 - (M / k) ^ 2 := by
    rw [hq] at hqpos
    exact Real.sqrt_pos.mp hqpos
  have hqSq : q ^ 2 = 1 - (M / k) ^ 2 := by
    rw [hq, Real.sq_sqrt (le_of_lt hradqpos)]
  have hratio0 : 0 ≤ M / K ∧ M / K ≤ 1 - δ := by
    constructor
    · positivity
    · apply (div_le_iff₀ hKpos).2
      nlinarith [hbulk]
  have hmul1 := mul_le_mul_of_nonneg_left hratio0.2 hratio0.1
  have hmul2 := mul_le_mul_of_nonneg_right hratio0.2 (by linarith : 0 ≤ 1 - δ)
  have hsqratio : (M / K) ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith [hmul1, hmul2]
  have hrad0lower : δ ^ 2 ≤ 1 - (M / K) ^ 2 := by nlinarith [hsqratio, hδ, hδ1]
  have hrad0pos : 0 < 1 - (M / K) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hδ) hrad0lower
  have hq0pos : 0 < q0 := by rw [hq0]; exact Real.sqrt_pos.2 hrad0pos
  have hq0Sq : q0 ^ 2 = 1 - (M / K) ^ 2 := by
    rw [hq0, Real.sq_sqrt (le_of_lt hrad0pos)]
  have hq0ge : δ ≤ q0 := by
    calc
      δ = Real.sqrt (δ ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hδ.le]
      _ ≤ Real.sqrt (1 - (M / K) ^ 2) := Real.sqrt_le_sqrt hrad0lower
      _ = q0 := hq0.symm
  have hδsqrt : δ ≤ Real.sqrt δ := by
    calc
      δ = Real.sqrt (δ ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hδ.le]
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt (by nlinarith [hδ1])
  have hq0sqrt : Real.sqrt δ ≤ Real.sqrt q0 := Real.sqrt_le_sqrt hq0ge
  have hXrad : 0 ≤ (K / k) * (L ^ 2 - M ^ 2) := by
    have hfac : 0 ≤ (L - M) * (L + M) :=
      mul_nonneg (sub_nonneg.mpr hML) (add_nonneg (by linarith : 0 ≤ L) hM0)
    have hratio : 0 ≤ K / k := div_nonneg hKpos.le hkpos.le
    have hEq : L ^ 2 - M ^ 2 = (L - M) * (L + M) := by ring
    rw [hEq]
    exact mul_nonneg hratio hfac
  have hAnonneg : 0 ≤ A := by rw [hA]; exact Real.sqrt_nonneg _
  have hA2 : A ^ 2 = (K / k) * (L ^ 2 - M ^ 2) := by
    rw [hA, Real.sq_sqrt hXrad]
  have hxpos : 0 < x := by simpa only [hxdef] using mul_pos hkpos hqpos
  have hypos : 0 < y := by simpa only [hydef] using mul_pos hKpos hq0pos
  have hxSq : x ^ 2 = k ^ 2 - M ^ 2 := by
    rw [hxdef, mul_pow, hqSq]
    field_simp [ne_of_gt hkpos]
  have hySq : y ^ 2 = K ^ 2 - M ^ 2 := by
    rw [hydef, mul_pow, hq0Sq]
    field_simp [ne_of_gt hKpos]
  have hxlow : k * δ / 4 ≤ x := by
    calc
      k * δ / 4 = k * (δ / 4) := by ring
      _ ≤ k * q := mul_le_mul_of_nonneg_left hqmin hkpos.le
      _ = x := hxdef.symm
  exact ⟨hkpos, hKpos, hqpos, hq0pos, hq0ge, hδsqrt, hq0sqrt,
    hAnonneg, hA2, hxpos, hypos, hxSq, hySq, hxlow⟩

lemma h3es_odd_geom_compare (k K L M δ q q0 A x y X Y : ℝ)
    (hk : 1 / 2 ≤ k) (hK : K = k + 1) (hL : L = k + 1 / 2)
    (hM0 : 0 ≤ M) (hML : M ≤ L)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbulk : M ≤ (1 - δ) * K)
    (hq : q = Real.sqrt (1 - (M / k) ^ 2))
    (hq0 : q0 = Real.sqrt (1 - (M / K) ^ 2))
    (hqmin : δ / 4 ≤ q)
    (hA : A = Real.sqrt ((K / k) * (L ^ 2 - M ^ 2)))
    (hxdef : x = k * q) (hydef : y = K * q0)
    (hXdef : X = A / Real.sqrt q) (hYdef : Y = K * Real.sqrt q0) :
    |A * Real.sqrt (2 / (Real.pi * q)) -
      Real.sqrt (2 / Real.pi) * K * Real.sqrt q0| ≤ 16 / δ ^ 2 := by
  have hdata := h3es_odd_geom_data k K L M δ q q0 A x y hk hK hL hM0 hML hδ hδ1 hbulk hq hq0 hqmin hA hxdef hydef
  rcases hdata with ⟨hkpos, hKpos, hqpos, hq0pos, hq0ge, hδsqrt, hq0sqrt,
    hAnonneg, hA2, hxpos, hypos, hxSq, hySq, hxlow⟩
  have hD := h3es_odd_geom_D k K L M δ x y hk hK hL hδ hxpos hypos hxSq hySq hxlow
  have hX2 : X ^ 2 = K * ((L ^ 2 - M ^ 2) / x) := by
    rw [hXdef, div_pow, Real.sq_sqrt (le_of_lt hqpos), hA2]
    field_simp [ne_of_gt hkpos, ne_of_gt hqpos]
    rw [hxdef]
    ring
  have hY2 : Y ^ 2 = K * y := by
    rw [hYdef, hydef, mul_pow, Real.sq_sqrt (le_of_lt hq0pos)]
    ring
  have hsqdiff : X ^ 2 - Y ^ 2 = K * ((L ^ 2 - M ^ 2) / x - y) := by
    rw [hX2, hY2]
    ring
  have hXnonneg : 0 ≤ X := by rw [hXdef]; exact div_nonneg hAnonneg (Real.sqrt_nonneg _)
  have hYnonneg : 0 ≤ Y := by rw [hYdef]; positivity
  have hYlower : K * δ ≤ Y := by
    rw [hYdef]
    have hmul := mul_le_mul_of_nonneg_left hq0sqrt hKpos.le
    have hmul' := mul_le_mul_of_nonneg_left hδsqrt hKpos.le
    exact le_trans hmul' hmul
  have hden : K * δ ≤ X + Y := by linarith [hXnonneg, hYlower]
  have hXminusY := h3es_odd_geom_abs K δ X Y ((L ^ 2 - M ^ 2) / x - y)
    hKpos hδ hden hD hsqdiff hXnonneg hYnonneg
  have hfactorP : Real.sqrt (2 / (Real.pi * q)) =
      Real.sqrt (2 / Real.pi) / Real.sqrt q := by
    have hdiv : 2 / (Real.pi * q) = (2 / Real.pi) / q := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hqpos]
    rw [hdiv, Real.sqrt_div (by positivity)]
  have hsnonneg : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hpi2 : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsle : Real.sqrt (2 / Real.pi) ≤ 1 := by
    calc
      Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).2 hpi2)
      _ = 1 := by norm_num
  have hgeomEq : A * Real.sqrt (2 / (Real.pi * q)) -
      Real.sqrt (2 / Real.pi) * K * Real.sqrt q0 = Real.sqrt (2 / Real.pi) * (X - Y) := by
    rw [hfactorP, hXdef, hYdef]
    ring
  rw [hgeomEq, abs_mul, abs_of_nonneg hsnonneg]
  calc
    Real.sqrt (2 / Real.pi) * |X - Y| ≤
        Real.sqrt (2 / Real.pi) * (16 / δ ^ 2) :=
      mul_le_mul_of_nonneg_left hXminusY hsnonneg
    _ ≤ 16 / δ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsle (show 0 ≤ 16 / δ ^ 2 by positivity)]

lemma h3es_odd_ratio_cancel (K k : ℝ) (hk : k ≠ 0) :
    (2 * K) / (2 * k) = K / k := by
  field_simp [hk]

lemma h3es_odd_ratio_bound (k K : ℝ) (hk : 1 / 2 ≤ k) (hK : K = k + 1) : K / k ≤ 3 := by
  apply (div_le_iff₀ (by linarith : 0 < k)).2
  rw [hK]
  nlinarith [hk]

lemma h3es_odd_transport_bound (S P Q c k : ℝ) (hPQ : Q = P)
    (h : |S - P| ≤ c / k) : |S - Q| ≤ c / k := by
  rw [hPQ]
  exact h

lemma h3es_odd_equator_q_formula (l m : ℕ) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) =
      Real.sqrt (1 - ((m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) ^ 2) := by
  simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3q, Real.sin_pi_div_two]

lemma h3es_odd_small_case (hrate : SphereLib.Slepian.Internal.BulkVariance.Defs.t3binomRate)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρlt : ρ < 1) (l m p n : ℕ)
    (hml : m < l) (hsmall : (l : ℝ) < 4 / (1 - ρ)) :
    |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) *
        ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
      Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n) -
      Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
        Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| ≤
      100 / (1 - ρ) ^ 2 := by
  let δ : ℝ := 1 - ρ
  have hδ : 0 < δ := sub_pos.mpr hρlt
  have hδ1 : δ ≤ 1 := sub_le_self 1 hρ
  have hL1n : 1 ≤ l := by omega
  let L : ℝ := (l : ℝ)
  let M : ℝ := (m : ℝ)
  let K : ℝ := L + 1 / 2
  let k : ℝ := L - 1 / 2
  let A : ℝ := Real.sqrt (((2 * L + 1) / (2 * L - 1)) * (L ^ 2 - M ^ 2))
  let S : ℝ := Real.sqrt (k * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n)
  let q0 : ℝ := Real.sqrt (1 - (M / K) ^ 2)
  let T : ℝ := Real.sqrt (2 / Real.pi) * K * Real.sqrt q0
  have hL1 : 1 ≤ L := by change (1 : ℝ) ≤ (l : ℝ); exact_mod_cast hL1n
  have hM0 : 0 ≤ M := by positivity
  have hML : M ≤ L := by change (m : ℝ) ≤ (l : ℝ); exact_mod_cast (Nat.le_of_lt hml)
  have hKform : K = L + 1 / 2 := rfl
  have hLR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hL1n
  have hkpos : 0 < k := by dsimp [k, L]; linarith
  have hKpos : 0 < K := by dsimp [K, L]; linarith
  have hkdef : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) = k := by
    have hl1 : 1 ≤ l := hL1n
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, k, L]
    rw [Nat.cast_sub hl1]
    ring
  have hKdef : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l = K := by
    simp [K, L, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  have hq0target : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) = q0 := by
    simp [q0, M, K, L, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, Real.sin_pi_div_two]
  have hAUpper : A ≤ 2 * K := h3es_odd_A_bound L M K A hL1 hM0 hML hKform rfl
  have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
  have hscalele : Real.sqrt (2 / Real.pi) ≤ 1 := by
    calc
      Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three]))
      _ = 1 := by norm_num
  let bp : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p
  let bn : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n
  have hBP := h3es_odd_binom_bound hrate p
  have hBN := h3es_odd_binom_bound hrate n
  have hbpnn : 0 ≤ bp := by dsimp [bp]; exact le_of_lt hBP.1
  have hbnnn : 0 ≤ bn := by dsimp [bn]; exact le_of_lt hBN.1
  have hbpProd : bp * bn ≤ (9 / 8) ^ 2 := by
    calc
      bp * bn ≤ (9 / 8) * bn := mul_le_mul_of_nonneg_right hBP.2 hbnnn
      _ ≤ (9 / 8) * (9 / 8) := mul_le_mul_of_nonneg_left hBN.2 (by norm_num)
      _ = (9 / 8) ^ 2 := by ring
  have hkKsq : k ≤ K ^ 2 := by
    dsimp [k, K, L]
    nlinarith [sq_nonneg (l : ℝ)]
  have hradS : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) * bp * bn ≤ ((9 / 8) * K) ^ 2 := by
    rw [hkdef]
    calc
      k * bp * bn = k * (bp * bn) := by ring
      _ ≤ k * ((9 / 8) ^ 2) := mul_le_mul_of_nonneg_left hbpProd (le_of_lt hkpos)
      _ ≤ K ^ 2 * ((9 / 8) ^ 2) := mul_le_mul_of_nonneg_right hkKsq (sq_nonneg (9 / 8))
      _ = ((9 / 8) * K) ^ 2 := by ring
  have hradS' : k * bp * bn ≤ ((9 / 8) * K) ^ 2 := by simpa [hkdef] using hradS
  have hSbound : S ≤ (9 / 8) * K := by
    change Real.sqrt (k * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n) ≤ (9 / 8) * K
    calc
      Real.sqrt (k * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n) ≤
        Real.sqrt (((9 / 8) * K) ^ 2) := Real.sqrt_le_sqrt (by simpa [bp, bn] using hradS')
      _ = (9 / 8) * K := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hASbound : A * S ≤ (9 / 4) * K ^ 2 := by
    calc
      A * S ≤ (2 * K) * S := mul_le_mul_of_nonneg_right hAUpper (Real.sqrt_nonneg _)
      _ ≤ (2 * K) * ((9 / 8) * K) := mul_le_mul_of_nonneg_left hSbound (by positivity)
      _ = (9 / 4) * K ^ 2 := by ring
  have hASnonneg : 0 ≤ A * S := mul_nonneg hAnonneg (Real.sqrt_nonneg _)
  have hMleK : M ≤ K := by rw [hKform]; linarith [hML]
  have hratio0 : M / K ≤ 1 := (div_le_one hKpos).2 hMleK
  have hq0le : q0 ≤ 1 := by
    dsimp [q0]
    calc
      Real.sqrt (1 - (M / K) ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M / K)])
      _ = 1 := by norm_num
  have hsqrtq0le : Real.sqrt q0 ≤ 1 := by
    calc
      Real.sqrt q0 ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq0le
      _ = 1 := by norm_num
  have hTbound : T ≤ K := by
    have hscaleK : Real.sqrt (2 / Real.pi) * K ≤ K := by
      calc
        Real.sqrt (2 / Real.pi) * K ≤ 1 * K := mul_le_mul_of_nonneg_right hscalele hKpos.le
        _ = K := by ring
    calc
      T = (Real.sqrt (2 / Real.pi) * K) * Real.sqrt q0 := by rfl
      _ ≤ K * Real.sqrt q0 := mul_le_mul_of_nonneg_right hscaleK (Real.sqrt_nonneg _)
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hsqrtq0le hKpos.le
      _ = K := by ring
  have hTnonneg : 0 ≤ T := by dsimp [T]; positivity
  have hsmallAbs : |A * S - T| ≤ (9 / 4) * K ^ 2 + K := by
    calc
      |A * S - T| = |A * S + (-T)| := congrArg abs (by ring)
      _ ≤ |A * S| + |-T| := abs_add_le _ _
      _ = A * S + T := by rw [abs_of_nonneg hASnonneg, abs_neg, abs_of_nonneg hTnonneg]
      _ ≤ (9 / 4) * K ^ 2 + K := add_le_add hASbound hTbound
  have hLsmall : L < 4 / δ := by simpa [L, δ] using hsmall
  have hδL : δ * L < 4 := by
    simpa [mul_comm] using (lt_div_iff₀ hδ).mp hLsmall
  have hδhalf : δ / 2 ≤ 1 / 2 := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).2
    nlinarith only [hδ1]
  have hKbound : K ≤ 5 / δ := by
    apply (le_div_iff₀ hδ).2
    have hcross : K * δ ≤ 5 := by
      rw [hKform]
      calc
        (L + 1 / 2) * δ = L * δ + δ / 2 := by ring
        _ ≤ 4 + 1 / 2 := add_le_add (le_of_lt (by simpa [mul_comm] using hδL)) hδhalf
        _ ≤ 5 := by norm_num
    exact hcross
  have hKsqbound : K ^ 2 ≤ (5 / δ) ^ 2 := by
    have hh := mul_self_le_mul_self hKpos.le hKbound
    simpa [pow_two] using hh
  have hδsq : δ ^ 2 ≤ δ := by
    have hh := mul_le_mul_of_nonneg_left hδ1 hδ.le
    simpa [pow_two] using hh
  have hdiv5 : 5 / δ ≤ 5 / δ ^ 2 := by
    apply (div_le_div_iff₀ hδ (sq_pos_of_pos hδ)).2
    have hh := mul_le_mul_of_nonneg_left hδsq (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith only [hh]
  have hsmallBound : (9 / 4) * K ^ 2 + K ≤ 100 / δ ^ 2 := by
    calc
      (9 / 4) * K ^ 2 + K ≤ (9 / 4) * (5 / δ) ^ 2 + 5 / δ :=
        add_le_add (mul_le_mul_of_nonneg_left hKsqbound (by norm_num)) hKbound
      _ ≤ (9 / 4) * (5 / δ) ^ 2 + 5 / δ ^ 2 := add_le_add_right hdiv5 ((9 / 4) * (5 / δ) ^ 2)
      _ ≤ 100 / δ ^ 2 := by
        field_simp [ne_of_gt hδ]
        norm_num
  rw [hkdef, hKdef, hq0target]
  change |A * S - T| ≤ 100 / δ ^ 2
  exact hsmallAbs.trans hsmallBound

theorem main : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esOdd := by
  intro hrate ρ hρ hρlt
  let δ : ℝ := 1 - ρ
  let α : ℝ := 1 - δ / 2
  have hδ : 0 < δ := sub_pos.mpr hρlt
  have hδ1 : δ ≤ 1 := sub_le_self 1 hρ
  have hα0 : 0 ≤ α := by dsimp [α, δ]; nlinarith [hρ]
  have hαlt : α < 1 := by dsimp [α]; linarith [hδ]
  have hEven : SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esEven :=
    SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even.main
  unfold SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Defs.esEven at hEven
  obtain ⟨Ce, hCepos, hEbound⟩ := hEven hrate α hα0 hαlt
  let C : ℝ := 6 * Ce + 16 / δ ^ 2 + 100 / δ ^ 2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro l m hml hodd hbound
  obtain ⟨p, n, hp, hn, hsum, hpn, hdiff⟩ := h3es_odd_parity_decomp l m hml hodd
  have hL1n : 1 ≤ l := by omega
  let L : ℝ := (l : ℝ)
  let M : ℝ := (m : ℝ)
  let K : ℝ := L + 1 / 2
  let k : ℝ := L - 1 / 2
  let pr : ℝ := (p : ℝ)
  let nr : ℝ := (n : ℝ)
  have hL1 : 1 ≤ L := by change (1 : ℝ) ≤ (l : ℝ); exact_mod_cast hL1n
  have hM0 : 0 ≤ M := by positivity
  have hML : M ≤ L := by change (m : ℝ) ≤ (l : ℝ); exact_mod_cast (Nat.le_of_lt hml)
  have hKform : K = L + 1 / 2 := rfl
  have hKform2 : K = k + 1 := by dsimp [K, k, L]; ring
  have hLform : L = k + 1 / 2 := by dsimp [k, L]; ring
  have hkpos : 0 < k := by dsimp [k, L]; linarith [hL1]
  have hKpos : 0 < K := by dsimp [K, L]; linarith [hL1]
  have hkhalf : 1 / 2 ≤ k := by dsimp [k, L]; linarith [hL1]
  have hKdef : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l = K := by
    simp [K, L, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  have hkdef : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) = k := by
    have hl1 : 1 ≤ l := hL1n
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, k, L]
    rw [Nat.cast_sub hl1]
    ring
  have hsumR : pr + nr = L - 1 := by
    dsimp [pr, nr, L]
    exact_mod_cast hsum
  have hpnR : pr = nr + M := by
    dsimp [pr, nr, M]
    exact_mod_cast hpn
  have hMbulk : M ≤ ρ * K := by
    simpa [M, K, L, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] using hbound
  let A : ℝ := Real.sqrt (((2 * L + 1) / (2 * L - 1)) * (L ^ 2 - M ^ 2))
  let S : ℝ := Real.sqrt (k * SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom p *
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom n)
  let q0 : ℝ := Real.sqrt (1 - (M / K) ^ 2)
  let T : ℝ := Real.sqrt (2 / Real.pi) * K * Real.sqrt q0
  have hq0target : SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2) = q0 := by
    simp [q0, M, K, L, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, Real.sin_pi_div_two]
  have hAUpper : A ≤ 2 * K := h3es_odd_A_bound L M K A hL1 hM0 hML hKform rfl
  have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
  have hscalele : Real.sqrt (2 / Real.pi) ≤ 1 := by
    calc
      Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three]))
      _ = 1 := by norm_num
  by_cases hlarge : 4 / δ ≤ L
  · have hδL : 4 ≤ δ * L := by
      have hh : 4 ≤ L * δ := (div_le_iff₀ hδ).mp hlarge
      nlinarith [hh]
    have hcoeffeq : α * k - ρ * K = δ * L / 2 - 1 + 3 * δ / 4 := by
      dsimp [α, δ, k, K, L]
      ring
    have hcoeff : ρ * K ≤ α * k := by
      nlinarith [hcoeffeq, hδL, hδ]
    have hbulkEven : M ≤ α * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) := by
      rw [hkdef]
      calc
        M ≤ ρ * K := hMbulk
        _ ≤ α * k := hcoeff
    have hsub : m ≤ l - 1 := by omega
    have heven : Even ((l - 1) - m) := by
      refine ⟨n, ?_⟩
      omega
    have hEvenApprox0 := hEbound (l - 1) m hsub heven hbulkEven
    let q : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (l - 1) m (Real.pi / 2)
    have hqb := SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Even.equator_q_bounds
      α (l - 1) m hα0 hαlt hbulkEven
    have hqalphaSq : (δ / 4) ^ 2 ≤ 1 - α ^ 2 := by
      dsimp [α]
      nlinarith [hδ, hδ1]
    have hqalpha : δ / 4 ≤ Real.sqrt (1 - α ^ 2) := by
      calc
        δ / 4 = Real.sqrt ((δ / 4) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ Real.sqrt (1 - α ^ 2) := Real.sqrt_le_sqrt hqalphaSq
    have hqmin : δ / 4 ≤ q := by
      calc
        δ / 4 ≤ Real.sqrt (1 - α ^ 2) := hqalpha
        _ ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (l - 1) m (Real.pi / 2) := hqb.1
        _ = q := rfl
    have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hqmin
    have hqle' : q ≤ 1 := by simpa [q] using hqb.2
    have hqform : q = Real.sqrt (1 - (M / k) ^ 2) := by
      dsimp [q]
      have hh := h3es_odd_equator_q_formula (l - 1) m
      rw [hkdef] at hh
      simpa [M, k, L] using hh
    have hEvenApprox : |S - Real.sqrt (2 / Real.pi) / Real.sqrt q| ≤ Ce / k := by
      have hh := hEvenApprox0
      rw [hkdef] at hh
      simpa [S, q, hp, hn] using hh
    have hq0form : q0 = Real.sqrt (1 - (M / K) ^ 2) := rfl
    have hAgeom : A = Real.sqrt ((K / k) * (L ^ 2 - M ^ 2)) := by
      have hnum : 2 * L + 1 = 2 * K := by
        change 2 * L + 1 = 2 * (L + 1 / 2)
        ring
      have hden : 2 * L - 1 = 2 * k := by
        change 2 * L - 1 = 2 * (L - 1 / 2)
        ring
      have hratio : (2 * L + 1) / (2 * L - 1) = K / k := by
        rw [hnum, hden]
        exact h3es_odd_ratio_cancel K k (ne_of_gt hkpos)
      dsimp [A]
      rw [hratio]
    have hMbulk' : M ≤ (1 - δ) * K := by simpa [δ] using hMbulk
    have hgeom := h3es_odd_geom_compare k K L M δ q q0 A (k * q) (K * q0)
      (A / Real.sqrt q) (K * Real.sqrt q0) hkhalf hKform2 hLform hM0 hML hδ hδ1 hMbulk'
      hqform hq0form hqmin hAgeom rfl rfl rfl rfl
    have hfactorP : Real.sqrt (2 / (Real.pi * q)) =
        Real.sqrt (2 / Real.pi) / Real.sqrt q := by
      have hdiv : 2 / (Real.pi * q) = (2 / Real.pi) / q := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hqpos]
      rw [hdiv, Real.sqrt_div (by positivity)]
    have hEvenApproxGeom :
        |S - Real.sqrt (2 / (Real.pi * q))| ≤ Ce / k :=
      h3es_odd_transport_bound S (Real.sqrt (2 / Real.pi) / Real.sqrt q)
        (Real.sqrt (2 / (Real.pi * q))) Ce k hfactorP hEvenApprox
    have hKoverk : K / k ≤ 3 := h3es_odd_ratio_bound k K hkhalf hKform2
    have hAerr : A * |S - Real.sqrt (2 / (Real.pi * q))| ≤ 6 * Ce := by
      calc
        A * |S - Real.sqrt (2 / (Real.pi * q))| ≤
            2 * K * |S - Real.sqrt (2 / (Real.pi * q))| :=
          mul_le_mul_of_nonneg_right hAUpper (abs_nonneg _)
        _ ≤ 2 * K * (Ce / k) := mul_le_mul_of_nonneg_left hEvenApproxGeom (by positivity)
        _ = 2 * Ce * (K / k) := by
          field_simp [ne_of_gt hkpos]
          all_goals ring
        _ ≤ 6 * Ce := by
          calc
            2 * Ce * (K / k) ≤ 2 * Ce * 3 :=
              mul_le_mul_of_nonneg_left hKoverk (mul_nonneg (by norm_num) hCepos.le)
            _ = 6 * Ce := by ring
    have htri : |A * S - T| ≤ A * |S - Real.sqrt (2 / (Real.pi * q))| +
        |A * Real.sqrt (2 / (Real.pi * q)) - T| := by
      calc
        |A * S - T| = |A * (S - Real.sqrt (2 / (Real.pi * q))) +
            (A * Real.sqrt (2 / (Real.pi * q)) - T)| :=
          congrArg abs (by ring)
        _ ≤ |A * (S - Real.sqrt (2 / (Real.pi * q)))| +
            |A * Real.sqrt (2 / (Real.pi * q)) - T| := abs_add_le _ _
        _ = A * |S - Real.sqrt (2 / (Real.pi * q))| +
            |A * Real.sqrt (2 / (Real.pi * q)) - T| := by rw [abs_mul, abs_of_nonneg hAnonneg]
    have hfinalLarge : |A * S - T| ≤ C := by
      calc
        |A * S - T| ≤ A * |S - Real.sqrt (2 / (Real.pi * q))| +
            |A * Real.sqrt (2 / (Real.pi * q)) - T| := htri
        _ ≤ 6 * Ce + 16 / δ ^ 2 := add_le_add hAerr hgeom
        _ ≤ C := by
          have hpos100 : 0 ≤ 100 / δ ^ 2 := by positivity
          dsimp [C]
          linarith [hpos100]
    have hmainLarge :
        |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
            Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 + m) / 2) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 - m) / 2)) -
          Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
            Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| ≤ C := by
      rw [← hp, ← hn, hkdef, hKdef, hq0target]
      change |A * S - T| ≤ C
      exact hfinalLarge
    exact hmainLarge
  ·
    have hsmall : (l : ℝ) < 4 / δ := by
      exact lt_of_not_ge hlarge
    have hsmallBound := h3es_odd_small_case hrate ρ hρ hρlt l m p n hml (by simpa [δ] using hsmall)
    have hsmallBound' : |A * S - T| ≤ 100 / δ ^ 2 := by
      rw [hkdef, hKdef, hq0target] at hsmallBound
      change |A * S - T| ≤ 100 / δ ^ 2 at hsmallBound
      exact hsmallBound
    have hmainSmall :
        |Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
            Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (l - 1) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 + m) / 2) *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - 1 - m) / 2)) -
          Real.sqrt (2 / Real.pi) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
            Real.sqrt (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m (Real.pi / 2))| ≤ C := by
      rw [← hp, ← hn, hkdef, hKdef, hq0target]
      change |A * S - T| ≤ C
      have hCe0 : 0 ≤ Ce := le_of_lt hCepos
      have hpos : 0 ≤ 6 * Ce + 16 / δ ^ 2 + 1 :=
        add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCe0) (by positivity)) (by norm_num)
      have hboundC : 100 / δ ^ 2 ≤ C := by
        dsimp [C]
        nlinarith [hpos]
      exact le_trans hsmallBound' hboundC
    exact hmainSmall


end SphereLib.Slepian.Internal.BulkVariance.EquatorStirling.Odd
