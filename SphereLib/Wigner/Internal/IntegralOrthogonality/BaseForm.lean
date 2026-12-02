import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.BaseForm`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm

theorem canon (a b : ℤ) (β : ℝ) (ha : 0 ≤ a) (hb : |b| ≤ a) :
    SphereLib.Wigner.smallD a.toNat a b β ^ 2 =
      ((2 * a.toNat).factorial : ℝ) / ((((a + b).natAbs).factorial : ℝ) * (((a - b).natAbs).factorial : ℝ)) *
        Real.cos (β / 2) ^ (2 * (a + b).natAbs) * Real.sin (β / 2) ^ (2 * (a - b).natAbs) := by
  have hcast : ((a.toNat : ℤ) = a) := Int.toNat_of_nonneg ha
  have hab : 0 ≤ a + b := by linarith [abs_le.mp hb]
  have hab' : 0 ≤ a - b := by linarith [abs_le.mp hb]
  have hP : ((a + b).natAbs = (a + b).toNat) := by
    apply Int.ofNat_inj.mp
    rw [Int.natAbs_of_nonneg hab, Int.toNat_of_nonneg hab]
  have hQ : ((a - b).natAbs = (a - b).toNat) := by
    apply Int.ofNat_inj.mp
    rw [Int.natAbs_of_nonneg hab', Int.toNat_of_nonneg hab']
  rw [hP, hQ]
  simp only [SphereLib.Wigner.smallD]
  rw [Finset.sum_eq_single 0]
  case h₀ =>
    intro s hs hs0
    have hlt : 0 < s := Nat.pos_of_ne_zero hs0
    have harg : (a.toNat : ℤ) - a - (s : ℤ) < 0 := by rw [hcast]; push_cast; omega
    have hz : SphereLib.Wigner.invFacZ ((a.toNat : ℤ) - a - (s : ℤ)) = 0 :=
      SphereLib.Wigner.invFacZ_neg harg
    have hprod : (SphereLib.Wigner.invFacZ ((a.toNat : ℤ) + b - (s : ℤ)) *
        SphereLib.Wigner.invFacZ (s : ℤ) *
        SphereLib.Wigner.invFacZ (a - b + (s : ℤ)) *
        SphereLib.Wigner.invFacZ ((a.toNat : ℤ) - a - (s : ℤ)) : ℚ) = 0 := by
      rw [hz, mul_zero]
    apply mul_eq_zero_of_left
    apply mul_eq_zero_of_left
    apply mul_eq_zero_of_right
    exact_mod_cast hprod
  case h₁ =>
    intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [hcast]
  push_cast
  rw [show ((a - b + 0 : ℤ) = a - b) by ring, show ((a + b - 0 : ℤ) = a + b) by ring,
    show ((a - a - 0 : ℤ) = 0) by ring, show ((2 * a + b - a - 0 : ℤ) = a + b) by ring,
    show ((a - a : ℤ) = 0) by ring]
  have hF1 : SphereLib.Wigner.facZ (a + a) = (((2 * a.toNat).factorial : ℕ) : ℚ) := by
    rw [SphereLib.Wigner.facZ_nonneg (by linarith : (0:ℤ) ≤ a + a)]
    congr 1
    rw [Int.toNat_add ha ha, two_mul]
  have hF2 : SphereLib.Wigner.facZ (0 : ℤ) = 1 := SphereLib.Wigner.facZ_zero
  have hF3 : SphereLib.Wigner.facZ (a + b) = (((a + b).toNat.factorial : ℕ) : ℚ) :=
    SphereLib.Wigner.facZ_nonneg hab
  have hF4 : SphereLib.Wigner.facZ (a - b) = (((a - b).toNat.factorial : ℕ) : ℚ) :=
    SphereLib.Wigner.facZ_nonneg hab'
  have hI1 : SphereLib.Wigner.invFacZ (a + b) = 1 / (((a + b).toNat.factorial : ℕ) : ℚ) :=
    SphereLib.Wigner.invFacZ_nonneg hab
  have hI0 : SphereLib.Wigner.invFacZ (0 : ℤ) = 1 := SphereLib.Wigner.invFacZ_zero
  have hI2 : SphereLib.Wigner.invFacZ (a - b) = 1 / (((a - b).toNat.factorial : ℕ) : ℚ) :=
    SphereLib.Wigner.invFacZ_nonneg hab'
  rw [hF1, hF2, hF3, hF4, hI1, hI0, hI2]
  push_cast
  have hsq : 0 ≤ (↑(2 * a.toNat).factorial * 1 * ↑(a + b).toNat.factorial * ↑(a - b).toNat.factorial : ℝ) := by
    positivity
  have hsign : ((-1 : ℝ) ^ (a - b).natAbs) ^ 2 = 1 := by
    rw [← pow_mul, show ((a - b).natAbs * 2) = 2 * (a - b).natAbs by ring, pow_mul, neg_one_sq, one_pow]
  have hcos : (Real.cos (β / 2) ^ (a + b).toNat) ^ 2 = Real.cos (β / 2) ^ (2 * (a + b).toNat) := by
    rw [← pow_mul, show ((a + b).toNat * 2) = 2 * (a + b).toNat by ring]
  have hsin : (Real.sin (β / 2) ^ (a - b).toNat) ^ 2 = Real.sin (β / 2) ^ (2 * (a - b).toNat) := by
    rw [← pow_mul, show ((a - b).toNat * 2) = 2 * (a - b).toNat by ring]
  simp only [mul_pow]
  rw [Real.sq_sqrt hsq, hsign, hcos, hsin, one_mul]
  have h1 : (↑(a + b).toNat.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (↑(a - b).toNat.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

theorem sq_sign (x : ℝ) (k : ℕ) : ((-1 : ℝ) ^ k * x) ^ 2 = x ^ 2 := by
  rw [mul_pow]
  have hk : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  rw [hk, one_mul]

theorem sq_swap (l : ℕ) (m' m : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD l m' m β ^ 2 = SphereLib.Wigner.smallD l m m' β ^ 2 := by
  have h := SphereLib.Wigner.smallD_swap l m' m β
  rw [h, sq_sign]

theorem sq_neg (l : ℕ) (m' m : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD l m' m β ^ 2 = SphereLib.Wigner.smallD l (-m') (-m) β ^ 2 := by
  have h := SphereLib.Wigner.smallD_neg l m' m β
  rw [h, sq_sign]

theorem absMax_toNat (x y : ℤ) : (max |x| |y|).toNat = max x.natAbs y.natAbs := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  omega

theorem natAbs_sum_diff (x y : ℤ) : (x + y).natAbs + (x - y).natAbs = 2 * max x.natAbs y.natAbs := by
  omega

theorem p_plus_q (m' m : ℤ) :
    ((m' + m).natAbs + (m' - m).natAbs : ℕ) = 2 * (max |m'| |m|).toNat := by
  rw [absMax_toNat]
  exact natAbs_sum_diff m' m

theorem canonCore (a b : ℤ) (β : ℝ) (ha : 0 ≤ a) (hb : |b| ≤ a) :
    SphereLib.Wigner.smallD (max |a| |b|).toNat a b β ^ 2 =
      ((2 * (max |a| |b|).toNat).factorial : ℝ) /
          ((((a + b).natAbs).factorial : ℝ) * (((a - b).natAbs).factorial : ℝ)) *
        Real.cos (β / 2) ^ (2 * (a + b).natAbs) * Real.sin (β / 2) ^ (2 * (a - b).natAbs) := by
  have e : a.toNat = (max |a| |b|).toNat := by
    rw [abs_of_nonneg ha]
    have hmax : max a |b| = a := max_eq_left hb
    rw [hmax]
  rw [← e]
  exact canon a b β ha hb

theorem canonGen (m' m : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD (max |m'| |m|).toNat m' m β ^ 2 =
      ((2 * (max |m'| |m|).toNat).factorial : ℝ) /
          ((((m' + m).natAbs).factorial : ℝ) * (((m' - m).natAbs).factorial : ℝ)) *
        Real.cos (β / 2) ^ (2 * (m' + m).natAbs) * Real.sin (β / 2) ^ (2 * (m' - m).natAbs) := by
  rcases le_total |m| |m'| with hBA | hAB
  · rcases le_total 0 m' with hm' | hm'
    · have hle : |m| ≤ m' := by rw [← abs_of_nonneg hm']; exact hBA
      exact canonCore m' m β hm' hle
    · rw [sq_neg]
      have hBA' : |m| ≤ -m' := by rw [abs_of_nonpos hm'] at hBA; exact hBA
      have h1 : 0 ≤ -m' := by linarith
      have h := canonCore (-m') (-m) β h1 (by rw [abs_neg]; exact hBA')
      rw [show (max |-m'| |-m|) = max |m'| |m| by rw [abs_neg, abs_neg],
        show ((-m' + -m : ℤ)).natAbs = (m' + m).natAbs by omega,
        show ((-m' - -m : ℤ)).natAbs = (m' - m).natAbs by omega] at h
      exact h
  · rcases le_total 0 m with hm | hm
    · rw [sq_swap]
      have hle : |m'| ≤ m := by rw [← abs_of_nonneg hm]; exact hAB
      have h := canonCore m m' β hm hle
      rw [show (max |m| |m'|) = max |m'| |m| by rw [max_comm],
        show ((m + m' : ℤ)).natAbs = (m' + m).natAbs by omega,
        show ((m - m' : ℤ)).natAbs = (m' - m).natAbs by omega] at h
      exact h
    · rw [sq_swap, sq_neg]
      have hAB' : |m'| ≤ -m := by rw [abs_of_nonpos hm] at hAB; exact hAB
      have h1 : 0 ≤ -m := by linarith
      have h := canonCore (-m) (-m') β h1 (by rw [abs_neg]; exact hAB')
      rw [show (max |-m| |-m'|) = max |m'| |m| by rw [abs_neg, abs_neg, max_comm],
        show ((-m + -m' : ℤ)).natAbs = (m' + m).natAbs by omega,
        show ((-m - -m' : ℤ)).natAbs = (m' - m).natAbs by omega] at h
      exact h

theorem main : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBaseForm := by
  unfold SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBaseForm
  intro m' m
  refine ⟨(m' + m).natAbs, (m' - m).natAbs, ?_, ?_⟩
  · exact p_plus_q m' m
  · intro β
    exact canonGen m' m β


end SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm
