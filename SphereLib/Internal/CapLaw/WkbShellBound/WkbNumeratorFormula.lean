import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
import SphereLib.Internal.CapLaw.WkbShellBound.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkRegularityRatioBound.Defs
open SphereLib.Internal.CapLaw.WkbShellBound.Defs

/-! leaf H3KS_ks_wkb_numerator of blueprint H3KS -/

namespace SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorFormula

theorem main : SphereLib.Internal.CapLaw.WkbShellBound.Defs.ksWkbNumerator := by
  intro B k a p q r s P Q R S hB hk ha hp hq hr hs hpP hqQ hrR hsS
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hk
  have hdiv : B / k ≤ 2 * B := by
    apply (div_le_iff₀ hkpos).2
    have hmul := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * B by positivity)
    nlinarith
  have hpert : ∀ (x X : ℝ), |x| ≤ B → |x - X| ≤ B / k → |X| ≤ 3 * B := by
    intro x X hx hdiff
    calc
      |X| = |(X - x) + x| := by congr 1 <;> ring
      _ ≤ |X - x| + |x| := abs_add_le _ _
      _ ≤ B / k + B := by
        apply add_le_add
        · rw [show X - x = -(x - X) by ring, abs_neg]
          exact hdiff
        · exact hx
      _ ≤ 3 * B := by nlinarith
  have hP : |P| ≤ 3 * B := hpert p P hp hpP
  have hQ : |Q| ≤ 3 * B := hpert q Q hq hqQ
  have hR : |R| ≤ 3 * B := hpert r R hr hrR
  have hS : |S| ≤ 3 * B := hpert s S hs hsS
  have hprod : ∀ (x y X Y : ℝ), |x| ≤ B → |y| ≤ B →
      |x - X| ≤ B / k → |y - Y| ≤ B / k → |Y| ≤ 3 * B →
      |x * y - X * Y| ≤ 4 * B ^ 2 / k := by
    intro x y X Y hx hy hxX hyY hY
    calc
      |x * y - X * Y| = |x * (y - Y) + Y * (x - X)| := by congr 1 <;> ring
      _ ≤ |x * (y - Y)| + |Y * (x - X)| := abs_add_le _ _
      _ = |x| * |y - Y| + |Y| * |x - X| := by rw [abs_mul, abs_mul]
      _ ≤ B * (B / k) + (3 * B) * (B / k) := by
        apply add_le_add
        · calc
            |x| * |y - Y| ≤ B * |y - Y| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            _ ≤ B * (B / k) := mul_le_mul_of_nonneg_left hyY (le_of_lt hB)
        · calc
            |Y| * |x - X| ≤ (3 * B) * |x - X| := mul_le_mul_of_nonneg_right hY (abs_nonneg _)
            _ ≤ (3 * B) * (B / k) := mul_le_mul_of_nonneg_left hxX (by positivity)
      _ = 4 * B ^ 2 / k := by ring
  have hpq : |p * q - P * Q| ≤ 4 * B ^ 2 / k := hprod p q P Q hp hq hpP hqQ hQ
  have hrs : |r * s - R * S| ≤ 4 * B ^ 2 / k := hprod r s R S hr hs hrR hsS hS
  have hinner : |(p * q - P * Q) - (r * s - R * S)| ≤
      |p * q - P * Q| + |r * s - R * S| := by
    calc
      |(p * q - P * Q) - (r * s - R * S)| =
          |(p * q - P * Q) + -(r * s - R * S)| := by congr 1 <;> ring
      _ ≤ |p * q - P * Q| + |-(r * s - R * S)| := abs_add_le _ _
      _ = |p * q - P * Q| + |r * s - R * S| := by rw [abs_neg]
  have hdouble : |p * q - P * Q| + |r * s - R * S| ≤ 8 * (B ^ 2 / k) := by
    calc
      |p * q - P * Q| + |r * s - R * S| ≤ (4 * B ^ 2 / k) + (4 * B ^ 2 / k) := add_le_add hpq hrs
      _ = 8 * (B ^ 2 / k) := by field_simp [ne_of_gt hkpos] <;> ring
  calc
    |a * (p * q - r * s) - a * (P * Q - R * S)| =
        |a * ((p * q - P * Q) - (r * s - R * S))| := by congr 1 <;> ring
    _ = |a| * |(p * q - P * Q) - (r * s - R * S)| := abs_mul _ _
    _ ≤ 1 * |(p * q - P * Q) - (r * s - R * S)| :=
        mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ ≤ 1 * (|p * q - P * Q| + |r * s - R * S|) :=
        mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ ≤ 8 * (B ^ 2 / k) := by
        calc
          1 * (|p * q - P * Q| + |r * s - R * S|) ≤
              |p * q - P * Q| + |r * s - R * S| := by norm_num
          _ ≤ 8 * (B ^ 2 / k) := hdouble
    _ ≤ 12 * (B ^ 2 / k) := by
        have hratio : 0 ≤ B ^ 2 / k := div_nonneg (sq_nonneg B) (le_of_lt hkpos)
        nlinarith [hratio]
    _ = 12 * B ^ 2 / k := by field_simp [ne_of_gt hkpos] <;> ring


end SphereLib.Internal.CapLaw.WkbShellBound.WkbNumeratorFormula
