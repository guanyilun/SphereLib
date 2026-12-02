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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs

/-! The proof of `BulkVariance.EquatorValues.Normalize`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Normalize

theorem main (hev : SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Defs.evValue) :
    ∀ l m : ℕ, m ≤ l → Even (l - m) →
      SphereLib.Slepian.assocLegendreN l m 0 =
        (-1 : ℝ) ^ ((l - m) / 2) * Real.sqrt
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l + m) / 2) *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom ((l - m) / 2)) := by
  intro l m hml heven
  let a : ℕ := (l - m) / 2
  let b : ℕ := (l + m) / 2
  have ha : 2 * a = l - m := by
    dsimp [a]
    exact Nat.mul_div_cancel' (Even.two_dvd heven)
  have hplusEven : Even (l + m) := by
    rcases heven with ⟨q, hq⟩
    refine ⟨q + m, ?_⟩
    omega
  have hb : 2 * b = l + m := by
    dsimp [b]
    exact Nat.mul_div_cancel' (Even.two_dvd hplusEven)
  have hab : a + b = l := by omega
  have hsubNat : 2 * a - a = a := by omega
  have hsumNat : 2 * b - b = b := by omega
  have hchooseA : (Nat.choose (2 * a) a : ℝ) * (a.factorial : ℝ) ^ 2 = ((2 * a).factorial : ℝ) := by
    have hn := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
    rw [hsubNat] at hn
    have hnreal : (Nat.choose (2 * a) a : ℝ) * (a.factorial : ℝ) * (a.factorial : ℝ) = ((2 * a).factorial : ℝ) := by
      exact_mod_cast hn
    nlinarith [hnreal]
  have hchooseB : (Nat.choose (2 * b) b : ℝ) * (b.factorial : ℝ) ^ 2 = ((2 * b).factorial : ℝ) := by
    have hn := Nat.choose_mul_factorial_mul_factorial (show b ≤ 2 * b by omega)
    rw [hsumNat] at hn
    have hnreal : (Nat.choose (2 * b) b : ℝ) * (b.factorial : ℝ) * (b.factorial : ℝ) = ((2 * b).factorial : ℝ) := by
      exact_mod_cast hn
    nlinarith [hnreal]
  let A : ℝ := ((2 * (l : ℝ) + 1) / 2) * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)
  let F : ℝ := ((l + m).factorial : ℝ) /
    (2 ^ l * ((l - m) / 2).factorial * ((l + m) / 2).factorial : ℝ)
  let B : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l *
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom b *
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom a
  have hprod : A * F ^ 2 = B := by
    dsimp [A, F, B, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3binom]
    rw [← ha, ← hb]
    rw [← hchooseA, ← hchooseB]
    field_simp
    have hdivA : 2 * a / 2 = a := by omega
    have hdivB : 2 * b / 2 = b := by omega
    have hpow : (4 : ℝ) ^ b * 4 ^ a = (2 : ℝ) ^ (l * 2) := by
      calc
        (4 : ℝ) ^ b * 4 ^ a = 4 ^ (a + b) := by rw [mul_comm, ← pow_add]
        _ = 4 ^ l := by rw [hab]
        _ = (2 : ℝ) ^ (l * 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
          rw [← pow_mul]
          exact congrArg (fun n : ℕ => (2 : ℝ) ^ n) (Nat.mul_comm 2 l)
    have hpowR : ((2 : ℝ) ^ l) ^ 2 = (2 : ℝ) ^ (l * 2) := by rw [← pow_mul]
    rw [hdivA, hdivB]
    calc
      _ = ((Nat.choose (2 * a) a : ℝ) * (a.factorial : ℝ) ^ 2 *
            (Nat.choose (2 * b) b : ℝ) * (b.factorial : ℝ) ^ 2) *
            (4 ^ b * 4 ^ a) := by ring
      _ = ((Nat.choose (2 * a) a : ℝ) * (a.factorial : ℝ) ^ 2 *
            (Nat.choose (2 * b) b : ℝ) * (b.factorial : ℝ) ^ 2) *
            (2 : ℝ) ^ (l * 2) := by rw [hpow]
      _ = (Nat.choose (2 * a) a : ℝ) * (Nat.choose (2 * b) b : ℝ) *
            ((2 : ℝ) ^ l) ^ 2 * (a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2 := by
          rw [← hpowR]
          ac_rfl
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hF_nonneg : 0 ≤ F := by
    dsimp [F]
    positivity
  have hsqrt : Real.sqrt A * F = Real.sqrt B := by
    rw [← hprod, Real.sqrt_mul hA_nonneg, Real.sqrt_sq_eq_abs, abs_of_nonneg hF_nonneg]
  have hleft : SphereLib.Slepian.assocLegendreN l m 0 = (-1 : ℝ) ^ a * (Real.sqrt A * F) := by
    simp only [SphereLib.Slepian.assocLegendreN]
    rw [hev l m hml heven]
    simp [A, F, a, b, mul_assoc, mul_left_comm, mul_comm]
    <;> ring
  rw [hleft, hsqrt]


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Normalize
