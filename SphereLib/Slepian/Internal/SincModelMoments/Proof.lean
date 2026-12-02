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
import SphereLib.Analysis.Internal.SechIntegrals.Proof
import SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof
import SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.Proof
import SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof

/-! The proof of `SincModelMoments`. -/

namespace SphereLib.Slepian.Internal.SincModelMoments.Proof

-- MODELLAW_whole: SphereLib.Slepian.ModelLaw
-- This file proves `assembly`: the statement of ModelLaw follows from the three analytic leaves
-- `SincModelMoments.Trim`, `SincModelMoments.CrossTerms` and `SincModelMoments.LogCoordinates` (statements verbatim from the blueprint inputs) together with the staged
-- `SechIntegrals` identity (SphereLib.Analysis.Internal.SechIntegrals.Proof), which supplies the constant
-- `symMomentConstant n = 2 / 4^n * (1 / (2 pi) * integral sech^(2n))`.
-- `main` is `assembly` applied to their staged proofs from SphereLib.Internal.All.

theorem mlaw_abs_add3 (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  calc |x + y + z| ≤ |x + y| + |z| := abs_add_le (x + y) z
    _ ≤ (|x| + |y|) + |z| := add_le_add (abs_add_le x y) le_rfl

theorem mlaw_const (n : ℕ) (hn : 1 ≤ n) :
    SphereLib.Slepian.symMomentConstant n =
      2 / (4 : ℝ) ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)) := by
  have hs := SphereLib.Analysis.Internal.SechIntegrals.Proof.main (n - 1)
  rw [Nat.sub_add_cancel hn] at hs
  simpa [SphereLib.Slepian.symMomentConstant] using hs.symm

theorem assembly
    (htrim : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
          SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel| ≤
        C * Real.sqrt (1 + Real.log R₁ + Real.log R₂))
    (hwords : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel -
          2 / 4 ^ n * SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
            (fun u v => 1 / (Real.pi * (u + v)))| ≤
        C * Real.sqrt (1 + Real.log R₁ + Real.log R₂))
    (hcarl : ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ R R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      R / A ≤ R₁ → R₁ ≤ A * R → R / A ≤ R₂ → R₂ ≤ A * R →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) (fun u v => 1 / (Real.pi * (u + v))) -
          Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))| ≤ C) :
    SphereLib.Slepian.ModelLaw := by
  intro n hn A hA η hη
  obtain ⟨CT, hCT⟩ := htrim n hn
  obtain ⟨CW, hCW⟩ := hwords n hn
  obtain ⟨CC, hCC⟩ := hcarl n hn A hA
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hconst : SphereLib.Slepian.symMomentConstant n =
      2 / (4 : ℝ) ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)) :=
    mlaw_const n hn
  have ha : 0 ≤ 2 / (4 : ℝ) ^ n := by positivity
  -- nonnegative versions of the three leaf constants
  have hCT0 : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
          SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel| ≤
        |CT| * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
    intro R₁ R₂ h1 h2
    exact le_trans (hCT R₁ R₂ h1 h2)
      (mul_le_mul_of_nonneg_right (le_abs_self CT) (Real.sqrt_nonneg _))
  have hCW0 : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel -
          2 / 4 ^ n * SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
            (fun u v => 1 / (Real.pi * (u + v)))| ≤
        |CW| * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by
    intro R₁ R₂ h1 h2
    exact le_trans (hCW R₁ R₂ h1 h2)
      (mul_le_mul_of_nonneg_right (le_abs_self CW) (Real.sqrt_nonneg _))
  have hCC0 : ∀ R R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ →
      R / A ≤ R₁ → R₁ ≤ A * R → R / A ≤ R₂ → R₂ ≤ A * R →
      |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) (fun u v => 1 / (Real.pi * (u + v))) -
          Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))| ≤ |CC| := by
    intro R R₁ R₂ h1 h2 h3 h4 h5 h6
    exact le_trans (hCC R R₁ R₂ h1 h2 h3 h4 h5 h6) (le_abs_self CC)
  -- threshold
  set B1 : ℝ := 2 * (|CT| + |CW|) * Real.sqrt (3 + 2 * Real.log A) / η with hB1
  set B2 : ℝ := 2 * (2 / (4 : ℝ) ^ n) * |CC| / η with hB2
  set X : ℝ := max 1 (max (B1 ^ 2) B2) with hX
  have hB1nonneg : 0 ≤ B1 := by rw [hB1]; positivity
  have hB2nonneg : 0 ≤ B2 := by rw [hB2]; positivity
  refine ⟨A * Real.exp X, ?_⟩
  intro R hR R₁ R₂ hR1lo hR1hi hR2lo hR2hi
  have hRpos : 0 < R := lt_of_lt_of_le (mul_pos hApos (Real.exp_pos X)) hR
  have hR1pos : 0 < R₁ := lt_of_lt_of_le (div_pos hRpos hApos) hR1lo
  have hR2pos : 0 < R₂ := lt_of_lt_of_le (div_pos hRpos hApos) hR2lo
  have hRA : A ≤ R := by
    have h1 : A ≤ A * Real.exp X := by
      have h2 : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp (by positivity)
      nlinarith [Real.exp_pos X]
    exact le_trans h1 hR
  have hR1ge1 : 1 ≤ R₁ := le_trans ((le_div_iff₀ hApos).mpr (by simpa using hRA)) hR1lo
  have hR2ge1 : 1 ≤ R₂ := le_trans ((le_div_iff₀ hApos).mpr (by simpa using hRA)) hR2lo
  have hX1 : 1 ≤ X := by rw [hX]; exact le_max_left 1 _
  have hX2 : B1 ^ 2 ≤ X := by rw [hX]; exact le_trans (le_max_left (B1 ^ 2) B2) (le_max_right 1 _)
  have hX3 : B2 ≤ X := by rw [hX]; exact le_trans (le_max_right (B1 ^ 2) B2) (le_max_right 1 _)
  have hL : X ≤ Real.log R := by
    have h1 : Real.log (A * Real.exp X) = Real.log A + X := by
      rw [Real.log_mul (ne_of_gt hApos) (ne_of_gt (Real.exp_pos X)), Real.log_exp]
    have h2 : Real.log (A * Real.exp X) ≤ Real.log R :=
      Real.log_le_log (mul_pos hApos (Real.exp_pos X)) hR
    linarith
  have hlogRpos : 0 < Real.log R := lt_of_lt_of_le (by linarith : (0:ℝ) < X) hL
  have h1leL : (1 : ℝ) ≤ Real.log R := le_trans hX1 hL
  have hlogR1 : Real.log R₁ ≤ Real.log A + Real.log R := by
    have h : Real.log R₁ ≤ Real.log (A * R) := Real.log_le_log hR1pos hR1hi
    rwa [Real.log_mul (ne_of_gt hApos) (ne_of_gt hRpos)] at h
  have hlogR2 : Real.log R₂ ≤ Real.log A + Real.log R := by
    have h : Real.log R₂ ≤ Real.log (A * R) := Real.log_le_log hR2pos hR2hi
    rwa [Real.log_mul (ne_of_gt hApos) (ne_of_gt hRpos)] at h
  have hS : (1 : ℝ) + Real.log R₁ + Real.log R₂ ≤ (3 + 2 * Real.log A) * Real.log R := by
    nlinarith [hlogA, h1leL]
  have hsqr : Real.sqrt (1 + Real.log R₁ + Real.log R₂) ≤
      Real.sqrt (3 + 2 * Real.log A) * Real.sqrt (Real.log R) := by
    have h1 : Real.sqrt (1 + Real.log R₁ + Real.log R₂) ≤
        Real.sqrt ((3 + 2 * Real.log A) * Real.log R) := Real.sqrt_le_sqrt hS
    have h2 : Real.sqrt ((3 + 2 * Real.log A) * Real.log R) =
        Real.sqrt (3 + 2 * Real.log A) * Real.sqrt (Real.log R) :=
      Real.sqrt_mul (by positivity) _
    linarith
  have hB1le : 2 * (|CT| + |CW|) * Real.sqrt (3 + 2 * Real.log A) ≤ η * Real.sqrt (Real.log R) := by
    have h2 : B1 ≤ Real.sqrt (Real.log R) := by
      have h3 : Real.sqrt (B1 ^ 2) ≤ Real.sqrt (Real.log R) :=
        Real.sqrt_le_sqrt (le_trans hX2 hL)
      have h4 : Real.sqrt (B1 ^ 2) = B1 := by
        rw [Real.sqrt_sq_eq_abs]; exact abs_of_nonneg hB1nonneg
      linarith
    have h4 : η * B1 = 2 * (|CT| + |CW|) * Real.sqrt (3 + 2 * Real.log A) := by
      rw [hB1, mul_div_cancel₀ _ (ne_of_gt hη)]
    have h5 : (0 : ℝ) ≤ Real.sqrt (Real.log R) := Real.sqrt_nonneg _
    have h6 : η * B1 ≤ η * Real.sqrt (Real.log R) := mul_le_mul_of_nonneg_left h2 (le_of_lt hη)
    linarith
  have hB2le : 2 * (2 / (4 : ℝ) ^ n) * |CC| ≤ η * Real.log R := by
    have h1 : B2 ≤ Real.log R := le_trans hX3 hL
    have h2 : η * B2 = 2 * (2 / (4 : ℝ) ^ n) * |CC| := by
      rw [hB2, mul_div_cancel₀ _ (ne_of_gt hη)]
    have h3 : η * B2 ≤ η * Real.log R := mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
    linarith
  -- main estimate
  rw [SphereLib.Slepian.modelMoment_eq_cycMoment, hconst]
  have hkey : SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
      2 / 4 ^ n * (Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))) =
      (SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
        SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel) +
      (SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂) SphereLib.Slepian.sincKernel -
        2 / 4 ^ n * SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
          (fun u v => 1 / (Real.pi * (u + v)))) +
      2 / 4 ^ n * (SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
          (fun u v => 1 / (Real.pi * (u + v))) -
        Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))) := by
    ring
  have hsum : |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
      2 / 4 ^ n * (Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)))| ≤
      (|CT| + |CW|) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) + 2 / 4 ^ n * |CC| := by
    rw [hkey]
    refine le_trans (mlaw_abs_add3 _ _ _) (add_le_add ?_ ?_)
    · refine le_trans (add_le_add (hCT0 R₁ R₂ hR1ge1 hR2ge1) (hCW0 R₁ R₂ hR1ge1 hR2ge1)) ?_
      have h : |CT| * Real.sqrt (1 + Real.log R₁ + Real.log R₂) +
          |CW| * Real.sqrt (1 + Real.log R₁ + Real.log R₂) =
          (|CT| + |CW|) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) := by ring
      linarith
    · have h : |2 / 4 ^ n * (SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
            (fun u v => 1 / (Real.pi * (u + v))) -
          Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)))| =
          2 / 4 ^ n * |SphereLib.Analysis.cycMoment n (Set.Ioo 1 R₁) (Set.Ioo 1 R₂)
            (fun u v => 1 / (Real.pi * (u + v))) -
          Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))| := by
        rw [abs_mul, abs_of_nonneg ha]
      rw [h]
      exact mul_le_mul_of_nonneg_left (hCC0 R R₁ R₂ hR1ge1 hR2ge1 hR1lo hR1hi hR2lo hR2hi) ha
  -- divide by log R
  have hdiv : SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel /
        Real.log R - 2 / 4 ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)) =
      (SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
        2 / 4 ^ n * (Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)))) /
        Real.log R := by
    have h1 : 2 / 4 ^ n * (Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))) =
        Real.log R * (2 / 4 ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))) := by
      ring
    rw [h1, sub_div]
    have h2 : Real.log R * (2 / 4 ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))) /
        Real.log R = 2 / 4 ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)) := by
      field_simp [ne_of_gt hlogRpos]
    rw [h2]
  have hfin : |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel -
      2 / 4 ^ n * (Real.log R * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n)))| ≤
      η * Real.log R := by
    have h1 : (|CT| + |CW|) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) ≤ η * Real.log R / 2 := by
      calc (|CT| + |CW|) * Real.sqrt (1 + Real.log R₁ + Real.log R₂)
          ≤ (|CT| + |CW|) * (Real.sqrt (3 + 2 * Real.log A) * Real.sqrt (Real.log R)) :=
            mul_le_mul_of_nonneg_left hsqr (by positivity)
        _ = 2 * (|CT| + |CW|) * Real.sqrt (3 + 2 * Real.log A) * Real.sqrt (Real.log R) / 2 := by ring
        _ ≤ η * Real.sqrt (Real.log R) * Real.sqrt (Real.log R) / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hB1le (Real.sqrt_nonneg _)
        _ = η * Real.log R / 2 := by
            have hu : Real.sqrt (Real.log R) * Real.sqrt (Real.log R) = Real.log R :=
              Real.mul_self_sqrt (le_of_lt hlogRpos)
            nlinarith
    have h2 : 2 / 4 ^ n * |CC| ≤ η * Real.log R / 2 := by
      calc 2 / 4 ^ n * |CC| = 2 * (2 / 4 ^ n * |CC|) / 2 := by ring
        _ ≤ η * Real.log R / 2 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            have h : 2 * (2 / 4 ^ n * |CC|) = 2 * (2 / (4 : ℝ) ^ n) * |CC| := by ring
            rw [h]; exact hB2le
    have h3 : (|CT| + |CW|) * Real.sqrt (1 + Real.log R₁ + Real.log R₂) + 2 / 4 ^ n * |CC| ≤
        η * Real.log R := by linarith
    exact le_trans hsum h3
  have hgoal : |SphereLib.Analysis.cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) SphereLib.Slepian.sincKernel /
        Real.log R - 2 / 4 ^ n * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ (2 * n))| ≤ η := by
    rw [hdiv, abs_div, abs_of_pos hlogRpos]
    exact (div_le_iff₀ hlogRpos).mpr (by linarith [hfin])
  exact hgoal


theorem main : SphereLib.Slepian.ModelLaw := by
  exact assembly SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.main
    SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.Proof.main
    SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof.main


end SphereLib.Slepian.Internal.SincModelMoments.Proof
