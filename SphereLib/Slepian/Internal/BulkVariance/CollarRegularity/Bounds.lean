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
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs

/-! The proof of `BulkVariance.CollarRegularity.Bounds`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Bounds

theorem main : SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crBounds := by
  intro s₀ ρ hs₀ hρ₀ hρ₁
  let a : ℝ := Real.sqrt (1 - ρ ^ 2)
  let b₁ : ℝ := 1 / (s₀ ^ 3 * a)
  let b₂ : ℝ := (4 + b₁) / (s₀ ^ 6 * (1 - ρ ^ 2))
  let b₃ : ℝ := 1 / (4 * s₀ ^ 2)
  let B : ℝ := max 1 (max (1 / a) (max b₁ (max b₂ b₃)))
  have hρsq : ρ ^ 2 < 1 := by
    have h₁ : 0 < 1 - ρ := by linarith
    have h₂ : 0 < 1 + ρ := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hasq : 0 < 1 - ρ ^ 2 := by linarith
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 hasq
  have ha_sq : a ^ 2 = 1 - ρ ^ 2 := by
    dsimp [a]
    rw [Real.sq_sqrt (le_of_lt hasq)]
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hB_one : 1 ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hB_inva : 1 / a ≤ B := by
    dsimp [B]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hB_b₁ : b₁ ≤ B := by
    dsimp [B]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_b₂ : b₂ ≤ B := by
    dsimp [B]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB_b₃ : b₃ ≤ B := by
    dsimp [B]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨B, hB, ?_⟩
  intro c t hc₀ hc₁ hs₀t hratio
  have hspos : 0 < Real.sin t := lt_of_lt_of_le hs₀ hs₀t
  have hsin_nonneg : 0 ≤ Real.sin t := hspos.le
  have hcos_abs : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hx_nonneg : 0 ≤ c / Real.sin t := div_nonneg hc₀ hspos.le
  have hx_sq : (c / Real.sin t) ^ 2 ≤ ρ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) (add_nonneg hx_nonneg hρ₀)]
  have hrad_lo : 1 - ρ ^ 2 ≤ 1 - (c / Real.sin t) ^ 2 := by linarith
  have hqlo : a ≤ SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := by
    dsimp [a, SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ]
    exact Real.sqrt_le_sqrt hrad_lo
  have hqhi : SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ≤ 1 := by
    rw [SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith [sq_nonneg (c / Real.sin t)]
  have hqpos : 0 < SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := lt_of_lt_of_le ha hqlo
  have hqnonneg : 0 ≤ SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := hqpos.le
  have hsin3 : s₀ ^ 3 ≤ Real.sin t ^ 3 := by gcongr
  have hsin6 : s₀ ^ 6 ≤ Real.sin t ^ 6 := by gcongr
  have hden1 : s₀ ^ 3 * a ≤ Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := by
    calc
      s₀ ^ 3 * a ≤ Real.sin t ^ 3 * a := mul_le_mul_of_nonneg_right hsin3 ha.le
      _ ≤ Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t :=
        mul_le_mul_of_nonneg_left hqlo (by positivity)
  have hden1pos : 0 < Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := by positivity
  have hden2 : s₀ ^ 6 * (1 - ρ ^ 2) ≤ Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2 := by
    rw [← ha_sq]
    calc
      s₀ ^ 6 * a ^ 2 ≤ Real.sin t ^ 6 * a ^ 2 := mul_le_mul_of_nonneg_right hsin6 (sq_nonneg a)
      _ ≤ Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hqlo) (add_nonneg ha.le hqnonneg)]) (by positivity)
  have hden2pos : 0 < Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2 := by positivity
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hnum1 : c ^ 2 * |Real.cos t| ≤ 1 := by
    calc
      c ^ 2 * |Real.cos t| ≤ 1 * 1 := mul_le_mul hc2 hcos_abs (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hq1bound : |SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| ≤ b₁ := by
    rw [SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg c)]
    rw [abs_of_pos hden1pos]
    dsimp [b₁]
    calc
      c ^ 2 * |Real.cos t| / (Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) ≤
          1 / (Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) :=
        div_le_div_of_nonneg_right hnum1 hden1pos.le
      _ ≤ 1 / (s₀ ^ 3 * a) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
  have hsinabs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hspow2 : |Real.sin t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsinabs
  have hspow3 : |Real.sin t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsinabs
  have hspow4 : |Real.sin t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsinabs
  have htermA : |Real.sin t ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hqnonneg]
    calc
      |Real.sin t| ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ≤ 1 * 1 :=
        mul_le_mul hspow4 hqhi hqnonneg (by norm_num)
      _ = 1 := by ring
  have htermB₁ : |3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| ≤ 3 := by
    calc
      |3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t|
          = 3 * |Real.sin t| ^ 2 * |Real.cos t| * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)), abs_pow,
              abs_of_nonneg hqnonneg]
      _ ≤ 3 * 1 * 1 * 1 := by gcongr
      _ = 3 := by ring
  have htermB₂ : |Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| ≤ b₁ := by
    rw [abs_mul, abs_pow]
    calc
      |Real.sin t| ^ 3 * |SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| ≤ 1 * b₁ :=
        mul_le_mul hspow3 hq1bound (abs_nonneg _) (by norm_num)
      _ = b₁ := by ring
  have hinner : |3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
      Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| ≤ 3 + b₁ := by
    calc
      _ ≤ |3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| +
          |Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| := abs_add_le _ _
      _ ≤ 3 + b₁ := add_le_add htermB₁ htermB₂
  have htermC : |Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
      Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t)| ≤ 3 + b₁ := by
    rw [abs_mul]
    calc
      |Real.cos t| * |3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
          Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t| ≤ 1 * (3 + b₁) :=
        mul_le_mul hcos_abs hinner (abs_nonneg _) (by positivity)
      _ = 3 + b₁ := by ring
  have hfirst : |(-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| =
      |Real.sin t ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| := by
    calc
      |(-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| =
          |-(Real.sin t ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t)| := by congr 1 <;> ring
      _ = |Real.sin t ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| := abs_neg _
  have hinside : |((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) -
      Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
        Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t)| ≤ 4 + b₁ := by
    calc
      _ = |((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) +
          (-(Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
            Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t)))| := by congr 1 <;> ring
      _ ≤ |((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t)| +
          |-(Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
            Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t))| := abs_add_le _ _
      _ = |Real.sin t ^ 4 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t| +
          |Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
            Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t)| := by rw [hfirst, abs_neg]
      _ ≤ 1 + (3 + b₁) := add_le_add htermA htermC
      _ = 4 + b₁ := by ring
  have hnum2 : |c ^ 2 * (((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) -
      Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
        Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t))| ≤ 4 + b₁ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc
      c ^ 2 * |((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) -
          Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
            Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t)| ≤ c ^ 2 * (4 + b₁) :=
        mul_le_mul_of_nonneg_left hinside (sq_nonneg c)
      _ ≤ 1 * (4 + b₁) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = 4 + b₁ := by ring
  have hq2bound : |SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ2 c t| ≤ b₂ := by
    rw [SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ2, abs_div]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2)]
    dsimp [b₂]
    calc
      |c ^ 2 * (((-Real.sin t ^ 4) * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t) -
          Real.cos t * (3 * Real.sin t ^ 2 * Real.cos t * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t +
            Real.sin t ^ 3 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ1 c t))| /
          (Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2) ≤
          (4 + b₁) / (Real.sin t ^ 6 * SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crQ c t ^ 2) :=
        div_le_div_of_nonneg_right hnum2 hden2pos.le
      _ ≤ (4 + b₁) / (s₀ ^ 6 * (1 - ρ ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
  have hsin2 : s₀ ^ 2 ≤ Real.sin t ^ 2 := by gcongr
  have hden3 : 4 * s₀ ^ 2 ≤ 4 * Real.sin t ^ 2 := by nlinarith
  have ht3r : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3r t| ≤ b₃ := by
    rw [SphereLib.Slepian.Internal.BulkVariance.Defs.t3r, abs_of_nonneg (by positivity)]
    dsimp [b₃]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden3
  have hinv_a : 1 / B ≤ a := by
    apply (div_le_iff₀ hB).2
    have hx := (div_le_iff₀ ha).mp hB_inva
    simpa [mul_comm] using hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans hinv_a hqlo
  · exact le_trans hqhi hB_one
  · exact le_trans hq1bound hB_b₁
  · exact le_trans hq2bound hB_b₂
  · exact le_trans ht3r hB_b₃


end SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Bounds
