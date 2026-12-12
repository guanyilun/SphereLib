import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
import SphereLib.Internal.CapLaw.SincKernelLogMass.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.SincKernelLogMass.Defs

/-! leaf H3SL_sl_log_shift of blueprint H3SL -/

namespace SphereLib.Internal.CapLaw.SincKernelLogMass.LogarithmicShiftBound

theorem main : SphereLib.Internal.CapLaw.SincKernelLogMass.Defs.slLogShift := by
  intro a₀ a₁ ha₀ ha₀₁
  refine ⟨max |Real.log a₀| |Real.log ((3 / 2 : ℝ) * a₁)|, ?_⟩
  intro L hL A hA
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by norm_num) hLr
  rcases hA with ⟨hA₀, hA₁⟩
  have hApos : 0 < A := lt_of_lt_of_le ha₀ hA₀
  have ha₁pos : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  have hkpos : 0 < SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L := by
    change 0 < (L : ℝ) + 1 / 2
    positivity
  have hfactorLo : (1 : ℝ) ≤ SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L / (L : ℝ) := by
    change (1 : ℝ) ≤ ((L : ℝ) + 1 / 2) / (L : ℝ)
    rw [le_div_iff₀ hLpos]
    nlinarith
  have hfactorHi : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L / (L : ℝ) ≤ (3 / 2 : ℝ) := by
    change ((L : ℝ) + 1 / 2) / (L : ℝ) ≤ (3 / 2 : ℝ)
    rw [div_le_iff₀ hLpos]
    nlinarith
  have hratioEq :
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ) =
        (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L / (L : ℝ)) * A := by
    change (((L : ℝ) + 1 / 2) * A) / (L : ℝ) =
      (((L : ℝ) + 1 / 2) / (L : ℝ)) * A
    field_simp [ne_of_gt hLpos]
  have hratioLo : a₀ ≤ (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ) := by
    rw [hratioEq]
    have hmul := mul_le_mul_of_nonneg_right hfactorLo (le_of_lt hApos)
    calc
      a₀ ≤ A := hA₀
      _ = (1 : ℝ) * A := by ring
      _ ≤ (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L / (L : ℝ)) * A := by simpa using hmul
  have hratioHi :
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ) ≤ (3 / 2 : ℝ) * a₁ := by
    rw [hratioEq]
    have hmul₁ := mul_le_mul_of_nonneg_right hfactorHi (le_of_lt hApos)
    have hmul₂ := mul_le_mul_of_nonneg_left hA₁ (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
    calc
      (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L / (L : ℝ)) * A ≤ (3 / 2 : ℝ) * A := hmul₁
      _ ≤ (3 / 2 : ℝ) * a₁ := hmul₂
  have hupperPos : (0 : ℝ) < (3 / 2 : ℝ) * a₁ := by positivity
  have hratioPos : (0 : ℝ) < (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ) :=
    lt_of_lt_of_le ha₀ hratioLo
  have hlogLo : Real.log a₀ ≤ Real.log ((SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ)) :=
    Real.log_le_log ha₀ hratioLo
  have hlogHi :
      Real.log ((SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ)) ≤ Real.log ((3 / 2 : ℝ) * a₁) :=
    Real.log_le_log hratioPos hratioHi
  have hC₀ : |Real.log a₀| ≤ max |Real.log a₀| |Real.log ((3 / 2 : ℝ) * a₁)| := le_max_left _ _
  have hC₁ : |Real.log ((3 / 2 : ℝ) * a₁)| ≤ max |Real.log a₀| |Real.log ((3 / 2 : ℝ) * a₁)| := le_max_right _ _
  have hmainAbs :
      |Real.log ((SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3k L * A) / (L : ℝ))| ≤
        max |Real.log a₀| |Real.log ((3 / 2 : ℝ) * a₁)| := by
    apply abs_le.mpr
    constructor
    · have h₀ := abs_le.mp hC₀
      linarith
    · have h₁ := abs_le.mp hC₁
      linarith
  rw [← Real.log_div (mul_ne_zero hkpos.ne' hApos.ne') (ne_of_gt hLpos)]
  exact hmainAbs


end SphereLib.Internal.CapLaw.SincKernelLogMass.LogarithmicShiftBound
