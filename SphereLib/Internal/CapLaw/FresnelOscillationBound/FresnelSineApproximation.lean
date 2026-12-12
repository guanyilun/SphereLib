import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.FresnelOscillationBound.Defs

/-! leaf H2F_h2f_final of blueprint H2F -/

namespace SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelSineApproximation

lemma h2f_center_im (T : ℝ) :
    (Complex.exp (Complex.I * (T : ℂ)) *
      (2 * ((Real.sqrt (Real.pi / T) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2))).im =
      Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4) := by
  let E : ℂ := Complex.exp (Complex.I * (T : ℂ))
  let r : ℝ := Real.sqrt (Real.pi / T)
  let c : ℂ := (r : ℂ) * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2
  have harg : Complex.I * (T : ℂ) + -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((T - Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast <;> ring
  have hprod : E * (2 * c) = (r : ℂ) *
      Complex.exp (((T - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    calc
      E * (2 * c) = (r : ℂ) * (E * Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
        dsimp [E, c] <;> ring
      _ = (r : ℂ) * Complex.exp
          (Complex.I * (T : ℂ) + -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]
      _ = (r : ℂ) * Complex.exp (((T - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [harg]
  calc
    (Complex.exp (Complex.I * (T : ℂ)) *
      (2 * ((Real.sqrt (Real.pi / T) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2))).im =
        (E * (2 * c)).im := by
          dsimp [E, c, r] <;> ring
    _ = ((r : ℂ) * Complex.exp (((T - Real.pi / 4 : ℝ) : ℂ) * Complex.I)).im := by
      rw [hprod]
    _ = Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4) := by
      rw [Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im] <;> simp [r]

theorem main : ∀ T : ℝ, 1 ≤ T → ∀ I0 : ℂ,
    ‖I0 - (Real.sqrt (Real.pi / T) : ℂ) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T →
    |(Complex.exp (Complex.I * (T : ℂ)) * (2 * I0)).im -
      Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := by
  intro T hT I0 hI0
  let c : ℂ := (Real.sqrt (Real.pi / T) : ℂ) *
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2
  let E : ℂ := Complex.exp (Complex.I * (T : ℂ))
  have hbound : ‖I0 - c‖ ≤ 1 / T := by
    simpa [c] using hI0
  have hmain := h2f_center_im T
  have hcomplex : E * (2 * I0) - E * (2 * c) = E * (2 * (I0 - c)) := by
    dsimp [E] <;> ring
  have hdiff : (E * (2 * I0)).im - (E * (2 * c)).im =
      (E * (2 * (I0 - c))).im := by
    have h := congrArg Complex.im hcomplex
    simpa using h
  calc
    |(Complex.exp (Complex.I * (T : ℂ)) * (2 * I0)).im -
        Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| =
      |(E * (2 * (I0 - c))).im| := by
        rw [← hmain, hdiff]
    _ ≤ ‖E * (2 * (I0 - c))‖ := Complex.abs_im_le_norm _
    _ = 2 * ‖I0 - c‖ := by
      simp [E, Complex.norm_exp_I_mul_ofReal]
    _ ≤ 2 * (1 / T) := by
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 2 / T := by ring


end SphereLib.Internal.CapLaw.FresnelOscillationBound.FresnelSineApproximation
