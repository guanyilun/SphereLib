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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.Final`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.Final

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


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.Final
