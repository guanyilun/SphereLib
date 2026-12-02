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

/-! The proof of `BulkVariance.EquatorValues.TDerivative`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.EquatorValues.TDerivative

lemma h3ev_assoc_differentiable_at_zero (l m : ℕ) :
    DifferentiableAt ℝ (SphereLib.Slepian.assocLegendreN l m) 0 := by
  have hbase : 1 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hpow : DifferentiableAt ℝ (fun x : ℝ => (1 - x ^ 2) ^ ((m : ℝ) / 2)) 0 := by
    have hbaseD : DifferentiableAt ℝ (fun x : ℝ => 1 - x ^ 2) 0 := by fun_prop
    have h :=
      (Real.differentiableAt_rpow_const_of_ne ((m : ℝ) / 2) hbase).comp 0 hbaseD
    convert h using 1 <;> funext x <;> rfl
  have hpoly : DifferentiableAt ℝ
      (fun x : ℝ => (Polynomial.derivative^[m]
        (SphereLib.Slepian.legendrePoly l)).eval x) 0 := by
    fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : ℝ =>
      Real.sqrt ((2 * (l : ℝ) + 1) / 2 * ((l - m).factorial : ℝ) /
        ((l + m).factorial : ℝ))) 0 := differentiableAt_const _
  unfold SphereLib.Slepian.assocLegendreN
  exact (hconst.mul hpow).mul hpoly

theorem main : ∀ l m : ℕ, m ≤ l →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m (Real.pi / 2) =
      SphereLib.Slepian.assocLegendreN l m 0 ∧
    deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) =
      -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := by
  intro l m hml
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    norm_num [Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi / 2) = 0 := by
    norm_num [Real.cos_pi_div_two]
  have hassoccomp : DifferentiableAt ℝ (SphereLib.Slepian.assocLegendreN l m)
      (Real.cos (Real.pi / 2)) := by
    simpa [hcos] using h3ev_assoc_differentiable_at_zero l m
  have hrootdiff : DifferentiableAt ℝ
      (fun z : ℝ => Real.sqrt (Real.sin z)) (Real.pi / 2) :=
    (Real.differentiableAt_sin).sqrt hsin
  have hcompdiff : DifferentiableAt ℝ
      (fun z : ℝ => SphereLib.Slepian.assocLegendreN l m (Real.cos z))
      (Real.pi / 2) :=
    hassoccomp.comp (Real.pi / 2) Real.differentiableAt_cos
  have hrootderiv : deriv (fun z : ℝ => Real.sqrt (Real.sin z))
      (Real.pi / 2) = 0 := by
    rw [deriv_sqrt Real.differentiableAt_sin hsin]
    simp
  have hcompderiv :
      deriv (fun z : ℝ => SphereLib.Slepian.assocLegendreN l m (Real.cos z))
          (Real.pi / 2) = -deriv (SphereLib.Slepian.assocLegendreN l m) 0 := by
    change deriv ((SphereLib.Slepian.assocLegendreN l m) ∘ Real.cos)
      (Real.pi / 2) = _
    rw [deriv_comp (Real.pi / 2) hassoccomp Real.differentiableAt_cos]
    rw [Real.cos_pi_div_two, Real.deriv_cos, Real.sin_pi_div_two]
    ring
  constructor
  · simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3u,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
  · change deriv ((fun z : ℝ => Real.sqrt (Real.sin z)) *
        (fun z : ℝ => SphereLib.Slepian.assocLegendreN l m (Real.cos z)))
        (Real.pi / 2) = _
    rw [deriv_mul hrootdiff hcompdiff, hrootderiv, hcompderiv]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two]


end SphereLib.Slepian.Internal.BulkVariance.EquatorValues.TDerivative
