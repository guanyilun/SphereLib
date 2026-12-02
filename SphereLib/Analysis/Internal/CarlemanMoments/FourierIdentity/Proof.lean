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
import SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof
import SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof
import SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution

/-! The proof of `CarlemanMoments.FourierIdentity`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.Proof

theorem p096_kernel_continuous :
    Continuous (fun x : ℝ => 1 / (2 * Real.pi * Real.cosh (x / 2))) := by
  have hden : Continuous (fun x : ℝ => 2 * Real.pi * Real.cosh (x / 2)) :=
    continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))
  exact continuous_const.div hden (fun x => by positivity)

theorem p096_kernel_bdd :
    ∃ M : ℝ, ∀ x : ℝ, |1 / (2 * Real.pi * Real.cosh (x / 2))| ≤ M := by
  refine ⟨1 / (2 * Real.pi), ?_⟩
  intro x
  have h2 : 0 < 2 * Real.pi := by positivity
  have hcosh : 0 < Real.cosh (x / 2) := Real.cosh_pos _
  have hden : 0 < 2 * Real.pi * Real.cosh (x / 2) := by positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi * Real.cosh (x / 2)))]
  apply (div_le_iff₀ hden).2
  have hx : (1 / (2 * Real.pi)) * (2 * Real.pi * Real.cosh (x / 2)) =
      Real.cosh (x / 2) := by
    field_simp [ne_of_gt h2]
  rw [hx]
  exact Real.one_le_cosh _

theorem p096_kernel_integrable :
    MeasureTheory.Integrable
      (fun x : ℝ => 1 / (2 * Real.pi * Real.cosh (x / 2))) MeasureTheory.volume :=
  SphereLib.Analysis.Internal.CarlemanMoments.SechIntegrable.Proof.main.1

theorem main : ∀ n : ℕ, 1 ≤ n →
  (∫ z : Fin (n - 1) → ℝ,
    ∏ i : Fin n,
      1 / (2 * Real.pi * Real.cosh
        (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
          (if h : (finRotate n i).val < n - 1 then
            z ⟨(finRotate n i).val, h⟩ else 0)) / 2))) =
    1 / (2 * Real.pi) *
      ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n := by
  intro n hn
  have h102 : (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2))) =
      SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof.p103Conv (n - 1) 0 :=
    SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.main n hn
      (fun x : ℝ => 1 / (2 * Real.pi * Real.cosh (x / 2)))
      p096_kernel_continuous p096_kernel_bdd p096_kernel_integrable
  have hF := SphereLib.Analysis.Internal.CarlemanMoments.OddOrders.Proof.p103_fourier_integral_at_zero (n - 1)
  have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [hsub] at hF
  exact h102.trans hF


end SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.Proof
