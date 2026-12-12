import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry

/-! leaf WODE_whole of blueprint WODE -/

namespace SphereLib.Internal.Spin.WignerSmallDSecondOrderODE

theorem main (l : ℕ) (m' m : ℤ) (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    deriv (deriv (fun b => SphereLib.Wigner.smallD l m' m b)) θ +
      Real.cos θ / Real.sin θ * deriv (fun b => SphereLib.Wigner.smallD l m' m b) θ +
      ((l : ℝ) * (l + 1) - ((m' : ℝ) ^ 2 + (m : ℝ) ^ 2 - 2 * m' * m * Real.cos θ) / Real.sin θ ^ 2) *
        SphereLib.Wigner.smallD l m' m θ = 0 := by
  let f : ℝ → ℝ := fun b => SphereLib.Wigner.smallD l m' m b
  have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ0, hθπ⟩
  have hsin : Real.sin θ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_mem_Ioo hθ)
  have hsm : ContDiff ℝ 2 f := by
    simpa [f] using SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth.main l m' m
  have hdf : DifferentiableAt ℝ (deriv f) θ :=
    (hsm.differentiable_deriv_two).differentiableAt
  have hprod :
      deriv (fun b : ℝ => Real.sin b * deriv f b) θ =
        Real.cos θ * deriv f θ + Real.sin θ * deriv (deriv f) θ := by
    rw [deriv_fun_mul ((Real.hasDerivAt_sin θ).differentiableAt) hdf, Real.deriv_sin]
  have hode := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.main l m' m θ hθ
  rw [hprod] at hode
  field_simp [hsin] at hode ⊢
  nlinarith [hode]


end SphereLib.Internal.Spin.WignerSmallDSecondOrderODE
