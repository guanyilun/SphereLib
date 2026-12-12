import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Spectral.CapSpectralFunctionLaw

/-! leaf CUMUL4_whole of blueprint CUMUL4 -/

namespace SphereLib.Internal.Spectral.CapCumulantAsymptotic.CapFourthCumulantLaw

theorem main :
  ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
      if h : i < L + 1 - m then
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
      else 0
    let κ₄ : ℕ → ℕ → ℝ := fun L m =>
      ∑ i ∈ Finset.range (L + 1 - m), (σ L m i - 6 * σ L m i ^ 2)
    Filter.Tendsto
      (fun L : ℕ => (κ₄ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, κ₄ L m) /
        (L * Real.log L)) Filter.atTop (nhds 0) := by
  intro Θ hΘ hΘ' σ κ₄
  have hg : ContinuousOn (fun u : ℝ => 1 - 6 * u) (Set.Icc 0 (1 / 4)) := by fun_prop
  have hi : (∫ t in (0 : ℝ)..1, (fun u : ℝ => 1 - 6 * u) (t * (1 - t))) = 0 := by
    have e : (fun t : ℝ => (fun u : ℝ => 1 - 6 * u) (t * (1 - t))) = fun t => 1 - 6 * t + 6 * t ^ 2 := by
      funext t; ring
    rw [show (∫ t in (0 : ℝ)..1, (fun u : ℝ => 1 - 6 * u) (t * (1 - t))) = ∫ t in (0 : ℝ)..1, (1 - 6 * t + 6 * t ^ 2) from by
      simp only [e]]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    · norm_num
    all_goals first
      | exact intervalIntegrable_const
      | exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      | exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      | exact (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hlim := SphereLib.Internal.Spectral.CapSpectralFunctionLaw.main Θ hΘ hΘ' (fun u : ℝ => 1 - 6 * u) hg
  rw [hi, mul_zero] at hlim
  convert hlim using 3 with L
  simp only [κ₄]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · congr 1; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro i _; ring


end SphereLib.Internal.Spectral.CapCumulantAsymptotic.CapFourthCumulantLaw
