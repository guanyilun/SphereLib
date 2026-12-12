import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs

/-! leaf EDGECMP_edgecmp_of_o1 of blueprint EDGECMP -/

namespace SphereLib.Internal.Interval.EdgeKernelComparison.EdgeKernelAsymptoticComparison

theorem main :
    (∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n →
      ∃ Q : ℝ, ∀ R₁ R₂ : ℕ,
        let k : ℤ → ℝ := fun d =>
          if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
        let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v =>
          k ((u : ℤ) + (v : ℤ) + 1)
        |((H * H.transpose) ^ n).trace -
          SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ Q) →
    (∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A →
      ∀ η : ℝ, η > 0 → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ R₁ R₂ : ℕ,
        R / A ≤ R₁ → (R₁ : ℝ) ≤ A * R → R / A ≤ R₂ → (R₂ : ℝ) ≤ A * R →
        let k : ℤ → ℝ := fun d =>
          if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
        let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v =>
          k ((u : ℤ) + (v : ℤ) + 1)
        |((H * H.transpose) ^ n).trace -
          SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤
          η * Real.log R) := by
  intro h W hW hW' n hn A hA η hη
  obtain ⟨Q, hQ⟩ := h W hW hW' n hn
  refine ⟨max 2 (Real.exp (|Q| / η)), ?_⟩
  intro R hR R₁ R₂ hR₁lo hR₁hi hR₂lo hR₂hi
  have hRbig : (2 : ℝ) ≤ R := le_trans (le_max_left 2 _) hR
  have hexp : Real.exp (|Q| / η) ≤ R := le_trans (le_max_right 2 _) hR
  have hlog : |Q| / η ≤ Real.log R := by
    calc
      |Q| / η = Real.log (Real.exp (|Q| / η)) := by rw [Real.log_exp]
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) hexp
  have hmul : |Q| ≤ Real.log R * η := (div_le_iff₀ hη).mp hlog
  have hfinal : Q ≤ η * Real.log R := by
    calc
      Q ≤ |Q| := le_abs_self Q
      _ ≤ Real.log R * η := hmul
      _ = η * Real.log R := mul_comm _ _
  exact le_trans (hQ R₁ R₂) hfinal


end SphereLib.Internal.Interval.EdgeKernelComparison.EdgeKernelAsymptoticComparison
