import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Internal.Spin.WignerSmallDLadderDerivative

/-! leaf SPINLOWER_whole of blueprint SPINLOWER -/

namespace SphereLib.Internal.Spin.WignerSmallDLoweringDerivative.WignerSmallDLoweringFormula

theorem main : ∀ (l : ℕ) (m n : ℤ) (β : ℝ), 0 < β → β < Real.pi →
  HasDerivAt (fun b => SphereLib.Wigner.smallD l m (n - 1) b)
    (-(Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * SphereLib.Wigner.smallD l m n β) -
      Real.cos β / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β +
      ((n : ℝ) * Real.cos β - m) / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β) β := by
  intro l m n β hβ hβπ
  have hsin : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ hβπ).ne'
  have hx0 : 0 < Real.pi - β := by have := Real.pi_pos; linarith
  have hxπ : Real.pi - β < Real.pi := by have := Real.pi_pos; linarith
  have hdneg : ((1 - n) - 1 : ℤ) = -n := by omega
  have hneg : (-(n - 1) : ℤ) = 1 - n := by omega
  have hrad : (((l : ℝ) + ((1 - n : ℤ) : ℝ)) * ((l : ℝ) - ((1 - n : ℤ) : ℝ) + 1))
      = (((l : ℝ) + n) * ((l : ℝ) - n + 1)) := by
    push_cast
    ring
  have harg : Real.pi - (Real.pi - β) = β := by ring
  have hpi : ∀ t : ℝ, SphereLib.Wigner.smallD l m (n - 1) t
      = (-1 : ℝ) ^ ((l : ℤ) + m).natAbs * SphereLib.Wigner.smallD l m (1 - n) (Real.pi - t) := by
    intro t
    have h := SphereLib.Wigner.smallD_pi_sub l m (n - 1) (Real.pi - t)
    rw [hneg] at h
    have hargt : Real.pi - (Real.pi - t) = t := by ring
    rw [hargt] at h
    exact h
  have hpi2 : SphereLib.Wigner.smallD l m n β
      = (-1 : ℝ) ^ ((l : ℤ) + m).natAbs * SphereLib.Wigner.smallD l m (-n) (Real.pi - β) := by
    have h := SphereLib.Wigner.smallD_pi_sub l m n (Real.pi - β)
    rw [harg] at h
    exact h
  have hpi2b : (-1 : ℝ) ^ ((l : ℤ) + m).natAbs * SphereLib.Wigner.smallD l m (-n) (Real.pi - β)
      = SphereLib.Wigner.smallD l m n β := by rw [hpi2]
  have hpi3b : (-1 : ℝ) ^ ((l : ℤ) + m).natAbs * SphereLib.Wigner.smallD l m (1 - n) (Real.pi - β)
      = SphereLib.Wigner.smallD l m (n - 1) β := by rw [hpi]
  have hlad := SphereLib.Internal.Spin.WignerSmallDLadderDerivative.whole l m (1 - n) (Real.pi - β) hx0 hxπ
  rw [hdneg, hrad] at hlad
  have hsub : HasDerivAt (fun t : ℝ => Real.pi - t) (-1) β := by
    have h1 : HasDerivAt (fun t : ℝ => t) 1 β := hasDerivAt_id β
    have h2 : HasDerivAt (fun _ : ℝ => Real.pi) 0 β := hasDerivAt_const β Real.pi
    have h3 := h2.sub h1
    have h4 : (0 - 1 : ℝ) = -1 := by ring
    rw [h4] at h3
    exact h3
  have hchain := HasDerivAt.comp β hlad hsub
  have hmul := HasDerivAt.const_mul ((-1 : ℝ) ^ ((l : ℤ) + m).natAbs) hchain
  have hfeq : (fun y : ℝ => (-1 : ℝ) ^ ((l : ℤ) + m).natAbs *
        ((fun b => SphereLib.Wigner.smallD l m (1 - n) b) ∘ (fun t => Real.pi - t)) y)
      = (fun b => SphereLib.Wigner.smallD l m (n - 1) b) := by
    funext y
    exact (hpi y).symm
  refine Eq.mp ?_ hmul
  refine congrArg₂ (fun (F : ℝ → ℝ) (z : ℝ) => HasDerivAt F z β) hfeq ?_
  push_cast
  rw [mul_neg_one, mul_neg, mul_sub, mul_left_comm, hpi2b, mul_left_comm, hpi3b]
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  field_simp [hsin]
  ring


end SphereLib.Internal.Spin.WignerSmallDLoweringDerivative.WignerSmallDLoweringFormula
