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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! The proof of `MomentsToCount.Squeeze`. -/

namespace SphereLib.Analysis.Internal.MomentsToCount.Squeeze.Proof

theorem main :
  ∀ (n : ℕ → ℕ → ℕ) (lam : ∀ L m : ℕ, Fin (n L m) → ℝ)
    (P : ℕ → ℕ → Prop) (s : ℕ → ℝ) (c : ℝ),
    (∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1) →
    (∀ᶠ L : ℕ in Filter.atTop, 0 < s L) →
    (∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
          |(∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)) / s L -
            c * (∫ t in (0 : ℝ)..1, f t)| ≤ η) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (∀ τ : ℝ, 0 < τ →
        ∃ f g : ℝ → ℝ,
          ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
          ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            t * (1 - t) * f t ≤ (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ∧
            (if ε < t ∧ t < 1 - ε then (1 : ℝ) else 0) ≤ t * (1 - t) * g t) ∧
          |(∫ t in (0 : ℝ)..1, f t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ ∧
          |(∫ t in (0 : ℝ)..1, g t) - 2 * Real.log ((1 - ε) / ε)| ≤ τ) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
          |((Finset.univ.filter (fun i : Fin (n L m) =>
              ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ) / s L -
            2 * c * Real.log ((1 - ε) / ε)| ≤ η := by
  intro n lam P s c hlam hs hconv ε hε hεhalf hcut η hη
  classical
  let τ : ℝ := η / (4 * (|c| + 1))
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  obtain ⟨f, g, hf, hg, hbr, hfi, hgi⟩ := hcut τ hτ
  have hfev := hconv f hf (η / 4) (by positivity)
  have hgev := hconv g hg (η / 4) (by positivity)
  have hfrac : |c| / (4 * (|c| + 1)) ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (|c| + 1))).2
    nlinarith [abs_nonneg c]
  have hτbound : |c| * τ ≤ η / 4 := by
    calc
      |c| * τ = η * (|c| / (4 * (|c| + 1))) := by
        dsimp [τ]
        ring
      _ ≤ η * ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hfrac hη.le
      _ = η / 4 := by ring
  let J : ℝ := 2 * Real.log ((1 - ε) / ε)
  have hcenter : c * J = 2 * c * Real.log ((1 - ε) / ε) := by
    dsimp [J]
    ring
  have hcf : |c * (∫ t in (0 : ℝ)..1, f t) - c * J| ≤ η / 4 := by
    calc
      |c * (∫ t in (0 : ℝ)..1, f t) - c * J| =
          |c| * |(∫ t in (0 : ℝ)..1, f t) - J| := by
        rw [← mul_sub, abs_mul]
      _ ≤ |c| * τ := mul_le_mul_of_nonneg_left hfi (abs_nonneg c)
      _ ≤ η / 4 := hτbound
  have hcg : |c * (∫ t in (0 : ℝ)..1, g t) - c * J| ≤ η / 4 := by
    calc
      |c * (∫ t in (0 : ℝ)..1, g t) - c * J| =
          |c| * |(∫ t in (0 : ℝ)..1, g t) - J| := by
        rw [← mul_sub, abs_mul]
      _ ≤ |c| * τ := mul_le_mul_of_nonneg_left hgi (abs_nonneg c)
      _ ≤ η / 4 := hτbound
  filter_upwards [hs, hfev, hgev] with L hpos hfe hge
  intro m hPm
  let pred : Fin (n L m) → Prop := fun i =>
    ε < lam L m i ∧ lam L m i < 1 - ε
  let sf : ℝ := ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * f (lam L m i)
  let sg : ℝ := ∑ i : Fin (n L m), lam L m i * (1 - lam L m i) * g (lam L m i)
  let count : ℝ := ((Finset.univ.filter pred).card : ℝ)
  have hlowSum : sf ≤ ∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0 := by
    dsimp [sf]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbr (lam L m i) ⟨(hlam L m i).1, (hlam L m i).2⟩).1
  have hhighSum : (∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0) ≤ sg := by
    dsimp [sg]
    apply Finset.sum_le_sum
    intro i hi
    exact (hbr (lam L m i) ⟨(hlam L m i).1, (hlam L m i).2⟩).2
  have hcount : count = ∑ i : Fin (n L m), if pred i then (1 : ℝ) else 0 := by
    dsimp [count, pred]
    simp
  have hlow : sf / s L ≤ count / s L := by
    rw [hcount]
    exact div_le_div_of_nonneg_right hlowSum hpos.le
  have hhigh : count / s L ≤ sg / s L := by
    rw [hcount]
    exact div_le_div_of_nonneg_right hhighSum hpos.le
  have hfe' : |sf / s L - c * (∫ t in (0 : ℝ)..1, f t)| ≤ η / 4 := by
    simpa [sf] using hfe m hPm
  have hge' : |sg / s L - c * (∫ t in (0 : ℝ)..1, g t)| ≤ η / 4 := by
    simpa [sg] using hge m hPm
  have hflo : c * J - η / 4 ≤ c * (∫ t in (0 : ℝ)..1, f t) := by
    have h := (abs_le.mp hcf).1
    linarith
  have hghi : c * (∫ t in (0 : ℝ)..1, g t) ≤ c * J + η / 4 := by
    have h := (abs_le.mp hcg).2
    linarith
  have hflow : c * (∫ t in (0 : ℝ)..1, f t) - η / 4 ≤ sf / s L := by
    have h := (abs_le.mp hfe').1
    linarith
  have hghigh : sg / s L ≤ c * (∫ t in (0 : ℝ)..1, g t) + η / 4 := by
    have h := (abs_le.mp hge').2
    linarith
  have hresultlo : c * J - η ≤ count / s L := by
    linarith
  have hresulthi : count / s L ≤ c * J + η := by
    linarith
  have hfinal : |count / s L - c * J| ≤ η := by
    apply abs_le.mpr
    constructor <;> linarith
  simpa [count, hcenter] using hfinal


end SphereLib.Analysis.Internal.MomentsToCount.Squeeze.Proof
