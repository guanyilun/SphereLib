import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.Assemble`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Assemble

lemma woaux_ode (X A s d lf : ℝ) (hs : s ≠ 0) (h : X / s - A / s ^ 2 * d = -lf * d) :
    X = (A / s - lf * s) * d := by
  have h3 : X / s = A / s ^ 2 * d - lf * d := by linarith
  have h2 : X = s * (A / s ^ 2 * d - lf * d) := by
    have hsx : s * (X / s) = X := by field_simp [hs]
    rw [← hsx, h3]
  have h4 : s * (A / s ^ 2 * d - lf * d) = (A / s - lf * s) * d := by
    field_simp [hs]
  rw [h2, h4]

lemma woaux_ll {k k' : ℕ} (h : k ≠ k') :
    (k : ℝ) * (k + 1) ≠ (k' : ℝ) * (k' + 1) := by
  intro heq
  have h2 : ((k : ℝ) - k') * ((k : ℝ) + k' + 1) = 0 := by
    linear_combination heq
  have h3 : ((k : ℝ) + k' + 1) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h2 with h5 | h5
  · exact h (by exact_mod_cast (sub_eq_zero.mp h5))
  · exact absurd h5 h3

lemma woaux_norm
    (hBase : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBaseForm)
    (hBeta : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBeta)
    (hNorm : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woNormStep)
    (m' m : ℤ) (l : ℕ) (hl : max |m'| |m| ≤ (l : ℤ)) :
    (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) = 2 / (2 * (l:ℝ) + 1) := by
  obtain ⟨p, q, hpq, hsq⟩ := hBase m' m
  have hz : 0 ≤ max |m'| |m| := le_max_of_le_left (abs_nonneg m')
  have hz' : ((max |m'| |m|).toNat : ℤ) = max |m'| |m| := Int.toNat_of_nonneg hz
  set l0 : ℕ := (max |m'| |m|).toNat with hl0
  have hC : ∀ b : ℝ, SphereLib.Wigner.smallD l0 m' m b ^ 2 =
      ((2 * l0).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ)) *
        Real.cos (b / 2) ^ (2 * p) * Real.sin (b / 2) ^ (2 * q) := hsq
  have hconv : ∀ b : ℝ,
      SphereLib.Wigner.smallD l0 m' m b ^ 2 * Real.sin b =
        (((2 * l0).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ))) *
          (Real.cos (b / 2) ^ (2 * p) * Real.sin (b / 2) ^ (2 * q) * Real.sin b) := by
    intro b
    rw [hC b]
    ring
  have hbase : (2 * (l0 : ℝ) + 1) *
      (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l0 m' m β ^ 2 * Real.sin β) = 2 := by
    have i1 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l0 m' m β ^ 2 * Real.sin β) =
        ∫ β in (0:ℝ)..Real.pi, (((2 * l0).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ))) *
          (Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β) := by
      apply intervalIntegral.integral_congr
      intro b hb
      exact hconv b
    rw [i1]
    have i2 : (∫ β in (0:ℝ)..Real.pi, (((2 * l0).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ))) *
          (Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β)) =
        (((2 * l0).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ))) *
          (∫ β in (0:ℝ)..Real.pi, Real.cos (β / 2) ^ (2 * p) * Real.sin (β / 2) ^ (2 * q) * Real.sin β) :=
      intervalIntegral.integral_const_mul _ _
    rw [i2, hBeta p q]
    have hnp : (p.factorial : ℝ) ≠ 0 := by positivity
    have hnq : (q.factorial : ℝ) ≠ 0 := by positivity
    have hnk : ((2 * l0).factorial : ℝ) ≠ 0 := by positivity
    have hne : ((p + q + 1).factorial : ℝ) ≠ 0 := by positivity
    have hK1 : 2 * (l0 : ℝ) + 1 ≠ 0 := by positivity
    have hfact : ((p + q + 1).factorial : ℝ) = (2 * (l0 : ℝ) + 1) * ((2 * l0).factorial : ℝ) := by
      rw [hpq, Nat.factorial_succ]
      push_cast
      ring
    rw [hfact]
    field_simp [hnp, hnq, hnk, hK1]
  have hinv : ∀ t : ℕ, (2 * ((l0 + t : ℕ) : ℝ) + 1) *
      (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD (l0 + t) m' m β ^ 2 * Real.sin β) = 2 := by
    intro t
    induction t with
    | zero => exact hbase
    | succ t ih =>
      have hstep := hNorm (l0 + t) m' m (by
        rw [← hz']
        exact_mod_cast (Nat.le_add_right l0 t))
      rw [← Nat.add_assoc]
      have hcast : (((l0 + t + 1 : ℕ) : ℝ)) = ((l0 + t : ℕ) : ℝ) + 1 := by norm_cast
      rw [hcast]
      have hscal : (2 * (((l0 + t : ℕ) : ℝ) + 1) + 1) = (2 * ((l0 + t : ℕ) : ℝ) + 3) := by ring
      rw [hscal, hstep]
      exact ih
  have hle : l0 ≤ l := by
    rw [← hz'] at hl
    exact_mod_cast hl
  have hidx : l0 + (l - l0) = l := Nat.add_sub_cancel' hle
  have h2 := hinv (l - l0)
  rw [hidx] at h2
  have h3 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) * (2 * (l : ℝ) + 1) = 2 :=
    (mul_comm _ _).trans h2
  have hK1 : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) =
      (∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) *
        ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 1)) := by
    rw [div_self hK1, mul_one]
  have h5 : ((∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) *
        ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 1))) =
      ((∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β) * (2 * (l : ℝ) + 1)) /
        (2 * (l : ℝ) + 1) := by ring
  rw [h4, h5, h3]

theorem main :
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woODE →
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woSmooth →
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woSturm →
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBaseForm →
    SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woBeta →
    (SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woOrthDiff →
      SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woNormStep) →
    ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
      (∫ β in (0 : ℝ)..Real.pi,
          SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD l' m' m β * Real.sin β) =
        if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 := by
  intro hODE hSmooth hSturm hBase hBeta hNormArrow l l' m' m hml hmm hml' hmm'
  have hOrth : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woOrthDiff := by
    intro k k' n' n hne
    refine hSturm (fun b => SphereLib.Wigner.smallD k n' n b)
        (fun b => SphereLib.Wigner.smallD k' n' n b)
        (fun b => (((n : ℝ) ^ 2 + (n' : ℝ) ^ 2 - 2 * n * n' * Real.cos b) / Real.sin b))
        ((k : ℝ) * (k + 1)) ((k' : ℝ) * (k' + 1))
        (hSmooth k n' n) (hSmooth k' n' n) (woaux_ll hne) ?_ ?_
    · intro b hb
      have hs : Real.sin b ≠ 0 := (Real.sin_pos_of_mem_Ioo hb).ne'
      exact woaux_ode _ _ _ _ _ hs (hODE k n' n b hb)
    · intro b hb
      have hs : Real.sin b ≠ 0 := (Real.sin_pos_of_mem_Ioo hb).ne'
      exact woaux_ode _ _ _ _ _ hs (hODE k' n' n b hb)
  have hNorm : SphereLib.Wigner.Internal.IntegralOrthogonality.Defs.woNormStep := hNormArrow hOrth
  by_cases hll' : l = l'
  · rw [if_pos hll']
    have hnn := woaux_norm hBase hBeta hNorm m' m l (max_le_iff.mpr ⟨hml, hmm⟩)
    have hconv2 : (∫ β in (0:ℝ)..Real.pi,
            SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD l' m' m β * Real.sin β) =
        ∫ β in (0:ℝ)..Real.pi, SphereLib.Wigner.smallD l m' m β ^ 2 * Real.sin β := by
      apply intervalIntegral.integral_congr
      intro b hb
      show SphereLib.Wigner.smallD l m' m b * SphereLib.Wigner.smallD l' m' m b * Real.sin b =
        SphereLib.Wigner.smallD l m' m b ^ 2 * Real.sin b
      rw [hll', pow_two]
    rw [hconv2]
    exact hnn
  · rw [if_neg hll']
    exact hOrth l l' m' m hll'


end SphereLib.Wigner.Internal.IntegralOrthogonality.Assemble
