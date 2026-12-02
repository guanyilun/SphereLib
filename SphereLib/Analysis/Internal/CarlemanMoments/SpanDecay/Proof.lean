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

/-! The proof of `CarlemanMoments.SpanDecay`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.Proof

theorem path_abs_bound {α : Type*} (f : α → α) (g : α → ℝ) (a : α) (m : ℕ) :
    |g a - g (f^[m] a)| ≤ ∑ t ∈ Finset.range m, |g (f^[t] a) - g (f^[t + 1] a)| := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        |g a - g (f^[m + 1] a)| = |(g a - g (f^[m] a)) + (g (f^[m] a) - g (f^[m + 1] a))| := by congr 1 <;> ring
        _ ≤ |g a - g (f^[m] a)| + |g (f^[m] a) - g (f^[m + 1] a)| := abs_add_le _ _
        _ ≤ (∑ t ∈ Finset.range m, |g (f^[t] a) - g (f^[t + 1] a)|) + |g (f^[m] a) - g (f^[m + 1] a)| := by gcongr

theorem cycle_span_bound (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (i j : Fin n) :
    2 * |x i - x j| ≤ ∑ k : Fin n, |x k - x (finRotate n k)| := by
  letI : NeZero n := ⟨by omega⟩
  by_cases hij : i = j
  · subst j
    simp only [sub_self, abs_zero, mul_zero]
    exact Finset.sum_nonneg (fun k hk => abs_nonneg _)
  · let d : Fin n := j - i
    have hdne : d ≠ 0 := by
      intro h
      apply hij
      dsimp [d] at h
      exact (sub_eq_zero.mp h).symm
    have hdpos : 0 < d.val := Fin.pos_iff_ne_zero.mpr hdne
    let m : Fin n := ⟨n - d.val, by omega⟩
    have hdm : d + m = 0 := by
      apply Fin.ext
      simp [m, Fin.val_add, Nat.add_sub_of_le (Nat.le_of_lt d.isLt)]
    have hfirstCycle : finCycle d i = j := by
      simp [finCycle, d]
    have hfirst : (finRotate n)^[d.val] i = j := by
      rw [← finCycle_eq_finRotate_iterate]
      exact hfirstCycle
    have hsecond : (finRotate n)^[m.val] j = i := by
      rw [← finCycle_eq_finRotate_iterate]
      calc
        finCycle m j = finCycle m (finCycle d i) := by rw [hfirstCycle]
        _ = (i + d) + m := rfl
        _ = i := by rw [add_assoc, hdm, add_zero]
    let A : ℕ → ℝ := fun t => |x ((finRotate n)^[t] i) - x ((finRotate n)^[t + 1] i)|
    have hpath1 := path_abs_bound (finRotate n) x i d.val
    have hpath2 := path_abs_bound (finRotate n) x j m.val
    have hsum_path :
        (∑ t ∈ Finset.range d.val, A t) + (∑ t ∈ Finset.range m.val, A (d.val + t)) =
          ∑ t ∈ Finset.range n, A t := by
      have hdmval : d.val + m.val = n := by
        dsimp [m]
        omega
      calc
        (∑ t ∈ Finset.range d.val, A t) + (∑ t ∈ Finset.range m.val, A (d.val + t)) =
            ∑ t ∈ Finset.range (d.val + m.val), A t := (Finset.sum_range_add A d.val m.val).symm
        _ = ∑ t ∈ Finset.range n, A t := by rw [hdmval]
    have hsum_orbit : (∑ t : Fin n, A t.val) = ∑ k : Fin n, |x k - x (finRotate n k)| := by
      unfold A
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
      intro t
      have ht : (finRotate n)^[t.val] i = i + t := by
        rw [← finCycle_eq_finRotate_iterate]
        rfl
      have ht' : (finRotate n)^[t.val + 1] i = finRotate n (i + t) := by
        rw [Function.iterate_succ_apply']
        rw [ht]
      rw [ht, ht']
      rfl
    have hsum_path_orbit : (∑ t ∈ Finset.range n, A t) = ∑ t : Fin n, A t.val := by
      exact (Fin.sum_univ_eq_sum_range (fun t : ℕ => A t) n).symm
    have hsum_path_total :
        (∑ t ∈ Finset.range n, A t) = ∑ k : Fin n, |x k - x (finRotate n k)| := by
      rw [hsum_path_orbit, hsum_orbit]
    have hpath1' : |x i - x j| ≤ ∑ t ∈ Finset.range d.val, A t := by
      simpa [A, hfirst] using hpath1
    have hpath2' : |x j - x i| ≤ ∑ t ∈ Finset.range m.val, A (d.val + t) := by
      have hshift (t : ℕ) :
          |x ((finRotate n)^[t] j) - x ((finRotate n)^[t + 1] j)| = A (d.val + t) := by
        have h0 : (finRotate n)^[t] j = (finRotate n)^[d.val + t] i := by
          calc
            (finRotate n)^[t] j = (finRotate n)^[t] ((finRotate n)^[d.val] i) := by rw [hfirst]
            _ = (finRotate n)^[t + d.val] i := (Function.iterate_add_apply (finRotate n) t d.val i).symm
            _ = (finRotate n)^[d.val + t] i := by congr 1 <;> omega
        have h1 : (finRotate n)^[t + 1] j = (finRotate n)^[d.val + t + 1] i := by
          calc
            (finRotate n)^[t + 1] j = (finRotate n)^[t + 1] ((finRotate n)^[d.val] i) := by rw [hfirst]
            _ = (finRotate n)^[t + 1 + d.val] i := (Function.iterate_add_apply (finRotate n) (t + 1) d.val i).symm
            _ = (finRotate n)^[d.val + t + 1] i := by congr 1 <;> omega
        simp [A, h0, h1]
      calc
        |x j - x i| = |x j - x ((finRotate n)^[m.val] j)| := by rw [hsecond]
        _ ≤ ∑ t ∈ Finset.range m.val, |x ((finRotate n)^[t] j) - x ((finRotate n)^[t + 1] j)| := hpath2
        _ = ∑ t ∈ Finset.range m.val, A (d.val + t) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact hshift t
    have htriangle : |x i - x j| + |x j - x i| = 2 * |x i - x j| := by
      rw [abs_sub_comm]
      ring
    rw [← htriangle]
    calc
      |x i - x j| + |x j - x i| ≤
          (∑ t ∈ Finset.range d.val, A t) + (∑ t ∈ Finset.range m.val, A (d.val + t)) := by linarith [hpath1', hpath2']
      _ = ∑ k : Fin n, |x k - x (finRotate n k)| := by rw [hsum_path, hsum_path_total]

theorem kernel_exp_bound (t : ℝ) :
    1 / (2 * Real.pi * Real.cosh (t / 2)) ≤ (1 / Real.pi) * Real.exp (-|t| / 2) := by
  have hcosh : Real.exp (|t| / 2) ≤ 2 * Real.cosh (t / 2) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, Real.cosh_eq]
      calc
        Real.exp (t / 2) ≤ Real.exp (t / 2) + Real.exp (-(t / 2)) :=
          le_add_of_nonneg_right (le_of_lt (Real.exp_pos _))
        _ = 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by ring
    · have harg : -t / 2 = -(t / 2) := by ring
      rw [abs_of_nonpos ht, harg, Real.cosh_eq]
      calc
        Real.exp (-(t / 2)) ≤ Real.exp (t / 2) + Real.exp (-(t / 2)) :=
          le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))
        _ = 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by ring
  have hden : 0 < 2 * Real.pi * Real.cosh (t / 2) := by positivity
  have he : 0 < Real.pi * Real.exp (|t| / 2) := by positivity
  have hcomp : Real.pi * Real.exp (|t| / 2) ≤ 2 * Real.pi * Real.cosh (t / 2) := by
    have h := mul_le_mul_of_nonneg_left hcosh (le_of_lt Real.pi_pos)
    nlinarith
  have hrewrite : (1 / Real.pi) * Real.exp (-|t| / 2) = 1 / (Real.pi * Real.exp (|t| / 2)) := by
    have harg : -|t| / 2 = -(|t| / 2) := by ring
    rw [harg, Real.exp_neg]
    field_simp
  rw [hrewrite]
  exact (div_le_div_iff₀ hden he).2 (by nlinarith)

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (i j : Fin n),
  (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
    (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := by
  intro n hn x i j
  have hfac (k : Fin n) := kernel_exp_bound (x k - x (finRotate n k))
  have hprod := Finset.prod_le_prod₀
    (s := Finset.univ)
    (fun k hk => by positivity)
    (fun k hk => hfac k)
  have hform :
      (∏ k : Fin n, (1 / Real.pi) * Real.exp (-|x k - x (finRotate n k)| / 2)) =
        (1 / Real.pi) ^ n * Real.exp (-((∑ k : Fin n, |x k - x (finRotate n k)|) / 2)) := by
    rw [Finset.prod_mul_distrib]
    rw [Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_sum]
    have hs : (∑ k : Fin n, (-|x k - x (finRotate n k)| / 2)) =
        -((∑ k : Fin n, |x k - x (finRotate n k)|) / 2) := by
      calc
        (∑ k : Fin n, (-|x k - x (finRotate n k)| / 2)) =
            ∑ k : Fin n, -( |x k - x (finRotate n k)| / 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = -(∑ k : Fin n, |x k - x (finRotate n k)| / 2) := by rw [Finset.sum_neg_distrib]
        _ = -((∑ k : Fin n, |x k - x (finRotate n k)|) / 2) := by rw [Finset.sum_div]
    rw [hs]
  rw [hform] at hprod
  have hspan := cycle_span_bound n hn x i j
  have hexp : -((∑ k : Fin n, |x k - x (finRotate n k)|) / 2) ≤ -|x i - x j| := by
    nlinarith
  have hmono := Real.exp_le_exp.mpr hexp
  have hc : 0 ≤ (1 / Real.pi) ^ n := by positivity
  calc
    (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
        (1 / Real.pi) ^ n * Real.exp (-((∑ k : Fin n, |x k - x (finRotate n k)|) / 2)) := hprod
    _ ≤ (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := mul_le_mul_of_nonneg_left hmono hc


end SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.Proof
