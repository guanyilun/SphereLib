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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.BlockCross`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.BlockCross

lemma assoc_cont (l m : ℕ) :
    Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m x) := by
  unfold SphereLib.Slepian.assocLegendreN
  fun_prop

theorem main : ∀ Θ : ℝ, ∀ L m : ℕ,
      (∀ i j : Fin (L + 1 - m),
        (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN (m+i) m x *
          SphereLib.Slepian.assocLegendreN (m+j) m x) = if i = j then 1 else 0) →
      SphereLib.Slepian.blockVariance Θ L m =
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2 := by
  classical
  intro Θ L m horth
  let n := L + 1 - m
  let f : Fin n → ℝ → ℝ := fun i x =>
    SphereLib.Slepian.assocLegendreN (m + i.val) m x
  let A : Fin n → Fin n → ℝ := fun i j => ∫ x in Real.cos Θ..1, f i x * f j x
  let B : Fin n → Fin n → ℝ := fun i j => ∫ y in (-1 : ℝ)..Real.cos Θ, f i y * f j y
  have hfcont (i j : Fin n) : Continuous (fun x : ℝ => f i x * f j x) := by
    dsimp [f]
    exact (assoc_cont _ _).mul (assoc_cont _ _)
  have hsym (i j : Fin n) : A i j = A j i := by
    dsimp [A]
    apply intervalIntegral.integral_congr
    intro x hx
    change f i x * f j x = f j x * f i x
    ring
  have hvar : SphereLib.Slepian.blockVariance Θ L m =
      ∑ i : Fin n, (A i i - ∑ j : Fin n, A i j * A j i) := by
    unfold SphereLib.Slepian.blockVariance
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
      SphereLib.Slepian.capBlock, Complex.re_sum, Complex.ofReal_re,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im]
    dsimp [A, f, n]
    simp only [Finset.sum_sub_distrib]
    simp [Complex.re_sum, Complex.mul_re, Complex.ofReal_im]
  have hcomp (i j : Fin n) : B i j = (if i = j then 1 else 0) - A i j := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hfcont i j).intervalIntegrable (-1) (Real.cos Θ))
      ((hfcont i j).intervalIntegrable (Real.cos Θ) 1)
    have ho := horth i j
    rw [← hsplit] at ho
    change (∫ y in (-1 : ℝ)..Real.cos Θ, f i y * f j y) =
      (if i = j then 1 else 0) - (∫ x in Real.cos Θ..1, f i x * f j x)
    linarith
  have hsumInt {α : Type} (s : Finset α) (a b : ℝ) (g : α → ℝ → ℝ)
      (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
      (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
    exact intervalIntegral.integral_finsetSum hg
  have hdouble {α β : Type} [Fintype α] [Fintype β] (a b : ℝ)
      (g : α → β → ℝ → ℝ)
      (hg : ∀ i j, IntervalIntegrable (g i j) MeasureTheory.volume a b) :
      (∫ x in a..b, ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, g i j x) =
        ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∫ x in a..b, g i j x := by
    have hinnerInt (i : α) :
        IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.univ, g i j x)
          MeasureTheory.volume a b := by
      have hs : IntervalIntegrable (∑ j ∈ Finset.univ, fun x : ℝ => g i j x)
          MeasureTheory.volume a b := by
        apply IntervalIntegrable.sum
        intro j hj
        exact hg i j
      convert hs using 1
      funext x
      simp only [Finset.sum_apply]
    calc
      (∫ x in a..b, ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, g i j x) =
          ∑ i ∈ Finset.univ, ∫ x in a..b, ∑ j ∈ Finset.univ, g i j x :=
        hsumInt Finset.univ a b (fun i x => ∑ j ∈ Finset.univ, g i j x)
          (fun i hi => hinnerInt i)
      _ = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∫ x in a..b, g i j x := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsumInt Finset.univ a b (g i) (fun j hj => hg i j)
  have hexpand (x y : ℝ) : t2Block L m x y ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (f i x * f j x) * (f i y * f j y) := by
    change (∑ i : Fin n, f i x * f i y) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hinner (x : ℝ) :
      (∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (f i x * f j x) * B i j := by
    calc
      _ = ∫ y in (-1 : ℝ)..Real.cos Θ,
          ∑ i : Fin n, ∑ j : Fin n, (f i x * f j x) * (f i y * f j y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact hexpand x y
      _ = ∑ i : Fin n, ∑ j : Fin n,
          ∫ y in (-1 : ℝ)..Real.cos Θ, (f i x * f j x) * (f i y * f j y) :=
        hdouble (-1) (Real.cos Θ) (fun i j y => (f i x * f j x) * (f i y * f j y)) (by
          intro i j
          exact (((hfcont i j).const_mul (f i x * f j x)).intervalIntegrable _ _))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [B]
        rw [intervalIntegral.integral_const_mul]
  have hcross :
      (∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
    calc
      _ = ∫ x in Real.cos Θ..1,
          ∑ i : Fin n, ∑ j : Fin n, (f i x * f j x) * B i j := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hinner x
      _ = ∑ i : Fin n, ∑ j : Fin n,
          ∫ x in Real.cos Θ..1, (f i x * f j x) * B i j :=
        hdouble (Real.cos Θ) 1 (fun i j x => (f i x * f j x) * B i j) (by
          intro i j
          exact ((hfcont i j).mul continuous_const).intervalIntegrable _ _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [A]
        rw [intervalIntegral.integral_mul_const]
  have halg :
      (∑ i : Fin n, (A i i - ∑ j : Fin n, A i j * A j i)) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hdelta : ∑ j : Fin n, A i j * (if i = j then 1 else 0) = A i i := by
      simp
    have hsymm : ∑ j : Fin n, A i j * A j i = ∑ j : Fin n, A i j * A i j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hsym i j]
    calc
      A i i - ∑ j : Fin n, A i j * A j i =
          (∑ j : Fin n, A i j * (if i = j then 1 else 0)) -
            ∑ j : Fin n, A i j * A i j := by rw [hdelta, hsymm]
      _ = ∑ j : Fin n, A i j * ((if i = j then 1 else 0) - A i j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ j : Fin n, A i j * B i j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcomp i j]
  rw [hvar, hcross]
  exact halg


end SphereLib.Slepian.Internal.TotalVariance.BlockCross
