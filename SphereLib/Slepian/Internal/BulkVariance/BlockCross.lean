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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.BlockCross`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.BlockCross

theorem t3_cap_entry (Θ : ℝ) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi)
    (L m : ℕ) (i j : Fin (L + 1 - m)) :
    (∫ x in Real.cos Θ..1,
      SphereLib.Slepian.assocLegendreN (m + i.val) m x *
        SphereLib.Slepian.assocLegendreN (m + j.val) m x) =
      ∫ t in (0 : ℝ)..Θ,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (m + i.val) m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (m + j.val) m t := by
  let g : ℝ → ℝ := fun x =>
    SphereLib.Slepian.assocLegendreN (m + i.val) m x *
      SphereLib.Slepian.assocLegendreN (m + j.val) m x
  have hg : Continuous g := by
    dsimp [g]
    have h1 : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN (m + i.val) m x) := by
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    have h2 : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN (m + j.val) m x) := by
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    exact h1.mul h2
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) Θ,
      HasDerivAt Real.cos (-Real.sin x) x := by
    intro x hx
    exact Real.hasDerivAt_cos x
  have hsin : ContinuousOn (fun x : ℝ => -Real.sin x) (Set.uIcc (0 : ℝ) Θ) := by
    exact (continuous_neg.comp Real.continuous_sin).continuousOn
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Θ) (f := Real.cos) (f' := fun x => -Real.sin x) (g := g)
    hder hsin hg
  have hchange' : (∫ t in (0 : ℝ)..Θ, g (Real.cos t) * (-Real.sin t)) =
      ∫ x in (1 : ℝ)..Real.cos Θ, g x := by
    simpa [g, Function.comp_apply, Real.cos_zero] using hchange
  have hmain : (∫ x in Real.cos Θ..1, g x) =
      ∫ t in (0 : ℝ)..Θ, g (Real.cos t) * Real.sin t := by
    calc
      (∫ x in Real.cos Θ..1, g x) = -(∫ x in (1 : ℝ)..Real.cos Θ, g x) := by
        rw [intervalIntegral.integral_symm]
      _ = -(∫ t in (0 : ℝ)..Θ, g (Real.cos t) * (-Real.sin t)) := by
        rw [← hchange']
      _ = ∫ t in (0 : ℝ)..Θ, g (Real.cos t) * Real.sin t := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        funext t
        ring
  rw [hmain]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) Θ := by
    simpa only [Set.uIcc_of_le hΘ0, Set.mem_Icc] using ht
  have hts : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (le_trans ht'.2 hΘpi)
  change SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos t) *
      SphereLib.Slepian.assocLegendreN (m + j.val) m (Real.cos t) * Real.sin t =
    (Real.sqrt (Real.sin t) *
      SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos t)) *
    (Real.sqrt (Real.sin t) *
      SphereLib.Slepian.assocLegendreN (m + j.val) m (Real.cos t))
  calc
    _ = Real.sqrt (Real.sin t) ^ 2 *
        (SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos t) *
          SphereLib.Slepian.assocLegendreN (m + j.val) m (Real.cos t)) := by
      rw [Real.sq_sqrt hts]
      ring
    _ = _ := by ring

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho → ∀ Θ : ℝ, 0 < Θ →
    Θ ≤ Real.pi / 2 → ∀ L m : ℕ,
    SphereLib.Slepian.blockVariance Θ L m =
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi := by
  intro h Θ hΘ hΘpi L m
  classical
  by_cases hm : m ≤ L
  · let ι := Fin (L + 1 - m)
    let u : ι → ℝ → ℝ := fun i t =>
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (m + i.val) m t
    let A : ι → ι → ℝ := fun i j => ∫ t in (0 : ℝ)..Θ, u i t * u j t
    let B : ι → ι → ℝ := fun i j => ∫ t in Θ..Real.pi, u i t * u j t
    have hcont (i j : ι) : Continuous (fun t : ℝ => u i t * u j t) := by
      unfold u SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    have hfull (i j : ι) : A i j + B i j = if i = j then 1 else 0 := by
      have horth := h (m + i.val) (m + j.val) m (by omega) (by omega)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont i j).intervalIntegrable (0 : ℝ) Θ (μ := MeasureTheory.volume))
        ((hcont i j).intervalIntegrable Θ Real.pi (μ := MeasureTheory.volume))
      have hidx : m + i.val = m + j.val ↔ i = j := by
        constructor
        · intro hij
          apply Fin.ext
          exact Nat.add_left_cancel hij
        · intro hij
          simpa [hij]
      calc
        A i j + B i j = ∫ t in (0 : ℝ)..Real.pi, u i t * u j t := by
          dsimp [A, B]
          rw [hsplit]
        _ = if i = j then 1 else 0 := by
          simpa only [u, hidx] using horth
    have hentry (i j : ι) : SphereLib.Slepian.capBlock Θ L m i j = (A i j : ℂ) := by
      dsimp [SphereLib.Slepian.capBlock, A, u]
      exact congrArg (fun x : ℝ => (x : ℂ))
        (t3_cap_entry Θ (le_of_lt hΘ) (by linarith [hΘpi, Real.pi_pos]) L m i j)
    have hvariance : SphereLib.Slepian.blockVariance Θ L m =
        ∑ i : ι, (A i i - ∑ j : ι, A i j * A j i) := by
      simp [SphereLib.Slepian.blockVariance, Matrix.trace, Matrix.mul_apply, hentry, A]
      rfl
    have horthrow (i : ι) : ∑ j : ι, A i j * (A j i + B j i) = A i i := by
      calc
        ∑ j : ι, A i j * (A j i + B j i) =
            ∑ j : ι, A i j * (if j = i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hfull j i]
        _ = A i i := by simp
    have hrow (i : ι) : A i i - ∑ j : ι, A i j * A j i =
        ∑ j : ι, A i j * B j i := by
      have hsum : (∑ j : ι, A i j * A j i) +
          (∑ j : ι, A i j * B j i) = A i i := by
        calc
          _ = ∑ j : ι, (A i j * A j i + A i j * B j i) := by
            rw [← Finset.sum_add_distrib]
          _ = ∑ j : ι, A i j * (A j i + B j i) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = A i i := horthrow i
      linarith
    have hcross : SphereLib.Slepian.blockVariance Θ L m =
        ∑ i : ι, ∑ j : ι, A i j * B j i := by
      rw [hvariance]
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i
    have hu (i : ι) : Continuous (u i) := by
      unfold u SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    let F : ι → ι → ℝ → ℝ → ℝ := fun i j t s =>
      (u i t * u j t) * (u j s * u i s)
    have hFcont (i j : ι) : Continuous (fun p : ℝ × ℝ => F i j p.1 p.2) := by
      dsimp [F]
      exact (((hu i).mul (hu j)).comp continuous_fst).mul
        (((hu j).mul (hu i)).comp continuous_snd)
    have hFint (i j : ι) (t : ℝ) :
        IntervalIntegrable (fun s : ℝ => F i j t s) MeasureTheory.volume Θ Real.pi := by
      exact (hFcont i j).comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable Θ Real.pi
    have hinner (i j : ι) (t : ℝ) :
        (∫ s in Θ..Real.pi, F i j t s) = (u i t * u j t) * B j i := by
      dsimp [F, B]
      rw [intervalIntegral.integral_const_mul]
    have htermCont (i j : ι) : Continuous (fun t : ℝ => (u i t * u j t) * B j i) :=
      (hcont i j).mul continuous_const
    have htermInt (i j : ι) : IntervalIntegrable
        (fun t : ℝ => (u i t * u j t) * B j i) MeasureTheory.volume 0 Θ :=
      (htermCont i j).intervalIntegrable 0 Θ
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
    have houterSum := hdouble (α := ι) (β := ι) (0 : ℝ) Θ
      (fun i j t => (u i t * u j t) * B j i) (by
        intro i j
        exact htermInt i j)
    have hmass : SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi =
        ∑ i : ι, ∑ j : ι, A i j * B j i := by
      unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
      have hK (t s : ℝ) : SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s =
          ∑ i : ι, u i t * u i s := by
        rfl
      have hsq (t s : ℝ) :
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 =
            ∑ i : ι, ∑ j : ι, F i j t s := by
        rw [hK]
        calc
          (∑ i : ι, u i t * u i s) ^ 2 =
              (∑ i : ι, u i t * u i s) * (∑ j : ι, u j t * u j s) := by ring
          _ = ∑ i : ι, ∑ j : ι, F i j t s := by
            rw [Fintype.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [F]
            ring
      calc
        (∫ t in (0 : ℝ)..Θ, ∫ s in Θ..Real.pi,
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2) =
            ∫ t in (0 : ℝ)..Θ, ∫ s in Θ..Real.pi,
              ∑ i : ι, ∑ j : ι, F i j t s := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply intervalIntegral.integral_congr
          intro s hs
          exact hsq t s
        _ = ∫ t in (0 : ℝ)..Θ, ∑ i : ι, ∑ j : ι, (u i t * u j t) * B j i := by
          apply intervalIntegral.integral_congr
          intro t ht
          calc
            (∫ s in Θ..Real.pi, ∑ i : ι, ∑ j : ι, F i j t s) =
                ∑ i : ι, ∑ j : ι, ∫ s in Θ..Real.pi, F i j t s := by
              exact hdouble (α := ι) (β := ι) Θ Real.pi
                (fun i j s => F i j t s) (by intro i j; exact hFint i j t)
            _ = ∑ i : ι, ∑ j : ι, (u i t * u j t) * B j i := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              exact hinner i j t
        _ = ∑ i : ι, ∑ j : ι, A i j * B j i := by
          rw [houterSum]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          dsimp [A]
          rw [intervalIntegral.integral_mul_const]
    calc
      SphereLib.Slepian.blockVariance Θ L m = ∑ i : ι, ∑ j : ι, A i j * B j i := hcross
      _ = SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi := hmass.symm
  · have hzero : L + 1 - m = 0 := by omega
    simp [SphereLib.Slepian.blockVariance,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass, hzero]


end SphereLib.Slepian.Internal.BulkVariance.BlockCross
