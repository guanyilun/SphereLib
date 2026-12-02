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

/-! The proof of `TotalVariance.CrossSum`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CrossSum

theorem main : ∀ (Θ : ℝ) (L : ℕ),
      (∀ m ≤ L, SphereLib.Slepian.blockVariance Θ L m =
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2) →
      (∀ x y : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) / (2 * Real.pi) =
          (2 * t2Block L 0 x y) ^ 2 + 2 * ∑ m ∈ Finset.Icc 1 L, (2 * t2Block L m x y) ^ 2) →
      SphereLib.Slepian.totalVariance Θ L = (1 / (8 * Real.pi)) *
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2 := by
  intro Θ L hvar hparse
  let c : ℝ := Real.cos Θ
  have hc0 : (-1 : ℝ) ≤ c := by
    dsimp [c]
    exact Real.neg_one_le_cos Θ
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact Real.cos_le_one Θ
  have hpt (x y : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) =
        (8 * Real.pi) * ((t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) := by
    have hn : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hp := hparse x y hx hy
    have hmul : (∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) =
        (2 * Real.pi) * ((2 * t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (2 * t2Block L m x y) ^ 2) := by
      calc
        _ = ((2 * t2Block L 0 x y) ^ 2 +
            2 * ∑ m ∈ Finset.Icc 1 L, (2 * t2Block L m x y) ^ 2) * (2 * Real.pi) :=
          (div_eq_iff hn).mp hp
        _ = _ := by ring
    rw [hmul]
    have hs0 : (2 * t2Block L 0 x y) ^ 2 = 4 * (t2Block L 0 x y) ^ 2 := by ring
    have hs (m : ℕ) : (2 * t2Block L m x y) ^ 2 = 4 * (t2Block L m x y) ^ 2 := by ring
    simp_rw [hs0, hs]
    rw [← Finset.mul_sum]
    ring
  have hinner (x : ℝ) (hx : x ∈ Set.Ioo c 1) :
      (∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (t2Q L).eval (t2Dot x y φ) ^ 2) =
      ∫ y in (-1 : ℝ)..c, (8 * Real.pi) *
        ((t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc0
    intro y hy
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · exact lt_of_le_of_lt hc0 hx.1
      · exact hx.2
    have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · exact hy.1
      · exact lt_of_lt_of_le hy.2 hc1
    exact hpt x y hx' hy'
  have htriple :
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) =
      ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (8 * Real.pi) *
        ((t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc1
    intro x hx
    exact hinner x hx
  have hassoc (l m : ℕ) : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN l m x) := by
    unfold SphereLib.Slepian.assocLegendreN
    fun_prop
  have hblock (m : ℕ) : Continuous (fun p : ℝ × ℝ => t2Block L m p.1 p.2) := by
    classical
    unfold t2Block
    let f : Fin (L + 1 - m) → (ℝ × ℝ) → ℝ := fun i p =>
      SphereLib.Slepian.assocLegendreN (m + i) m p.1 *
        SphereLib.Slepian.assocLegendreN (m + i) m p.2
    have hf (i : Fin (L + 1 - m)) : Continuous (f i) := by
      dsimp [f]
      exact ((hassoc (m + i) m).comp continuous_fst).mul
        ((hassoc (m + i) m).comp continuous_snd)
    have hsum : ∀ s : Finset (Fin (L + 1 - m)), Continuous (s.sum f) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          convert (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) using 1
          funext p
          simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hf a).add ih
    change Continuous (fun p : ℝ × ℝ => ∑ i : Fin (L + 1 - m), f i p)
    have hfun : (fun p : ℝ × ℝ => ∑ i : Fin (L + 1 - m), f i p) = Finset.univ.sum f := by
      funext p
      simp only [Finset.sum_apply]
    rw [hfun]
    exact hsum Finset.univ
  have hblock_sq (m : ℕ) : Continuous (fun p : ℝ × ℝ => t2Block L m p.1 p.2 ^ 2) :=
    (hblock m).pow 2
  have hparam (m : ℕ) : Continuous (fun x : ℝ =>
      ∫ y in Set.Icc (-1 : ℝ) c, (t2Block L m x y) ^ 2) := by
    exact continuous_parametric_integral_of_continuous
      (f := fun x y => (t2Block L m x y) ^ 2) (hblock_sq m) isCompact_Icc
  have hparam_eq (m : ℕ) :
      (fun x : ℝ => ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) =
      (fun x : ℝ => ∫ y in Set.Icc (-1 : ℝ) c, (t2Block L m x y) ^ 2) := by
    funext x
    rw [intervalIntegral.integral_of_le hc0]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc (x := (-1 : ℝ)) (y := c)
      (f := fun y => (t2Block L m x y) ^ 2)).symm
  have houtInt (m : ℕ) :
      IntervalIntegrable (fun x : ℝ => ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2)
        MeasureTheory.volume c 1 := by
    rw [hparam_eq m]
    exact (hparam m).intervalIntegrable c 1 (μ := MeasureTheory.volume)
  have hinInt (m : ℕ) (x : ℝ) :
      IntervalIntegrable (fun y : ℝ => (t2Block L m x y) ^ 2)
        MeasureTheory.volume (-1 : ℝ) c := by
    have hcont : Continuous (fun y : ℝ => (t2Block L m x y) ^ 2) :=
      ((hblock m).comp (continuous_const.prodMk continuous_id)).pow 2
    exact hcont.intervalIntegrable (-1 : ℝ) c (μ := MeasureTheory.volume)
  have hsumY (x : ℝ) :
      (∫ y in (-1 : ℝ)..c,
        (t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) =
      (∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
        2 * ∑ m ∈ Finset.Icc 1 L,
          ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2 := by
    have hsumInt : IntervalIntegrable
        (fun y : ℝ => 2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2)
        MeasureTheory.volume (-1 : ℝ) c := by
      have hsum : IntervalIntegrable
          (fun y : ℝ => ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2)
          MeasureTheory.volume (-1 : ℝ) c := by
        have hs : IntervalIntegrable
            (∑ m ∈ Finset.Icc 1 L, fun y : ℝ => (t2Block L m x y) ^ 2)
            MeasureTheory.volume (-1 : ℝ) c := by
          apply IntervalIntegrable.sum
          intro m hm
          exact hinInt m x
        convert hs using 1
        funext y
        simp only [Finset.sum_apply]
      exact hsum.const_mul 2
    rw [intervalIntegral.integral_add (hinInt 0 x) hsumInt]
    have hfs : (fun y : ℝ => 2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) =
        (fun y : ℝ => ∑ m ∈ Finset.Icc 1 L, 2 * (t2Block L m x y) ^ 2) := by
      funext y
      rw [Finset.mul_sum]
    rw [hfs, intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    · intro m hm
      exact (hinInt m x).const_mul 2
  have hsumX :
      (∫ x in c..1,
        (∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
          2 * ∑ m ∈ Finset.Icc 1 L,
            ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) =
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
        2 * ∑ m ∈ Finset.Icc 1 L,
          ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2 := by
    have hsumInt : IntervalIntegrable
        (fun x : ℝ => 2 * ∑ m ∈ Finset.Icc 1 L,
          ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2)
        MeasureTheory.volume c 1 := by
      have hsum : IntervalIntegrable
          (fun x : ℝ => ∑ m ∈ Finset.Icc 1 L,
            ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2)
          MeasureTheory.volume c 1 := by
        have hs : IntervalIntegrable
            (∑ m ∈ Finset.Icc 1 L, fun x : ℝ =>
              ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2)
            MeasureTheory.volume c 1 := by
          apply IntervalIntegrable.sum
          intro m hm
          exact houtInt m
        convert hs using 1
        funext x
        simp only [Finset.sum_apply]
      exact hsum.const_mul 2
    rw [intervalIntegral.integral_add (houtInt 0) hsumInt]
    have hfs : (fun x : ℝ => 2 * ∑ m ∈ Finset.Icc 1 L,
          ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) =
        (fun x : ℝ => ∑ m ∈ Finset.Icc 1 L,
          2 * ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) := by
      funext x
      rw [Finset.mul_sum]
    rw [hfs, intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, Finset.mul_sum]
    · intro m hm
      exact (houtInt m).const_mul 2
  have hYfun :
      (fun x : ℝ => ∫ y in (-1 : ℝ)..c,
        (t2Block L 0 x y) ^ 2 + 2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) =
      (fun x : ℝ => (∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
        2 * ∑ m ∈ Finset.Icc 1 L, ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) := by
    funext x
    exact hsumY x
  have hscaled :
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c, (8 * Real.pi) *
        ((t2Block L 0 x y) ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2)) =
      (8 * Real.pi) * ((∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
        2 * ∑ m ∈ Finset.Icc 1 L,
          ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) := by
    calc
      _ = (8 * Real.pi) * (∫ x in c..1,
          ∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2 +
            2 * ∑ m ∈ Finset.Icc 1 L, (t2Block L m x y) ^ 2) := by
        simp only [intervalIntegral.integral_const_mul]
      _ = (8 * Real.pi) * (∫ x in c..1,
          (∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
            2 * ∑ m ∈ Finset.Icc 1 L,
              ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2) := by
        rw [← hYfun]
      _ = _ := by rw [hsumX]
  have hblock0 : SphereLib.Slepian.blockVariance Θ L 0 =
      ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2 := by
    simpa [c] using hvar 0 (Nat.zero_le L)
  have hblocksum : ∀ m ∈ Finset.Icc 1 L,
      SphereLib.Slepian.blockVariance Θ L m =
        ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2 := by
    intro m hm
    have hle : m ≤ L := (Finset.mem_Icc.mp hm).2
    simpa [c] using hvar m hle
  calc
    SphereLib.Slepian.totalVariance Θ L =
        SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockVariance Θ L m := by
      rfl
    _ = (∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L 0 x y) ^ 2) +
          2 * ∑ m ∈ Finset.Icc 1 L,
            ∫ x in c..1, ∫ y in (-1 : ℝ)..c, (t2Block L m x y) ^ 2 := by
      rw [hblock0]
      congr 2
      apply Finset.sum_congr rfl
      intro m hm
      exact hblocksum m hm
    _ = (1 / (8 * Real.pi)) *
        (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) := by
      rw [htriple, hscaled]
      field_simp [Real.pi_ne_zero]


end SphereLib.Slepian.Internal.TotalVariance.CrossSum
