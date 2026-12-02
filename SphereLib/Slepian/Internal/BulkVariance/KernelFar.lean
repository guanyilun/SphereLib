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

/-! The proof of `BulkVariance.KernelFar`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelFar

theorem t3u_square_integrable (hortho : SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho)
    (l m : ℕ) (hm : m ≤ l) :
    IntervalIntegrable (fun t : ℝ => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t)
      MeasureTheory.volume 0 Real.pi := by
  by_contra hnot
  have h := hortho l l m hm hm
  rw [intervalIntegral.integral_undef hnot] at h
  norm_num at h

theorem t3u_square_subint_le_one (hortho : SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho)
    (l m : ℕ) (hm : m ≤ l) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫ t in a..b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t ≤ 1 := by
  have hfull := t3u_square_integrable hortho l m hm
  have hpos : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)]
      (fun t : ℝ => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t) :=
    Filter.Eventually.of_forall (fun t => mul_self_nonneg _)
  have hmono := intervalIntegral.integral_mono_interval ha hab hb hpos hfull
  have hnorm : (∫ t in (0 : ℝ)..Real.pi,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t) = 1 := by
    have h := hortho l l m hm hm
    simpa using h
  rw [hnorm] at hmono
  exact hmono

theorem t3a_le_one (L m : ℕ) (hm : m ≤ L) : SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m ≤ 1 := by
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3a
  rw [Real.sqrt_le_one, div_le_one (by positivity)]
  have hm' : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm
  nlinarith [sq_nonneg (L : ℝ), sq_nonneg (m : ℝ)]

theorem t3_cd_pointwise_square_bound (hcd : SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd)
    (L m : ℕ) (hm : m ≤ L) (t s c : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi)
    (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) (hc : 0 < c) (hsep : c ≤ Real.cos t - Real.cos s) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤ 2 / c ^ 2 *
      ((SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t) *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s) +
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t) *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)) := by
  let D : ℝ := Real.cos t - Real.cos s
  let a : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m
  let x : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s
  let y : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s
  have hrel : D * SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s = a * (x - y) := by
    simpa [D, a, x, y] using hcd L m hm t ht s hs
  have hD : 0 < D := lt_of_lt_of_le hc hsep
  have ha0 : 0 ≤ a := by dsimp [a, SphereLib.Slepian.Internal.BulkVariance.Defs.t3a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; exact t3a_le_one L m hm
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hDsq : c ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg (D - c)]
  have hxsq : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  have hrelsq : (D * SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 = (a * (x - y)) ^ 2 :=
    congrArg (fun z : ℝ => z ^ 2) hrel
  have hrelprod : D ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 = a ^ 2 * (x - y) ^ 2 := by
    nlinarith [hrelsq]
  have hprod : c ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    calc
      c ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 ≤
          D ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 :=
        mul_le_mul_of_nonneg_right hDsq (sq_nonneg _)
      _ = a ^ 2 * (x - y) ^ 2 := hrelprod
      _ ≤ (x - y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
      _ ≤ 2 * (x ^ 2 + y ^ 2) := hxsq
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hfinal : SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) / c ^ 2 := by
    apply (le_div_iff₀ hc2).2
    simpa [mul_comm] using hprod
  calc
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) / c ^ 2 := hfinal
    _ = 2 / c ^ 2 *
        ((SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t) *
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s) +
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t) *
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)) := by
      dsimp [x, y]
      ring

theorem t3_inner_sq_cont {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)
    ) (c e : ℝ) (hce : c ≤ e) :
    Continuous (fun t : ℝ => ∫ s in c..e, K t s ^ 2) := by
  have hsq : Continuous (Function.uncurry (fun t s : ℝ => K t s ^ 2)) := hK.pow 2
  have hset : Continuous (fun t : ℝ => ∫ s in Set.Icc c e, K t s ^ 2 ∂MeasureTheory.volume) :=
    continuous_parametric_integral_of_continuous hsq isCompact_Icc
  have heq : (fun t : ℝ => ∫ s in c..e, K t s ^ 2) =
      (fun t => ∫ s in Set.Icc c e, K t s ^ 2 ∂MeasureTheory.volume) := by
    funext t
    rw [intervalIntegral.integral_of_le hce, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact heq ▸ hset

theorem t3_rect_bound_generic {K : ℝ → ℝ → ℝ} {f1 f2 g1 g2 : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (a b c e C : ℝ) (hab : a ≤ b) (hce : c ≤ e)
    (hf1 : IntervalIntegrable f1 MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable f2 MeasureTheory.volume a b)
    (hg1 : IntervalIntegrable g1 MeasureTheory.volume c e)
    (hg2 : IntervalIntegrable g2 MeasureTheory.volume c e)
    (hpt : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e,
      K t s ^ 2 ≤ C * (f1 t * g1 s + f2 t * g2 s))
    (hp1 : (∫ t in a..b, f1 t) * (∫ s in c..e, g1 s) ≤ 1)
    (hp2 : (∫ t in a..b, f2 t) * (∫ s in c..e, g2 s) ≤ 1)
    (hC : 0 ≤ C) :
    ∫ t in a..b, ∫ s in c..e, K t s ^ 2 ≤ 2 * C := by
  let I1 : ℝ := ∫ s in c..e, g1 s
  let I2 : ℝ := ∫ s in c..e, g2 s
  let F : ℝ → ℝ := fun t => ∫ s in c..e, K t s ^ 2
  let G : ℝ → ℝ := fun t => C * (f1 t * I1 + f2 t * I2)
  have hFcont : Continuous F := by
    dsimp [F]
    exact t3_inner_sq_cont hK c e hce
  have hFint : IntervalIntegrable F MeasureTheory.volume a b := hFcont.intervalIntegrable a b
  have hGint : IntervalIntegrable G MeasureTheory.volume a b := by
    dsimp [G]
    exact ((hf1.mul_const I1).add (hf2.mul_const I2)).const_mul C
  have hKI (t : ℝ) : IntervalIntegrable (fun s => K t s ^ 2) MeasureTheory.volume c e := by
    have hct : Continuous (fun s => K t s) := hK.comp (continuous_const.prodMk continuous_id)
    exact (hct.pow 2).intervalIntegrable c e
  have hUpperEq (t : ℝ) :
      (∫ s in c..e, C * (f1 t * g1 s + f2 t * g2 s)) = C * (f1 t * I1 + f2 t * I2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hg1.const_mul (f1 t)) (hg2.const_mul (f2 t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGeq : (∫ t in a..b, G t) = C * ((∫ t in a..b, f1 t) * I1 + (∫ t in a..b, f2 t) * I2) := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf1.mul_const I1) (hf2.mul_const I2),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc a b) : F t ≤ G t := by
    have hi : ∀ s ∈ Set.Icc c e, K t s ^ 2 ≤ C * (f1 t * g1 s + f2 t * g2 s) :=
      fun s hs => hpt t ht s hs
    have hupper : IntervalIntegrable (fun s => C * (f1 t * g1 s + f2 t * g2 s)) MeasureTheory.volume c e :=
      ((hg1.const_mul (f1 t)).add (hg2.const_mul (f2 t))).const_mul C
    have hm := intervalIntegral.integral_mono_on hce (hKI t) hupper hi
    rw [hUpperEq t] at hm
    simpa [F, G] using hm
  have hOuter := intervalIntegral.integral_mono_on hab hFint hGint hPoint
  rw [hGeq] at hOuter
  have hp1' : (∫ t in a..b, f1 t) * I1 ≤ 1 := by simpa [I1] using hp1
  have hp2' : (∫ t in a..b, f2 t) * I2 ≤ 1 := by simpa [I2] using hp2
  have hsum : (∫ t in a..b, f1 t) * I1 + (∫ t in a..b, f2 t) * I2 ≤ 2 := by linarith
  calc
    (∫ t in a..b, F t) ≤ C * ((∫ t in a..b, f1 t) * I1 + (∫ t in a..b, f2 t) * I2) := hOuter
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC
    _ = 2 * C := by ring

theorem t3_far_rect_bound (hcd : SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd)
    (hortho : SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho)
    (hcont : SphereLib.Slepian.Internal.BulkVariance.Defs.t3Kcont)
    (L m : ℕ) (hm : m ≤ L) (a b c e q : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hc : 0 ≤ c) (hce : c ≤ e) (he : e ≤ Real.pi)
    (hq : 0 < q)
    (hsep : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e, q ≤ Real.cos t - Real.cos s) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) a b c e ≤ 4 / q ^ 2 := by
  let f1 : ℝ → ℝ := fun t => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t
  let f2 : ℝ → ℝ := fun t => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t
  let g1 : ℝ → ℝ := fun s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s
  let g2 : ℝ → ℝ := fun s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s
  let C : ℝ := 2 / q ^ 2
  have hmP : m ≤ L + 1 := by omega
  have hf1 : IntervalIntegrable f1 MeasureTheory.volume a b := by
    apply (t3u_square_integrable hortho (L + 1) m hmP).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le ha (le_trans hab hb)
    · exact Set.mem_uIcc_of_le (le_trans ha hab) hb
  have hf2 : IntervalIntegrable f2 MeasureTheory.volume a b := by
    apply (t3u_square_integrable hortho L m hm).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le ha (le_trans hab hb)
    · exact Set.mem_uIcc_of_le (le_trans ha hab) hb
  have hg1 : IntervalIntegrable g1 MeasureTheory.volume c e := by
    apply (t3u_square_integrable hortho L m hm).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le hc (le_trans hce he)
    · exact Set.mem_uIcc_of_le (le_trans hc hce) he
  have hg2 : IntervalIntegrable g2 MeasureTheory.volume c e := by
    apply (t3u_square_integrable hortho (L + 1) m hmP).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le hc (le_trans hce he)
    · exact Set.mem_uIcc_of_le (le_trans hc hce) he
  have hpt : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤ C * (f1 t * g1 s + f2 t * g2 s) := by
    intro t ht s hs
    have ht0 : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
    have hs0 : s ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_trans hc hs.1, le_trans hs.2 he⟩
    have hp := t3_cd_pointwise_square_bound hcd L m hm t s q ht0 hs0 hq (hsep t ht s hs)
    simpa [C, f1, f2, g1, g2] using hp
  have hf1norm := t3u_square_subint_le_one hortho (L + 1) m hmP a b ha hab hb
  have hf2norm := t3u_square_subint_le_one hortho L m hm a b ha hab hb
  have hg1norm := t3u_square_subint_le_one hortho L m hm c e hc hce he
  have hg2norm := t3u_square_subint_le_one hortho (L + 1) m hmP c e hc hce he
  have hf1non : 0 ≤ ∫ t in a..b, f1 t := intervalIntegral.integral_nonneg hab (fun t ht => mul_self_nonneg _)
  have hf2non : 0 ≤ ∫ t in a..b, f2 t := intervalIntegral.integral_nonneg hab (fun t ht => mul_self_nonneg _)
  have hg1non : 0 ≤ ∫ s in c..e, g1 s := intervalIntegral.integral_nonneg hce (fun s hs => mul_self_nonneg _)
  have hg2non : 0 ≤ ∫ s in c..e, g2 s := intervalIntegral.integral_nonneg hce (fun s hs => mul_self_nonneg _)
  have hp1 : (∫ t in a..b, f1 t) * (∫ s in c..e, g1 s) ≤ 1 := by nlinarith
  have hp2 : (∫ t in a..b, f2 t) * (∫ s in c..e, g2 s) ≤ 1 := by nlinarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmain := t3_rect_bound_generic (K := SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m)
    (f1 := f1) (f2 := f2) (g1 := g1) (g2 := g2) (hK := hcont L m) a b c e C hab hce hf1 hf2 hg1 hg2 hpt hp1 hp2 hC
  have hC' : 2 * C = 4 / q ^ 2 := by dsimp [C]; ring
  rw [hC'] at hmain
  simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass] using hmain

theorem t3_mass_nonneg {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K a b c d := by
  let F : ℝ → ℝ := fun t => ∫ s in c..d, K t s ^ 2
  have hFcont : Continuous F := by
    dsimp [F]
    exact t3_inner_sq_cont hK c d hcd
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  exact intervalIntegral.integral_nonneg hcd (fun s hs => sq_nonneg (K t s))

theorem t3_mass_split_far {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (a b θ c d e : ℝ) (hab : a ≤ b) (hbθ : b ≤ θ) (hcd : c ≤ d) (hde : d ≤ e) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K a θ c e -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K b θ c d =
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K a b c e +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K b θ d e := by
  let Fce : ℝ → ℝ := fun t => ∫ s in c..e, K t s ^ 2
  let Fcd : ℝ → ℝ := fun t => ∫ s in c..d, K t s ^ 2
  let Fde : ℝ → ℝ := fun t => ∫ s in d..e, K t s ^ 2
  have hKI (t x y : ℝ) : IntervalIntegrable (fun s => K t s ^ 2) MeasureTheory.volume x y := by
    have hct : Continuous (fun s => K t s) := hK.comp (continuous_const.prodMk continuous_id)
    exact (hct.pow 2).intervalIntegrable x y
  have hFce : Continuous Fce := by
    dsimp [Fce]
    exact t3_inner_sq_cont hK c e (le_trans hcd hde)
  have hFcd : Continuous Fcd := by
    dsimp [Fcd]
    exact t3_inner_sq_cont hK c d hcd
  have hFde : Continuous Fde := by
    dsimp [Fde]
    exact t3_inner_sq_cont hK d e hde
  have hInner (t : ℝ) : Fce t = Fcd t + Fde t := by
    dsimp [Fce, Fcd, Fde]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hKI t c d) (hKI t d e)]
  have hFid : Fce = fun t => Fcd t + Fde t := funext hInner
  have hOuterAdd (x y : ℝ) :
      (∫ t in x..y, Fce t) = (∫ t in x..y, Fcd t) + (∫ t in x..y, Fde t) := by
    rw [hFid]
    exact intervalIntegral.integral_add (hFcd.intervalIntegrable x y) (hFde.intervalIntegrable x y)
  have hFcdSplit : (∫ t in a..θ, Fcd t) =
      (∫ t in a..b, Fcd t) + (∫ t in b..θ, Fcd t) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hFcd.intervalIntegrable a b) (hFcd.intervalIntegrable b θ)).symm
  have hFdeSplit : (∫ t in a..θ, Fde t) =
      (∫ t in a..b, Fde t) + (∫ t in b..θ, Fde t) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hFde.intervalIntegrable a b) (hFde.intervalIntegrable b θ)).symm
  change (∫ t in a..θ, Fce t) - (∫ t in b..θ, Fcd t) =
      (∫ t in a..b, Fce t) + (∫ t in b..θ, Fde t)
  calc
    _ = ((∫ t in a..θ, Fcd t) + (∫ t in a..θ, Fde t)) - (∫ t in b..θ, Fcd t) := by
      rw [hOuterAdd a θ]
    _ = (((∫ t in a..b, Fcd t) + (∫ t in b..θ, Fcd t)) +
          ((∫ t in a..b, Fde t) + (∫ t in b..θ, Fde t))) - (∫ t in b..θ, Fcd t) := by
      rw [hFcdSplit, hFdeSplit]
    _ = (∫ t in a..b, Fce t) + (∫ t in b..θ, Fde t) := by
      ring_nf
      rw [← hOuterAdd a b]
      ring

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho →
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3Kcont →
          ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
            0 < δ → δ < 1 → SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
              ∃ B > 0, ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
                |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ Θ Real.pi -
                  SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ B := by
  intro hcd hortho hcont Θ δ d hΘ hΘ' hδ hδ' hgood
  rcases hgood with ⟨hd, hΘd, hpiGood, _hsine⟩
  have hΘpi : Θ < Real.pi := by
    calc
      Θ ≤ Real.pi / 2 := hΘ'
      _ < Real.pi := by nlinarith [Real.pi_pos]
  have hΘdNon : 0 ≤ Θ - d := le_of_lt hΘd
  have hΘdLe : Θ - d ≤ Θ := by linarith
  have hΘNon : 0 ≤ Θ := le_of_lt hΘ
  have hΘLePi : Θ ≤ Real.pi := hΘpi.le
  have hΘdLePi : Θ - d ≤ Real.pi := le_trans hΘdLe hΘLePi
  have hΘplusPi : Θ + d < Real.pi := by linarith [hΘ', hpiGood]
  have hΘplusNon : 0 ≤ Θ + d := by linarith
  have hΘlePlus : Θ ≤ Θ + d := by linarith
  have hq1pos : 0 < Real.cos (Θ - d) - Real.cos Θ := by
    have hs := Real.cos_lt_cos_of_nonneg_of_le_pi hΘdNon hΘLePi (by linarith : Θ - d < Θ)
    linarith
  have hq2pos : 0 < Real.cos Θ - Real.cos (Θ + d) := by
    have hs := Real.cos_lt_cos_of_nonneg_of_le_pi hΘNon hΘplusPi.le (by linarith : Θ < Θ + d)
    linarith
  let q1 : ℝ := Real.cos (Θ - d) - Real.cos Θ
  let q2 : ℝ := Real.cos Θ - Real.cos (Θ + d)
  have hq1 : 0 < q1 := by simpa [q1] using hq1pos
  have hq2 : 0 < q2 := by simpa [q2] using hq2pos
  have hsep1 : ∀ t ∈ Set.Icc (0 : ℝ) (Θ - d), ∀ s ∈ Set.Icc Θ Real.pi,
      q1 ≤ Real.cos t - Real.cos s := by
    intro t ht s hs
    have hct := Real.cos_le_cos_of_nonneg_of_le_pi ht.1 hΘdLePi ht.2
    have hcs := Real.cos_le_cos_of_nonneg_of_le_pi hΘNon hs.2 hs.1
    dsimp [q1]
    linarith
  have hsep2 : ∀ t ∈ Set.Icc (Θ - d) Θ, ∀ s ∈ Set.Icc (Θ + d) Real.pi,
      q2 ≤ Real.cos t - Real.cos s := by
    intro t ht s hs
    have htNon : 0 ≤ t := le_trans hΘdNon ht.1
    have hct := Real.cos_le_cos_of_nonneg_of_le_pi htNon hΘLePi ht.2
    have hcs := Real.cos_le_cos_of_nonneg_of_le_pi hΘplusNon hs.2 hs.1
    dsimp [q2]
    linarith
  have hSinNon : 0 ≤ Real.sin Θ := Real.sin_nonneg_of_nonneg_of_le_pi hΘNon hΘLePi
  have hFactor : (1 - δ) * Real.sin Θ ≤ 1 := by
    calc
      (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ :=
        mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1) hSinNon
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one Θ) (by norm_num)
      _ = 1 := by norm_num
  let B : ℝ := 4 / q1 ^ 2 + 4 / q2 ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro L' m' hbulk'
  have hm' : m' ≤ L' := by
    have hmr : (m' : ℝ) ≤ (L' : ℝ) := by
      calc
        (m' : ℝ) ≤ (1 - δ) * Real.sin Θ * (L' : ℝ) := hbulk'
        _ ≤ 1 * (L' : ℝ) := mul_le_mul_of_nonneg_right hFactor (by positivity)
        _ = (L' : ℝ) := by ring
    exact_mod_cast hmr
  have hsplit' := t3_mass_split_far
    (K := SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') (hcont L' m')
    (0 : ℝ) (Θ - d) Θ Θ (Θ + d) Real.pi
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hfar1' := t3_far_rect_bound hcd hortho hcont L' m' hm' (0 : ℝ) (Θ - d) Θ Real.pi q1
    (by norm_num) hΘdNon hΘdLePi hΘNon hΘLePi (le_refl Real.pi) hq1 hsep1
  have hfar2' := t3_far_rect_bound hcd hortho hcont L' m' hm' (Θ - d) Θ (Θ + d) Real.pi q2
    hΘdNon hΘdLe hΘLePi hΘplusNon hΘplusPi.le (le_refl Real.pi) hq2 hsep2
  have hnon1' := t3_mass_nonneg (hcont L' m') (0 : ℝ) (Θ - d) Θ Real.pi (by linarith) hΘLePi
  have hnon2' := t3_mass_nonneg (hcont L' m') (Θ - d) Θ (Θ + d) Real.pi hΘdLe hΘplusPi.le
  have hsum' : SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') 0 (Θ - d) Θ Real.pi +
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') (Θ - d) Θ (Θ + d) Real.pi ≤ B := by
    dsimp [B]
    exact add_le_add hfar1' hfar2'
  have hnon' : 0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') 0 (Θ - d) Θ Real.pi +
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') (Θ - d) Θ (Θ + d) Real.pi :=
    add_nonneg hnon1' hnon2'
  calc
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') 0 Θ Θ Real.pi -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') (Θ - d) Θ Θ (Θ + d)|
        = |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') 0 (Θ - d) Θ Real.pi +
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L' m') (Θ - d) Θ (Θ + d) Real.pi| := by
            rw [hsplit']
    _ ≤ B := by rw [abs_of_nonneg hnon']; exact hsum'


end SphereLib.Slepian.Internal.BulkVariance.KernelFar
