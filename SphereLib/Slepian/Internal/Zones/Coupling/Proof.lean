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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelFar
import SphereLib.Slepian.Internal.BulkVariance.BlockCross
import SphereLib.Slepian.Internal.BulkVariance

/-! Machine-found proof (Lean service goal ZFAR_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.Coupling.Proof

theorem zfar_integral_bound_sum
    {K : ℝ → ℝ → ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (a b c e C : ℝ)
    (hab : a ≤ b) (hce : c ≤ e)
    (hf₁ : IntervalIntegrable f₁ MeasureTheory.volume a b)
    (hf₂ : IntervalIntegrable f₂ MeasureTheory.volume a b)
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume c e)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume c e)
    (hpt : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e,
      K t s ^ 2 ≤ C * (f₁ t * g₁ s + f₂ t * g₂ s))
    (hsum : (∫ t in a..b, f₁ t) * (∫ s in c..e, g₁ s) +
      (∫ t in a..b, f₂ t) * (∫ s in c..e, g₂ s) ≤ 1)
    (hC : 0 ≤ C) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K a b c e ≤ C := by
  let F : ℝ → ℝ := fun t => ∫ s in c..e, K t s ^ 2
  let G : ℝ → ℝ := fun t => C *
    (f₁ t * (∫ s in c..e, g₁ s) + f₂ t * (∫ s in c..e, g₂ s))
  have hFcont : Continuous F := by
    dsimp [F]
    exact SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3_inner_sq_cont hK c e hce
  have hFint : IntervalIntegrable F MeasureTheory.volume a b := hFcont.intervalIntegrable a b
  have hGint : IntervalIntegrable G MeasureTheory.volume a b := by
    dsimp [G]
    exact ((hf₁.mul_const (∫ s in c..e, g₁ s)).add
      (hf₂.mul_const (∫ s in c..e, g₂ s))).const_mul C
  have hKI (t : ℝ) : IntervalIntegrable (fun s => K t s ^ 2)
      MeasureTheory.volume c e := by
    have hct : Continuous (fun s => K t s) :=
      hK.comp (continuous_const.prodMk continuous_id)
    exact (hct.pow 2).intervalIntegrable c e
  have hUpperEq (t : ℝ) :
      (∫ s in c..e, C * (f₁ t * g₁ s + f₂ t * g₂ s)) = G t := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hg₁.const_mul (f₁ t)) (hg₂.const_mul (f₂ t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hGeq : (∫ t in a..b, G t) = C *
      ((∫ t in a..b, f₁ t) * (∫ s in c..e, g₁ s) +
       (∫ t in a..b, f₂ t) * (∫ s in c..e, g₂ s)) := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf₁.mul_const (∫ s in c..e, g₁ s))
        (hf₂.mul_const (∫ s in c..e, g₂ s)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc a b) : F t ≤ G t := by
    have hi : ∀ s ∈ Set.Icc c e,
        K t s ^ 2 ≤ C * (f₁ t * g₁ s + f₂ t * g₂ s) :=
      fun s hs => hpt t ht s hs
    have hupper : IntervalIntegrable
        (fun s => C * (f₁ t * g₁ s + f₂ t * g₂ s)) MeasureTheory.volume c e :=
      ((hg₁.const_mul (f₁ t)).add (hg₂.const_mul (f₂ t))).const_mul C
    have hm := intervalIntegral.integral_mono_on hce (hKI t) hupper hi
    rw [hUpperEq t] at hm
    simpa [F] using hm
  have hOuter := intervalIntegral.integral_mono_on hab hFint hGint hPoint
  rw [hGeq] at hOuter
  calc
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass K a b c e = ∫ t in a..b, F t := rfl
    _ ≤ C * ((∫ t in a..b, f₁ t) * (∫ s in c..e, g₁ s) +
        (∫ t in a..b, f₂ t) * (∫ s in c..e, g₂ s)) := hOuter
    _ ≤ C := by nlinarith [mul_nonneg hC (sub_nonneg.mpr hsum)]

theorem zfar_rect_bound_sharp
    (hcd : SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd)
    (hortho : SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho)
    (hcont : SphereLib.Slepian.Internal.BulkVariance.Defs.t3Kcont)
    (L m : ℕ) (hm : m ≤ L) (a b c e q : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (he : e ≤ Real.pi) (hq : 0 < q)
    (hsep : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e,
      q ≤ Real.cos t - Real.cos s) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) a b c e ≤ 1 / q ^ 2 := by
  let f₁ : ℝ → ℝ := fun t =>
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t
  let f₂ : ℝ → ℝ := fun t =>
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t
  let g₁ : ℝ → ℝ := fun s =>
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s
  let g₂ : ℝ → ℝ := fun s =>
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s
  let C : ℝ := 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 / q ^ 2
  have hm₁ : m ≤ L + 1 := by omega
  have hf₁ : IntervalIntegrable f₁ MeasureTheory.volume a b := by
    apply (SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
      hortho (L + 1) m hm₁).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hf₂ : IntervalIntegrable f₂ MeasureTheory.volume a b := by
    apply (SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
      hortho L m hm).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume c e := by
    apply (SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
      hortho L m hm).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hg₂ : IntervalIntegrable g₂ MeasureTheory.volume c e := by
    apply (SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
      hortho (L + 1) m hm₁).mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hpt : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc c e,
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤
        C * (f₁ t * g₁ s + f₂ t * g₂ s) := by
    intro t ht s hs
    let D : ℝ := Real.cos t - Real.cos s
    let α : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m
    let x : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s
    let y : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s
    have ht₀ : t ∈ Set.Icc (0 : ℝ) Real.pi := by
      have ht1 : a ≤ t := ht.1
      have ht2 : t ≤ b := ht.2
      exact ⟨by linarith, by linarith⟩
    have hs₀ : s ∈ Set.Icc (0 : ℝ) Real.pi := by
      have hs1 : c ≤ s := hs.1
      have hs2 : s ≤ e := hs.2
      exact ⟨by linarith, by linarith⟩
    have hrel : D * SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s = α * (x - y) := by
      simpa [D, α, x, y] using hcd L m hm t ht₀ s hs₀
    have hD : q ≤ D := by simpa [D] using hsep t ht s hs
    have hDsq : q ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg (D - q)]
    have hrelSq : D ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 =
        α ^ 2 * (x - y) ^ 2 := by
      nlinarith [congrArg (fun z : ℝ => z ^ 2) hrel]
    have hdiff : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (x + y)]
    have hprod : q ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 ≤
        2 * α ^ 2 * (x ^ 2 + y ^ 2) := by
      calc
        q ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 ≤
            D ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2 :=
          mul_le_mul_of_nonneg_right hDsq (sq_nonneg _)
        _ = α ^ 2 * (x - y) ^ 2 := hrelSq
        _ ≤ 2 * α ^ 2 * (x ^ 2 + y ^ 2) := by
          nlinarith [sq_nonneg α, hdiff]
    have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
    have hquot : SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤
        (2 * α ^ 2 * (x ^ 2 + y ^ 2)) / q ^ 2 :=
      (le_div_iff₀ hq2).2 (by simpa [mul_comm] using hprod)
    calc
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 ≤
          (2 * α ^ 2 * (x ^ 2 + y ^ 2)) / q ^ 2 := hquot
      _ = C * (f₁ t * g₁ s + f₂ t * g₂ s) := by
        dsimp [C, f₁, f₂, g₁, g₂, α, x, y]
        ring
  have hf1_non : 0 ≤ ∫ t in a..b, f₁ t :=
    intervalIntegral.integral_nonneg hab (fun t ht => mul_self_nonneg _)
  have hf2_non : 0 ≤ ∫ t in a..b, f₂ t :=
    intervalIntegral.integral_nonneg hab (fun t ht => mul_self_nonneg _)
  have hg1_non : 0 ≤ ∫ s in c..e, g₁ s :=
    intervalIntegral.integral_nonneg hce (fun s hs => mul_self_nonneg _)
  have hg2_non : 0 ≤ ∫ s in c..e, g₂ s :=
    intervalIntegral.integral_nonneg hce (fun s hs => mul_self_nonneg _)
  have hdisjoint (n : ℕ) (hn : m ≤ n) :
      (∫ t in a..b,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t) +
      (∫ s in c..e,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s) ≤ 1 := by
    have hwhole := SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_subint_le_one
      hortho n m hn a e ha (le_trans hab (le_trans hbc hce)) he
    have hgapInt : IntervalIntegrable
        (fun z : ℝ => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z) MeasureTheory.volume b c :=
      (SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
        hortho n m hn).mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc_of_le (by linarith) (by linarith))
          (Set.mem_uIcc_of_le (by linarith) (by linarith)))
    have hgapNon : 0 ≤ ∫ z in b..c,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z :=
      intervalIntegral.integral_nonneg hbc (fun z hz => mul_self_nonneg _)
    have hfirst :
        (∫ t in a..b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t) +
        (∫ z in b..c, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z) =
        ∫ z in a..c, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z :=
      intervalIntegral.integral_add_adjacent_intervals
        ((SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
          hortho n m hn).mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (by linarith) (by linarith))
            (Set.mem_uIcc_of_le (by linarith) (by linarith))))
        hgapInt
    have hsecond :
        (∫ z in a..c, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z) +
        (∫ s in c..e, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s) =
        ∫ z in a..e, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z :=
      intervalIntegral.integral_add_adjacent_intervals
        ((SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
          hortho n m hn).mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (by linarith) (by linarith))
            (Set.mem_uIcc_of_le (by linarith) (by linarith))))
        ((SphereLib.Slepian.Internal.BulkVariance.KernelFar.t3u_square_integrable
          hortho n m hn).mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (by linarith) (by linarith))
            (Set.mem_uIcc_of_le (by linarith) (by linarith))))
    have hle :
        (∫ t in a..b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t) +
        (∫ s in c..e, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s) ≤
        (∫ t in a..b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t) +
        (∫ z in b..c, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m z) +
        (∫ s in c..e, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s) := by
      linarith [hgapNon]
    have hchain : (∫ t in a..b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m t) +
        (∫ s in c..e, SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u n m s) ≤ 1 := by
      linarith [hgapNon, hfirst, hsecond, hwhole]
    exact hchain
  have hplus : (∫ t in a..b, f₁ t) + (∫ s in c..e, g₂ s) ≤ 1 := by
    simpa [f₁, g₂] using hdisjoint (L + 1) hm₁
  have hminus : (∫ t in a..b, f₂ t) + (∫ s in c..e, g₁ s) ≤ 1 := by
    simpa [f₂, g₁] using hdisjoint L hm
  have hsum : (∫ t in a..b, f₁ t) * (∫ s in c..e, g₁ s) +
      (∫ t in a..b, f₂ t) * (∫ s in c..e, g₂ s) ≤ 1 := by
    let X : ℝ := ∫ t in a..b, f₁ t
    let Y : ℝ := ∫ t in a..b, f₂ t
    let Z : ℝ := ∫ s in c..e, g₁ s
    let W : ℝ := ∫ s in c..e, g₂ s
    have hX0 : 0 ≤ X := by simpa [X] using hf1_non
    have hY0 : 0 ≤ Y := by simpa [Y] using hf2_non
    have hZ0 : 0 ≤ Z := by simpa [Z] using hg1_non
    have hW0 : 0 ≤ W := by simpa [W] using hg2_non
    have hXW : X + W ≤ 1 := by simpa [X, W] using hplus
    have hYZ : Y + Z ≤ 1 := by simpa [Y, Z] using hminus
    have hZ : Z ≤ 1 - Y := by linarith
    have hW : W ≤ 1 - X := by linarith
    have hX1 : X ≤ 1 := by linarith
    have hY1 : Y ≤ 1 := by linarith
    have hprod : X * (1 - Y) + Y * (1 - X) ≤ 1 := by
      have hxy : 0 ≤ X * Y := mul_nonneg hX0 hY0
      have hcomp : 0 ≤ (1 - X) * (1 - Y) :=
        mul_nonneg (sub_nonneg.mpr hX1) (sub_nonneg.mpr hY1)
      nlinarith
    have hXZ : X * Z ≤ X * (1 - Y) := mul_le_mul_of_nonneg_left hZ hX0
    have hYW : Y * W ≤ Y * (1 - X) := mul_le_mul_of_nonneg_left hW hY0
    calc
      X * Z + Y * W ≤ X * (1 - Y) + Y * (1 - X) := add_le_add hXZ hYW
      _ ≤ 1 := hprod
  have hα₂ : (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 ≤ 1 / 2 := by
    unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3a
    have hmR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm
    have hrad : 0 ≤ ((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((L : ℝ) + 1 - (m : ℝ))]
    have hden : 0 < (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3) := by positivity
    rw [Real.sq_sqrt (div_nonneg hrad (le_of_lt hden))]
    rw [div_le_iff₀ hden]
    have hexp : (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3) =
        4 * (L : ℝ) ^ 2 + 8 * (L : ℝ) + 3 := by ring
    rw [hexp]
    have hnum : ((L : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 ≤
        (1 / 2) * (4 * (L : ℝ) ^ 2 + 8 * (L : ℝ) + 3) := by
      nlinarith [sq_nonneg (L : ℝ), sq_nonneg (m : ℝ),
        (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
    exact hnum
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCq : C ≤ 1 / q ^ 2 := by
    have hcoef : 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 ≤ 1 := by
      nlinarith [hα₂]
    have hCmul : C * q ^ 2 =
        2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m) ^ 2 := by
      dsimp [C]
      field_simp [ne_of_gt (sq_pos_of_pos hq)]
    apply (le_div_iff₀ (sq_pos_of_pos hq)).2
    rw [hCmul]
    exact hcoef
  exact le_trans
    (zfar_integral_bound_sum (hcont L m) a b c e C hab hce hf₁ hf₂ hg₁ hg₂ hpt hsum hC) hCq

theorem main :
    ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ L m : ℕ,
      (SphereLib.Slepian.capBlock Θ₁ L m *
        (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re ≤
        1 / (Real.cos Θ₁ - Real.cos Θ₂) ^ 2 := by
  intro Θ₁ Θ₂ hΘ₁ hΘ₁₂ hΘ₂ L m
  let gap : ℝ := Real.cos Θ₁ - Real.cos Θ₂
  have hΘ₂pos : 0 < Θ₂ := lt_trans hΘ₁ hΘ₁₂
  have hΘ₁pi : Θ₁ < Real.pi := lt_trans hΘ₁₂ hΘ₂
  have hgap : 0 < gap := by
    dsimp [gap]
    have hstrict : StrictAntiOn Real.cos (Set.Icc (0 : ℝ) Real.pi) := Real.strictAntiOn_cos
    have hlt := hstrict
      (show Θ₁ ∈ Set.Icc (0 : ℝ) Real.pi from ⟨le_of_lt hΘ₁, le_of_lt (lt_trans hΘ₁₂ hΘ₂)⟩)
      (show Θ₂ ∈ Set.Icc (0 : ℝ) Real.pi from ⟨le_of_lt (lt_trans hΘ₁ hΘ₁₂), le_of_lt hΘ₂⟩)
      hΘ₁₂
    linarith [hlt]
  by_cases hm : m ≤ L
  · let ι := Fin (L + 1 - m)
    let u : ι → ℝ → ℝ := fun i t =>
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (m + i.val) m t
    let A : ι → ι → ℝ := fun i j => ∫ t in (0 : ℝ)..Θ₁, u i t * u j t
    let A₂ : ι → ι → ℝ := fun i j => ∫ t in (0 : ℝ)..Θ₂, u i t * u j t
    let B : ι → ι → ℝ := fun i j => ∫ t in Θ₂..Real.pi, u i t * u j t
    have hcont (i j : ι) : Continuous (fun t : ℝ => u i t * u j t) := by
      unfold u SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    have hu (i : ι) : Continuous (u i) := by
      unfold u SphereLib.Slepian.Internal.BulkVariance.Defs.t3u
      unfold SphereLib.Slepian.assocLegendreN
      fun_prop
    have hcap₁ (i j : ι) : SphereLib.Slepian.capBlock Θ₁ L m i j = (A i j : ℂ) := by
      dsimp [SphereLib.Slepian.capBlock, A, u]
      exact congrArg (fun x : ℝ => (x : ℂ))
        (SphereLib.Slepian.Internal.BulkVariance.BlockCross.t3_cap_entry Θ₁
          (le_of_lt hΘ₁) (le_of_lt hΘ₁pi) L m i j)
    have hcap₂ (i j : ι) : SphereLib.Slepian.capBlock Θ₂ L m i j = (A₂ i j : ℂ) := by
      dsimp [SphereLib.Slepian.capBlock, A₂, u]
      exact congrArg (fun x : ℝ => (x : ℂ))
        (SphereLib.Slepian.Internal.BulkVariance.BlockCross.t3_cap_entry Θ₂
          (le_of_lt hΘ₂pos) (le_of_lt hΘ₂) L m i j)
    have hfull (i j : ι) : A₂ i j + B i j = if i = j then 1 else 0 := by
      have horth := SphereLib.Slepian.Internal.BulkVariance.t3_orthogonality
        (m + i.val) (m + j.val) m (by omega) (by omega)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont i j).intervalIntegrable (0 : ℝ) Θ₂ (μ := MeasureTheory.volume))
        ((hcont i j).intervalIntegrable Θ₂ Real.pi (μ := MeasureTheory.volume))
      have hidx : m + i.val = m + j.val ↔ i = j := by
        constructor
        · intro hij
          apply Fin.ext
          exact Nat.add_left_cancel hij
        · intro hij
          rw [hij]
      calc
        A₂ i j + B i j = ∫ t in (0 : ℝ)..Real.pi, u i t * u j t := by
          dsimp [A₂, B]
          rw [hsplit]
        _ = if i = j then 1 else 0 := by
          simpa only [u, hidx] using horth
    have hcomp_delta (i j : ι) : B i j = (if i = j then 1 else 0) - A₂ i j := by
      have hh := hfull i j
      by_cases hij : i = j <;> simp [hij] at hh ⊢ <;> linarith
    have hcomp (i j : ι) :
        (1 - SphereLib.Slepian.capBlock Θ₂ L m) i j = (B i j : ℂ) := by
      rw [Matrix.sub_apply, Matrix.one_apply, hcap₂]
      by_cases hij : i = j
      · subst j
        simp only [if_pos rfl]
        have hc : B i i = 1 - A₂ i i := by
          have hh := hfull i i
          simp at hh
          linarith
        norm_num
        exact_mod_cast hc.symm
      · simp only [if_neg hij]
        have hc : B i j = -A₂ i j := by
          have hh := hfull i j
          simp [hij] at hh
          linarith
        have hc' := congrArg (fun x : ℝ => (x : ℂ)) hc
        simpa using hc'.symm
    have htrace :
        (SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re =
          ∑ i : ι, ∑ j : ι, A i j * B j i := by
      simp [Matrix.trace, Matrix.mul_apply, hcap₁, hcomp, Complex.ofReal_mul] <;> rfl
    let F : ι → ι → ℝ → ℝ → ℝ := fun i j t s =>
      (u i t * u j t) * (u j s * u i s)
    have hFcont (i j : ι) : Continuous (fun p : ℝ × ℝ => F i j p.1 p.2) := by
      dsimp [F]
      exact (((hu i).mul (hu j)).comp continuous_fst).mul
        (((hu j).mul (hu i)).comp continuous_snd)
    have hFint (i j : ι) (t : ℝ) :
        IntervalIntegrable (fun s : ℝ => F i j t s) MeasureTheory.volume Θ₂ Real.pi := by
      exact (hFcont i j).comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable Θ₂ Real.pi
    have hinner (i j : ι) (t : ℝ) :
        (∫ s in Θ₂..Real.pi, F i j t s) = (u i t * u j t) * B j i := by
      dsimp [F, B]
      rw [intervalIntegral.integral_const_mul]
    have htermCont (i j : ι) :
        Continuous (fun t : ℝ => (u i t * u j t) * B j i) :=
      (hcont i j).mul continuous_const
    have htermInt (i j : ι) : IntervalIntegrable
        (fun t : ℝ => (u i t * u j t) * B j i) MeasureTheory.volume 0 Θ₁ :=
      (htermCont i j).intervalIntegrable 0 Θ₁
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
          intervalIntegral.integral_finsetSum (fun i hi => hinnerInt i)
        _ = ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, ∫ x in a..b, g i j x := by
          apply Finset.sum_congr rfl
          intro i hi
          exact intervalIntegral.integral_finsetSum (fun j hj => hg i j)
    have houterSum := hdouble (α := ι) (β := ι) (0 : ℝ) Θ₁
      (fun i j t => (u i t * u j t) * B j i) (by
        intro i j
        exact htermInt i j)
    have hmass :
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) 0 Θ₁ Θ₂ Real.pi =
          ∑ i : ι, ∑ j : ι, A i j * B j i := by
      unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
      have hK (t s : ℝ) : SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s =
          ∑ i : ι, u i t * u i s := by rfl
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
        (∫ t in (0 : ℝ)..Θ₁, ∫ s in Θ₂..Real.pi,
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s) ^ 2) =
            ∫ t in (0 : ℝ)..Θ₁, ∫ s in Θ₂..Real.pi,
              ∑ i : ι, ∑ j : ι, F i j t s := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply intervalIntegral.integral_congr
          intro s hs
          exact hsq t s
        _ = ∫ t in (0 : ℝ)..Θ₁, ∑ i : ι, ∑ j : ι,
              (u i t * u j t) * B j i := by
          apply intervalIntegral.integral_congr
          intro t ht
          calc
            (∫ s in Θ₂..Real.pi, ∑ i : ι, ∑ j : ι, F i j t s) =
                ∑ i : ι, ∑ j : ι, ∫ s in Θ₂..Real.pi, F i j t s := by
              exact hdouble (α := ι) (β := ι) Θ₂ Real.pi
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
    have hcd' : SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd :=
      SphereLib.Slepian.Internal.BulkVariance.t3_cd_telescope
        (SphereLib.Slepian.Internal.BulkVariance.t3_three_term
          SphereLib.Slepian.Internal.BulkVariance.t3_orthogonality)
    have hmassBound := zfar_rect_bound_sharp hcd'
      SphereLib.Slepian.Internal.BulkVariance.t3_orthogonality
      SphereLib.Slepian.Internal.BulkVariance.t3_kernel_continuous L m hm
      0 Θ₁ Θ₂ Real.pi gap (by norm_num) (le_of_lt hΘ₁)
      (le_of_lt hΘ₁₂) (le_of_lt hΘ₂) le_rfl hgap (by
        intro t ht s hs
        have ht0 : 0 ≤ t := ht.1
        have htΘ : t ≤ Θ₁ := ht.2
        have hsΘ : Θ₂ ≤ s := hs.1
        have hsπ : s ≤ Real.pi := hs.2
        have hcos₁ : Real.cos Θ₁ ≤ Real.cos t :=
          Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [hΘ₂]) htΘ
        have hcos₂ : Real.cos s ≤ Real.cos Θ₂ :=
          Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Θ₂ from hΘ₂pos.le) hsπ hsΘ
        dsimp [gap]
        linarith)
    rw [htrace, ← hmass]
    simpa [gap] using hmassBound
  · have hdim : L + 1 - m = 0 := by omega
    have htrace :
        (SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re = 0 := by
      simp [Matrix.trace, hdim]
    rw [htrace]
    have hden : 0 < (Real.cos Θ₁ - Real.cos Θ₂) ^ 2 := sq_pos_of_pos hgap
    positivity


end SphereLib.Slepian.Internal.Zones.Coupling.Proof
