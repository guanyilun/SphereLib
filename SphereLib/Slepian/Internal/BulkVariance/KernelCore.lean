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

/-! The proof of `BulkVariance.KernelCore`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelCore

lemma t3u_diff_local (l m : ℕ) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t := by
  have hsin : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)
  have hbase : 1 - Real.cos t ^ 2 ≠ 0 := by
    have hsq := Real.sin_sq_add_cos_sq t
    intro hz
    have hsin2 : Real.sin t ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have heq : Real.sin t ^ 2 = 0 := by nlinarith
    exact hsin2 heq
  have hroot : DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (Real.sin x)) t :=
    (Real.differentiableAt_sin).sqrt hsin
  have hbaseD : DifferentiableAt ℝ (fun x : ℝ => 1 - Real.cos x ^ 2) t := by fun_prop
  have hp : DifferentiableAt ℝ
      (fun x : ℝ => (1 - Real.cos x ^ 2) ^ ((m : ℝ) / 2)) t := by
    have h := (Real.differentiableAt_rpow_const_of_ne ((m : ℝ) / 2) hbase).comp t hbaseD
    convert h using 1 <;> funext x <;> rfl
  have hpoly : DifferentiableAt ℝ
      (fun x : ℝ => (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos x)) t := by
    fun_prop
  have hconst : DifferentiableAt ℝ
      (fun _ : ℝ => Real.sqrt (((2 * (l : ℝ) + 1) / 2) * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))) t :=
    differentiableAt_const _
  have hprod := hroot.mul ((hconst.mul hp).mul hpoly)
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3u SphereLib.Slepian.assocLegendreN
  exact hprod

lemma t3u_lipschitz_j (Θ δ d B : ℝ)
    (hg : SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d)
    (hw : SphereLib.Slepian.Internal.BulkVariance.Defs.t3wkb Θ δ d B)
    (L m l : ℕ) (hbulk : SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m)
    (hl : l = L ∨ l = L + 1) {x y : ℝ}
    (hx : x ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d)
    (hy : y ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d)
    (hxy : x < y) :
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m y -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m x| ≤
        B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l * (y - x) := by
  rcases hg with ⟨hd, htheta, hpi, hsin⟩
  have hcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Set.Icc x y) := by
    intro z hz
    have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
      change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d at hx
      change Θ - d ≤ y ∧ y ≤ Real.pi / 2 + d at hy
      exact ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d at hzJ
    have hz0 : 0 < z := htheta.trans_le hzJ.1
    have hzpi : z < Real.pi := hzJ.2.trans_lt hpi
    exact (t3u_diff_local l m hz0 hzpi).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Set.Ioo x y) := by
    intro z hz
    have hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
      change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d at hx
      change Θ - d ≤ y ∧ y ≤ Real.pi / 2 + d at hy
      exact ⟨hx.1.trans (le_of_lt hz.1), (le_of_lt hz.2).trans hy.2⟩
    change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d at hzJ
    have hz0 : 0 < z := htheta.trans_le hzJ.1
    have hzpi : z < Real.pi := hzJ.2.trans_lt hpi
    exact (t3u_diff_local l m hz0 hzpi).differentiableWithinAt
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope
    (f := SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) hxy hcont hdiff
  have hcJ : c ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ c ∧ c ≤ Real.pi / 2 + d
    change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d at hx
    change Θ - d ≤ y ∧ y ≤ Real.pi / 2 + d at hy
    exact ⟨hx.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hy.2⟩
  obtain ⟨_, _, hder⟩ := hw L m l hbulk hl c hcJ
  have hgap : 0 < y - x := sub_pos.mpr hxy
  have heq' : SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m y -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m x =
      deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) c * (y - x) := by
    rw [heq]
    field_simp
  calc
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m y -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m x| =
      |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) c * (y - x)| := by rw [heq']
    _ = |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) c| * (y - x) := by
      rw [abs_mul, abs_of_pos hgap]
    _ ≤ (B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l) * (y - x) :=
      mul_le_mul_of_nonneg_right hder (le_of_lt hgap)

lemma t3a_abs_le_one (L m : ℕ) (hm : m ≤ L) :
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m| ≤ 1 := by
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3a
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hmR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm
  have hden : 0 < (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 3) := by positivity
  apply (div_le_one hden).2
  nlinarith

lemma t3cos_gap_j (Θ δ d : ℝ)
    (hg : SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d)
    {t s : ℝ} (ht : t ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d)
    (hs : s ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) (hts : t < s) :
    (1 - δ / 2) * Real.sin Θ * (s - t) ≤ Real.cos t - Real.cos s := by
  rcases hg with ⟨hd, htheta, hpi, hsin⟩
  have hcont : ContinuousOn Real.cos (Set.Icc t s) := Real.continuous_cos.continuousOn
  have hdiff : DifferentiableOn ℝ Real.cos (Set.Ioo t s) := by
    intro x hx
    exact Real.differentiableAt_cos.differentiableWithinAt
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope (f := Real.cos) hts hcont hdiff
  have hcJ : c ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ c ∧ c ≤ Real.pi / 2 + d
    change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
    change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d at hs
    exact ⟨ht.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hs.2⟩
  have hsc := hsin c hcJ
  have hgap : 0 < s - t := sub_pos.mpr hts
  have heq' : Real.cos t - Real.cos s = Real.sin c * (s - t) := by
    rw [Real.deriv_cos] at heq
    field_simp at heq ⊢
    nlinarith [heq]
  rw [heq']
  exact mul_le_mul_of_nonneg_right hsc (le_of_lt hgap)

lemma t3K_bound_offdiag (hcd : SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd)
    (Θ δ d B : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg : SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d)
    (hw : SphereLib.Slepian.Internal.BulkVariance.Defs.t3wkb Θ δ d B) (hB : 0 < B)
    (L m : ℕ) (hbulk : SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m)
    {t s : ℝ} (ht : t ∈ Set.Icc (Θ - d) Θ)
    (hs : s ∈ Set.Icc Θ (Θ + d)) (hts : t < s) :
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤
      (5 * B ^ 2 / ((1 - δ / 2) * Real.sin Θ)) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
  have hthetaPi : Θ < Real.pi := by linarith [Real.pi_pos, hΘpi]
  have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hthetaPi
  have hfac : 0 < 1 - δ / 2 := by linarith
  have hcpos : 0 < (1 - δ / 2) * Real.sin Θ := mul_pos hfac hsinΘ
  have hg₀ := hg
  rcases hg with ⟨hd, hleft, hright, hgoodSin⟩
  have htJ : t ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d
    exact ⟨ht.1, ht.2.trans (by linarith)⟩
  have hsJ : s ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d
    exact ⟨by linarith [hs.1], by linarith [hs.2, hΘpi]⟩
  have ht01 : t ∈ Set.Icc (0 : ℝ) Real.pi := by
    exact ⟨le_of_lt (hleft.trans_le htJ.1), le_of_lt (htJ.2.trans_lt hright)⟩
  have hs01 : s ∈ Set.Icc (0 : ℝ) Real.pi := by
    exact ⟨le_of_lt (hleft.trans_le hsJ.1), le_of_lt (hsJ.2.trans_lt hright)⟩
  have hbulk' : (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) := by
    simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk] using hbulk
  have hsinΘ0 : 0 ≤ Real.sin Θ := le_of_lt hsinΘ
  have hcoef : (1 - δ) * Real.sin Θ ≤ 1 := by
    calc
      (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ := by
        exact mul_le_mul_of_nonneg_right (by linarith) hsinΘ0
      _ ≤ 1 := by nlinarith [Real.sin_le_one Θ]
  have hmR : (m : ℝ) ≤ (L : ℝ) := by
    calc
      (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) := hbulk'
      _ ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg L)
      _ = (L : ℝ) := by ring
  have hmL : m ≤ L := by exact_mod_cast hmR
  have hkLpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hkA : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) ≤
      3 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    push_cast
    nlinarith
  have hgap : 0 < s - t := sub_pos.mpr hts
  have hkApos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hLipA₀ := t3u_lipschitz_j Θ δ d B hg₀ hw L m (L + 1) hbulk (Or.inr rfl) htJ hsJ hts
  have hLipA :
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤
          B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) * (s - t) := by
    simpa only [abs_sub_comm] using hLipA₀
  have hLipV₀ := t3u_lipschitz_j Θ δ d B hg₀ hw L m L hbulk (Or.inl rfl) htJ hsJ hts
  have hLipV :
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| ≤
          B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    simpa only [abs_sub_comm] using hLipV₀
  obtain ⟨_, hvalV, _⟩ := hw L m L hbulk (Or.inl rfl) s hsJ
  obtain ⟨_, hvalA, _⟩ := hw L m (L + 1) hbulk (Or.inr rfl) s hsJ
  have htermA :
      |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| ≤
          3 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    rw [abs_mul]
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| *
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| ≤
            (B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) * (s - t)) *
              |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| :=
          mul_le_mul_of_nonneg_right hLipA (abs_nonneg _)
      _ ≤ (B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) * (s - t)) * B :=
          mul_le_mul_of_nonneg_left hvalV (mul_nonneg (mul_nonneg (le_of_lt hB) (le_of_lt hkApos)) (le_of_lt hgap))
      _ = B ^ 2 * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) * (s - t)) := by ring
      _ ≤ B ^ 2 * (3 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkA (le_of_lt hgap)) (sq_nonneg B)
      _ = 3 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by ring
  have htermV :
      |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤
          B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    rw [abs_mul]
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| *
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤
            (B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t)) *
              |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| :=
          mul_le_mul_of_nonneg_right hLipV (abs_nonneg _)
      _ ≤ (B * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t)) * B :=
          mul_le_mul_of_nonneg_left hvalA (mul_nonneg (mul_nonneg (le_of_lt hB) (le_of_lt hkLpos)) (le_of_lt hgap))
      _ = B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by ring
  have hDform :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s =
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s) *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s) *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s := by ring
  have hD :
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤
        4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    rw [hDform]
    calc
      _ ≤ |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s) *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| +
          |(SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s) *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| := abs_sub _ _
      _ ≤ 3 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) +
          B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := add_le_add htermA htermV
      _ = 4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by ring
  have hden :
      (1 - δ / 2) * Real.sin Θ * (s - t) ≤ Real.cos t - Real.cos s :=
    t3cos_gap_j Θ δ d hg₀ htJ hsJ hts
  have hdenpos : 0 < Real.cos t - Real.cos s :=
    lt_of_lt_of_le (mul_pos hcpos hgap) hden
  have hcd' := hcd L m hmL t ht01 s hs01
  have hnum :
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m *
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)| ≤
        4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    rw [abs_mul]
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m| *
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤
          1 * |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| :=
        mul_le_mul_of_nonneg_right (t3a_abs_le_one L m hmL) (abs_nonneg _)
      _ ≤ 4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by simpa using hD
  have hEqAbs : (Real.cos t - Real.cos s) *
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| =
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m *
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)| := by
    have habs := congrArg abs hcd'
    rw [abs_mul, abs_of_pos hdenpos] at habs
    exact habs
  have hprod :
      (1 - δ / 2) * Real.sin Θ * (s - t) *
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤
      4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := by
    calc
      _ ≤ (Real.cos t - Real.cos s) *
            |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| :=
        mul_le_mul_of_nonneg_right hden (abs_nonneg _)
      _ = |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)| := hEqAbs
      _ ≤ 4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * (s - t) := hnum
  have hcancel :
      (1 - δ / 2) * Real.sin Θ *
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤
      4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    have hmul :
        ((1 - δ / 2) * Real.sin Θ *
            |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s|) * (s - t) ≤
          (4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) * (s - t) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hprod
    exact le_of_mul_le_mul_right hmul hgap
  have hdiv :
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤
        (5 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) /
          ((1 - δ / 2) * Real.sin Θ) :=
    (le_div_iff₀ hcpos).2 (by
      have hcancel_comm :
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| * ((1 - δ / 2) * Real.sin Θ) ≤
            4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
        simpa [mul_comm] using hcancel
      calc
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| * ((1 - δ / 2) * Real.sin Θ) ≤
          4 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := hcancel_comm
        _ ≤ 5 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
          have hp : 0 ≤ B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L :=
            mul_nonneg (sq_nonneg B) (le_of_lt hkLpos)
          nlinarith)
  calc
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤
      (5 * B ^ 2 * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) /
        ((1 - δ / 2) * Real.sin Θ) := hdiv
    _ = (5 * B ^ 2 / ((1 - δ / 2) * Real.sin Θ)) *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
      field_simp [hcpos.ne']

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3Kcont →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    0 < δ → δ < 1 → SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
    (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3wkb Θ δ d B) →
    ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3core Θ δ d B := by
  intro hcd hkcont Θ δ d hΘ hΘpi hδ hδ1 hgood hwex
  obtain ⟨B, hB, hw⟩ := hwex
  let c₀ : ℝ := (1 - δ / 2) * Real.sin Θ
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    have hthetaPi : Θ < Real.pi := by linarith [Real.pi_pos, hΘpi]
    have hsintheta : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hthetaPi
    have hfactor : 0 < 1 - δ / 2 := by linarith
    exact mul_pos hfactor hsintheta
  let C : ℝ := 5 * B ^ 2 / c₀
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hB)) hc₀
  refine ⟨C, hC, ?_⟩
  intro L m hbulk t ht s hs
  have htsle : t ≤ s := ht.2.trans hs.1
  by_cases hts : t < s
  · have h := t3K_bound_offdiag hcd Θ δ d B hΘ hΘpi hδ hδ1 hgood hw hB L m hbulk ht hs hts
    change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤ C *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
    simpa [C, c₀] using h
  · have htsEq : t = s := le_antisymm htsle (le_of_not_gt hts)
    subst s
    have htTheta : t = Θ := le_antisymm ht.2 hs.1
    subst t
    let S : Set ℝ := {x : ℝ |
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m x Θ| ≤
        C * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L}
    have hline : Continuous (fun x : ℝ =>
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m x Θ) := by
      change Continuous ((Function.uncurry (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m)) ∘
        (fun x : ℝ => (x, Θ)))
      exact (hkcont L m).comp (continuous_id.prodMk continuous_const)
    have habsline : Continuous (fun x : ℝ =>
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m x Θ|) := hline.abs
    have hclosed : IsClosed S := by
      dsimp [S]
      exact isClosed_le habsline continuous_const
    have hsubset : Set.Ioo (Θ - d) Θ ⊆ S := by
      intro x hx
      have htx : x ∈ Set.Icc (Θ - d) Θ :=
        ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hsΘ : Θ ∈ Set.Icc Θ (Θ + d) :=
        ⟨le_rfl, by rcases hgood with ⟨hd, _, _, _⟩; linarith⟩
      have hbound := t3K_bound_offdiag hcd Θ δ d B hΘ hΘpi hδ hδ1 hgood hw hB
        L m hbulk htx hsΘ hx.2
      change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m x Θ| ≤
        C * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
      simpa [C, c₀] using hbound
    have hleftpos : 0 < d := by rcases hgood with ⟨hd, _, _, _⟩; exact hd
    have hne : Θ - d ≠ Θ := by linarith
    have hThetaClosure : Θ ∈ closure (Set.Ioo (Θ - d) Θ) := by
      rw [closure_Ioo hne]
      exact ⟨by linarith, le_rfl⟩
    have hThetaS : Θ ∈ S := (hclosed.closure_subset_iff).2 hsubset hThetaClosure
    change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m Θ Θ| ≤
      C * SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
    exact hThetaS


end SphereLib.Slepian.Internal.BulkVariance.KernelCore
