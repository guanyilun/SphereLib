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

/-! The proof of `TotalVariance.Far`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Far

theorem t2Area_bounds (c r : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r ∧
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r ≤ 2 * Real.pi := by
  let g : ℝ → ℝ := fun x =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)
  have hlen : 0 ≤ 2 * Real.pi := by positivity
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    dsimp [g]
    apply intervalIntegral.integral_nonneg_of_forall hlen
    intro φ
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut
    split_ifs <;> norm_num
  have hg_le : ∀ x, g x ≤ 2 * Real.pi := by
    intro x
    dsimp [g]
    have hdot : Continuous (fun φ : ℝ =>
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ) := by
      fun_prop [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot]
    have hfinite : MeasureTheory.volume (Set.uIoc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
      rw [Set.uIoc_of_le hlen, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hi : IntervalIntegrable
        (fun φ : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ))
        MeasureTheory.volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff]
      refine MeasureTheory.IntegrableOn.of_bound hfinite ?_ 1 ?_
      · have hm : Measurable (fun φ : ℝ =>
            if SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ < c then (1 : ℝ) else 0) := by
          exact Measurable.ite (measurableSet_lt hdot.measurable measurable_const)
            measurable_const measurable_const
        change MeasureTheory.AEStronglyMeasurable
          (fun φ : ℝ => if SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ < c then (1 : ℝ) else 0)
          (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi)))
        exact hm.aestronglyMeasurable
      · filter_upwards [] with φ
        simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut]
        split_ifs <;> norm_num
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono hlen hi hconst
      (show (fun φ : ℝ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut c
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ)) ≤ fun _ => (1 : ℝ) from
        fun φ => by simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut]; split_ifs <;> norm_num)
    simpa using hmono
  have houter_nonneg : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    apply intervalIntegral.integral_nonneg_of_forall hlen
    intro φ
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Cut
    split_ifs <;> norm_num
  have houter_le : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area c r ≤ 2 * Real.pi := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Area
    change (∫ x in c..1, g x) ≤ 2 * Real.pi
    by_cases ho : IntervalIntegrable g MeasureTheory.volume c 1
    · have hconst : IntervalIntegrable (fun _ : ℝ => (2 * Real.pi : ℝ)) MeasureTheory.volume c 1 := intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono (show c ≤ 1 by linarith) ho hconst
        (show g ≤ fun _ => (2 * Real.pi : ℝ) from hg_le)
      rw [intervalIntegral.integral_const] at hmono
      have hmul : (1 - c) * (2 * Real.pi) ≤ 1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmono' : (∫ x in c..1, g x) ≤ (1 - c) * (2 * Real.pi) := by simpa using hmono
      linarith
    · rw [intervalIntegral.integral_undef ho]
      positivity
  exact ⟨houter_nonneg, houter_le⟩

lemma t2_poly_cos_subst (p : Polynomial ℝ) (a : ℝ) :
    (∫ r in a..Real.pi, (p.eval (Real.cos r)) ^ 2 * Real.sin r) =
      ∫ x in (-1 : ℝ)..Real.cos a, (p.eval x) ^ 2 := by
  have hF : Continuous (fun x : ℝ => (p.eval x) ^ 2) := by
    exact (Polynomial.continuous p).pow 2
  have hderiv : ∀ x ∈ Set.uIcc Real.pi a, HasDerivAt Real.cos (-Real.sin x) x := by
    intro x hx
    simpa using Real.hasDerivAt_cos x
  have hcont : ContinuousOn (fun x : ℝ => -Real.sin x) (Set.uIcc Real.pi a) :=
    Real.continuous_sin.neg.continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := Real.pi) (b := a)
    (f := Real.cos) (f' := fun x => -Real.sin x)
    (g := fun x : ℝ => (p.eval x) ^ 2) hderiv hcont hF
  calc
    (∫ r in a..Real.pi, (p.eval (Real.cos r)) ^ 2 * Real.sin r) =
        - ∫ r in Real.pi..a, (p.eval (Real.cos r)) ^ 2 * Real.sin r := by
          rw [intervalIntegral.integral_symm]
    _ = ∫ r in Real.pi..a, (p.eval (Real.cos r)) ^ 2 * (-Real.sin r) := by
          rw [← intervalIntegral.integral_neg]
          congr 1
          funext r
          ring
    _ = ∫ x in (-1 : ℝ)..Real.cos a, (p.eval x) ^ 2 := by
          simpa [Real.cos_pi] using hsub

lemma t2_sq_diff_bound {q N p p' d δ : ℝ} (hrel : d * q = N * (p - p'))
    (hN : 0 ≤ N) (hδ : 0 < δ) (hd : δ ≤ d) :
    q ^ 2 ≤ 2 * N ^ 2 / δ ^ 2 * (p ^ 2 + p' ^ 2) := by
  have hdpos : 0 < d := lt_of_lt_of_le hδ hd
  have hq : q = N * (p - p') / d := by
    apply (eq_div_iff hdpos.ne').2
    nlinarith
  have hrec : d⁻¹ ≤ δ⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hδ hd
  have habs : |q| ≤ N * |p - p'| / δ := by
    calc
      |q| = N * |p - p'| / d := by
        rw [hq, abs_div, abs_mul, abs_of_nonneg hN, abs_of_pos hdpos]
      _ = N * |p - p'| * d⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ N * |p - p'| * δ⁻¹ := by
        exact mul_le_mul_of_nonneg_left hrec (mul_nonneg hN (abs_nonneg _))
      _ = N * |p - p'| / δ := by rw [div_eq_mul_inv]
  have hq2 : q ^ 2 ≤ (N * |p - p'| / δ) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg q)
        (div_nonneg (mul_nonneg hN (abs_nonneg _)) hδ.le)).2 habs
  have hdiff : |p - p'| ^ 2 ≤ 2 * (p ^ 2 + p' ^ 2) := by
    rw [sq_abs]
    nlinarith [sq_nonneg (p + p')]
  calc
    q ^ 2 ≤ (N * |p - p'| / δ) ^ 2 := hq2
    _ = N ^ 2 / δ ^ 2 * |p - p'| ^ 2 := by
      field_simp [ne_of_gt hδ] <;> ring
    _ ≤ N ^ 2 / δ ^ 2 * (2 * (p ^ 2 + p' ^ 2)) :=
      mul_le_mul_of_nonneg_left hdiff (div_nonneg (sq_nonneg N) (sq_nonneg δ))
    _ = 2 * N ^ 2 / δ ^ 2 * (p ^ 2 + p' ^ 2) := by ring

lemma t2_far_pointwise (Θ a r : ℝ) (L : ℕ)
    (hΘ : Real.cos Θ ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (har : a ≤ r) (hrπ : r ≤ Real.pi)
    (hcd : ∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x =
        t2N L * ((t2P L).eval x - (t2P (L+1)).eval x)) :
    |t2Power Θ L r| ≤ 2 * t2N L ^ 2 / (1 - Real.cos a) ^ 2 *
      (((t2P L).eval (Real.cos r)) ^ 2 + ((t2P (L+1)).eval (Real.cos r)) ^ 2) * Real.sin r := by
  have ha0 : 0 ≤ a := le_of_lt ha.1
  have hapi : a ≤ Real.pi := by linarith [ha.2, Real.pi_gt_three]
  have hcos_a : Real.cos a < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := a) (by norm_num) hapi ha.1
    simpa using h
  have hδ : 0 < 1 - Real.cos a := by linarith
  have hcosr : Real.cos r ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0 hrπ har
  have hden : 1 - Real.cos a ≤ 1 - Real.cos r := by linarith
  have hsin : 0 ≤ Real.sin r := by
    apply Real.sin_nonneg_of_mem_Icc
    exact ⟨by linarith, hrπ⟩
  have harea := t2Area_bounds (Real.cos Θ) r hΘ.1 hΘ.2
  have hareaAbs : |t2Area (Real.cos Θ) r| ≤ 2 * Real.pi := by
    rw [abs_of_nonneg harea.1]
    exact harea.2
  have hweight : |t2Weight (Real.cos Θ) r| ≤ Real.sin r := by
    unfold t2Weight
    rw [abs_div, abs_mul, abs_of_nonneg hsin,
      abs_of_pos (show 0 < 8 * Real.pi by positivity)]
    apply (div_le_iff₀ (show 0 < 8 * Real.pi by positivity)).2
    calc
      |t2Area (Real.cos Θ) r| * Real.sin r ≤ (2 * Real.pi) * Real.sin r :=
        mul_le_mul_of_nonneg_right hareaAbs hsin
      _ ≤ (8 * Real.pi) * Real.sin r :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) hsin
      _ = Real.sin r * (8 * Real.pi) := by ring
  have hN : 0 ≤ t2N L := by
    unfold t2N
    positivity
  have hq := t2_sq_diff_bound
    (q := (t2Q L).eval (Real.cos r)) (N := t2N L)
    (p := (t2P L).eval (Real.cos r)) (p' := (t2P (L+1)).eval (Real.cos r))
    (d := 1 - Real.cos r) (δ := 1 - Real.cos a)
    (by simpa using hcd L (Real.cos r)) hN hδ hden
  calc
    |t2Power Θ L r| = |t2Weight (Real.cos Θ) r| * ((t2Q L).eval (Real.cos r)) ^ 2 := by
      rw [t2Power, t2Kernel, abs_mul]
      rw [abs_of_nonneg (sq_nonneg ((t2Q L).eval (Real.cos r)))]
    _ ≤ Real.sin r * ((t2Q L).eval (Real.cos r)) ^ 2 :=
      mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ ≤ Real.sin r * (2 * t2N L ^ 2 / (1 - Real.cos a) ^ 2 *
          (((t2P L).eval (Real.cos r)) ^ 2 + ((t2P (L+1)).eval (Real.cos r)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hq hsin
    _ = 2 * t2N L ^ 2 / (1 - Real.cos a) ^ 2 *
          (((t2P L).eval (Real.cos r)) ^ 2 + ((t2P (L+1)).eval (Real.cos r)) ^ 2) * Real.sin r := by ring

theorem main : ∀ (Θ a : ℝ), Real.cos Θ ∈ Set.Icc (0 : ℝ) 1 → a ∈ Set.Ioc (0 : ℝ) 1 →
      (∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x =
        t2N L * ((t2P L).eval x - (t2P (L+1)).eval x)) →
      (∀ l : ℕ, (∫ x in (-1 : ℝ)..1, (t2P l).eval x ^ 2) = 2 / (2 * (l : ℝ) + 1)) →
      ∃ C > 0, ∀ L : ℕ, |∫ r in a..Real.pi, t2Power Θ L r| ≤ C * t2N L := by
  intro Θ a hΘ ha hcd hnorm
  have ha0 : 0 ≤ a := le_of_lt ha.1
  have hapi : a ≤ Real.pi := by linarith [ha.2, Real.pi_gt_three]
  have hcos_a : Real.cos a < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := a) (by norm_num) hapi ha.1
    simpa using h
  have hδ : 0 < 1 - Real.cos a := by linarith
  refine ⟨8 / (1 - Real.cos a) ^ 2, by positivity, ?_⟩
  intro L
  let P1 : Polynomial ℝ := t2P L
  let P2 : Polynomial ℝ := t2P (L + 1)
  let K : ℝ := 2 * t2N L ^ 2 / (1 - Real.cos a) ^ 2
  let S : ℝ → ℝ := fun r => (P1.eval (Real.cos r)) ^ 2 + (P2.eval (Real.cos r)) ^ 2
  let G : ℝ → ℝ := fun r => K * (S r * Real.sin r)
  have hP1c : Continuous (fun r : ℝ => P1.eval (Real.cos r)) := by
    exact (Polynomial.continuous P1).comp Real.continuous_cos
  have hP2c : Continuous (fun r : ℝ => P2.eval (Real.cos r)) := by
    exact (Polynomial.continuous P2).comp Real.continuous_cos
  have hSc : Continuous S := by
    dsimp [S]
    exact (hP1c.pow 2).add (hP2c.pow 2)
  have hGc : Continuous G := by
    dsimp [G]
    exact continuous_const.mul (hSc.mul Real.continuous_sin)
  have hGi : IntervalIntegrable G MeasureTheory.volume a Real.pi := hGc.intervalIntegrable a Real.pi
  have hpoint : ∀ r ∈ Set.Icc a Real.pi, |t2Power Θ L r| ≤ G r := by
    intro r hr
    have h := t2_far_pointwise Θ a r L hΘ ha hr.1 hr.2 hcd
    simpa [G, S, K, P1, P2, mul_assoc] using h
  let A : ℝ → ℝ := fun r => (P1.eval (Real.cos r)) ^ 2 * Real.sin r
  let B : ℝ → ℝ := fun r => (P2.eval (Real.cos r)) ^ 2 * Real.sin r
  have hAc : Continuous A := by
    dsimp [A]
    exact (hP1c.pow 2).mul Real.continuous_sin
  have hBc : Continuous B := by
    dsimp [B]
    exact (hP2c.pow 2).mul Real.continuous_sin
  have hdecomp : (fun r : ℝ => S r * Real.sin r) = fun r => A r + B r := by
    funext r
    simp [S, A, B]
    ring
  have hsubsum : (∫ r in a..Real.pi, S r * Real.sin r) =
      (∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
        (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2) := by
    calc
      (∫ r in a..Real.pi, S r * Real.sin r) =
          ∫ r in a..Real.pi, A r + B r := by
            exact congrArg (fun f : ℝ → ℝ => ∫ r in a..Real.pi, f r) hdecomp
      _ = (∫ r in a..Real.pi, A r) + (∫ r in a..Real.pi, B r) :=
            intervalIntegral.integral_add (hAc.intervalIntegrable a Real.pi) (hBc.intervalIntegrable a Real.pi)
      _ = (∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
            (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2) := by
            dsimp [A, B]
            rw [t2_poly_cos_subst, t2_poly_cos_subst]
  have hP1fullc : Continuous (fun x : ℝ => (P1.eval x) ^ 2) :=
    (Polynomial.continuous P1).pow 2
  have hP2fullc : Continuous (fun x : ℝ => (P2.eval x) ^ 2) :=
    (Polynomial.continuous P2).pow 2
  have hP1fulli : IntervalIntegrable (fun x : ℝ => (P1.eval x) ^ 2) MeasureTheory.volume (-1) 1 :=
    hP1fullc.intervalIntegrable (-1) 1
  have hP2fulli : IntervalIntegrable (fun x : ℝ => (P2.eval x) ^ 2) MeasureTheory.volume (-1) 1 :=
    hP2fullc.intervalIntegrable (-1) 1
  have hsub1 : (∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) ≤
      ∫ x in (-1 : ℝ)..1, (P1.eval x) ^ 2 := by
    exact intervalIntegral.integral_mono_interval le_rfl (Real.neg_one_le_cos a) (Real.cos_le_one a)
      (MeasureTheory.ae_of_all _ (fun x => sq_nonneg (P1.eval x))) hP1fulli
  have hsub2 : (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2) ≤
      ∫ x in (-1 : ℝ)..1, (P2.eval x) ^ 2 := by
    exact intervalIntegral.integral_mono_interval le_rfl (Real.neg_one_le_cos a) (Real.cos_le_one a)
      (MeasureTheory.ae_of_all _ (fun x => sq_nonneg (P2.eval x))) hP2fulli
  have hNpos : 0 < t2N L := by
    unfold t2N
    positivity
  have hden1 : t2N L ≤ 2 * (L : ℝ) + 1 := by
    unfold t2N
    have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg' L
    have hmul : (L : ℝ) ≤ 2 * (L : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hL
      simpa only [one_mul] using h
    simpa [add_comm] using add_le_add_right hmul 1
  have hratio1 : 2 / (2 * (L : ℝ) + 1) ≤ 2 / t2N L := by
    rw [div_le_div_iff₀ (a := (2 : ℝ)) (b := 2 * (L : ℝ) + 1)
      (c := (2 : ℝ)) (d := t2N L) (by positivity) hNpos]
    gcongr
  have hden2 : t2N L ≤ 2 * ((L + 1 : ℕ) : ℝ) + 1 := by
    exact hden1.trans (calc
      2 * (L : ℝ) + 1 ≤ 2 * (L : ℝ) + 1 + 2 :=
        le_add_of_nonneg_right (by norm_num)
      _ = 2 * ((L + 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        ring)
  have hratio2 : 2 / (2 * ((L + 1 : ℕ) : ℝ) + 1) ≤ 2 / t2N L := by
    rw [div_le_div_iff₀ (a := (2 : ℝ)) (b := 2 * ((L + 1 : ℕ) : ℝ) + 1)
      (c := (2 : ℝ)) (d := t2N L) (by positivity) hNpos]
    gcongr
  have hnormsum :
      (∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
        (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2) ≤ 4 / t2N L := by
    calc
      _ ≤ (∫ x in (-1 : ℝ)..1, (P1.eval x) ^ 2) +
            (∫ x in (-1 : ℝ)..1, (P2.eval x) ^ 2) := add_le_add hsub1 hsub2
      _ = 2 / (2 * (L : ℝ) + 1) + 2 / (2 * ((L + 1 : ℕ) : ℝ) + 1) := by
            rw [hnorm L, hnorm (L + 1)]
      _ ≤ 2 / t2N L + 2 / t2N L := add_le_add hratio1 hratio2
      _ = 4 / t2N L := by ring
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hGint : (∫ r in a..Real.pi, G r) = K *
      ((∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
        (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2)) := by
    calc
      (∫ r in a..Real.pi, G r) = K * (∫ r in a..Real.pi, S r * Real.sin r) := by
        simpa [G] using (intervalIntegral.integral_const_mul K (fun r : ℝ => S r * Real.sin r))
      _ = K * ((∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
            (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2)) := by rw [hsubsum]
  have hGbound : (∫ r in a..Real.pi, G r) ≤ 8 / (1 - Real.cos a) ^ 2 * t2N L := by
    rw [hGint]
    calc
      K * ((∫ x in (-1 : ℝ)..Real.cos a, (P1.eval x) ^ 2) +
          (∫ x in (-1 : ℝ)..Real.cos a, (P2.eval x) ^ 2)) ≤ K * (4 / t2N L) :=
        mul_le_mul_of_nonneg_left hnormsum hK
      _ = 8 / (1 - Real.cos a) ^ 2 * t2N L := by
        dsimp [K]
        field_simp [ne_of_gt hδ, ne_of_gt hNpos] <;> ring
  by_cases hfi : IntervalIntegrable (fun r : ℝ => t2Power Θ L r) MeasureTheory.volume a Real.pi
  · have hupper := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hfi hGi
      (fun r hr => (abs_le.mp (hpoint r hr)).2)
    have hlower := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hfi.neg hGi
      (fun r hr => by
        rcases abs_le.mp (hpoint r hr) with ⟨hlo, hhi⟩
        change -t2Power Θ L r ≤ G r
        linarith)
    change (∫ r in a..Real.pi, -t2Power Θ L r) ≤ ∫ r in a..Real.pi, G r at hlower
    rw [intervalIntegral.integral_neg] at hlower
    have hAbs : |∫ r in a..Real.pi, t2Power Θ L r| ≤ ∫ r in a..Real.pi, G r := by
      apply abs_le.mpr
      constructor
      · linarith
      · exact hupper
    exact hAbs.trans hGbound
  · simpa [intervalIntegral.integral_undef hfi] using
      (show 0 ≤ 8 / (1 - Real.cos a) ^ 2 * t2N L by positivity)


end SphereLib.Slepian.Internal.TotalVariance.Far
