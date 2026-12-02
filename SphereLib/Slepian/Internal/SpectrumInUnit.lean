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
import SphereLib.Slepian.Internal.SpectrumInUnit.Defs
import SphereLib.Slepian.Internal.SpectrumInUnit.ShiftedPolyOrthog
import SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary
import SphereLib.Slepian.Internal.SpectrumInUnit.Ibp
import SphereLib.Slepian.Internal.SpectrumInUnit.TransferCoeff
import SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.SpectrumInUnit.Defs

/-! `SpectrumInUnit`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.SpectrumInUnit

theorem h0_shifted_poly_orthog : ∀ (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n),
    (∫ x in (0 : ℝ)..1, p.eval x * Polynomial.aeval x (Polynomial.shiftedLegendre n)) = 0 := SphereLib.Slepian.Internal.SpectrumInUnit.ShiftedPolyOrthog.main

theorem h0_weight_boundary : ∀ (m j : ℕ) (hj : j < m) (q : Polynomial ℝ),
    (Polynomial.derivative^[j] (h0Weight m * q)).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] (h0Weight m * q)).eval 1 = 0 := SphereLib.Slepian.Internal.SpectrumInUnit.WeightBoundary.main

theorem h0_ibp : ∀ (m : ℕ) (u v : Polynomial ℝ)
    (hv : ∀ j < m, (Polynomial.derivative^[j] v).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] v).eval 1 = 0),
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[m] u).eval x * v.eval x) =
      (-1 : ℝ) ^ m * ∫ x in (-1 : ℝ)..1, u.eval x * (Polynomial.derivative^[m] v).eval x := SphereLib.Slepian.Internal.SpectrumInUnit.Ibp.main

theorem h0_transfer_coeff : ∀ (m k : ℕ) (hm : m ≤ k) (p : Polynomial ℝ) (hp : p.natDegree ≤ k),
    (h0Transfer m p).coeff k = ((k + m).descFactorial (2 * m) : ℝ) * p.coeff k := SphereLib.Slepian.Internal.SpectrumInUnit.TransferCoeff.main

theorem h0_gram_quad : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (a b : ℝ) (c : ι → ℂ),
    RCLike.re (dotProduct (star c) (Matrix.mulVec (h0Gram f a b) c)) =
      ∫ x in a..b, ‖∑ i, c i * (f i x : ℂ)‖ ^ 2 := SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad.main

theorem h0_affine_integral (f : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, f x) = 2 * ∫ t in (0 : ℝ)..1, f (1 - 2 * t) := by
  have h := (intervalIntegral.mul_integral_comp_sub_mul
    (a := (0 : ℝ)) (b := 1) (f := f) (c := 2) (d := 1)).symm
  norm_num only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by norm_num] at h
  exact h

theorem h0_legendre_affine_eval (n : ℕ) (t : ℝ) :
    (SphereLib.Slepian.legendrePoly n).eval (1 - 2 * t) =
      Polynomial.aeval t (Polynomial.shiftedLegendre n) := by
  unfold SphereLib.Slepian.legendrePoly
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  have ht : 1 / 2 * (1 - (1 - 2 * t)) = t := by ring
  rw [ht, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

theorem h0_legendre_degree (n : ℕ) :
    (SphereLib.Slepian.legendrePoly n).natDegree ≤ n := by
  unfold SphereLib.Slepian.legendrePoly
  refine Polynomial.natDegree_comp_le.trans ?_
  have hb : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by compute_degree
  have hm : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_shiftedLegendre n)
  simpa only [mul_one] using Nat.mul_le_mul hm hb

theorem h0_ordinary_orthog (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (∫ x in (-1 : ℝ)..1, p.eval x * (SphereLib.Slepian.legendrePoly n).eval x) = 0 := by
  let q := p.comp (1 - Polynomial.C 2 * Polynomial.X)
  have hq : q.natDegree < n := by
    have hb : (1 - Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by compute_degree
    exact lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hb)) hp
  rw [h0_affine_integral]
  have h := h0_shifted_poly_orthog n q hq
  have he : (∫ t in (0 : ℝ)..1, p.eval (1 - 2 * t) *
        (SphereLib.Slepian.legendrePoly n).eval (1 - 2 * t)) =
      ∫ t in (0 : ℝ)..1, q.eval t * Polynomial.aeval t (Polynomial.shiftedLegendre n) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [h0_legendre_affine_eval]
    simp [q, Polynomial.eval_comp]
  rw [he, h, mul_zero]

theorem h0_ordinary_norm (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (SphereLib.Slepian.legendrePoly n).eval x ^ 2) = 2 / (2 * n + 1) := by
  rw [h0_affine_integral]
  simp only [h0_legendre_affine_eval, SphereLib.Legendre.integral_shiftedLegendre_sq]
  ring

theorem h0_transfer_degree (m k : ℕ) (hm : m ≤ k) (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    (h0Transfer m p).natDegree ≤ k := by
  have hw : (h0Weight m).natDegree ≤ 2 * m := by
    unfold h0Weight
    have hb : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by compute_degree
    exact Polynomial.natDegree_pow_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right m hb)
  have hd : (Polynomial.derivative^[m] p).natDegree ≤ k - m :=
    (Polynomial.natDegree_iterate_derivative p m).trans (Nat.sub_le_sub_right hp m)
  have hwd := Polynomial.natDegree_mul_le_of_le hw hd
  have hf := (Polynomial.natDegree_iterate_derivative (h0Weight m * Polynomial.derivative^[m] p) m).trans
    (Nat.sub_le_sub_right hwd m)
  unfold h0Transfer
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)

theorem h0_transfer_integral (m : ℕ) (p q : Polynomial ℝ) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * (Polynomial.derivative^[m] p).eval x *
      (Polynomial.derivative^[m] q).eval x) = ∫ x in (-1 : ℝ)..1, (h0Transfer m q).eval x * p.eval x := by
  have h := h0_ibp m p (h0Weight m * Polynomial.derivative^[m] q)
    (fun j hj => h0_weight_boundary m j hj _)
  rw [← intervalIntegral.integral_const_mul] at h
  simpa [h0Weight, h0Transfer, mul_assoc, mul_left_comm, mul_comm] using h

theorem h0_weighted_product (l k m : ℕ) (hm : m ≤ k) (hkl : k ≤ l) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly k)).eval x) =
      if l = k then ((k + m).factorial : ℝ) / (k - m).factorial * (2 / (2 * k + 1)) else 0 := by
  rw [h0_transfer_integral]
  let p := SphereLib.Slepian.legendrePoly k
  have hd := h0_transfer_degree m k hm p (h0_legendre_degree k)
  by_cases he : l = k
  · subst l
    let A : ℝ := (k + m).descFactorial (2 * m)
    let r := h0Transfer m p - Polynomial.C A * p
    have hrd : r.natDegree ≤ k := by
      simpa only [max_self] using Polynomial.natDegree_sub_le_of_le hd
        ((Polynomial.natDegree_C_mul_le A p).trans (h0_legendre_degree k))
    have hrc : r.coeff k = 0 := by
      simp [r, A, h0_transfer_coeff m k hm p (h0_legendre_degree k)]
    have hrz : (∫ x in (-1 : ℝ)..1, r.eval x * p.eval x) = 0 := by
      by_cases hz : r = 0
      · simp [hz]
      · refine h0_ordinary_orthog k r (lt_of_le_of_ne hrd ?_)
        intro heq
        exact (Polynomial.leadingCoeff_ne_zero.mpr hz) (by simpa [Polynomial.leadingCoeff, heq] using hrc)
    have hre (x : ℝ) : (h0Transfer m p).eval x * p.eval x = r.eval x * p.eval x + A * (p.eval x ^ 2) := by
      simp [r]
      ring
    change (∫ x in (-1 : ℝ)..1, (h0Transfer m p).eval x * p.eval x) = _
    have hi : (∫ x in (-1 : ℝ)..1, (h0Transfer m p).eval x * p.eval x) =
          ∫ x in (-1 : ℝ)..1, r.eval x * p.eval x + A * (p.eval x ^ 2) :=
      intervalIntegral.integral_congr (fun x _ => hre x)
    rw [hi, intervalIntegral.integral_add, hrz, zero_add, intervalIntegral.integral_const_mul]
    · change A * (∫ x in (-1 : ℝ)..1, (SphereLib.Slepian.legendrePoly k).eval x ^ 2) = _
      rw [h0_ordinary_norm]
      have hn := Nat.factorial_mul_descFactorial (show 2 * m ≤ k + m by omega)
      rw [show k + m - 2 * m = k - m by omega] at hn
      have hn' : ((k - m).factorial : ℝ) * A = (k + m).factorial := by
        dsimp [A]
        exact_mod_cast hn
      have hpos : (0 : ℝ) < ((k - m).factorial : ℝ) := by positivity
      have hA : A = ((k + m).factorial : ℝ) / ((k - m).factorial : ℝ) :=
        (eq_div_iff hpos.ne').mpr ((mul_comm A _).trans hn')
      rw [hA]
      simp
    · exact ((Polynomial.continuous r).mul (Polynomial.continuous p)).intervalIntegrable _ _
    · exact (continuous_const.mul ((Polynomial.continuous p).pow 2)).intervalIntegrable _ _
  · rw [ite_eq_right he]
    exact h0_ordinary_orthog l _ (hd.trans_lt (lt_of_le_of_ne hkl (Ne.symm he)))

theorem h0_assoc_continuous (l m : ℕ) : Continuous (SphereLib.Slepian.assocLegendreN l m) := by
  change Continuous (fun x : ℝ => h0Scale l m * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x)
  have hb : Continuous (fun x : ℝ => (1 - x ^ 2) ^ ((m : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
  exact (continuous_const.mul hb).mul (Polynomial.continuous _)

theorem h0_assoc_full_ordered (l k m : ℕ) (hm : m ≤ k) (hkl : k ≤ l) :
    (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN k m x) =
      if l = k then 1 else 0 := by
  have hp : (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN k m x) =
      ∫ x in (-1 : ℝ)..1, (h0Scale l m * h0Scale k m) * ((1 - x ^ 2) ^ m *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly k)).eval x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx' : 0 ≤ 1 - x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ x + 1 by linarith [hx.1])]
    have hw : (1 - x ^ 2) ^ ((m : ℝ) / 2) * (1 - x ^ 2) ^ ((m : ℝ) / 2) = (1 - x ^ 2) ^ m := by
      rw [← Real.rpow_add_of_nonneg hx' (by positivity) (by positivity),
        show (m : ℝ) / 2 + (m : ℝ) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
    change (h0Scale l m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * _) *
      (h0Scale k m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * _) = _
    rw [← hw]
    ring
  rw [hp, intervalIntegral.integral_const_mul, h0_weighted_product l k m hm hkl]
  split_ifs with he
  · subst l
    rw [← pow_two]
    unfold h0Scale
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · exact mul_zero _

theorem h0_assoc_full (l k m : ℕ) (hl : m ≤ l) (hk : m ≤ k) :
    (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN k m x) =
      if l = k then 1 else 0 := by
  rcases le_total k l with h | h
  · exact h0_assoc_full_ordered l k m hk h
  · have hcomm := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := 1) (fun x _ =>
        mul_comm (SphereLib.Slepian.assocLegendreN l m x) (SphereLib.Slepian.assocLegendreN k m x))
    rw [hcomm, h0_assoc_full_ordered k l m hl h]
    exact if_congr eq_comm rfl rfl

theorem main : ∀ Θ : ℝ, SphereLib.Slepian.SpectrumInUnit Θ := by
  intro Θ L m i
  let ι := Fin (L + 1 - m)
  let f : ι → ℝ → ℝ := fun j => SphereLib.Slepian.assocLegendreN (m + j.val) m
  have hf (j : ι) : Continuous (f j) := h0_assoc_continuous _ _
  have hG : h0Gram f (-1) 1 = (1 : Matrix ι ι ℂ) := by
    ext j k
    change ((∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN (m + j.val) m x *
        SphereLib.Slepian.assocLegendreN (m + k.val) m x : ℝ) : ℂ) = _
    rw [h0_assoc_full _ _ _ (by omega) (by omega), Matrix.one_apply]
    have h : m + j.val = m + k.val ↔ j = k :=
      ⟨fun hjk => Fin.ext (Nat.add_left_cancel hjk), fun hjk => by rw [hjk]⟩
    rw [if_congr h rfl rfl]
    split_ifs <;> simp
  let hA := SphereLib.Slepian.capBlock_isHermitian Θ L m
  let c : ι → ℂ := ⇑(hA.eigenvectorBasis i)
  let g : ℝ → ℝ := fun x => ‖∑ j, c j * (f j x : ℂ)‖ ^ 2
  have hcap : hA.eigenvalues i = ∫ x in Real.cos Θ..1, g x := by
    rw [hA.eigenvalues_eq]
    exact h0_gram_quad f hf _ _ c
  have hfull : (∫ x in (-1 : ℝ)..1, g x) = 1 := by
    rw [← h0_gram_quad f hf (-1) 1 c, hG, Matrix.one_mulVec]
    rw [dotProduct_comm]
    change RCLike.re (dotProduct (hA.eigenvectorBasis i).ofLp (star (hA.eigenvectorBasis i).ofLp)) = 1
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    change RCLike.re (inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)) = 1
    rw [inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hg : Continuous g := by unfold g; fun_prop
  have hleft : 0 ≤ ∫ x in (-1 : ℝ)..Real.cos Θ, g x :=
    intervalIntegral.integral_nonneg (Real.neg_one_le_cos Θ) (fun x _ => sq_nonneg _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable (-1) (Real.cos Θ)) (hg.intervalIntegrable (Real.cos Θ) 1)
  change 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1
  rw [hcap]
  refine ⟨intervalIntegral.integral_nonneg (Real.cos_le_one Θ) (fun x _ => sq_nonneg _), ?_⟩
  linarith


end SphereLib.Slepian.Internal.SpectrumInUnit
