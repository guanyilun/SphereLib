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

/-! The proof of `TotalVariance.BandCoefs`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.BandCoefs

lemma t2P_natDegree_le (l : ℕ) :
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).natDegree ≤ l := by
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2P SphereLib.Slepian.legendrePoly
  refine Polynomial.natDegree_comp_le.trans ?_
  have hb : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by
    compute_degree
  have hm : ((Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)).natDegree ≤ l :=
    Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_shiftedLegendre l)
  simpa only [mul_one] using Nat.mul_le_mul hm hb

lemma t2Q_natDegree_le (L : ℕ) :
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).natDegree ≤ L := by
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  calc
    (Polynomial.C (2 * (l : ℝ) + 1) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).natDegree ≤
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ ≤ l := t2P_natDegree_le l
    _ ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hl)

lemma t2_integral_cos_int_freq_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ)) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hreorder :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ)) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (φ * (n : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    congr 1
    ring
  rw [hreorder, intervalIntegral.integral_comp_mul_right (a := 0) (b := 2 * Real.pi)
    (c := (n : ℝ)) (f := Real.cos) hnR]
  have heq : (2 * Real.pi) * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  have hi : (∫ t in (0 : ℝ)..((2 * Real.pi) * (n : ℝ)), Real.cos t) = 0 := by
    rw [integral_cos, heq, Real.sin_int_mul_pi]
    simp
  simp [hi]

lemma t2_integral_cos_prod_zero (k m : ℕ) (hkm : k < m) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) = 0 := by
  have hk : ((k : ℤ) - (m : ℤ)) ≠ 0 := by omega
  have hs : ((k : ℤ) + (m : ℤ)) ≠ 0 := by omega
  calc
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (((k : ℝ) - (m : ℝ)) * φ) +
            Real.cos (((k : ℝ) + (m : ℝ)) * φ)) / 2 := by
              apply intervalIntegral.integral_congr
              intro φ hφ
              have htrig :
                  2 * Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) =
                    Real.cos (((k : ℝ) - (m : ℝ)) * φ) +
                      Real.cos (((k : ℝ) + (m : ℝ)) * φ) := by
                calc
                  2 * Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ) =
                      Real.cos (((k : ℝ) * φ) - ((m : ℝ) * φ)) +
                        Real.cos (((k : ℝ) * φ) + ((m : ℝ) * φ)) :=
                          Real.two_mul_cos_mul_cos _ _
                  _ = _ := by congr 2 <;> ring_nf
              calc
                _ = (2 * Real.cos ((k : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) / 2 := by ring_nf
                _ = _ := by rw [htrig]
    _ = (1 / 2 : ℝ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((k : ℝ) - (m : ℝ)) * φ)) +
        (1 / 2 : ℝ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((k : ℝ) + (m : ℝ)) * φ)) := by
              rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
              · ring_nf
              · exact (by fun_prop : Continuous fun φ : ℝ =>
                  Real.cos (((k : ℝ) - (m : ℝ)) * φ)).intervalIntegrable _ _
              · exact (by fun_prop : Continuous fun φ : ℝ =>
                  Real.cos (((k : ℝ) + (m : ℝ)) * φ)).intervalIntegrable _ _
    _ = 0 := by
          rw [show (k : ℝ) - (m : ℝ) = (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) by push_cast; ring]
          rw [show (k : ℝ) + (m : ℝ) = (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) by push_cast; ring]
          rw [t2_integral_cos_int_freq_zero ((k : ℤ) - (m : ℤ)) hk,
            t2_integral_cos_int_freq_zero ((k : ℤ) + (m : ℤ)) hs]
          simp

lemma t2_cosPolynomial_coef_zero (q : Polynomial ℝ) (m : ℕ) (hq : q.natDegree < m) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef (fun φ => q.eval (Real.cos φ)) m = 0 := by
  have hmem : q ∈ Polynomial.degreeLT ℝ m := by
    rw [Polynomial.mem_degreeLT]
    by_cases hzero : q = 0
    · simp [hzero]
    · rw [← Polynomial.natDegree_lt_iff_degree_lt hzero]
      exact hq
  have hcoeff : ∀ i < m,
      IsUnit (Polynomial.Chebyshev.chebyshevTSequence ℝ i).leadingCoeff := by
    intro i hi
    apply isUnit_iff_ne_zero.mpr
    change (Polynomial.Chebyshev.T ℝ (i : ℤ)).leadingCoeff ≠ 0
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    positivity
  rw [← Polynomial.Sequence.span_degreeLT
      (Polynomial.Chebyshev.chebyshevTSequence ℝ) hcoeff,
    show Set.Iio m = (Finset.range m : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul,
    Polynomial.Chebyshev.chebyshevTSequence, Polynomial.Chebyshev.T_real_cos,
    smul_eq_mul, Int.cast_natCast]
  have hsum :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ i ∈ Finset.range m, c i * Real.cos ((i : ℝ) * φ)) *
          Real.cos ((m : ℝ) * φ)) = 0 := by
    have hrewrite :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑ i ∈ Finset.range m, c i * Real.cos ((i : ℝ) * φ)) *
            Real.cos ((m : ℝ) * φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ i ∈ Finset.range m,
            (c i * Real.cos ((i : ℝ) * φ)) * Real.cos ((m : ℝ) * φ)) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      change (∑ i ∈ Finset.range m, c i * Real.cos ((i : ℝ) * φ)) *
          Real.cos ((m : ℝ) * φ) =
        ∑ i ∈ Finset.range m, (c i * Real.cos ((i : ℝ) * φ)) *
          Real.cos ((m : ℝ) * φ)
      rw [Finset.sum_mul]
    rw [hrewrite, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i hi
      have hmul :
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (c i * Real.cos ((i : ℝ) * φ)) * Real.cos ((m : ℝ) * φ)) =
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            c i * (Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        ring
      rw [hmul, intervalIntegral.integral_const_mul,
        t2_integral_cos_prod_zero i m (Finset.mem_range.mp hi)]
      simp
    · intro i hi
      have hc : Continuous fun φ : ℝ =>
          (c i * Real.cos ((i : ℝ) * φ)) * Real.cos ((m : ℝ) * φ) := by fun_prop
      exact hc.intervalIntegrable _ _
  rw [hsum]
  simp

lemma t2_low_degree_coef_zero (p : Polynomial ℝ) (a b : ℝ) (m : ℕ)
    (hp : p.natDegree < m) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
      (fun φ => p.eval (a + b * Real.cos φ)) m = 0 := by
  let q := p.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hdeg : q.natDegree ≤ p.natDegree := by
    dsimp [q]
    refine Polynomial.natDegree_comp_le.trans ?_
    have hb : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
      compute_degree
    simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hb
  have hq : q.natDegree < m := lt_of_le_of_lt hdeg hp
  have heval : ∀ φ, q.eval (Real.cos φ) = p.eval (a + b * Real.cos φ) := by
    intro φ
    simp [q, Polynomial.eval_comp]
  have hfun :
      (fun φ => p.eval (a + b * Real.cos φ)) = (fun φ => q.eval (Real.cos φ)) :=
    funext (fun φ => (heval φ).symm)
  rw [hfun]
  exact t2_cosPolynomial_coef_zero q m hq

lemma t2Q_coef_sum (L : ℕ) (x y : ℝ) (m : ℕ) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
      (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).eval
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m =
    ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
        (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m := by
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hnum :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) *
            Real.cos ((m : ℝ) * φ)) =
      ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ) * Real.cos ((m : ℝ) * φ)) := by
    have hrewrite :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑ l ∈ Finset.range (L + 1),
            (2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) *
              Real.cos ((m : ℝ) * φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ l ∈ Finset.range (L + 1),
            ((2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) * Real.cos ((m : ℝ) * φ)) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      change (∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) *
          Real.cos ((m : ℝ) * φ) =
        ∑ l ∈ Finset.range (L + 1),
          ((2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) * Real.cos ((m : ℝ) * φ)
      rw [Finset.sum_mul]
    rw [hrewrite, intervalIntegral.integral_finsetSum]
    · calc
        _ = ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
              (∫ φ in (0 : ℝ)..(2 * Real.pi),
                (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
                  (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ) *
                    Real.cos ((m : ℝ) * φ)) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hmul :
              (∫ φ in (0 : ℝ)..(2 * Real.pi),
                ((2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
                  (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) *
                    Real.cos ((m : ℝ) * φ)) =
              (∫ φ in (0 : ℝ)..(2 * Real.pi),
                (2 * (l : ℝ) + 1) *
                  ((SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
                    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ) *
                      Real.cos ((m : ℝ) * φ))) := by
            apply intervalIntegral.integral_congr
            intro φ hφ
            ring
          rw [hmul, intervalIntegral.integral_const_mul]
        _ = _ := rfl
    · intro l hl
      have hc : Continuous fun φ : ℝ =>
          ((2 * (l : ℝ) + 1) * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) * Real.cos ((m : ℝ) * φ) := by
        simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot]
        fun_prop
      exact hc.intervalIntegrable _ _
  rw [hnum]
  simp only [Finset.sum_div, mul_div_assoc]

lemma t2_sum_if_eq_fin (L m : ℕ) (hm : m ≤ L) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range (L + 1), if m ≤ l then 2 * f l else 0) =
      ∑ i : Fin (L + 1 - m), 2 * f (m + i.val) := by
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (L + 1)).filter (fun l : ℕ => m ≤ l) = Finset.Icc m L := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilter]
  have hIco : Finset.Icc m L = Finset.Ico m (L + 1) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIco, show L + 1 = m + (L + 1 - m) by omega, Finset.sum_Ico_eq_sum_range]
  rw [← Fin.sum_univ_eq_sum_range]

theorem main :
    ∀ (L : ℕ) (x y : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ l m : ℕ, m ≤ l →
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
            (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m =
          2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
            (2 * (l : ℝ) + 1)) →
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).natDegree ≤ L ∧
        ∀ m ≤ L,
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
              (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Q L).eval
                (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m =
            2 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Block L m x y := by
  intro L x y hx hy hcoef
  constructor
  · exact t2Q_natDegree_le L
  · intro m hm
    rw [t2Q_coef_sum]
    have hterms :
        (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) *
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
            (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m) =
        ∑ l ∈ Finset.range (L + 1),
          if m ≤ l then 2 * (SphereLib.Slepian.assocLegendreN l m x *
            SphereLib.Slepian.assocLegendreN l m y) else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hml : m ≤ l
      · rw [if_pos hml, hcoef l m hml]
        have hden : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
      · rw [if_neg hml]
        have hlt : l < m := Nat.lt_of_not_ge hml
        have hzero :
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
              (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
                (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m = 0 := by
          simpa only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot] using
            (t2_low_degree_coef_zero (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l)
              (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
                SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) m
              (lt_of_le_of_lt (t2P_natDegree_le l) hlt))
        simp [hzero]
    rw [hterms]
    have hsum := t2_sum_if_eq_fin L m hm
      (fun l => SphereLib.Slepian.assocLegendreN l m x *
        SphereLib.Slepian.assocLegendreN l m y)
    rw [hsum]
    simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Block]
    rw [Finset.mul_sum]


end SphereLib.Slepian.Internal.TotalVariance.BandCoefs
