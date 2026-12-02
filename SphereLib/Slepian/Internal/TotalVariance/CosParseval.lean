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

/-! The proof of `TotalVariance.CosParseval`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CosParseval

lemma t2cp_cos_int_freq_zero (n : ℤ) (hn : n ≠ 0) :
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

lemma t2cp_cos_freq_zero (n : ℕ) (hn : n ≠ 0) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * φ)) = 0 := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have h := t2cp_cos_int_freq_zero (n : ℤ) hnz
  convert h using 1 <;> congr 1 <;> push_cast

lemma t2cp_cos_prod_zero (i j : ℕ) (hij : i ≠ j) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((i : ℝ) * φ) * Real.cos ((j : ℝ) * φ)) = 0 := by
  have hsub : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
  have hadd : ((i : ℤ) + (j : ℤ)) ≠ 0 := by omega
  calc
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((i : ℝ) * φ) * Real.cos ((j : ℝ) * φ)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (((i : ℝ) - (j : ℝ)) * φ) +
            Real.cos (((i : ℝ) + (j : ℝ)) * φ)) / 2 := by
              apply intervalIntegral.integral_congr
              intro φ hφ
              have htrig :
                  2 * Real.cos ((i : ℝ) * φ) * Real.cos ((j : ℝ) * φ) =
                    Real.cos (((i : ℝ) - (j : ℝ)) * φ) +
                      Real.cos (((i : ℝ) + (j : ℝ)) * φ) := by
                calc
                  2 * Real.cos ((i : ℝ) * φ) * Real.cos ((j : ℝ) * φ) =
                      Real.cos (((i : ℝ) * φ) - ((j : ℝ) * φ)) +
                        Real.cos (((i : ℝ) * φ) + ((j : ℝ) * φ)) :=
                          Real.two_mul_cos_mul_cos _ _
                  _ = _ := by congr 2 <;> ring_nf
              calc
                _ = (2 * Real.cos ((i : ℝ) * φ) * Real.cos ((j : ℝ) * φ)) / 2 := by ring_nf
                _ = _ := by rw [htrig]
    _ = (1 / 2 : ℝ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((i : ℝ) - (j : ℝ)) * φ)) +
        (1 / 2 : ℝ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((i : ℝ) + (j : ℝ)) * φ)) := by
              rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
              · ring_nf
              · exact (by fun_prop : Continuous fun φ : ℝ =>
                  Real.cos (((i : ℝ) - (j : ℝ)) * φ)).intervalIntegrable _ _
              · exact (by fun_prop : Continuous fun φ : ℝ =>
                  Real.cos (((i : ℝ) + (j : ℝ)) * φ)).intervalIntegrable _ _
    _ = 0 := by
          rw [show (i : ℝ) - (j : ℝ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) by push_cast; ring]
          rw [show (i : ℝ) + (j : ℝ) = (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) by push_cast; ring]
          rw [t2cp_cos_int_freq_zero ((i : ℤ) - (j : ℤ)) hsub,
            t2cp_cos_int_freq_zero ((i : ℤ) + (j : ℤ)) hadd]
          simp

lemma t2cp_cos_prod_self (i : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((i : ℝ) * φ) * Real.cos ((i : ℝ) * φ)) =
      if i = 0 then 2 * Real.pi else Real.pi := by
  by_cases hi : i = 0
  · subst i
    simp [intervalIntegral.integral_const]
  · have hipos : 0 < i := Nat.pos_of_ne_zero hi
    have hpoint : ∀ φ : ℝ,
        Real.cos ((i : ℝ) * φ) * Real.cos ((i : ℝ) * φ) =
          (1 + Real.cos ((2 * (i : ℝ)) * φ)) / 2 := by
      intro φ
      have htrig :
          2 * Real.cos ((i : ℝ) * φ) * Real.cos ((i : ℝ) * φ) =
            1 + Real.cos ((2 * (i : ℝ)) * φ) := by
        calc
          _ = Real.cos (((i : ℝ) * φ) - ((i : ℝ) * φ)) +
              Real.cos (((i : ℝ) * φ) + ((i : ℝ) * φ)) :=
                Real.two_mul_cos_mul_cos _ _
          _ = _ := by rw [sub_self, Real.cos_zero]; congr 2 <;> ring
      nlinarith
    have hpointInt :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((i : ℝ) * φ) * Real.cos ((i : ℝ) * φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (1 + Real.cos ((2 * (i : ℝ)) * φ)) / 2) := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      exact hpoint φ
    rw [hpointInt, intervalIntegral.integral_div, intervalIntegral.integral_add]
    · have hzero :
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((2 * (i : ℝ)) * φ)) = 0 := by
        have h2 : 2 * i ≠ 0 := by omega
        have := t2cp_cos_freq_zero (2 * i) h2
        convert this using 1 <;> push_cast <;> ring
      rw [hzero]
      simp only [intervalIntegral.integral_const]
      simp [hi]
    · exact (by fun_prop : Continuous fun φ : ℝ => (1 : ℝ)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun φ : ℝ =>
        Real.cos ((2 * (i : ℝ)) * φ)).intervalIntegrable _ _

theorem main :
    ∀ (p : Polynomial ℝ) (L : ℕ) (a b : ℝ), p.natDegree ≤ L →
      let g := fun φ => p.eval (a + b * Real.cos φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) / (2 * Real.pi) =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
  intro p L a b hp
  let g : ℝ → ℝ := fun φ => p.eval (a + b * Real.cos φ)
  let q : Polynomial ℝ := p.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hqdeg : q.natDegree ≤ p.natDegree := by
    dsimp [q]
    refine Polynomial.natDegree_comp_le.trans ?_
    have hbdeg : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
      compute_degree
    simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hbdeg
  have hqdeg' : q.natDegree < L + 1 := by omega
  have hmem : q ∈ Polynomial.degreeLT ℝ (L + 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hzero : q = 0
    · simp [hzero]
    · rw [← Polynomial.natDegree_lt_iff_degree_lt hzero]
      exact hqdeg'
  have hleading : ∀ i < L + 1,
      IsUnit (Polynomial.Chebyshev.chebyshevTSequence ℝ i).leadingCoeff := by
    intro i hi
    apply isUnit_iff_ne_zero.mpr
    change (Polynomial.Chebyshev.T ℝ (i : ℤ)).leadingCoeff ≠ 0
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    positivity
  rw [← Polynomial.Sequence.span_degreeLT
      (Polynomial.Chebyshev.chebyshevTSequence ℝ) hleading,
    show Set.Iio (L + 1) = (Finset.range (L + 1) : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, hqrep⟩ := hmem
  have hqeval (φ : ℝ) : q.eval (Real.cos φ) = p.eval (a + b * Real.cos φ) := by
    simp [q, Polynomial.eval_comp]
  have hrepr (φ : ℝ) :
      g φ = ∑ i ∈ Finset.range (L + 1), c i * Real.cos ((i : ℝ) * φ) := by
    change p.eval (a + b * Real.cos φ) = _
    calc
      p.eval (a + b * Real.cos φ) = q.eval (Real.cos φ) := (hqeval φ).symm
      _ = ∑ i ∈ Finset.range (L + 1), c i * Real.cos ((i : ℝ) * φ) := by
        rw [← hqrep]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul,
          Polynomial.Chebyshev.chebyshevTSequence, Polynomial.Chebyshev.T_real_cos,
          smul_eq_mul, Int.cast_natCast]

  have hcoef (m : ℕ) (hm : m ≤ L) :
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m =
        if m = 0 then c 0 else c m / 2 := by
    have hnum :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          g φ * Real.cos ((m : ℝ) * φ)) =
        ∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
      calc
        _ = ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∑ i ∈ Finset.range (L + 1),
              c i * (Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
                apply intervalIntegral.integral_congr
                intro φ hφ
                change g φ * Real.cos ((m : ℝ) * φ) = _
                rw [hrepr φ, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ = ∑ i ∈ Finset.range (L + 1),
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              c i * (Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
                rw [intervalIntegral.integral_finsetSum]
                intro i hi
                exact (by fun_prop : Continuous fun φ : ℝ =>
                  c i * (Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)))
                  |>.intervalIntegrable _ _
        _ = _ := by simp only [intervalIntegral.integral_const_mul]
    have hsum :
        (∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) =
        c m * (if m = 0 then 2 * Real.pi else Real.pi) := by
      classical
      rw [Finset.sum_eq_single m]
      · rw [t2cp_cos_prod_self]
      · intro i hi hne
        rw [t2cp_cos_prod_zero i m hne]
        simp
      · intro hnot
        have hmrange : m ∈ Finset.range (L + 1) := by simp; omega
        exact (hnot hmrange).elim
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
    rw [hnum, hsum]
    by_cases hm0 : m = 0
    · simp [hm0, intervalIntegral.integral_const]
      <;> field_simp [Real.pi_ne_zero]
      <;> ring
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      simp [hm0]
      field_simp [Real.pi_ne_zero]
      <;> ring

  have hcoefint (i : ℕ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * Real.cos ((i : ℝ) * φ)) =
        (2 * Real.pi) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
    field_simp [Real.pi_ne_zero]

  have hsquarepoint (φ : ℝ) :
      g φ ^ 2 = ∑ i ∈ Finset.range (L + 1),
        c i * (g φ * Real.cos ((i : ℝ) * φ)) := by
    calc
      g φ ^ 2 = g φ * g φ := by ring
      _ = g φ * (∑ i ∈ Finset.range (L + 1),
          c i * Real.cos ((i : ℝ) * φ)) := by rw [hrepr φ]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hsqint :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) =
        ∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            g φ * Real.cos ((i : ℝ) * φ)) := by
    calc
      _ = ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ i ∈ Finset.range (L + 1),
            c i * (g φ * Real.cos ((i : ℝ) * φ)) := by
              apply intervalIntegral.integral_congr
              intro φ hφ
              exact hsquarepoint φ
      _ = ∑ i ∈ Finset.range (L + 1),
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            c i * (g φ * Real.cos ((i : ℝ) * φ)) := by
              rw [intervalIntegral.integral_finsetSum]
              intro i hi
              exact (by fun_prop : Continuous fun φ : ℝ =>
                c i * (g φ * Real.cos ((i : ℝ) * φ))).intervalIntegrable _ _
      _ = _ := by simp only [intervalIntegral.integral_const_mul]
  have hsqcoef :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) =
        (2 * Real.pi) *
          (∑ i ∈ Finset.range (L + 1), c i *
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i) := by
    rw [hsqint]
    calc
      (∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * Real.cos ((i : ℝ) * φ))) =
        ∑ i ∈ Finset.range (L + 1), c i *
          ((2 * Real.pi) * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hcoefint]
      _ = (2 * Real.pi) *
          (∑ i ∈ Finset.range (L + 1), c i *
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
  have hfinalsum :
      (∑ i ∈ Finset.range (L + 1), c i *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i) =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
    classical
    have hset : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    calc
      c 0 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 +
          ∑ m ∈ Finset.Icc 1 L,
            c m * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 ^ 2 +
          ∑ m ∈ Finset.Icc 1 L,
            c m * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m := by
              rw [hcoef 0 (Nat.zero_le L)]
              change c 0 * c 0 + (∑ m ∈ Finset.Icc 1 L,
                  c m * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m) =
                c 0 ^ 2 + (∑ m ∈ Finset.Icc 1 L,
                  c m * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m)
              ring
      _ = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
              congr 1
              calc
                (∑ m ∈ Finset.Icc 1 L,
                    c m * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m) =
                  ∑ m ∈ Finset.Icc 1 L,
                    2 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
                      apply Finset.sum_congr rfl
                      intro m hm
                      have hmle : m ≤ L := (Finset.mem_Icc.mp hm).2
                      have hmne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
                      rw [hcoef m hmle]
                      simp [hmne]
                      ring
                _ = 2 * ∑ m ∈ Finset.Icc 1 L,
                    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
                      rw [Finset.mul_sum]
  calc
    (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) / (2 * Real.pi) =
        ((2 * Real.pi) *
          (∑ i ∈ Finset.range (L + 1), c i *
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g i)) / (2 * Real.pi) := by
              rw [hsqcoef]
    _ = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g 0 ^ 2 +
          2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef g m ^ 2 := by
          rw [hfinalsum]
          field_simp [Real.pi_ne_zero]


end SphereLib.Slepian.Internal.TotalVariance.CosParseval
