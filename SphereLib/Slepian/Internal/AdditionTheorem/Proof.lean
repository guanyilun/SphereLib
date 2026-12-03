import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SphereOperator.Proof
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.BandCoefs
import SphereLib.Slepian.Internal.TotalVariance.CosParseval
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity

/-! The proof of `Slepian.AdditionTheorem` (goal ADDITION of the Lean service). -/

namespace SphereLib.Slepian.Internal.AdditionTheorem.Proof

-- =====================================================================
--  Part 1: complex exponential / conjugation helpers
-- =====================================================================

theorem my_star_mul (x y : ℂ) : star (x * y) = star x * star y := map_mul (starRingEnd ℂ) x y
theorem my_star_div (x y : ℂ) : star (x / y) = star x / star y := map_div₀ (starRingEnd ℂ) x y
theorem my_star_ofReal (t : ℝ) : star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := Complex.conj_ofReal t
theorem my_star_intCast (m : ℤ) : star ((m : ℤ) : ℂ) = ((m : ℤ) : ℂ) :=
  map_intCast (starRingEnd ℂ) m
theorem my_star_I : star Complex.I = -Complex.I := Complex.conj_I
theorem my_star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) :=
  (Complex.exp_conj z).symm

theorem my_cast_pos (m : ℕ) (ψ : ℝ) :
    Complex.I * ((m : ℤ) : ℂ) * (ψ : ℂ) = ((((m : ℝ) * ψ : ℝ) : ℂ) * Complex.I) := by
  push_cast
  ring

theorem my_cast_neg (m : ℕ) (ψ : ℝ) :
    Complex.I * ((((-(m : ℤ)) : ℤ)) : ℂ) * (ψ : ℂ) =
      (((((-(m : ℝ)) * ψ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  push_cast
  ring

theorem my_exp_cos (t : ℝ) :
    Complex.exp (((t : ℝ) : ℂ) * Complex.I) =
      ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I :=
  Complex.exp_ofReal_mul_I t

theorem my_exp_pair (m : ℕ) (ψ : ℝ) :
    Complex.exp (Complex.I * ((m : ℤ) : ℂ) * (ψ : ℂ)) +
      Complex.exp (Complex.I * ((((-(m : ℤ)) : ℤ)) : ℂ) * (ψ : ℂ)) =
    ((2 * Real.cos ((m : ℝ) * ψ) : ℝ) : ℂ) := by
  rw [my_cast_pos, my_cast_neg, my_exp_cos, my_exp_cos]
  have hneg : (((((-(m : ℝ)) * ψ : ℝ) : ℝ))) = (-((((m : ℝ) * ψ : ℝ) : ℝ))) := by ring
  rw [hneg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem my_exp_pair2 (m : ℕ) (ψ : ℝ) :
    Complex.exp (Complex.I * ((((-((m : ℕ) : ℤ)) : ℤ)) : ℂ) * (ψ : ℂ)) +
      Complex.exp (Complex.I * ((((m : ℕ) : ℤ)) : ℂ) * (ψ : ℂ)) =
    ((2 * Real.cos ((m : ℝ) * ψ) : ℝ) : ℂ) := by
  have h : (-((m : ℕ) : ℤ)) = (-(m : ℤ)) := rfl
  rw [h, add_comm]
  exact my_exp_pair m ψ

theorem my_exp_zero (ψ : ℝ) :
    Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (ψ : ℂ)) = 1 := by
  have h : Complex.I * ((0 : ℤ) : ℂ) * (ψ : ℂ) = (0 : ℂ) := by
    push_cast
    ring
  rw [h, Complex.exp_zero]

theorem my_prod_form (P Q : ℝ) (e e' : ℂ) :
    ((((P : ℝ) : ℂ) * e / (Real.sqrt (2 * Real.pi) : ℂ)) *
      (((Q : ℝ) : ℂ) * e' / (Real.sqrt (2 * Real.pi) : ℂ))) =
    ((((P * Q / (2 * Real.pi) : ℝ) : ℂ)) * (e * e')) := by
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
    positivity
  have hrearr : (((((P : ℝ) : ℂ)) * e) * (((((Q : ℝ) : ℂ)) * e'))) =
      ((((((P : ℝ) : ℂ)) * (((Q : ℝ) : ℂ)))) * (e * e')) := by ring
  rw [div_mul_div_comm, hrearr, hs, ← Complex.ofReal_mul]
  conv_rhs => rw [Complex.ofReal_div, div_mul_eq_mul_div]

-- =====================================================================
--  Part 2: the term product
-- =====================================================================

def mOf (l k : ℕ) : ℤ := (k : ℤ) - ((l : ℕ) : ℤ)

noncomputable def YY (l k : ℕ) (θ φ θ' φ' : ℝ) : ℂ :=
  ((((SphereLib.Slepian.assocLegendreN l (mOf l k).natAbs (Real.cos θ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((mOf l k) : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)) *
    star (((((SphereLib.Slepian.assocLegendreN l (mOf l k).natAbs (Real.cos θ')) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((mOf l k) : ℂ) * (φ' : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)))

theorem y_prod (l k : ℕ) (θ φ θ' φ' : ℝ) :
    YY l k θ φ θ' φ' =
      (((((SphereLib.Slepian.assocLegendreN l (mOf l k).natAbs (Real.cos θ)) *
          SphereLib.Slepian.assocLegendreN l (mOf l k).natAbs (Real.cos θ') / (2 * Real.pi)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((mOf l k) : ℂ) * ((((φ - φ') : ℝ) : ℂ))) := by
  unfold YY
  set m : ℤ := mOf l k
  have hconjE : star (Complex.exp (Complex.I * ((m : ℂ)) * (φ' : ℂ))) =
      Complex.exp (-(Complex.I * ((m : ℂ)) * (φ' : ℂ))) := by
    rw [my_star_exp]
    congr 1
    simp only [my_star_mul, my_star_I, my_star_intCast, my_star_ofReal]
    ring
  have hconjP :
      star (((((SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ')) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((m : ℂ)) * (φ' : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)) =
      (((((SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ')) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((m : ℂ)) * (φ' : ℂ))) / (Real.sqrt (2 * Real.pi) : ℂ)) := by
    rw [my_star_div, my_star_mul, my_star_ofReal, my_star_ofReal, hconjE]
  rw [hconjP]
  rw [my_prod_form (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ))
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ'))
    (Complex.exp (Complex.I * ((m : ℂ)) * (φ : ℂ)))
    (Complex.exp (-(Complex.I * ((m : ℂ)) * (φ' : ℂ))))]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_sub]
  ring

-- =====================================================================
--  Part 3: splitting the sigma-type sum
-- =====================================================================

theorem sum_split (L : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), f (a.1 : ℕ) (a.2 : ℕ)) =
      ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (2 * l + 1), f l k := by
  have h : (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), f (a.1 : ℕ) (a.2 : ℕ)) =
      ∑ l : Fin (L + 1), ∑ k : Fin (2 * (l : ℕ) + 1), f (l : ℕ) (k : ℕ) := by
    rw [Fintype.sum_sigma
      (fun x : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1) => f (x.1 : ℕ) (x.2 : ℕ))]
  rw [h, Fin.sum_univ_eq_sum_range (fun l => ∑ k : Fin (2 * l + 1), f l k) (L + 1)]
  apply Finset.sum_congr rfl
  intro l hl
  exact Fin.sum_univ_eq_sum_range (f l) (2 * l + 1)

-- =====================================================================
--  Part 4: pairing k with 2l - k (i.e. m with -m)
-- =====================================================================

theorem pair_sum (l : ℕ) (T : ℕ → ℝ) (ψ : ℝ) :
    (∑ k ∈ Finset.range (2 * l + 1),
      ((T (Int.natAbs (mOf l k)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((mOf l k) : ℂ) * (ψ : ℂ))) =
    (((T 0 + 2 * ∑ m ∈ Finset.Icc 1 l, T m * Real.cos ((m : ℝ) * ψ)) : ℝ) : ℂ) := by
  set g : ℕ → ℂ := fun k => ((T (Int.natAbs (mOf l k)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((mOf l k) : ℂ) * (ψ : ℂ)) with hg
  have hs1 : (Finset.range (2 * l + 1)).sum g =
      (Finset.range l).sum g + (Finset.range (l + 1)).sum (fun x => g (l + x)) := by
    rw [show 2 * l + 1 = l + (l + 1) by omega]
    exact Finset.sum_range_add g l (l + 1)
  have hs2 : (Finset.range (l + 1)).sum (fun x => g (l + x)) =
      g l + (Finset.range l).sum (fun x => g (l + (x + 1))) := by
    have h := Finset.sum_range_succ' (fun x => g (l + x)) l
    rw [show (l + 0) = l by omega] at h
    rw [add_comm (Finset.sum (Finset.range l) (fun x => g (l + (x + 1)))) (g l)] at h
    exact h
  have hs3 : (Finset.range l).sum g = (Finset.range l).sum (fun x => g (l - 1 - x)) :=
    (Finset.sum_range_reflect g l).symm
  have hA : (Finset.range (2 * l + 1)).sum g =
      g l + (Finset.range l).sum (fun j => g (l - 1 - j) + g (l + (j + 1))) := by
    rw [hs1, hs2, hs3, add_left_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
  have hpair (j : ℕ) (hj : j < l) :
      g (l - 1 - j) + g (l + (j + 1)) =
        (((2 * (T (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * ψ))) : ℝ) : ℂ) := by
    rw [hg]
    beta_reduce
    have ha : mOf l (l - 1 - j) = (-((j + 1 : ℕ) : ℤ)) := by unfold mOf; omega
    have hb : mOf l (l + (j + 1)) = (((j + 1 : ℕ) : ℤ)) := by unfold mOf; omega
    rw [ha, hb, Int.natAbs_neg, Int.natAbs_natCast]
    rw [← mul_add]
    rw [my_exp_pair2 (j + 1) ψ]
    rw [← Complex.ofReal_mul]
    congr 1
    ring
  have hre : (Finset.range l).sum (fun j => T (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * ψ)) =
      ∑ m ∈ Finset.Icc 1 l, T m * Real.cos ((m : ℝ) * ψ) := by
    rw [← SphereLib.Slepian.Internal.CapGram.t1_pos_sum_range l
      (fun m => T m * Real.cos ((m : ℝ) * ψ))]
    apply Finset.sum_congr
    · ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    · intro m hm
      rfl
  have hsum2 : (Finset.range l).sum (fun j => g (l - 1 - j) + g (l + (j + 1))) =
      (((2 * ∑ m ∈ Finset.Icc 1 l, T m * Real.cos ((m : ℝ) * ψ)) : ℝ) : ℂ) := by
    have hinner : (Finset.range l).sum (fun j => g (l - 1 - j) + g (l + (j + 1))) =
        (Finset.range l).sum
          (fun j => (((2 * (T (j + 1) * Real.cos (((j + 1 : ℕ) : ℝ) * ψ))) : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpair j (Finset.mem_range.mp hj)
    rw [hinner, (Complex.ofReal_sum _ _).symm, (Finset.mul_sum _ _ _).symm, hre]
  have hgl : g l = ((T 0 : ℝ) : ℂ) := by
    rw [hg]
    beta_reduce
    have h : mOf l l = 0 := by unfold mOf; omega
    rw [h, Int.natAbs_zero, my_exp_zero, mul_one]
  rw [hA, hgl, hsum2]
  rw [← Complex.ofReal_add]

-- =====================================================================
--  Part 5: boundary helpers
-- =====================================================================

theorem my_assoc_one (l m : ℕ) (hm : 1 ≤ m) : SphereLib.Slepian.assocLegendreN l m 1 = 0 := by
  unfold SphereLib.Slepian.assocLegendreN
  have hz : (1 - (1 : ℝ) ^ 2) = 0 := by ring
  rw [hz]
  have hp : (0 : ℝ) ^ ((m : ℝ) / 2) = 0 := by
    apply Real.zero_rpow
    have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact ne_of_gt (div_pos h1 two_pos)
  rw [hp]
  ring

theorem my_assoc_neg_one (l m : ℕ) (hm : 1 ≤ m) : SphereLib.Slepian.assocLegendreN l m (-1) = 0 := by
  unfold SphereLib.Slepian.assocLegendreN
  have hz : (1 - (-1 : ℝ) ^ 2) = 0 := by ring
  rw [hz]
  have hp : (0 : ℝ) ^ ((m : ℝ) / 2) = 0 := by
    apply Real.zero_rpow
    have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact ne_of_gt (div_pos h1 two_pos)
  rw [hp]
  ring

theorem my_assoc_zero_at (l : ℕ) (x : ℝ) :
    SphereLib.Slepian.assocLegendreN l 0 x =
      Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.legendrePoly l).eval x := by
  unfold SphereLib.Slepian.assocLegendreN
  rw [Nat.sub_zero, Nat.add_zero]
  have h1 : (2 * (l : ℝ) + 1) / 2 * (((l.factorial : ℕ) : ℝ)) / (((l.factorial : ℕ) : ℝ))
      = (2 * (l : ℝ) + 1) / 2 := by
    field_simp
  have h2 : (1 - x ^ 2) ^ (((0 : ℕ) : ℝ) / 2) = 1 := by
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
  simp only [h1, h2, Function.iterate_zero_apply, mul_one]

theorem my_legendre_neg (l : ℕ) (x : ℝ) :
    (SphereLib.Slepian.legendrePoly l).eval (-x) =
      (-1 : ℝ) ^ l * (SphereLib.Slepian.legendrePoly l).eval x := by
  have h := SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity.h3ev_derivative_parity
    l 0 x (by omega)
  rw [Function.iterate_zero_apply, Nat.sub_zero] at h
  exact h

theorem my_sqrt_pair (A : ℝ) (hA : 0 ≤ A) : Real.sqrt A * Real.sqrt A = A :=
  Real.mul_self_sqrt hA

-- =====================================================================
--  Part 6: Fourier reconstruction (cosine series)
-- =====================================================================

theorem cos_recon (p : Polynomial ℝ) (L : ℕ) (a b : ℝ) (hp : p.natDegree ≤ L) (ψ : ℝ) :
    p.eval (a + b * Real.cos ψ) =
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
          (fun φ => p.eval (a + b * Real.cos φ)) 0 +
        2 * ∑ m ∈ Finset.Icc 1 L,
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
            (fun φ => p.eval (a + b * Real.cos φ)) m * Real.cos ((m : ℝ) * ψ) := by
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
      p.eval (a + b * Real.cos φ) =
        ∑ i ∈ Finset.range (L + 1), c i * Real.cos ((i : ℝ) * φ) := by
    calc
      p.eval (a + b * Real.cos φ) = q.eval (Real.cos φ) := (hqeval φ).symm
      _ = ∑ i ∈ Finset.range (L + 1), c i * Real.cos ((i : ℝ) * φ) := by
        rw [← hqrep]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul,
          Polynomial.Chebyshev.chebyshevTSequence, Polynomial.Chebyshev.T_real_cos,
          smul_eq_mul, Int.cast_natCast]
  have hnum (m : ℕ) (hm : m ≤ L) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          p.eval (a + b * Real.cos φ) * Real.cos ((m : ℝ) * φ)) =
        ∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
    calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          p.eval (a + b * Real.cos φ) * Real.cos ((m : ℝ) * φ)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∑ i ∈ Finset.range (L + 1),
              c i * (Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
                apply intervalIntegral.integral_congr
                intro φ hφ
                beta_reduce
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
      _ = ∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ)) := by
                simp only [intervalIntegral.integral_const_mul]
  have hsum (m : ℕ) (hm : m ≤ L) :
      (∑ i ∈ Finset.range (L + 1), c i *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((i : ℝ) * φ) * Real.cos ((m : ℝ) * φ))) =
        c m * (if m = 0 then 2 * Real.pi else Real.pi) := by
    classical
    rw [Finset.sum_eq_single m]
    · rw [SphereLib.Slepian.Internal.TotalVariance.CosParseval.t2cp_cos_prod_self]
    · intro i hi hne
      rw [SphereLib.Slepian.Internal.TotalVariance.CosParseval.t2cp_cos_prod_zero i m hne]
      simp
    · intro hnot
      have hmrange : m ∈ Finset.range (L + 1) := by simp; omega
      exact (hnot hmrange).elim
  have hcoef (m : ℕ) (hm : m ≤ L) :
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
          (fun φ => p.eval (a + b * Real.cos φ)) m =
        if m = 0 then c 0 else c m / 2 := by
    have hnu := hnum m hm
    have hsu := hsum m hm
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
    rw [hnu, hsu]
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl, if_pos rfl]
      field_simp [Real.pi_ne_zero] <;> ring
    · rw [if_neg hm0, if_neg hm0]
      field_simp [Real.pi_ne_zero] <;> ring
  have hcos0 : Real.cos ((((0 : ℕ) : ℝ)) * ψ) = 1 := by
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  have hsplit : (∑ i ∈ Finset.range (L + 1), c i * Real.cos ((i : ℝ) * ψ)) =
      c 0 + ∑ m ∈ Finset.Icc 1 L, c m * Real.cos ((m : ℝ) * ψ) := by
    rw [Finset.sum_range_succ' (fun i => c i * Real.cos ((i : ℝ) * ψ)) L]
    have hre : (Finset.range L).sum
        (fun i => c (i + 1) * Real.cos (((i + 1 : ℕ) : ℝ) * ψ)) =
        ∑ m ∈ Finset.Icc 1 L, c m * Real.cos ((m : ℝ) * ψ) := by
      rw [← SphereLib.Slepian.Internal.CapGram.t1_pos_sum_range L
        (fun m => c m * Real.cos ((m : ℝ) * ψ))]
      apply Finset.sum_congr
      · ext m
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      · intro m hm
        rfl
    rw [hre, hcos0, mul_one, add_comm]
  have h0 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
      (fun φ => p.eval (a + b * Real.cos φ)) 0 = c 0 := by
    have h := hcoef 0 (by omega)
    rw [if_pos rfl] at h
    exact h
  have hcm (m : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L) :
      c m = 2 * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
        (fun φ => p.eval (a + b * Real.cos φ)) m := by
    have h := hcoef m hmL
    rw [if_neg (by omega : ¬ (m = 0))] at h
    rw [h]
    field_simp <;> ring
  have hfin : (∑ m ∈ Finset.Icc 1 L, c m * Real.cos ((m : ℝ) * ψ)) =
      2 * ∑ m ∈ Finset.Icc 1 L,
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
          (fun φ => p.eval (a + b * Real.cos φ)) m) * Real.cos ((m : ℝ) * ψ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmL : m ≤ L := (Finset.mem_Icc.mp hm).2
    rw [hcm m hm1 hmL]
    ring
  rw [hrepr ψ, hsplit, h0, hfin]

-- =====================================================================
--  Part 7: the per-degree addition theorem
-- =====================================================================

noncomputable def tOf (l j : ℕ) (x y : ℝ) : ℝ :=
  SphereLib.Slepian.assocLegendreN l j x * SphereLib.Slepian.assocLegendreN l j y / (2 * Real.pi)

theorem per_l_interior (l : ℕ) (x y ψ : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    tOf l 0 x y + 2 * ∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  have hd : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  have hrec := cos_recon (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l) l (x * y)
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y)
      (SphereLib.Slepian.Internal.TotalVariance.BandCoefs.t2P_natDegree_le l) ψ
  have hcoef : ∀ m ≤ l,
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
          (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
            (x * y + (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) * Real.cos φ)) m =
        2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
          (2 * (l : ℝ) + 1) := by
    intro m hm
    exact SphereLib.Slepian.Internal.TotalVariance.t2_degree_coef l m x y hm hx hy
  have hA : (2 * (l : ℝ) + 1) / 2 *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
          (x * y + (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) * Real.cos ψ) =
      SphereLib.Slepian.assocLegendreN l 0 x * SphereLib.Slepian.assocLegendreN l 0 y +
        2 * ∑ m ∈ Finset.Icc 1 l,
          SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y *
            Real.cos ((m : ℝ) * ψ) := by
    rw [hrec, hcoef 0 (by omega)]
    have hs : (∑ m ∈ Finset.Icc 1 l,
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
            (fun φ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2P l).eval
              (x * y + (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
                SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) * Real.cos φ)) m *
            Real.cos ((m : ℝ) * ψ)) =
        ∑ m ∈ Finset.Icc 1 l,
          (2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
            (2 * (l : ℝ) + 1)) * Real.cos ((m : ℝ) * ψ) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hcoef m (Finset.mem_Icc.mp hm).2]
    rw [hs, mul_add]
    rw [show (2 * (l : ℝ) + 1) / 2 *
          (2 * (SphereLib.Slepian.assocLegendreN l 0 x *
            SphereLib.Slepian.assocLegendreN l 0 y) / (2 * (l : ℝ) + 1)) =
        SphereLib.Slepian.assocLegendreN l 0 x * SphereLib.Slepian.assocLegendreN l 0 y by
      field_simp <;> ring]
    have h2 : (2 * (l : ℝ) + 1) / 2 * (2 * ∑ m ∈ Finset.Icc 1 l,
          (2 * (SphereLib.Slepian.assocLegendreN l m x *
            SphereLib.Slepian.assocLegendreN l m y) / (2 * (l : ℝ) + 1)) *
            Real.cos ((m : ℝ) * ψ)) =
        2 * ∑ m ∈ Finset.Icc 1 l,
          SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y *
            Real.cos ((m : ℝ) * ψ) := by
      have hin : ∀ m ∈ Finset.Icc 1 l,
          (2 * (l : ℝ) + 1) *
              ((2 * (SphereLib.Slepian.assocLegendreN l m x *
                SphereLib.Slepian.assocLegendreN l m y) / (2 * (l : ℝ) + 1)) *
                Real.cos ((m : ℝ) * ψ)) =
            2 * (SphereLib.Slepian.assocLegendreN l m x *
              SphereLib.Slepian.assocLegendreN l m y * Real.cos ((m : ℝ) * ψ)) := by
        intro m hm
        field_simp <;> ring
      have hc : (2 * (l : ℝ) + 1) / 2 * 2 = 2 * (l : ℝ) + 1 := by
        field_simp <;> ring
      rw [← mul_assoc, hc, Finset.mul_sum]
      rw [show (∑ m ∈ Finset.Icc 1 l,
            (2 * (l : ℝ) + 1) *
              ((2 * (SphereLib.Slepian.assocLegendreN l m x *
                SphereLib.Slepian.assocLegendreN l m y) / (2 * (l : ℝ) + 1)) *
                Real.cos ((m : ℝ) * ψ))) =
          ∑ m ∈ Finset.Icc 1 l,
            2 * (SphereLib.Slepian.assocLegendreN l m x *
              SphereLib.Slepian.assocLegendreN l m y * Real.cos ((m : ℝ) * ψ)) by
        apply Finset.sum_congr rfl
        intro m hm
        exact hin m hm]
      rw [← Finset.mul_sum]
    rw [h2]
  have hL : tOf l 0 x y + 2 * ∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
      (SphereLib.Slepian.assocLegendreN l 0 x * SphereLib.Slepian.assocLegendreN l 0 y +
        2 * ∑ m ∈ Finset.Icc 1 l,
          SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y *
            Real.cos ((m : ℝ) * ψ)) / (2 * Real.pi) := by
    have hp : ∀ m : ℕ, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
        (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y *
          Real.cos ((m : ℝ) * ψ)) / (2 * Real.pi) := by
      intro m
      unfold tOf
      rw [div_mul_eq_mul_div]
    have h0 : tOf l 0 x y =
        (SphereLib.Slepian.assocLegendreN l 0 x *
          SphereLib.Slepian.assocLegendreN l 0 y) / (2 * Real.pi) := rfl
    rw [h0]
    rw [show (∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ)) =
        ∑ m ∈ Finset.Icc 1 l,
          (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y *
            Real.cos ((m : ℝ) * ψ)) / (2 * Real.pi) by
      apply Finset.sum_congr rfl
      intro m hm
      exact hp m]
    rw [← Finset.sum_div, mul_div_assoc', ← add_div]
  have key : ((2 * (l : ℝ) + 1) / 2 *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ)) /
        (2 * Real.pi) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hL, ← hA]
  exact key

theorem per_l_bd_core (l : ℕ) (x y ψ : ℝ) (hxs : x = 1 ∨ x = -1) :
    tOf l 0 x y + 2 * ∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  have hA : 0 ≤ (2 * (l : ℝ) + 1) / 2 := by positivity
  rcases hxs with h | h
  · subst h
    have hz : ∀ m ∈ Finset.Icc 1 l, tOf l m 1 y = 0 := by
      intro m hm
      have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      unfold tOf
      rw [my_assoc_one l m h1]
      ring
    have hsum : (∑ m ∈ Finset.Icc 1 l, tOf l m 1 y * Real.cos ((m : ℝ) * ψ)) = 0 := by
      rw [Finset.sum_eq_zero]
      intro m hm
      rw [hz m hm]
      ring
    rw [hsum, mul_zero, add_zero]
    unfold tOf
    rw [my_assoc_zero_at, my_assoc_zero_at]
    have hP1 : (SphereLib.Slepian.legendrePoly l).eval 1 = 1 :=
      SphereLib.Slepian.Internal.CapGram.t1_endpoint l
    rw [hP1]
    have hAA : (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (1 : ℝ)) *
        (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.legendrePoly l).eval y) =
        (2 * (l : ℝ) + 1) / 2 * (SphereLib.Slepian.legendrePoly l).eval y := by
      have hr : (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (1 : ℝ)) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.legendrePoly l).eval y) =
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * Real.sqrt ((2 * (l : ℝ) + 1) / 2)) *
            (SphereLib.Slepian.legendrePoly l).eval y := by ring
      rw [hr, Real.mul_self_sqrt hA]
    rw [hAA]
    have hsq : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by
      rw [show (1 : ℝ) - 1 ^ 2 = 0 by ring, Real.sqrt_zero]
    simp only [hsq, zero_mul, add_zero, one_mul]
    field_simp [Real.pi_ne_zero] <;> ring
  · subst h
    have hz : ∀ m ∈ Finset.Icc 1 l, tOf l m (-1) y = 0 := by
      intro m hm
      have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      unfold tOf
      rw [my_assoc_neg_one l m h1]
      ring
    have hsum : (∑ m ∈ Finset.Icc 1 l, tOf l m (-1) y * Real.cos ((m : ℝ) * ψ)) = 0 := by
      rw [Finset.sum_eq_zero]
      intro m hm
      rw [hz m hm]
      ring
    rw [hsum, mul_zero, add_zero]
    unfold tOf
    rw [my_assoc_zero_at, my_assoc_zero_at]
    have hPm : (SphereLib.Slepian.legendrePoly l).eval (-1) = (-1 : ℝ) ^ l := by
      rw [my_legendre_neg, SphereLib.Slepian.Internal.CapGram.t1_endpoint, mul_one]
    rw [hPm]
    have hAA : (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * ((-1 : ℝ) ^ l)) *
        (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.legendrePoly l).eval y) =
        (2 * (l : ℝ) + 1) / 2 * ((-1 : ℝ) ^ l * (SphereLib.Slepian.legendrePoly l).eval y) := by
      have hr : (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * ((-1 : ℝ) ^ l)) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * (SphereLib.Slepian.legendrePoly l).eval y) =
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * Real.sqrt ((2 * (l : ℝ) + 1) / 2)) *
            (((-1 : ℝ) ^ l) * (SphereLib.Slepian.legendrePoly l).eval y) := by ring
      rw [hr, Real.mul_self_sqrt hA]
    rw [hAA]
    have hsq : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by
      rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by ring, Real.sqrt_zero]
    simp only [hsq, zero_mul, add_zero, neg_one_mul]
    rw [my_legendre_neg]
    field_simp [Real.pi_ne_zero] <;> ring

theorem per_l_bd_core2 (l : ℕ) (x y ψ : ℝ) (hys : y = 1 ∨ y = -1) :
    tOf l 0 x y + 2 * ∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  have h1 : tOf l 0 x y = tOf l 0 y x := by
    unfold tOf
    ring
  have h2 : ∀ m : ℕ, tOf l m x y = tOf l m y x := by
    intro m
    unfold tOf
    ring
  have h3 : x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ
      = y * x + Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - x ^ 2) * Real.cos ψ := by ring
  rw [h1, h3]
  have h4 : (∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ))
      = (∑ m ∈ Finset.Icc 1 l, tOf l m y x * Real.cos ((m : ℝ) * ψ)) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [h2]
  rw [h4]
  exact per_l_bd_core l y x ψ hys

theorem per_l (l : ℕ) (x y ψ : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    tOf l 0 x y + 2 * ∑ m ∈ Finset.Icc 1 l, tOf l m x y * Real.cos ((m : ℝ) * ψ) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  by_cases hb : x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1
  · rcases hb with h | h | h | h
    · exact per_l_bd_core l x y ψ (Or.inr h)
    · exact per_l_bd_core l x y ψ (Or.inl h)
    · exact per_l_bd_core2 l x y ψ (Or.inr h)
    · exact per_l_bd_core2 l x y ψ (Or.inl h)
  · push_neg at hb
    exact per_l_interior l x y ψ
      ⟨lt_of_le_of_ne (Set.mem_Icc.mp hx).1 (Ne.symm hb.1),
        lt_of_le_of_ne (Set.mem_Icc.mp hx).2 hb.2.1⟩
      ⟨lt_of_le_of_ne (Set.mem_Icc.mp hy).1 (Ne.symm hb.2.2.1),
        lt_of_le_of_ne (Set.mem_Icc.mp hy).2 hb.2.2.2⟩

-- =====================================================================
--  Part 8: assembly
-- =====================================================================

theorem main :
    ∀ (L : ℕ) (θ φ θ' φ' : ℝ), 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
      (let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
       let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
         let l : ℕ := a.1
         let m : ℤ := (a.2 : ℤ) - (l : ℤ)
         (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
           Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
       (∑ a, Y a θ φ * star (Y a θ' φ')) =
         ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
             (SphereLib.Slepian.legendrePoly l).eval
               (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ)) := by
  intro L θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π
  show (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ') =
    ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ)
  have hsplit : (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ') =
      ∑ l ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (2 * l + 1), YY l k θ φ θ' φ' :=
    sum_split L (fun l k => YY l k θ φ θ' φ')
  rw [hsplit]
  have hx : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ), le_of_abs_le (Real.abs_cos_le_one θ)⟩
  have hy : Real.cos θ' ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ'), le_of_abs_le (Real.abs_cos_le_one θ')⟩
  have hsqθ : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθπ⟩)]
  have hsqθ' : Real.sqrt (1 - Real.cos θ' ^ 2) = Real.sin θ' := by
    have h1 : 1 - Real.cos θ' ^ 2 = Real.sin θ' ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ']
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ'0, hθ'π⟩)]
  have hper : ∀ l ∈ Finset.range (L + 1),
      (∑ k ∈ Finset.range (2 * l + 1), YY l k θ φ θ' φ') =
        (((2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) := by
    intro l hl
    have hterm : ∀ k ∈ Finset.range (2 * l + 1),
        YY l k θ φ θ' φ' =
          (((tOf l (Int.natAbs (mOf l k)) (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((mOf l k) : ℂ) * ((((φ - φ') : ℝ) : ℂ))) :=
      fun k hk => y_prod l k θ φ θ' φ'
    have step1 : (∑ k ∈ Finset.range (2 * l + 1), YY l k θ φ θ' φ') =
        ∑ k ∈ Finset.range (2 * l + 1),
          (((tOf l (Int.natAbs (mOf l k)) (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((mOf l k) : ℂ) * ((((φ - φ') : ℝ) : ℂ))) :=
      Finset.sum_congr rfl hterm
    have step2 : (∑ k ∈ Finset.range (2 * l + 1),
          (((tOf l (Int.natAbs (mOf l k)) (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((mOf l k) : ℂ) * ((((φ - φ') : ℝ) : ℂ)))) =
        (((tOf l 0 (Real.cos θ) (Real.cos θ') +
            2 * ∑ m ∈ Finset.Icc 1 l,
              tOf l m (Real.cos θ) (Real.cos θ') * Real.cos ((m : ℝ) * (φ - φ'))) : ℝ) : ℂ) :=
      pair_sum l (fun j => tOf l j (Real.cos θ) (Real.cos θ')) (φ - φ')
    have step3 : (((tOf l 0 (Real.cos θ) (Real.cos θ') +
            2 * ∑ m ∈ Finset.Icc 1 l,
              tOf l m (Real.cos θ) (Real.cos θ') * Real.cos ((m : ℝ) * (φ - φ'))) : ℝ) : ℂ) =
        (((2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ * Real.cos θ' + Real.sqrt (1 - Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos θ' ^ 2) * Real.cos (φ - φ')) : ℝ) : ℂ) := by
      rw [per_l l (Real.cos θ) (Real.cos θ') (φ - φ') hx hy]
    rw [step1, step2, step3, hsqθ, hsqθ']
  rw [Finset.sum_congr rfl hper]
  rw [(Complex.ofReal_sum _ _).symm]


end SphereLib.Slepian.Internal.AdditionTheorem.Proof
