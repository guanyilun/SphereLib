import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.CapMoments.ZonalMomentIdentity
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialRecurrence
import SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity

/-! leaf KENV_whole of blueprint KENV -/

namespace SphereLib.Internal.Crossing.LegendreKernelEnvelope

theorem kenv_cd (L : ℕ) (x : ℝ) :
    (1 - x) * (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x) =
      ((L : ℝ) + 1) * ((SphereLib.Slepian.legendrePoly L).eval x -
        (SphereLib.Slepian.legendrePoly (L + 1)).eval x) :=
  SphereLib.Internal.CapMoments.ZonalMomentIdentity.MOMID_sum_recurrence L x

theorem kenv_core_zero (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    ((0 : ℝ) + 1) *
      ((SphereLib.Slepian.legendrePoly 0).eval (Real.cos θ) -
        (SphereLib.Slepian.legendrePoly (0 + 1)).eval (Real.cos θ)) ^ 2 * Real.cos (θ / 2) ≤
      2 * Real.sin (θ / 2) := by
  have hP0 : (SphereLib.Slepian.legendrePoly 0).eval (Real.cos θ) = 1 := by
    simpa [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P] using
      SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialRecurrence.main.1 (Real.cos θ)
  have hP1 : (SphereLib.Slepian.legendrePoly (0 + 1)).eval (Real.cos θ) = Real.cos θ := by
    simpa [SphereLib.Internal.Foundations.TotalVarianceLaw.Defs.t2P, Nat.zero_add] using
      SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialRecurrence.main.2.1 (Real.cos θ)
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hπ]⟩
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h
    linarith
  rw [hP0, hP1, h1]
  have h2sc : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ≤
      Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (θ / 2) - Real.cos (θ / 2))]
  have hsq : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  have hsle : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one (θ / 2)
  have hB : 2 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2) ≤ 1 := by
    have hring : 2 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2) =
        Real.sin (θ / 2) ^ 2 * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by ring
    have hstep : Real.sin (θ / 2) ^ 2 * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ≤
        Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h2sc (sq_nonneg _)
    have hstep2 : Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) =
        Real.sin (θ / 2) ^ 2 := by rw [hsq]; ring
    have hstep3 : Real.sin (θ / 2) ^ 2 ≤ 1 := by nlinarith [hsle, hs]
    linarith [hring, hstep, hstep2, hstep3]
  have hcalc : ((0 : ℝ) + 1) * (2 * Real.sin (θ / 2) ^ 2) ^ 2 * Real.cos (θ / 2) =
      2 * Real.sin (θ / 2) * (2 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2)) := by ring
  rw [hcalc]
  have h2s : (0 : ℝ) ≤ 2 * Real.sin (θ / 2) := by positivity
  have hprod : 2 * Real.sin (θ / 2) * (2 * Real.sin (θ / 2) ^ 3 * Real.cos (θ / 2)) ≤
      2 * Real.sin (θ / 2) * 1 := mul_le_mul_of_nonneg_left hB h2s
  linarith [hprod]

theorem kenv_stmt_iff_norm (L : ℕ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    (((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
        ≤ 1 / (16 * Real.pi ^ 2) * ((L : ℝ) + 1) / (Real.sin θ * Real.sin (θ / 2) ^ 2)) ↔
      ((∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
        * (Real.sin θ * Real.sin (θ / 2) ^ 2) ≤ (L : ℝ) + 1) := by
  set S : ℝ := ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)
  set N : ℝ := (L : ℝ) + 1
  set s : ℝ := Real.sin (θ / 2)
  set st : ℝ := Real.sin θ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hst : 0 < st := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hpos1 : (0 : ℝ) < 16 * Real.pi ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < st * s ^ 2 := by positivity
  have hmulpos : (0 : ℝ) < (16 * Real.pi ^ 2) * (st * s ^ 2) := mul_pos hpos1 hpos2
  have hpow : ((1 : ℝ) / (4 * Real.pi)) ^ 2 = 1 / (16 * Real.pi ^ 2) := by field_simp; ring
  have hlhs : ((1 / (4 * Real.pi)) * S) ^ 2 = S ^ 2 / (16 * Real.pi ^ 2) := by
    rw [mul_pow, hpow]
    field_simp
  have e1 : S ^ 2 / (16 * Real.pi ^ 2) * ((16 * Real.pi ^ 2) * (st * s ^ 2)) =
      S ^ 2 * (st * s ^ 2) := by field_simp
  have e2 : (1 / (16 * Real.pi ^ 2) * N / (st * s ^ 2)) *
      ((16 * Real.pi ^ 2) * (st * s ^ 2)) = N := by field_simp
  constructor
  · intro hle
    rw [hlhs] at hle
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hmulpos)
    rw [e1, e2] at hm
    exact hm
  · intro hnorm
    have hm : S ^ 2 / (16 * Real.pi ^ 2) * ((16 * Real.pi ^ 2) * (st * s ^ 2)) ≤
        (1 / (16 * Real.pi ^ 2) * N / (st * s ^ 2)) * ((16 * Real.pi ^ 2) * (st * s ^ 2)) := by
      rw [e1, e2]
      exact hnorm
    rw [hlhs]
    exact (mul_le_mul_iff_of_pos_right hmulpos).1 hm

theorem kenv_norm_iff (L : ℕ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    ((∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
      * (Real.sin θ * Real.sin (θ / 2) ^ 2) ≤ (L : ℝ) + 1) ↔
    (((L : ℝ) + 1) *
      ((SphereLib.Slepian.legendrePoly L).eval (Real.cos θ) -
        (SphereLib.Slepian.legendrePoly (L + 1)).eval (Real.cos θ)) ^ 2 * Real.cos (θ / 2) ≤
      2 * Real.sin (θ / 2)) := by
  set S : ℝ := ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)
  set N : ℝ := (L : ℝ) + 1
  set d : ℝ := (SphereLib.Slepian.legendrePoly L).eval (Real.cos θ) -
    (SphereLib.Slepian.legendrePoly (L + 1)).eval (Real.cos θ)
  set s : ℝ := Real.sin (θ / 2)
  set c : ℝ := Real.cos (θ / 2)
  set st : ℝ := Real.sin θ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith [Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hπ]⟩
  have hst : 0 < st := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hN : 0 < N := by positivity
  have h1 : 1 - Real.cos θ = 2 * s ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h
    linarith
  have h2 : st = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h
    exact h
  have hcd : (1 - Real.cos θ) * S = N * d := kenv_cd L (Real.cos θ)
  have hS : 2 * s ^ 2 * S = N * d := by rw [← h1]; exact hcd
  have hsq : (2 * s ^ 2 * S) ^ 2 = (N * d) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hS
  have hexp : (2 * s ^ 2 * S) ^ 2 = 2 ^ 2 * (s ^ 2) ^ 2 * S ^ 2 := by ring
  have hexp2 : (N * d) ^ 2 = N ^ 2 * d ^ 2 := by ring
  have hs2sq : 2 ^ 2 * (s ^ 2) ^ 2 * S ^ 2 = N ^ 2 * d ^ 2 := by
    rw [← hexp, ← hexp2]
    exact hsq
  have hident : 2 * s * (S ^ 2 * (st * s ^ 2)) = N * (N * d ^ 2 * c) := by
    rw [h2]
    have hL : 2 * s * (S ^ 2 * (2 * s * c * s ^ 2)) = c * (2 ^ 2 * (s ^ 2) ^ 2 * S ^ 2) := by ring
    have hR : N * (N * d ^ 2 * c) = c * (N ^ 2 * d ^ 2) := by ring
    rw [hL, hR, hs2sq]
  have h2s : (0 : ℝ) < 2 * s := mul_pos two_pos hs
  constructor
  · intro hnorm
    have h := mul_le_mul_of_nonneg_left hnorm (le_of_lt h2s)
    rw [hident] at h
    have hR2 : 2 * s * N = N * (2 * s) := by ring
    rw [hR2] at h
    exact (mul_le_mul_iff_of_pos_left hN).1 h
  · intro hcore
    have h : N * (N * d ^ 2 * c) ≤ N * (2 * s) := mul_le_mul_of_nonneg_left hcore (le_of_lt hN)
    rw [← hident] at h
    have hL2 : N * (2 * s) = 2 * s * N := by ring
    rw [hL2] at h
    exact (mul_le_mul_iff_of_pos_left h2s).1 h

theorem main_of_core
    (hcore : ∀ (L : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      ((L : ℝ) + 1) *
        ((SphereLib.Slepian.legendrePoly L).eval (Real.cos θ) -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval (Real.cos θ)) ^ 2 * Real.cos (θ / 2) ≤
        2 * Real.sin (θ / 2)) :
    ∀ (L : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      ((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
        ≤ 1 / (16 * Real.pi ^ 2) * ((L : ℝ) + 1) / (Real.sin θ * Real.sin (θ / 2) ^ 2) := by
  intro L θ h0 hπ
  exact (kenv_stmt_iff_norm L θ h0 hπ).2 ((kenv_norm_iff L θ h0 hπ).2 (hcore L θ h0 hπ))

theorem core_of_main
    (hmain : ∀ (L : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      ((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
        ≤ 1 / (16 * Real.pi ^ 2) * ((L : ℝ) + 1) / (Real.sin θ * Real.sin (θ / 2) ^ 2)) :
    ∀ (L : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      ((L : ℝ) + 1) *
        ((SphereLib.Slepian.legendrePoly L).eval (Real.cos θ) -
          (SphereLib.Slepian.legendrePoly (L + 1)).eval (Real.cos θ)) ^ 2 * Real.cos (θ / 2) ≤
        2 * Real.sin (θ / 2) := by
  intro L θ h0 hπ
  exact (kenv_norm_iff L θ h0 hπ).1 ((kenv_stmt_iff_norm L θ h0 hπ).1 (hmain L θ h0 hπ))


theorem kenv_pred (L : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - x^2) * (SphereLib.Slepian.legendrePoly (L+1)).derivative.eval x =
      ((L : ℝ)+1) * ((SphereLib.Slepian.legendrePoly L).eval x -
        x * (SphereLib.Slepian.legendrePoly (L+1)).eval x) := by
  let θ := Real.arccos x
  have hc : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hs : Real.sin θ ^ 2 = 1 - x^2 := by
    linarith [Real.sin_sq_add_cos_sq θ, congrArg (fun y : ℝ => y^2) hc]
  have h := SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity.p217Pred (L+1) 0 0 θ
    (by omega) (by simp; positivity) (by simp; positivity)
  change ((L+1 : ℕ) : ℝ) * Real.sin θ *
      deriv (fun t => SphereLib.Wigner.smallD (L+1) 0 0 t) θ = _ at h
  simp only [SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity.p217D,
    SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity.p217A, SphereLib.Wigner.smallD_zero_zero,
    Int.cast_zero, mul_zero, sub_zero, Nat.add_sub_cancel] at h
  rw [SphereLib.Slepian.Internal.BulkVariance.AngularEquation.t3_poly_cos_deriv, hc] at h
  simp only [SphereLib.Wigner.smallDAlpha, Int.cast_zero, mul_zero, sub_zero] at h
  have hN : 0 < (L : ℝ) + 1 := by positivity
  simp only [Nat.cast_add, Nat.cast_one] at h
  simp only [zero_pow (show (2 : ℕ) ≠ 0 by decide), sub_zero] at h
  rw [Real.sqrt_mul_self (sq_nonneg ((L : ℝ) + 1))] at h
  have hh : ((L : ℝ) + 1)^2 / ((L : ℝ) + 1) = (L : ℝ) + 1 := by field_simp
  rw [hh] at h
  apply (mul_left_cancel₀ hN.ne' : ((L : ℝ) + 1) * _ = _ → _)
  rw [← hs]
  linear_combination -h

noncomputable def kenvG (L : ℕ) : Polynomial ℝ :=
  let p := SphereLib.Slepian.legendrePoly (L+1)
  (-p) + Polynomial.C (1 / ((L : ℝ)+1)) * (1 + Polynomial.X) * p.derivative

theorem kenv_G_eval (L : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (kenvG L).eval x * ((L : ℝ)+1) =
      ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval x := by
  have hn : ((L : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx.2.ne')
  rw [kenv_cd]
  simp only [kenvG, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
  have h := kenv_pred L x hx
  generalize (SphereLib.Slepian.legendrePoly (L+1)).eval x = p at h ⊢
  generalize (SphereLib.Slepian.legendrePoly (L+1)).derivative.eval x = d at h ⊢
  generalize (SphereLib.Slepian.legendrePoly L).eval x = a at h ⊢
  generalize (L : ℝ)+1 = n at hn h ⊢
  rw [show (-p + 1/n * (1+x)*d)*n = -p*n + (1+x)*d by field_simp]
  linear_combination h

theorem kenv_ode_ring {R : Type} [CommRing R] (x n c p a b d : R)
    (h : (1-x^2)*b - 2*x*a + n*(n+1)*p = 0)
    (hd : (1-x^2)*d - 4*x*b + (n*(n+1)-2)*a = 0)
    (hc : c*n = 1) :
    (1-x^2)*(-b+c*b+c*b+c*(1+x)*d) -
    (1+3*x)*(-a+c*a+c*(1+x)*b) + (n^2-1)*(-p+c*(1+x)*a) = 0 := by
  linear_combination (-1+c)*h + c*(1+x)*hd - ((n+1)*p+(1+x)*a)*hc

theorem kenv_G_ode (L : ℕ) :
    (1 - Polynomial.X^2) * (kenvG L).derivative.derivative -
      (1 + Polynomial.C 3 * Polynomial.X) * (kenvG L).derivative +
      Polynomial.C (((L : ℝ)+1)^2-1) * kenvG L = 0 := by
  let N : ℝ := (L : ℝ)+1
  let p := SphereLib.Slepian.legendrePoly (L+1)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hinv : Polynomial.C (1/N) * Polynomial.C N = (1 : Polynomial ℝ) := by
    rw [← Polynomial.C_mul, one_div_mul_cancel hN, Polynomial.C_1]
  have hp : (1-Polynomial.X^2) * p.derivative.derivative -
      Polynomial.C 2 * Polynomial.X * p.derivative + Polynomial.C (N*(N+1)) * p = 0 := by
    simpa [p, N, Nat.cast_add] using
      SphereLib.Slepian.Internal.BulkVariance.PolynomialOde.t3legendrePoly_ode (L+1)
  have hdp := congrArg Polynomial.derivative hp
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_zero, Polynomial.derivative_pow, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat] at hdp
  rw [kenvG]
  change _ * (-p + Polynomial.C (1/N) * (1 + Polynomial.X) * p.derivative).derivative.derivative -
    _ * (-p + Polynomial.C (1/N) * (1 + Polynomial.X) * p.derivative).derivative +
    Polynomial.C (N^2-1) * (-p + Polynomial.C (1/N) * (1 + Polynomial.X) * p.derivative) = _
  rw [Polynomial.C_sub, Polynomial.C_pow, Polynomial.C_1]
  simp only [Polynomial.derivative_neg, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_one,
    Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, zero_add, one_mul,
    Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1] at hp ⊢
  simp only [show (2 - 1 : ℕ) = 1 by decide, pow_one, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1] at hdp
  have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := (Polynomial.C_ofNat 2).symm
  have h3 : (3 : Polynomial ℝ) = Polynomial.C 3 := (Polynomial.C_ofNat 3).symm
  rw [← h2] at hp hdp
  rw [← h3]
  have h := kenv_ode_ring Polynomial.X (Polynomial.C N) (Polynomial.C (1/N)) p
    p.derivative p.derivative.derivative p.derivative.derivative.derivative
    (by linear_combination hp) (by linear_combination hdp) hinv
  linear_combination h

theorem kenv_eval_sum {ι : Type} (s : Finset ι) (F : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x :=
  map_sum (Polynomial.evalRingHom x) F s

theorem kenv_G_poly (L : ℕ) :
    Polynomial.C ((L : ℝ) + 1) * kenvG L = ∑ l ∈ Finset.range (L + 1),
      Polynomial.C (2 * (l : ℝ) + 1) * SphereLib.Slepian.legendrePoly l := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change _ = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, kenv_eval_sum]
  rw [mul_comm]
  exact kenv_G_eval L x hx

noncomputable def kenvR (L : ℕ) : ℝ := 1 / ((L : ℝ) + 1)^2

noncomputable def kenvF (L : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / ((L : ℝ) + 1)) *
    (kenvG L).comp (1 - Polynomial.C (2 * kenvR L) * Polynomial.X)

theorem kenv_F_eval (L : ℕ) (x : ℝ) :
    (kenvF L).eval x * ((L : ℝ) + 1)^2 =
      ∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (1 - 2 * kenvR L * x) := by
  have h := congrArg (Polynomial.eval (1 - 2 * kenvR L * x)) (kenv_G_poly L)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, kenv_eval_sum] at h
  rw [← h]
  simp only [kenvF, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  have hn : ((L : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem kenv_F_zero (L : ℕ) : (kenvF L).coeff 0 = 1 := by
  have h := kenv_F_eval L 0
  simp only [mul_zero, sub_zero, SphereLib.Slepian.Internal.CapGram.t1_endpoint, mul_one] at h
  have hh := SphereLib.Slepian.Internal.CapGram.t1_sum_odd L
  have hsum : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1)) = ((L : ℝ) + 1)^2 := by
    rw [← Finset.sum_div] at hh
    linarith
  rw [hsum, ← Polynomial.coeff_zero_eq_eval_zero] at h
  exact mul_right_cancel₀ (by positivity : ((L : ℝ) + 1)^2 ≠ 0) (h.trans (one_mul _).symm)

theorem kenv_affine_ode (p : Polynomial ℝ) (r a c : ℝ) (hr : r ≠ 0)
    (har : r*a = 1-r)
    (h : (1-Polynomial.X^2)*p.derivative.derivative -
      (1+Polynomial.C 3*Polynomial.X)*p.derivative + Polynomial.C a*p = 0) :
    let f := Polynomial.C c * p.comp (1-Polynomial.C (2*r)*Polynomial.X)
    Polynomial.X * (1-Polynomial.C r*Polynomial.X) * f.derivative.derivative +
      (Polynomial.C 2-Polynomial.C (3*r)*Polynomial.X)*f.derivative + Polynomial.C (1-r)*f = 0 := by
  dsimp only
  apply Polynomial.funext
  intro x
  have e := congrArg (Polynomial.eval (1-2*r*x)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at e
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, mul_one, sub_zero, Polynomial.derivative_zero,
    Polynomial.derivative_neg, add_zero, mul_zero, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_zero]
  linear_combination c*r*e - c*p.eval (1-2*r*x)*har

theorem kenv_F_ode (L : ℕ) :
    let r := kenvR L
    let f := kenvF L
    Polynomial.X * (1-Polynomial.C r*Polynomial.X) * f.derivative.derivative +
      (Polynomial.C 2-Polynomial.C (3*r)*Polynomial.X)*f.derivative + Polynomial.C (1-r)*f = 0 := by
  have hN : ((L : ℝ) + 1)^2 ≠ 0 := by positivity
  exact kenv_affine_ode (kenvG L) (kenvR L) (((L : ℝ) + 1)^2-1) (1/((L : ℝ)+1))
    (by unfold kenvR; positivity) (by unfold kenvR; field_simp) (kenv_G_ode L)

theorem kenv_coeff_ode (p : Polynomial ℝ) (r : ℝ) (j : ℕ)
    (h : Polynomial.X * (1 - Polynomial.C r * Polynomial.X) * p.derivative.derivative +
      (Polynomial.C 2 - Polynomial.C (3*r)*Polynomial.X)*p.derivative + Polynomial.C (1-r)*p = 0) :
    ((j : ℝ)+1)*((j : ℝ)+2)*p.coeff (j+1) + (1-r*((j : ℝ)+1)^2)*p.coeff j = 0 := by
  have he : Polynomial.X * (1 - Polynomial.C r * Polynomial.X) * p.derivative.derivative +
      (Polynomial.C 2 - Polynomial.C (3*r)*Polynomial.X)*p.derivative + Polynomial.C (1-r)*p =
      Polynomial.X*p.derivative.derivative - Polynomial.C r*(Polynomial.X^2*p.derivative.derivative) +
      Polynomial.C 2*p.derivative - Polynomial.C (3*r)*(Polynomial.X*p.derivative) + Polynomial.C (1-r)*p := by ring
  rw [he] at h
  have h := congrArg (fun q : Polynomial ℝ => q.coeff j) h
  cases j with
  | zero =>
      simp [Polynomial.coeff_derivative, Polynomial.coeff_X_pow_mul'] at h ⊢
      linarith
  | succ j =>
      cases j with
      | zero =>
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
            Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero] at h
          norm_num at h ⊢
          linear_combination h
      | succ j =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative,
            Polynomial.coeff_zero, Nat.cast_succ] at h ⊢
          linear_combination h

theorem kenv_R_bounds (L : ℕ) (hL : 1 ≤ L) : 0 < kenvR L ∧ kenvR L ≤ 1/4 := by
  have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  unfold kenvR
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((L : ℝ)-1)]

theorem kenv_sign_step (L j : ℕ) :
    let r := kenvR L
    let a := fun k : ℕ => (-1 : ℝ)^k * (kenvF L).coeff k
    ((j : ℝ)+1)*((j : ℝ)+2)*a (j+1) = (1-r*((j : ℝ)+1)^2)*a j := by
  dsimp only
  rw [pow_succ]
  linear_combination -((-1 : ℝ)^j) * kenv_coeff_ode (kenvF L) (kenvR L) j (kenv_F_ode L)

theorem kenv_sign_nonneg (L : ℕ) :
    let a := fun k : ℕ => (-1 : ℝ)^k * (kenvF L).coeff k
    ∀ j, 0 ≤ a j ∧ (L < j → a j = 0) := by
  let a := fun k : ℕ => (-1 : ℝ)^k * (kenvF L).coeff k
  change ∀ j, 0 ≤ a j ∧ (L < j → a j = 0)
  intro j
  induction j with
  | zero => simp [a, kenv_F_zero]
  | succ j ih =>
      have he : ((j : ℝ)+1)*((j : ℝ)+2)*a (j+1) = (1-kenvR L*((j : ℝ)+1)^2)*a j := kenv_sign_step L j
      have hpos : 0 < ((j : ℝ)+1)*((j : ℝ)+2) := by positivity
      by_cases hj : j < L
      · have hle : (j : ℝ)+1 ≤ (L : ℝ)+1 := by exact_mod_cast (show j+1 ≤ L+1 by omega)
        have hrat : 0 ≤ 1-kenvR L*((j : ℝ)+1)^2 := by
          unfold kenvR
          rw [one_div_mul_eq_div]
          have ht : ((j : ℝ)+1)^2 ≤ ((L : ℝ)+1)^2 := by gcongr
          have := (div_le_one (show 0 < ((L : ℝ)+1)^2 by positivity)).2 ht
          linarith
        exact ⟨nonneg_of_mul_nonneg_right (he ▸ mul_nonneg hrat ih.1) hpos, by omega⟩
      · have hz : (1-kenvR L*((j : ℝ)+1)^2)*a j = 0 := by
          rcases eq_or_lt_of_le (show L ≤ j by omega) with h | h
          · subst j
            unfold kenvR
            have hh : ((L : ℝ)+1)^2 ≠ 0 := by positivity
            rw [one_div_mul_cancel hh, sub_self, zero_mul]
          · rw [ih.2 h, mul_zero]
        have hh := (mul_eq_zero.mp (he.trans hz)).resolve_left hpos.ne'
        exact ⟨hh.ge, fun _ => hh⟩

theorem kenv_alternating (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, a (j+1) ≤ a j) (n k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, (-1 : ℝ)^i * a (k+i) ∧
      (∑ i ∈ Finset.range n, (-1 : ℝ)^i * a (k+i)) ≤ a k := by
  induction n generalizing k with
  | zero => simpa using ha k
  | succ n ih =>
      have e : (∑ i ∈ Finset.range (n+1), (-1 : ℝ)^i * a (k+i)) =
          a k - ∑ i ∈ Finset.range n, (-1 : ℝ)^i * a (k+1+i) := by
        rw [Finset.sum_range_succ']
        simp only [pow_succ, add_zero, pow_zero, one_mul]
        rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show k+(i+1) = k+1+i by omega]
        ring
      rw [e]
      constructor <;> linarith [(ih (k+1)).1, (ih (k+1)).2, hd k]

theorem kenv_alternating_eval (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, a (j+1) ≤ a j) (n : ℕ) :
    a 0 - a 1 ≤ (∑ i ∈ Finset.range (n+2), (-1 : ℝ)^i * a i) ∧
      (∑ i ∈ Finset.range (n+2), (-1 : ℝ)^i * a i) ≤ a 0 - a 1 + a 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have e : (∑ i ∈ Finset.range n, (-1 : ℝ)^(i+1+1) * a (i+1+1)) =
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * a (2+i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show i+1+1 = 2+i by omega, pow_add]
    ring
  rw [e]
  simp only [pow_zero, one_mul, zero_add, pow_one]
  have hh := kenv_alternating a ha hd n 2
  constructor <;> linarith

theorem kenv_series_bounds (L : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let r := kenvR L
    let f := kenvF L
    let a := (1-r)/2
    let b := (1-r)*(1-4*r)/12
    (1-a*x ≤ f.eval x ∧ f.eval x ≤ 1-a*x+b*x^2) ∧
      (-a ≤ f.derivative.eval x ∧ f.derivative.eval x ≤ -a+2*b*x) := by
  let r := kenvR L
  let f := kenvF L
  let a := fun j : ℕ => (-1 : ℝ)^j * f.coeff j
  change (1-((1-r)/2)*x ≤ f.eval x ∧ f.eval x ≤ 1-((1-r)/2)*x+(1-r)*(1-4*r)/12*x^2) ∧
    (-((1-r)/2) ≤ f.derivative.eval x ∧ f.derivative.eval x ≤ -((1-r)/2)+2*((1-r)*(1-4*r)/12)*x)
  have hsign : ∀ j, 0 ≤ a j ∧ (L < j → a j = 0) := kenv_sign_nonneg L
  have hstep (j : ℕ) : ((j : ℝ)+1)*((j : ℝ)+2)*a (j+1) = (1-r*((j : ℝ)+1)^2)*a j := kenv_sign_step L j
  have hr : 0 < r := by dsimp [r, kenvR]; positivity
  have hbound (j : ℕ) : ((j : ℝ)+1)*((j : ℝ)+2)*a (j+1) ≤ a j := by
    rw [hstep]
    exact mul_le_of_le_one_left (hsign j).1 (by nlinarith only [mul_nonneg hr.le (sq_nonneg ((j : ℝ)+1))])
  have hj (j : ℕ) : (0 : ℝ) ≤ j := by positivity
  have ha0 : a 0 = 1 := by simp [a, f, kenv_F_zero]
  have ha1 : a 1 = (1-r)/2 := by
    have h := hstep 0
    norm_num [ha0] at h
    linarith
  have ha2 : a 2 = (1-r)*(1-4*r)/12 := by
    have hh := hstep 1
    norm_num at hh
    rw [ha1] at hh
    nlinarith only [hh]
  have hsg (j : ℕ) : (-1 : ℝ)^j * a j = f.coeff j := by
    dsimp [a]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  let w := fun j : ℕ => a j * x^j
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (hsign j).1 (pow_nonneg hx _)
  have hwd (j : ℕ) : w (j+1) ≤ w j := by
    have hle : a (j+1) ≤ a j := by
      have hc : 1 ≤ ((j : ℝ)+1)*((j : ℝ)+2) := by nlinarith [sq_nonneg (j : ℝ), hj j]
      have hi := mul_le_mul_of_nonneg_right hc (hsign (j+1)).1
      linarith [hbound j]
    dsimp [w]
    rw [pow_succ, show a (j+1)*(x^j*x) = (x*a (j+1))*x^j by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hsign (j+1)).1 hx').trans hle) (pow_nonneg hx _)
  have hf := kenv_alternating_eval w hw hwd f.natDegree
  have eqf : f.eval x = ∑ j ∈ Finset.range (f.natDegree+2), (-1 : ℝ)^j * w j := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < f.natDegree+2)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show w j = a j*x^j by rfl, ← mul_assoc, hsg]
  let v := fun j : ℕ => ((j : ℝ)+1)*a (j+1)*x^j
  have hv (j : ℕ) : 0 ≤ v j := mul_nonneg (mul_nonneg (by positivity) (hsign (j+1)).1) (pow_nonneg hx _)
  have hvd (j : ℕ) : v (j+1) ≤ v j := by
    have hle : ((j : ℝ)+2)*a (j+2) ≤ ((j : ℝ)+1)*a (j+1) := by
      have h := hbound (j+1)
      push_cast at h
      have h1 : 1 ≤ (j : ℝ)+3 := by linarith [hj j]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (show 0 ≤ (j : ℝ)+2 by positivity) (hsign (j+2)).1)
      have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ (j : ℝ)+1 by linarith [hj j]) (hsign (j+1)).1
      nlinarith only [h, h2, h3]
    dsimp [v]
    push_cast
    rw [pow_succ]
    have hh : ((j : ℝ)+1+1)*a (j+1+1) = ((j : ℝ)+2)*a (j+2) := by ring_nf
    rw [hh]
    calc
      _ = (x * (((j : ℝ)+2)*a (j+2))) * x^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (mul_nonneg (by positivity) (hsign (j+2)).1) hx').trans hle) (pow_nonneg hx _)
  have hd := kenv_alternating v hv hvd (f.derivative.natDegree+1) 1
  have eqd : f.derivative.eval x = -(v 0 - ∑ j ∈ Finset.range (f.derivative.natDegree+1), (-1 : ℝ)^j * v (1+j)) := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.derivative.natDegree < f.derivative.natDegree+2)]
    have hh := Finset.sum_range_succ' (f := fun j => f.derivative.coeff j * x^j) (n := f.derivative.natDegree+1)
    rw [hh, neg_sub]
    have h0 : f.derivative.coeff 0 * x^0 = -v 0 := by
      simp [v, Polynomial.coeff_derivative, a]
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_derivative]
    dsimp [v]
    rw [show j+1 = 1+j by omega]
    push_cast
    have h := hsg (1+j+1)
    rw [show 1+j+1 = j+2 by omega, pow_add] at h
    norm_num at h
    rw [show 1+j+1 = j+2 by omega, ← h]
    ring
  rw [eqf, eqd]
  dsimp [w] at hf
  simp only [ha0, ha1, ha2, pow_zero, pow_one, mul_one, one_mul] at hf
  dsimp [v] at hd ⊢
  norm_num [ha1, ha2] at hd ⊢
  exact ⟨⟨by linarith [hf.1], hf.2⟩, by constructor <;> linarith [hd.1, hd.2]⟩

def keD (r x : ℝ) := x * (1-r*x)
noncomputable def keK (r x : ℝ) := Real.sqrt (keD r x)
noncomputable def keA (r x : ℝ) := Real.sqrt (2*x*keK r x)
noncomputable def keG (r x : ℝ) := (3-4*r*x)/(4*keD r x)
noncomputable def keQ (r x : ℝ) := 1-3/(16*x)+r/(16*(1-r*x))
noncomputable def keW (r : ℝ) (p : Polynomial ℝ) (x : ℝ) := keA r x * p.eval x
noncomputable def keV (r : ℝ) (p : Polynomial ℝ) (x : ℝ) :=
  keK r x * keA r x * (p.derivative.eval x + keG r x * p.eval x)

theorem ke_k_sq {r x : ℝ} (hx : 0 < x) (hy : 0 < 1-r*x) : keK r x ^ 2 = keD r x :=
  Real.sq_sqrt (mul_pos hx hy).le

theorem ke_k_pos {r x : ℝ} (hx : 0 < x) (hy : 0 < 1-r*x) : 0 < keK r x :=
  Real.sqrt_pos.2 (mul_pos hx hy)

theorem ke_a_sq {r x : ℝ} (hx : 0 < x) (hy : 0 < 1-r*x) : keA r x ^ 2 = 2*x*keK r x :=
  Real.sq_sqrt (by have := ke_k_pos hx hy; positivity)

theorem ke_derivs {r x : ℝ} (p : Polynomial ℝ) (hx : 0 < x) (hy : 0 < 1-r*x)
    (ho : keD r x * p.derivative.derivative.eval x + (2-3*r*x)*p.derivative.eval x + (1-r)*p.eval x = 0) :
    HasDerivAt (keW r p) (keV r p x / keK r x) x ∧
      HasDerivAt (keV r p) (-(keQ r x * keW r p x / keK r x)) x := by
  let d := keD r x
  let k := keK r x
  let a := keA r x
  let g := keG r x
  let h := 1-2*r*x
  have hd : 0 < d := mul_pos hx hy
  have hk : 0 < k := ke_k_pos hx hy
  have hks : k^2 = d := ke_k_sq hx hy
  have has : a^2 = 2*x*k := ke_a_sq hx hy
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity : 0 < 2*x*k)
  have dd : HasDerivAt (keD r) h x := by
    unfold keD h
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul r)) using 1 <;>
      first | (funext y; change y*(1-r*y) = y*(1-r*y); rfl) | (simp [id]; ring)
  have dk : HasDerivAt (keK r) (h/(2*k)) x := dd.sqrt hd.ne'
  have da0 : HasDerivAt (fun y => 2*y*keK r y) (2*k+2*x*(h/(2*k))) x := by
    simpa only [id, k, Pi.mul_def, mul_one] using (((hasDerivAt_id x).const_mul 2).mul dk)
  have da : HasDerivAt (keA r) (a*g) x := by
    unfold keA
    convert da0.sqrt (show 2*x*keK r x ≠ 0 by positivity) using 1
    change a*g = (2*k+2*x*(h/(2*k)))/(2*a)
    apply (eq_div_iff (by positivity : 2*a ≠ 0)).2
    calc
      a*g*(2*a) = 2*a^2*g := by ring
      _ = 2*k+2*x*(h/(2*k)) := by
        rw [has]
        dsimp [g, keG, h]
        rw [← show d = keD r x by rfl, ← hks]
        have he : k^2 = x*(1-r*x) := hks
        field_simp
        nlinarith only [he]
  let gp := ((-4*r)*d-(3-4*r*x)*h)/(4*d^2)
  have dg : HasDerivAt (keG r) gp x := by
    have hnum : HasDerivAt (fun y => 3-4*r*y) (-4*r) x := by
      convert (hasDerivAt_const x (3:ℝ)).sub ((hasDerivAt_id x).const_mul (4*r)) using 1 <;> first | rfl | (funext y; simp [id]) | simp [id]
    unfold keG
    convert hnum.div (dd.const_mul 4) (show 4*d ≠ 0 by positivity) using 1
    change gp = _
    unfold gp
    ring
  have dp := p.hasDerivAt x
  have dp' := p.derivative.hasDerivAt x
  constructor
  · unfold keW
    convert da.mul dp using 1
    change k*a*(p.derivative.eval x + g*p.eval x)/k = _
    field_simp
    ring
  · unfold keV
    convert (dk.mul da).mul (dp'.add (dg.mul dp)) using 1
    change -(keQ r x*(a*p.eval x)/k) =
      (h/(2*k)*a + k*(a*g))*(p.derivative.eval x+g*p.eval x) +
        k*a*(p.derivative.derivative.eval x+(gp*p.eval x+g*p.derivative.eval x))
    have e1 : h/2 + 2*d*g = 2-3*r*x := by
      dsimp [g, keG, h, d, keD]
      field_simp
      <;> ring
    have e2 : h/2*g+d*(g^2+gp)+keQ r x = 1-r := by
      dsimp [g, keG, gp, h, d, keD, keQ]
      field_simp
      <;> ring
    apply (mul_right_cancel₀ hk.ne' : _ * k = _ * k → _)
    generalize p.eval x = y at ho ⊢
    generalize p.derivative.eval x = y' at ho ⊢
    generalize p.derivative.derivative.eval x = y'' at ho ⊢
    change d*y''+(2-3*r*x)*y'+(1-r)*y = 0 at ho
    rw [neg_mul, div_mul_cancel₀ _ hk.ne']
    have ee : ((h/(2*k)*a + k*(a*g))*(y'+g*y) + k*a*(y''+(gp*y+g*y'))) * k =
        a * ((h/2+k^2*g)*(y'+g*y) + k^2*(y''+(gp*y+g*y'))) := by
      field_simp
      <;> ring
    rw [ee, hks]
    linear_combination -a*ho - a*y'*e1 - a*y*e2

theorem ke_q_deriv {r x : ℝ} (hx : 0 < x) (hy : 0 < 1-r*x) :
    HasDerivAt (keQ r) (3/(16*x^2)+r^2/(16*(1-r*x)^2)) x := by
  have d1 := (hasDerivAt_const x (3:ℝ)).div ((hasDerivAt_id x).const_mul 16)
    (show 16*x ≠ 0 by positivity)
  have d2 := (hasDerivAt_const x r).div
    (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul r)).const_mul 16)
    (show 16*(1-r*x) ≠ 0 by positivity)
  unfold keQ
  convert ((hasDerivAt_const x (1:ℝ)).sub d1).add d2 using 1
  · rfl
  · change _ = (0 - ((0 * (16*x) - 3*(16*1))/(16*x)^2)) + (0*(16*(1-r*x))-r*(16*(0-r*1)))/(16*(1-r*x))^2
    field_simp
    <;> ring

theorem ke_q_bound {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) (hy : 0 < 1-r*x) :
    13/16 ≤ keQ r x := by
  have h : 3/(16*x) ≤ (3:ℝ)/16 := by
    apply (div_le_iff₀ (show 0 < 16*x by positivity)).2
    linarith
  have h' : 0 ≤ r/(16*(1-r*x)) := by positivity
  unfold keQ
  linarith

theorem ke_energy_deriv {w v q : ℝ → ℝ} {x k q' : ℝ} (hk : k ≠ 0) (hq : q x ≠ 0)
    (hw : HasDerivAt w (v x / k) x) (hv : HasDerivAt v (-(q x*w x/k)) x)
    (hdq : HasDerivAt q q' x) :
    HasDerivAt (fun y => w y ^ 2 + v y ^ 2 / q y) (-q' * v x ^ 2 / q x ^ 2) x := by
  convert (hw.pow 2).add ((hv.pow 2).div hdq hq) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  <;> ring

theorem ke_ode_at (L : ℕ) (x : ℝ) :
    keD (kenvR L) x * (kenvF L).derivative.derivative.eval x +
      (2-3*kenvR L*x)*(kenvF L).derivative.eval x + (1-kenvR L)*(kenvF L).eval x = 0 := by
  have h := congrArg (Polynomial.eval x) (kenv_F_ode L)
  simpa only [keD, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero] using h

theorem ke_energy_mono (L : ℕ) (z : ℝ) (hz : 1 ≤ z) (hz' : 0 < 1-kenvR L*z) :
    let r := kenvR L
    let w := keW r (kenvF L)
    let v := keV r (kenvF L)
    w z ^ 2 + v z ^ 2 / keQ r z ≤ w 1 ^ 2 + v 1 ^ 2 / keQ r 1 := by
  let r := kenvR L
  let w := keW r (kenvF L)
  let v := keV r (kenvF L)
  let E := fun x => w x ^ 2 + v x ^ 2 / keQ r x
  change E z ≤ E 1
  have hr : 0 ≤ r := by dsimp [r, kenvR]; positivity
  have hd (x : ℝ) (hx : x ∈ Set.Icc 1 z) : ∃ a ≤ 0, HasDerivAt E a x := by
    have hx0 : 0 < x := by linarith [hx.1]
    have hy : 0 < 1-r*x := lt_of_lt_of_le hz' (by linarith [mul_le_mul_of_nonneg_left hx.2 hr])
    have hq : 0 < keQ r x := by linarith [ke_q_bound hr hx.1 hy]
    have H := ke_derivs (kenvF L) hx0 hy (ke_ode_at L x)
    refine ⟨_, ?_, ke_energy_deriv (ke_k_pos hx0 hy).ne' hq.ne' H.1 H.2 (ke_q_deriv hx0 hy)⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) (sq_nonneg _)
  have hm : AntitoneOn E (Set.Icc 1 z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 z)
    · intro x hx; obtain ⟨a, _, ha⟩ := hd x hx; exact ha.continuousAt.continuousWithinAt
    · intro x hx; obtain ⟨a, hna, ha⟩ := hd x (interior_subset hx); exact ha.differentiableAt.differentiableWithinAt
    · intro x hx; obtain ⟨a, hna, ha⟩ := hd x (interior_subset hx); rwa [ha.deriv]
  exact hm ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz

theorem ke_small_series (L : ℕ) (hL : 1 ≤ L) (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    let f := kenvF L
    1/2 ≤ f.eval x ∧ f.eval x ≤ 1-3*x/8 := by
  let r := kenvR L
  let a := (1-r)/2
  let b := (1-r)*(1-4*r)/12
  have hr := kenv_R_bounds L hL
  have h : (1-a*x ≤ (kenvF L).eval x ∧ (kenvF L).eval x ≤ 1-a*x+b*x^2) :=
    (kenv_series_bounds L x hx h1).1
  have ha : 0 ≤ a ∧ a ≤ 1/2 := by dsimp [a, r]; constructor <;> linarith [hr.1, hr.2]
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by dsimp [r]; linarith [hr.2]) (by dsimp [r]; linarith [hr.2])) (by norm_num)
  have hab : (3:ℝ)/8 ≤ a-b := by
    dsimp [a, b]
    nlinarith only [hr.2, mul_nonneg hr.1.le (show 0 ≤ 1/4-r by linarith [hr.2])]
  have hx2 : x^2 ≤ x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h1)]
  have u := mul_le_mul_of_nonneg_left hx2 hb
  have v := mul_le_mul_of_nonneg_right hab hx
  have w := mul_le_of_le_one_right ha.1 h1
  constructor <;> linarith [h.1,h.2,ha.2]

theorem ke_small_w (L : ℕ) (hL : 1 ≤ L) (x : ℝ) (hx : 0 < x)
    (h1 : x ≤ 1) (hy : 0 < 1-kenvR L*x) : keW (kenvR L) (kenvF L) x ^ 2 ≤ 1 := by
  let r := kenvR L
  let y := (kenvF L).eval x
  let k := keK r x
  have hr := (kenv_R_bounds L hL).1
  have hy1 : 0 ≤ y := le_trans (by norm_num) (ke_small_series L hL x hx.le h1).1
  have hy2 : y ≤ 1-3*x/8 := (ke_small_series L hL x hx.le h1).2
  have hk : k ≤ 1 := by
    have hh : keD r x ≤ x := by
      dsimp [keD]
      nlinarith only [mul_nonneg hr.le (sq_nonneg x)]
    exact Real.sqrt_le_one.mpr (hh.trans h1)
  have hxroot : Real.sqrt x ≤ (1+x)/2 := by
    nlinarith only [Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt x - 1)]
  have h0 : Real.sqrt x * y ≤ 2/3 := by
    calc
      _ ≤ Real.sqrt x * (1-3*x/8) := mul_le_mul_of_nonneg_left hy2 (Real.sqrt_nonneg _)
      _ ≤ (1+x)/2*(1-3*x/8) := mul_le_mul_of_nonneg_right hxroot (hy1.trans hy2)
      _ ≤ _ := by nlinarith only [sq_nonneg (x-5/6)]
  have hz : (Real.sqrt x * y)^2 ≤ (2/3)^2 := by gcongr
  unfold keW
  rw [mul_pow, ke_a_sq hx hy]
  change 2*x*k*y^2 ≤ 1
  have hxy : 0 ≤ x*y^2 := by positivity
  calc
    _ ≤ 2*x*y^2 := by nlinarith only [mul_le_mul_of_nonneg_right hk hxy]
    _ = 2*(Real.sqrt x*y)^2 := by rw [mul_pow, Real.sq_sqrt hx.le]; ring
    _ ≤ 1 := by nlinarith only [hz]

theorem ke_initial (L : ℕ) (hL : 1 ≤ L) :
    let r := kenvR L
    keW r (kenvF L) 1 ^ 2 + keV r (kenvF L) 1 ^ 2 / keQ r 1 ≤ 1 := by
  let r := kenvR L
  let y := (kenvF L).eval 1
  let dy := (kenvF L).derivative.eval 1
  let k := keK r 1
  let a := keA r 1
  let g := keG r 1
  have hr : 0 < r ∧ r ≤ 1/4 := kenv_R_bounds L hL
  have hbar : 0 < 1-r*1 := by linarith [hr.2]
  have hq := ke_q_bound hr.1.le (le_rfl : (1:ℝ) ≤ 1) hbar
  have hqp : 0 < keQ r 1 := by linarith
  have hk : 0 ≤ k ∧ k ≤ 1 := by
    constructor
    · exact Real.sqrt_nonneg _
    · apply Real.sqrt_le_one.mpr
      dsimp [keD]
      linarith [hr.1]
  have ha : a^2 ≤ 2 := by nlinarith only [ke_a_sq zero_lt_one hbar,hk.2]
  have hy : 1/2 ≤ y ∧ y ≤ 5/8 := by
    have hh := ke_small_series L hL 1 zero_le_one le_rfl
    exact ⟨hh.1, by linarith [hh.2]⟩
  have hd : -1/2 ≤ dy ∧ dy ≤ -1/3 := by
    have hh := (kenv_series_bounds L 1 zero_le_one le_rfl).2
    have haux : 0 ≤ r*(1-2*r) := mul_nonneg hr.1.le (by linarith [hr.2])
    constructor <;> nlinarith only [hh.1, hh.2, haux, hr.1]
  have hg : 2/3 ≤ g ∧ g ≤ 3/4 := by
    change 2/3 ≤ (3-4*r*1)/(4*(1*(1-r*1))) ∧ (3-4*r*1)/(4*(1*(1-r*1))) ≤ 3/4
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 4*(1*(1-r*1)))).2
      linarith [hr.2]
    · apply (div_le_iff₀ (by positivity : 0 < 4*(1*(1-r*1)))).2
      linarith [hr.1]
  have hy0 : 0 ≤ y := by linarith [hy.1]
  have hg0 : 0 ≤ g := by linarith [hg.1]
  have hlo : -(1:ℝ)/6 ≤ dy+g*y := by
    linarith [hd.1, mul_le_mul hg.1 hy.1 (by norm_num : 0 ≤ (1:ℝ)/2) hg0]
  have hhi : dy+g*y ≤ (1:ℝ)/6 := by
    linarith [hd.2, mul_le_mul hg.2 hy.2 hy0 (by norm_num : 0 ≤ (3:ℝ)/4)]
  have hv2 : (dy+g*y)^2 ≤ (1:ℝ)/36 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1/6+(dy+g*y) by linarith)]
  have hw2 : y^2 ≤ (5/8:ℝ)^2 := by exact pow_le_pow_left₀ hy0 hy.2 2
  have hk2 : k^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (show 0 ≤ 1+k by linarith [hk.1])]
  have hv : keV r (kenvF L) 1 ^ 2 ≤ 2/36 := by
    unfold keV
    rw [mul_pow, mul_pow]
    calc
      k^2*a^2*(dy+g*y)^2 ≤ 1*2*(1/36) := by gcongr
      _ = _ := by ring
  have hw : keW r (kenvF L) 1 ^ 2 ≤ 2*(5/8)^2 := by
    unfold keW
    rw [mul_pow]
    exact mul_le_mul ha hw2 (sq_nonneg y) (by norm_num)
  have hfrac : keV r (kenvF L) 1 ^ 2 / keQ r 1 ≤ 8/117 := by
    apply (div_le_iff₀ hqp).2
    linarith
  linarith

theorem ke_uniform (L : ℕ) (hL : 1 ≤ L) (x : ℝ) (hx : 0 < x)
    (hy : 0 < 1-kenvR L*x) : keW (kenvR L) (kenvF L) x ^ 2 ≤ 1 := by
  by_cases hh : x ≤ 1
  · exact ke_small_w L hL x hx hh hy
  · have hq : 0 < keQ (kenvR L) x := by
      linarith [ke_q_bound (kenv_R_bounds L hL).1.le (le_of_not_ge hh) hy]
    have he := (ke_energy_mono L x (le_of_not_ge hh) hy).trans (ke_initial L hL)
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ keV (kenvR L) (kenvF L) x ^ 2 / keQ (kenvR L) x)) he

theorem main :
    ∀ (L : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      ((1 / (4 * Real.pi)) * ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * (SphereLib.Slepian.legendrePoly l).eval (Real.cos θ)) ^ 2
        ≤ 1 / (16 * Real.pi ^ 2) * ((L : ℝ) + 1) / (Real.sin θ * Real.sin (θ / 2) ^ 2) := by
  intro L θ h0 hp
  apply (kenv_stmt_iff_norm L θ h0 hp).2
  by_cases hL : L = 0
  · subst L
    exact (kenv_norm_iff 0 θ h0 hp).2 (by simpa using kenv_core_zero θ h0 hp)
  let s := Real.sin (θ/2)
  let c := Real.cos (θ/2)
  let N := (L : ℝ)+1
  let x := N^2*s^2
  let r := kenvR L
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hN : 0 < N := by dsimp [N]; positivity
  have hsincos : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : r*x = s^2 := by
    change (1/N^2)*(N^2*s^2) = _
    field_simp
  have hy : 0 < 1-r*x := by rw [hx1]; nlinarith only [hsincos, sq_pos_of_pos hc]
  have hw := ke_uniform L (show 1 ≤ L by omega) x hx hy
  have ht : 2*(θ/2) = θ := by ring
  have hsθ : Real.sin θ = 2*s*c := by simpa only [s,c,ht] using Real.sin_two_mul (θ/2)
  have hcθ : Real.cos θ = 1-2*s^2 := by simpa only [s,ht] using Real.cos_two_mul_eq_one_sub (θ/2)
  have hK : keK r x = N*s*c := by
    rw [keK,keD,hx1,show 1-s^2 = c^2 by linarith]
    change Real.sqrt (N^2*s^2*c^2) = _
    rw [← mul_pow, ← mul_pow, Real.sqrt_sq (by positivity)]
  have he := kenv_F_eval L x
  change (kenvF L).eval x*N^2 = _ at he
  rw [show 1-2*kenvR L*x = Real.cos θ by change 1-2*r*x = _; rw [← mul_assoc, mul_comm 2 r, mul_assoc]; ring_nf at hx1 ⊢; linarith [hcθ]] at he
  rw [← he, hsθ]
  change ((kenvF L).eval x*N^2)^2*(2*s*c*s^2) ≤ N
  unfold keW at hw
  rw [mul_pow, ke_a_sq hx hy, hK] at hw
  have h := mul_le_mul_of_nonneg_left hw hN.le
  change N*(2*(N^2*s^2)*(N*s*c)*(kenvF L).eval x^2) ≤ N*1 at h
  linear_combination h


end SphereLib.Internal.Crossing.LegendreKernelEnvelope
