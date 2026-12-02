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

/-! The proof of `TotalVariance.ModePolynomial`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ModePolynomial

noncomputable def t2mpCosCoef (r m : ℕ) : ℝ :=
  SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
    (fun φ : ℝ => Real.cos φ ^ r) m

theorem t2mp_integral_cos_int_freq_zero (n : ℤ) (hn : n ≠ 0) :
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

theorem t2mp_cos_coef_succ_zero (r m : ℕ) (hm : 0 < m) :
    t2mpCosCoef (r + 1) m =
      (t2mpCosCoef r (m + 1) + t2mpCosCoef r (m - 1)) / 2 := by
  unfold t2mpCosCoef SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
  have hpoint : ∀ φ : ℝ,
      Real.cos φ ^ (r + 1) * Real.cos ((m : ℝ) * φ) =
        (Real.cos φ ^ r * Real.cos (((m + 1 : ℕ) : ℝ) * φ) +
          Real.cos φ ^ r * Real.cos (((m - 1 : ℕ) : ℝ) * φ)) / 2 := by
    intro φ
    have htrig :
        2 * Real.cos φ * Real.cos ((m : ℝ) * φ) =
          Real.cos (((m + 1 : ℕ) : ℝ) * φ) +
            Real.cos (((m - 1 : ℕ) : ℝ) * φ) := by
      have h := Real.two_mul_cos_mul_cos φ ((m : ℝ) * φ)
      have hmn : m ≠ 0 := by omega
      have hmle : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hmn
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hmle]
        norm_num
      have hsub : φ - (m : ℝ) * φ = -(((m - 1 : ℕ) : ℝ) * φ) := by
        rw [hcast]
        ring
      have hadd : φ + (m : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ := by push_cast; ring
      rw [hsub, Real.cos_neg, hadd] at h
      simpa [add_comm] using h
    rw [pow_succ]
    have hmul := congrArg (fun z : ℝ => Real.cos φ ^ r * z) htrig
    nlinarith
  have hint :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos φ ^ (r + 1) * Real.cos ((m : ℝ) * φ)) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos φ ^ r * Real.cos (((m + 1 : ℕ) : ℝ) * φ) +
          Real.cos φ ^ r * Real.cos (((m - 1 : ℕ) : ℝ) * φ)) / 2) := by
    apply intervalIntegral.integral_congr
    intro φ hφ
    exact hpoint φ
  rw [hint, intervalIntegral.integral_div, intervalIntegral.integral_add]
  · ring_nf
  · exact (by fun_prop : Continuous fun φ : ℝ =>
      Real.cos φ ^ r * Real.cos (((m + 1 : ℕ) : ℝ) * φ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun φ : ℝ =>
      Real.cos φ ^ r * Real.cos (((m - 1 : ℕ) : ℝ) * φ)).intervalIntegrable _ _

theorem t2mp_cos_coef_succ_zero_mzero (r : ℕ) :
    t2mpCosCoef (r + 1) 0 = t2mpCosCoef r 1 := by
  unfold t2mpCosCoef SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
  apply congrArg (fun z : ℝ => z / (2 * Real.pi))
  apply intervalIntegral.integral_congr
  intro φ hφ
  simp [pow_succ]

theorem t2mp_cos_coef_zero_bad (r : ℕ) : ∀ m : ℕ,
    (m > r ∨ m % 2 ≠ r % 2) → t2mpCosCoef r m = 0 := by
  induction r with
  | zero =>
      intro m hbad
      have hm : 0 < m := by
        rcases hbad with hgt | hpar
        · omega
        · simp at hpar
          omega
      unfold t2mpCosCoef SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
      have hn : (m : ℤ) ≠ 0 := by omega
      have hz := t2mp_integral_cos_int_freq_zero (m : ℤ) hn
      simpa using congrArg (fun z : ℝ => z / (2 * Real.pi)) hz
  | succ r ih =>
      intro m hbad
      by_cases hm0 : m = 0
      · subst m
        have hbad' : 1 > r ∨ 1 % 2 ≠ r % 2 := by omega
        rw [t2mp_cos_coef_succ_zero_mzero]
        exact ih 1 hbad'
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        rw [t2mp_cos_coef_succ_zero r m hpos]
        have h1 : t2mpCosCoef r (m + 1) = 0 := ih (m + 1) (by omega)
        have h2 : t2mpCosCoef r (m - 1) = 0 := ih (m - 1) (by omega)
        rw [h1, h2]
        ring

theorem t2mp_cos_coef_zero_low (r m : ℕ) (hm : r < m) :
    t2mpCosCoef r m = 0 := by
  exact t2mp_cos_coef_zero_bad r m (Or.inl hm)

theorem t2mp_cos_coef_diag (m : ℕ) :
    t2mpCosCoef m m = (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
      norm_num [t2mpCosCoef, SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef]
  | succ m ih =>
      rw [t2mp_cos_coef_succ_zero m (m + 1) (by omega)]
      have hzero : t2mpCosCoef m (m + 2) = 0 := t2mp_cos_coef_zero_low m (m + 2) (by omega)
      have hs : m + 1 - 1 = m := by omega
      rw [hs, hzero, zero_add, ih]
      ring

theorem t2mp_taylor_eval (p : Polynomial ℝ) (a z : ℝ) (N : ℕ)
    (hN : p.natDegree < N) :
    p.eval (a + z) = ∑ r ∈ Finset.range N,
      (Polynomial.hasseDeriv r p).eval a * z ^ r := by
  have htdeg : (p.taylor a).natDegree < N := by
    rw [Polynomial.natDegree_taylor]
    exact hN
  have hexp := Polynomial.as_sum_range_C_mul_X_pow' (p.taylor a) htdeg
  have heval : (p.taylor a).eval z = p.eval (a + z) := by
    rw [Polynomial.taylor_apply, Polynomial.eval_comp]
    simp
    congr 1
    ring
  rw [← heval, hexp]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Polynomial.taylor_coeff]

noncomputable def t2mpQ (p : Polynomial ℝ) (m : ℕ) (x : ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (p.natDegree + m + 1),
    if m ≤ r ∧ (r - m) % 2 = 0 then
      Polynomial.C (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ r * t2mpCosCoef r m) *
        (1 - Polynomial.X ^ 2) ^ ((r - m) / 2) *
        (Polynomial.hasseDeriv r p).comp (Polynomial.C x * Polynomial.X)
    else 0

theorem t2mp_taylor_mode_coef (p : Polynomial ℝ) (a b : ℝ) (m N : ℕ)
    (hN : p.natDegree < N) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
      (fun φ => p.eval (a + b * Real.cos φ)) m =
    ∑ r ∈ Finset.range N,
      (Polynomial.hasseDeriv r p).eval a * b ^ r * t2mpCosCoef r m := by
  have hfun : ∀ φ : ℝ,
      p.eval (a + b * Real.cos φ) * Real.cos ((m : ℝ) * φ) =
        ∑ r ∈ Finset.range N,
          ((Polynomial.hasseDeriv r p).eval a * b ^ r) *
            (Real.cos φ ^ r * Real.cos ((m : ℝ) * φ)) := by
    intro φ
    rw [t2mp_taylor_eval p a (b * Real.cos φ) N hN]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [mul_pow]
    ring
  unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
  have hint :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        p.eval (a + b * Real.cos φ) * Real.cos ((m : ℝ) * φ)) =
      ∑ r ∈ Finset.range N,
        ((Polynomial.hasseDeriv r p).eval a * b ^ r) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos φ ^ r * Real.cos ((m : ℝ) * φ)) := by
    calc
      _ = ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ r ∈ Finset.range N,
            ((Polynomial.hasseDeriv r p).eval a * b ^ r) *
              (Real.cos φ ^ r * Real.cos ((m : ℝ) * φ)) := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        exact hfun φ
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro r hr
          rw [intervalIntegral.integral_const_mul]
        · intro r hr
          exact (by fun_prop : Continuous fun φ : ℝ =>
            ((Polynomial.hasseDeriv r p).eval a * b ^ r) *
              (Real.cos φ ^ r * Real.cos ((m : ℝ) * φ))).intervalIntegrable _ _
  rw [hint, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_div_assoc]
  rfl

 theorem main :
    ∀ (p : Polynomial ℝ) (m : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      ∃ q : Polynomial ℝ,
        (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
            (fun φ => p.eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m =
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m * q.eval y) ∧
        q.eval 1 = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ m *
          (Polynomial.derivative^[m] p).eval x /
          (2 ^ m * (m.factorial : ℝ)) := by
  intro p m x hx
  let N : ℕ := p.natDegree + m + 1
  let q : Polynomial ℝ := t2mpQ p m x
  have hN : p.natDegree < N := by dsimp [N]; omega
  refine ⟨q, ?_, ?_⟩
  · intro y hy
    have hypos : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hy2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ 2 = 1 - y ^ 2 := by
      unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
      rw [Real.sq_sqrt hypos]
    have hcoef := t2mp_taylor_mode_coef p (x * y)
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) m N hN
    have hterm : ∀ r ∈ Finset.range N,
        (Polynomial.hasseDeriv r p).eval (x * y) *
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ r * t2mpCosCoef r m =
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m *
            (if m ≤ r ∧ (r - m) % 2 = 0 then
              Polynomial.C (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ r *
                  t2mpCosCoef r m) *
                (1 - Polynomial.X ^ 2) ^ ((r - m) / 2) *
                (Polynomial.hasseDeriv r p).comp
                  (Polynomial.C x * Polynomial.X)
             else 0).eval y := by
      intro r hr
      by_cases hg : m ≤ r ∧ (r - m) % 2 = 0
      · let k : ℕ := (r - m) / 2
        have hrEq : r = m + 2 * k := by dsimp [k]; omega
        have hyRho : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ r =
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m * (1 - y ^ 2) ^ k := by
          rw [hrEq, pow_add, pow_mul, hy2]
        have hbpow :
            (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ r =
            SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ r *
              SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ r := mul_pow _ _ _
        simp [hg, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hbpow, hyRho]
        ring
      · have hbad : m > r ∨ m % 2 ≠ r % 2 := by omega
        have hzero := t2mp_cos_coef_zero_bad r m hbad
        simp [hg, hzero]
    calc
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Coef
          (fun φ => p.eval (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x y φ)) m =
          ∑ r ∈ Finset.range N,
            (Polynomial.hasseDeriv r p).eval (x * y) *
              (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
                SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ r * t2mpCosCoef r m := by
        simpa [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot, N] using hcoef
      _ = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m * q.eval y := by
        dsimp [q]
        rw [t2mpQ, Polynomial.eval_finsetSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        exact hterm r hr
  · have hmN : m ∈ Finset.range N := by
      simp [N]
    have hsum :
        (t2mpQ p m x).eval 1 =
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ m *
            t2mpCosCoef m m * (Polynomial.hasseDeriv m p).eval x := by
      rw [t2mpQ, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single m]
      · simp [Polynomial.eval_comp]
      · intro r hr hne
        by_cases hg : m ≤ r ∧ (r - m) % 2 = 0
        · let k : ℕ := (r - m) / 2
          have hk : 0 < k := by dsimp [k]; omega
          simp only [if_pos hg]
          have hbase : Polynomial.eval 1 (1 - Polynomial.X ^ 2 : Polynomial ℝ) = 0 := by simp
          have hpow : Polynomial.eval 1
              ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ ((r - m) / 2)) = 0 := by
            rw [Polynomial.eval_pow, hbase]
            exact zero_pow (by omega)
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hpow]
          simp
        · simp [hg]
      · intro hnot
        exact (hnot hmN).elim
    have hder :
        Polynomial.derivative^[m] p = (m.factorial : ℝ) • Polynomial.hasseDeriv m p := by
      have hh := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := m)) p
      simpa only [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ] using hh.symm
    rw [hsum, t2mp_cos_coef_diag, div_pow]
    rw [hder]
    simp only [Polynomial.eval_smul]
    field_simp
    <;> ring


end SphereLib.Slepian.Internal.TotalVariance.ModePolynomial
