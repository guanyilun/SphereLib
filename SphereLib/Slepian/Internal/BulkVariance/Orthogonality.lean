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

/-! The proof of `BulkVariance.Orthogonality`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.Orthogonality

noncomputable def t3o_h0Weight (m : ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X ^ 2) ^ m

noncomputable def t3o_h0Transfer (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ m) *
    Polynomial.derivative^[m] (t3o_h0Weight m * Polynomial.derivative^[m] p)

noncomputable def t3o_h0Scale (l m : ℕ) : ℝ :=
  Real.sqrt ((2 * l + 1) / 2 * ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))

theorem t3o_shifted_poly_helper (n : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1,
      (∑ i ∈ Finset.range n, c i * x ^ i) *
        Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  have hcont (i : ℕ) :
      Continuous (fun x : ℝ => c i * x ^ i *
        Polynomial.aeval x (Polynomial.shiftedLegendre n)) := by
    exact (continuous_const.mul (continuous_id.pow i)).mul
      (Polynomial.differentiable_aeval
        (q := Polynomial.shiftedLegendre n)).continuous
  have hint (i : ℕ) :
      IntervalIntegrable (fun x : ℝ => c i * x ^ i *
        Polynomial.aeval x (Polynomial.shiftedLegendre n))
        MeasureTheory.volume (0 : ℝ) 1 :=
    (hcont i).intervalIntegrable _ _
  calc
    ∫ x in (0 : ℝ)..1,
        (∑ i ∈ Finset.range n, c i * x ^ i) *
          Polynomial.aeval x (Polynomial.shiftedLegendre n) =
      ∫ x in (0 : ℝ)..1,
        ∑ i ∈ Finset.range n,
          c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (∑ i ∈ Finset.range n, c i * x ^ i) *
            Polynomial.aeval x (Polynomial.shiftedLegendre n) =
          ∑ i ∈ Finset.range n,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n)
        rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range n,
          ∫ x in (0 : ℝ)..1,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
        rw [intervalIntegral.integral_finsetSum]
        intro i hi
        exact hint i
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        change ∫ x in (0 : ℝ)..1,
            c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0
        calc
          ∫ x in (0 : ℝ)..1,
              c i * x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n) =
            c i * (∫ x in (0 : ℝ)..1,
              x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n)) := by
                have hfun : (fun x : ℝ => c i * x ^ i *
                    Polynomial.aeval x (Polynomial.shiftedLegendre n)) =
                    (fun x : ℝ => c i *
                      (x ^ i * Polynomial.aeval x (Polynomial.shiftedLegendre n))) := by
                  funext x
                  ring
                rw [hfun, intervalIntegral.integral_const_mul]
          _ = 0 := by
                rw [SphereLib.Legendre.integral_pow_mul_shiftedLegendre n i hi']
                ring

theorem t3o_shifted_poly_orthog (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n) :
    ∫ x in (0 : ℝ)..1,
      p.eval x * Polynomial.aeval x (Polynomial.shiftedLegendre n) = 0 := by
  simpa only [Polynomial.eval_eq_sum_range' hp] using
    (t3o_shifted_poly_helper n (fun i => p.coeff i))

theorem t3o_iterate_derivative_eval_eq_zero_of_factor
    (p : Polynomial ℝ) (b : ℝ) (m j : ℕ) (hj : j < m)
    (hdiv : (Polynomial.X - Polynomial.C b) ^ m ∣ p) :
    (Polynomial.derivative^[j] p).eval b = 0 := by
  have hm : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
  exact Polynomial.dvd_iff_isRoot.mp
    ((dvd_pow_self _ hm).trans
      (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hdiv))

theorem t3o_h0_weight_factor_divides
    (m : ℕ) (q : Polynomial ℝ) (b : ℝ) (r : Polynomial ℝ)
    (hfactor : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C b) * r) :
    (Polynomial.X - Polynomial.C b) ^ m ∣ t3o_h0Weight m * q := by
  unfold t3o_h0Weight
  have hkey : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m * q =
      (Polynomial.X - Polynomial.C b) ^ m * (r ^ m * q) := by
    rw [hfactor, mul_pow]
    ring
  rw [hkey]
  exact dvd_mul_right _ _

theorem t3o_h0_weight_boundary : ∀ (m j : ℕ) (hj : j < m) (q : Polynomial ℝ),
    (Polynomial.derivative^[j] (t3o_h0Weight m * q)).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] (t3o_h0Weight m * q)).eval 1 = 0 := by
  intro m j hj q
  have hminus : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) * (1 - Polynomial.X) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hplus : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (Polynomial.X - Polynomial.C (1 : ℝ)) *
        ((Polynomial.C (-1 : ℝ)) * (Polynomial.X + 1)) := by
    rw [Polynomial.C_1, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hminusdiv : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ m ∣
      t3o_h0Weight m * q :=
    t3o_h0_weight_factor_divides m q (-1) (1 - Polynomial.X) hminus
  have hplusdiv : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ m ∣
      t3o_h0Weight m * q :=
    t3o_h0_weight_factor_divides m q 1
      ((Polynomial.C (-1 : ℝ)) * (Polynomial.X + 1)) hplus
  exact ⟨t3o_iterate_derivative_eval_eq_zero_of_factor
      (t3o_h0Weight m * q) (-1) m j hj hminusdiv,
    t3o_iterate_derivative_eval_eq_zero_of_factor
      (t3o_h0Weight m * q) 1 m j hj hplusdiv⟩

theorem t3o_ibp_iter_general : ∀ (n : ℕ) (a b : ℝ) (u v : Polynomial ℝ),
    (∀ j < n, (Polynomial.derivative^[j] v).eval a = 0 ∧
      (Polynomial.derivative^[j] v).eval b = 0) →
    (∫ x in a..b, (Polynomial.derivative^[n] u).eval x * v.eval x) =
      (-1 : ℝ) ^ n * ∫ x in a..b, u.eval x * (Polynomial.derivative^[n] v).eval x := by
  intro n
  induction n with
  | zero =>
      intro a b u v hv
      simp
  | succ n ih =>
      intro a b u v hv
      have hparts :
          (∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x) =
            (Polynomial.derivative^[n] u).eval b * v.eval b -
              (Polynomial.derivative^[n] u).eval a * v.eval a -
                ∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x := by
        refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun x => (Polynomial.derivative^[n] u).eval x)
          (u' := fun x => (Polynomial.derivative^[Nat.succ n] u).eval x)
          (v := fun x => v.eval x)
          (v' := fun x => (Polynomial.derivative v).eval x)
          (a := a) (b := b) ?_ ?_ ?_ ?_
        · intro x _hx
          have hh := Polynomial.hasDerivAt (Polynomial.derivative^[n] u) x
          convert hh using 1
          rw [Function.iterate_succ_apply']
        · intro x _hx
          exact Polynomial.hasDerivAt v x
        · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous a b
        · exact Continuous.intervalIntegrable (Polynomial.differentiable _).continuous a b
      have hbound :
          (Polynomial.derivative^[n] u).eval b * v.eval b -
              (Polynomial.derivative^[n] u).eval a * v.eval a = 0 := by
        have h0 := hv 0 (Nat.zero_lt_succ n)
        have h0' : v.eval a = 0 ∧ v.eval b = 0 := by simpa using h0
        rw [h0'.2, h0'.1]
        ring
      have hparts' :
          (∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x) =
            - ∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x := by
        linarith [hparts, hbound]
      have hih := ih a b u (Polynomial.derivative v) (by
        intro j hj
        have hjv := hv (j + 1) (Nat.succ_lt_succ hj)
        simpa only [← Function.iterate_succ_apply] using hjv)
      calc
        (∫ x in a..b, (Polynomial.derivative^[Nat.succ n] u).eval x * v.eval x) =
            - ∫ x in a..b, (Polynomial.derivative^[n] u).eval x *
              (Polynomial.derivative v).eval x := by
                linarith [hparts']
        _ = - ((-1 : ℝ) ^ n *
              ∫ x in a..b, u.eval x *
                (Polynomial.derivative^[n] (Polynomial.derivative v)).eval x) := by
                rw [hih]
        _ = (-1 : ℝ) ^ Nat.succ n *
              ∫ x in a..b, u.eval x *
                (Polynomial.derivative^[Nat.succ n] v).eval x := by
                rw [← Function.iterate_succ_apply]
                rw [pow_succ]
                ring

theorem t3o_h0_ibp (m : ℕ) (u v : Polynomial ℝ)
    (hv : ∀ j < m, (Polynomial.derivative^[j] v).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] v).eval 1 = 0) :
    (∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[m] u).eval x * v.eval x) =
      (-1 : ℝ) ^ m * ∫ x in (-1 : ℝ)..1,
        u.eval x * (Polynomial.derivative^[m] v).eval x := by
  exact t3o_ibp_iter_general m (-1) 1 u v hv

theorem t3o_coeff_C_iterate_derivative_mul
    (m k : ℕ) (hm : m ≤ k) (w p : Polynomial ℝ) (s : ℝ)
    (hw : w.natDegree ≤ 2 * m) (hp : p.natDegree ≤ k) :
    (Polynomial.C s * Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
      s * (((k + m).descFactorial m : ℝ) * w.coeff (2 * m) *
        ((k).descFactorial m : ℝ) * p.coeff k) := by
  have hderdeg : (Polynomial.derivative^[m] p).natDegree ≤ k - m :=
    (Polynomial.natDegree_iterate_derivative p m).trans
      (Nat.sub_le_sub_right hp m)
  have hmul0 := Polynomial.coeff_mul_add_eq_of_natDegree_le hw hderdeg
  have hindex : 2 * m + (k - m) = k + m := by omega
  have hmul : (w * Polynomial.derivative^[m] p).coeff (k + m) =
      w.coeff (2 * m) * (Polynomial.derivative^[m] p).coeff (k - m) := by
    rw [← hindex]
    exact hmul0
  have hinner : (Polynomial.derivative^[m] p).coeff (k - m) =
      ((k).descFactorial m : ℝ) * p.coeff k := by
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hm]
    simp
  have houter : (Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
      ((k + m).descFactorial m : ℝ) *
        (w * Polynomial.derivative^[m] p).coeff (k + m) := by
    rw [Polynomial.coeff_iterate_derivative]
    simp
  calc
    (Polynomial.C s * Polynomial.derivative^[m]
      (w * Polynomial.derivative^[m] p)).coeff k =
        s * (Polynomial.derivative^[m]
          (w * Polynomial.derivative^[m] p)).coeff k := by simp
    _ = s * (((k + m).descFactorial m : ℝ) *
          (w * Polynomial.derivative^[m] p).coeff (k + m)) := by rw [houter]
    _ = s * (((k + m).descFactorial m : ℝ) * w.coeff (2 * m) *
          ((k).descFactorial m : ℝ) * p.coeff k) := by
      rw [hmul, hinner]
      ring

theorem t3o_h0_transfer_coeff : ∀ (m k : ℕ) (hm : m ≤ k)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ k),
    (t3o_h0Transfer m p).coeff k =
      ((k + m).descFactorial (2 * m) : ℝ) * p.coeff k := by
  intro m k hm p hp
  have hbase : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by
    compute_degree
  have hbasecoeff : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).coeff 2 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    norm_num
  have hweight : (t3o_h0Weight m).coeff (2 * m) = (-1 : ℝ) ^ m := by
    unfold t3o_h0Weight
    rw [show 2 * m = m * 2 by omega]
    rw [Polynomial.coeff_pow_of_natDegree_le hbase, hbasecoeff]
  have hdf0 := Nat.descFactorial_mul_descFactorial
      (k := m) (m := 2 * m) (n := k + m) (by omega)
  have hdf : k.descFactorial m * (k + m).descFactorial m =
      (k + m).descFactorial (2 * m) := by
    have hsub₁ : k + m - m = k := by omega
    have hsub₂ : 2 * m - m = m := by omega
    rw [hsub₁, hsub₂] at hdf0
    exact hdf0
  have hdfR : ((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ) =
      ((k + m).descFactorial (2 * m) : ℝ) := by
    have hdfNat : (k + m).descFactorial m * k.descFactorial m =
        (k + m).descFactorial (2 * m) := by
      simpa [Nat.mul_comm] using hdf
    exact_mod_cast hdfNat
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    simp
  unfold t3o_h0Transfer
  rw [t3o_coeff_C_iterate_derivative_mul m k hm
    (t3o_h0Weight m) p ((-1 : ℝ) ^ m)
    (by
      unfold t3o_h0Weight
      exact (Polynomial.natDegree_pow_le_of_le m hbase).trans
        (by omega)) hp,
    hweight]
  calc
    (-1 : ℝ) ^ m *
        (((k + m).descFactorial m : ℝ) * (-1 : ℝ) ^ m *
          (k.descFactorial m : ℝ) * p.coeff k) =
        (((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ)) *
          p.coeff k := by
      calc
        _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (((k + m).descFactorial m : ℝ) * (k.descFactorial m : ℝ) * p.coeff k) := by ring
        _ = _ := by rw [hsign]; ring
    _ = ((k + m).descFactorial (2 * m) : ℝ) * p.coeff k := by rw [hdfR]

theorem t3o_legendre_affine_integral (f : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, f x) = 2 * ∫ t in (0 : ℝ)..1, f (1 - 2 * t) := by
  have h := (intervalIntegral.mul_integral_comp_sub_mul
    (a := (0 : ℝ)) (b := 1) (f := f) (c := 2) (d := 1)).symm
  norm_num only [mul_zero, sub_zero, mul_one,
    show (1 : ℝ) - 2 = -1 by norm_num] at h
  exact h

theorem t3o_legendre_affine_eval (n : ℕ) (t : ℝ) :
    (SphereLib.Slepian.legendrePoly n).eval (1 - 2 * t) =
      Polynomial.aeval t (Polynomial.shiftedLegendre n) := by
  unfold SphereLib.Slepian.legendrePoly
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  have ht : 1 / 2 * (1 - (1 - 2 * t)) = t := by ring
  rw [ht, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

theorem t3o_legendre_degree (n : ℕ) :
    (SphereLib.Slepian.legendrePoly n).natDegree ≤ n := by
  unfold SphereLib.Slepian.legendrePoly
  refine Polynomial.natDegree_comp_le.trans ?_
  have hb : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree ≤ 1 := by compute_degree
  have hm : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_shiftedLegendre n)
  simpa only [mul_one] using Nat.mul_le_mul hm hb

theorem t3o_ordinary_orthog (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree < n) :
    (∫ x in (-1 : ℝ)..1,
      p.eval x * (SphereLib.Slepian.legendrePoly n).eval x) = 0 := by
  let q := p.comp (1 - Polynomial.C 2 * Polynomial.X)
  have hq : q.natDegree < n := by
    have hb : (1 - Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by compute_degree
    exact lt_of_le_of_lt
      (Polynomial.natDegree_comp_le.trans
        (by simpa using Nat.mul_le_mul_left p.natDegree hb)) hp
  rw [t3o_legendre_affine_integral]
  have h := t3o_shifted_poly_orthog n q hq
  have he :
      (∫ t in (0 : ℝ)..1, p.eval (1 - 2 * t) *
        (SphereLib.Slepian.legendrePoly n).eval (1 - 2 * t)) =
      ∫ t in (0 : ℝ)..1, q.eval t * Polynomial.aeval t (Polynomial.shiftedLegendre n) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [t3o_legendre_affine_eval]
    simp [q, Polynomial.eval_comp]
  rw [he, h, mul_zero]

theorem t3o_ordinary_norm (n : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (SphereLib.Slepian.legendrePoly n).eval x ^ 2) = 2 / (2 * n + 1) := by
  rw [t3o_legendre_affine_integral]
  simp only [t3o_legendre_affine_eval, SphereLib.Legendre.integral_shiftedLegendre_sq]
  ring

theorem t3o_transfer_degree (m k : ℕ) (hm : m ≤ k) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) : (t3o_h0Transfer m p).natDegree ≤ k := by
  have hw : (t3o_h0Weight m).natDegree ≤ 2 * m := by
    unfold t3o_h0Weight
    have hb : (1 - (Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by compute_degree
    exact Polynomial.natDegree_pow_le.trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right m hb)
  have hd : (Polynomial.derivative^[m] p).natDegree ≤ k - m :=
    (Polynomial.natDegree_iterate_derivative p m).trans (Nat.sub_le_sub_right hp m)
  have hwd := Polynomial.natDegree_mul_le_of_le hw hd
  have hf := (Polynomial.natDegree_iterate_derivative
      (t3o_h0Weight m * Polynomial.derivative^[m] p) m).trans
    (Nat.sub_le_sub_right hwd m)
  unfold t3o_h0Transfer
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)

theorem t3o_transfer_integral (m : ℕ) (p q : Polynomial ℝ) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m *
      (Polynomial.derivative^[m] p).eval x *
      (Polynomial.derivative^[m] q).eval x) =
      ∫ x in (-1 : ℝ)..1, (t3o_h0Transfer m q).eval x * p.eval x := by
  have h := t3o_h0_ibp m p (t3o_h0Weight m * Polynomial.derivative^[m] q)
    (fun j hj => (t3o_h0_weight_boundary m j hj _))
  rw [← intervalIntegral.integral_const_mul] at h
  simpa [t3o_h0Weight, t3o_h0Transfer, mul_assoc, mul_left_comm, mul_comm] using h

theorem t3o_weighted_product (l k m : ℕ) (hm : m ≤ k) (hkl : k ≤ l) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly k)).eval x) =
      if l = k then ((k + m).factorial : ℝ) / (k - m).factorial *
        (2 / (2 * k + 1)) else 0 := by
  rw [t3o_transfer_integral]
  let p := SphereLib.Slepian.legendrePoly k
  have hd := t3o_transfer_degree m k hm p (t3o_legendre_degree k)
  by_cases he : l = k
  · subst l
    let A : ℝ := (k + m).descFactorial (2 * m)
    let r := t3o_h0Transfer m p - Polynomial.C A * p
    have hrd : r.natDegree ≤ k := by
      simpa only [max_self] using Polynomial.natDegree_sub_le_of_le hd
        ((Polynomial.natDegree_C_mul_le A p).trans (t3o_legendre_degree k))
    have hrc : r.coeff k = 0 := by
      simp [r, A, t3o_h0_transfer_coeff m k hm p (t3o_legendre_degree k)]
    have hrz : (∫ x in (-1 : ℝ)..1, r.eval x * p.eval x) = 0 := by
      by_cases hz : r = 0
      · simp [hz]
      · refine t3o_ordinary_orthog k r (lt_of_le_of_ne hrd ?_)
        intro heq
        exact (Polynomial.leadingCoeff_ne_zero.mpr hz)
          (by simpa [Polynomial.leadingCoeff, heq] using hrc)
    have hre (x : ℝ) :
        (t3o_h0Transfer m p).eval x * p.eval x =
          r.eval x * p.eval x + A * (p.eval x ^ 2) := by
      simp [r]
      ring
    change (∫ x in (-1 : ℝ)..1, (t3o_h0Transfer m p).eval x * p.eval x) = _
    have hi :
        (∫ x in (-1 : ℝ)..1, (t3o_h0Transfer m p).eval x * p.eval x) =
          ∫ x in (-1 : ℝ)..1, r.eval x * p.eval x + A * (p.eval x ^ 2) :=
      intervalIntegral.integral_congr (fun x _ => hre x)
    rw [hi, intervalIntegral.integral_add, hrz, zero_add,
      intervalIntegral.integral_const_mul]
    · change A * (∫ x in (-1 : ℝ)..1,
        (SphereLib.Slepian.legendrePoly k).eval x ^ 2) = _
      rw [t3o_ordinary_norm]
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
    exact t3o_ordinary_orthog l _
      (hd.trans_lt (lt_of_le_of_ne hkl (Ne.symm he)))

theorem t3o_assoc_continuous (l m : ℕ) :
    Continuous (SphereLib.Slepian.assocLegendreN l m) := by
  change Continuous (fun x : ℝ => t3o_h0Scale l m *
    (1 - x ^ 2) ^ ((m : ℝ) / 2) *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x)
  have hb : Continuous (fun x : ℝ => (1 - x ^ 2) ^ ((m : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
  exact (continuous_const.mul hb).mul (Polynomial.continuous _)

theorem t3o_assoc_full_ordered (l k m : ℕ) (hm : m ≤ k) (hkl : k ≤ l) :
    (∫ x in (-1 : ℝ)..1,
      SphereLib.Slepian.assocLegendreN l m x *
        SphereLib.Slepian.assocLegendreN k m x) = if l = k then 1 else 0 := by
  have hp :
      (∫ x in (-1 : ℝ)..1,
        SphereLib.Slepian.assocLegendreN l m x *
          SphereLib.Slepian.assocLegendreN k m x) =
      ∫ x in (-1 : ℝ)..1, (t3o_h0Scale l m * t3o_h0Scale k m) *
        ((1 - x ^ 2) ^ m *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly k)).eval x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx' : 0 ≤ 1 - x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2)
        (show 0 ≤ x + 1 by linarith [hx.1])]
    have hw : (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (1 - x ^ 2) ^ ((m : ℝ) / 2) = (1 - x ^ 2) ^ m := by
      rw [← Real.rpow_add_of_nonneg hx' (by positivity) (by positivity),
        show (m : ℝ) / 2 + (m : ℝ) / 2 = (m : ℝ) by ring,
        Real.rpow_natCast]
    change (t3o_h0Scale l m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * _) *
        (t3o_h0Scale k m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * _) = _
    rw [← hw]
    ring
  rw [hp, intervalIntegral.integral_const_mul,
    t3o_weighted_product l k m hm hkl]
  split_ifs with he
  · subst l
    rw [← pow_two]
    unfold t3o_h0Scale
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · exact mul_zero _

theorem t3o_assoc_full (l k m : ℕ) (hl : m ≤ l) (hk : m ≤ k) :
    (∫ x in (-1 : ℝ)..1,
      SphereLib.Slepian.assocLegendreN l m x *
        SphereLib.Slepian.assocLegendreN k m x) = if l = k then 1 else 0 := by
  rcases le_total k l with h | h
  · exact t3o_assoc_full_ordered l k m hk h
  · have hcomm := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
        (a := (-1 : ℝ)) (b := 1) (fun x _ =>
          mul_comm (SphereLib.Slepian.assocLegendreN l m x)
            (SphereLib.Slepian.assocLegendreN k m x))
    rw [hcomm, t3o_assoc_full_ordered k l m hl h]
    exact if_congr eq_comm rfl rfl

theorem main : SphereLib.Slepian.Internal.BulkVariance.Defs.t3ortho := by
  intro l j m hl hj
  let g : ℝ → ℝ := fun x =>
    SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN j m x
  have hg : Continuous g := (t3o_assoc_continuous l m).mul (t3o_assoc_continuous j m)
  have hchange :
      (∫ t in (0 : ℝ)..Real.pi, (g ∘ Real.cos) t * (-Real.sin t)) =
        ∫ x in (Real.cos 0)..(Real.cos Real.pi), g x := by
    apply intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos)
      (f' := fun t => -Real.sin t) (g := g)
    · intro x hx
      exact Real.hasDerivAt_cos x
    · exact (continuous_neg.comp Real.continuous_sin).continuousOn
    · exact hg
  have hchange' :
      (∫ t in (0 : ℝ)..Real.pi, (g ∘ Real.cos) t * (-Real.sin t)) =
        ∫ x in (1 : ℝ)..(-1), g x := by
    simpa using hchange
  have hprod :
      (∫ t in (0 : ℝ)..Real.pi,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u j m t) =
        ∫ t in (0 : ℝ)..Real.pi, -((g ∘ Real.cos) t * (-Real.sin t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change (Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN l m (Real.cos t)) *
        (Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN j m (Real.cos t)) = _
    have ht' : t ∈ Set.uIcc (0 : ℝ) Real.pi := ht
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi)] at ht'
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht'
    calc
      (Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN l m (Real.cos t)) *
          (Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN j m (Real.cos t)) =
        (Real.sqrt (Real.sin t) * Real.sqrt (Real.sin t)) *
          (SphereLib.Slepian.assocLegendreN l m (Real.cos t) *
            SphereLib.Slepian.assocLegendreN j m (Real.cos t)) := by ring
      _ = Real.sin t *
          (SphereLib.Slepian.assocLegendreN l m (Real.cos t) *
            SphereLib.Slepian.assocLegendreN j m (Real.cos t)) := by
          rw [← pow_two, Real.sq_sqrt hs]
      _ = -((g ∘ Real.cos) t * (-Real.sin t)) := by
          dsimp [g]
          ring
  rw [hprod, intervalIntegral.integral_neg, hchange']
  rw [intervalIntegral.integral_symm]
  rw [t3o_assoc_full l j m hl hj]
  ring


end SphereLib.Slepian.Internal.BulkVariance.Orthogonality
