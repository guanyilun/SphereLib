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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Wigner.Internal.LegendreLink.Proof

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! The proof of `BulkVariance.ThreeTerm.AssocIdentity`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.Proof

theorem coeff_comp_C_mul_X_aux (p : Polynomial ℝ) (a : ℝ) (n : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff n = a ^ n * p.coeff n := by
  rw [Polynomial.comp_C_mul_X_coeff]
  ring

theorem taylor_coeff_derivative_aux (p : Polynomial ℝ) (x : ℝ) (n : ℕ) :
    (p.taylor x).coeff n = (Polynomial.derivative^[n] p).eval x / (n.factorial : ℝ) := by
  rw [Polynomial.taylor_coeff]
  have he := congrArg (fun q : Polynomial ℝ => q.eval x)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := n)) p)
  simp only [LinearMap.smul_apply, Polynomial.eval_smul] at he
  simp only [nsmul_eq_mul] at he
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← he]
  field_simp

theorem coeff_product_deriv_aux (l m : ℕ) (β : ℝ) (hβ : Real.sin β ≠ 0) :
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
    (-1 : ℝ) ^ m * ((l.factorial : ℝ) / ((l + m).factorial : ℝ)) *
      Real.sin β ^ m *
      (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := by
  let c : ℝ := Real.cos (β / 2)
  let s : ℝ := Real.sin (β / 2)
  let x : ℝ := Real.cos β
  let y : ℝ := Real.sin β
  let q : Polynomial ℝ := (Polynomial.C c * Polynomial.X + Polynomial.C s) *
    (Polynomial.C (-s) * Polynomial.X + Polynomial.C c)
  have hdoubleCos : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring]
    rw [Real.cos_two_mul]
  have hcos : c ^ 2 - s ^ 2 = x := by
    dsimp [c, s, x]
    nlinarith [hdoubleCos, Real.sin_sq_add_cos_sq (β / 2)]
  have hdoubleSin : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring]
    rw [Real.sin_two_mul]
  have hsin : 2 * c * s = y := by
    dsimp [c, s, y]
    rw [hdoubleSin]
    ring
  have hmul : (Polynomial.C c * Polynomial.X + Polynomial.C s) *
      (Polynomial.C (-s) * Polynomial.X + Polynomial.C c) =
      Polynomial.C (c * (-s)) * Polynomial.X ^ 2 +
        Polynomial.C (c * c + s * (-s)) * Polynomial.X + Polynomial.C (s * c) := by
    simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg]
    ring_nf
  have hbase : q = Polynomial.C (c * s) + Polynomial.C x * Polynomial.X -
      Polynomial.C (c * s) * Polynomial.X ^ 2 := by
    dsimp [q]
    rw [hmul]
    have hcenter : c * c + s * (-s) = x := by nlinarith [hcos]
    rw [hcenter, mul_comm s c, show c * (-s) = -(c * s) by ring,
      Polynomial.C_neg]
    ring
  have hquad : (Polynomial.C x - Polynomial.C y * Polynomial.X) ^ 2 - 1 =
      Polynomial.C (-2 * y) * q := by
    have hycs : 2 * y * (c * s) = y ^ 2 := by
      calc
        2 * y * (c * s) = y * (2 * c * s) := by ring
        _ = y ^ 2 := by rw [hsin]; ring
    have hxy : x ^ 2 - 1 = -y ^ 2 := by
      have h := Real.sin_sq_add_cos_sq β
      dsimp [x, y]
      nlinarith
    have hleft : (Polynomial.C x - Polynomial.C y * Polynomial.X) ^ 2 - 1 =
        Polynomial.C (x ^ 2 - 1) + Polynomial.C (-2 * x * y) * Polynomial.X +
          Polynomial.C (y ^ 2) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_add,
        Polynomial.C_neg, Polynomial.C_1, map_ofNat]
      ring
    have hright : Polynomial.C (-2 * y) *
        (Polynomial.C (c * s) + Polynomial.C x * Polynomial.X -
          Polynomial.C (c * s) * Polynomial.X ^ 2) =
        Polynomial.C (-2 * y * (c * s)) + Polynomial.C (-2 * y * x) * Polynomial.X +
          Polynomial.C (2 * y * (c * s)) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg]
      ring
    rw [hbase]
    rw [hleft, hright]
    have hconst : x ^ 2 - 1 = -2 * y * (c * s) := by nlinarith [hxy, hycs]
    have hquadcoef : y ^ 2 = 2 * y * (c * s) := hycs.symm
    rw [show Polynomial.C (x ^ 2 - 1) = Polynomial.C (-2 * y * (c * s)) by
      exact congrArg Polynomial.C hconst,
      show Polynomial.C (-2 * x * y) = Polynomial.C (-2 * y * x) by
      congr 1 <;> ring,
      show Polynomial.C (y ^ 2) = Polynomial.C (2 * y * (c * s)) by
      exact congrArg Polynomial.C hquadcoef]
  let H : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ l
  let n : ℕ := l + m
  have hTaylor : (H.taylor x).comp (Polynomial.C (-y) * Polynomial.X) =
      H.comp (Polynomial.C x - Polynomial.C y * Polynomial.X) := by
    calc
      (H.taylor x).comp (Polynomial.C (-y) * Polynomial.X) =
          (H.comp (Polynomial.X + Polynomial.C x)).comp (Polynomial.C (-y) * Polynomial.X) := by
            rw [Polynomial.taylor_apply]
      _ = H.comp ((Polynomial.X + Polynomial.C x).comp (Polynomial.C (-y) * Polynomial.X)) := by
            rw [Polynomial.comp_assoc]
      _ = H.comp (Polynomial.C x - Polynomial.C y * Polynomial.X) := by
            congr 1
            rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
            simp only [Polynomial.C_neg]
            ring
  have hHcomp : H.comp (Polynomial.C x - Polynomial.C y * Polynomial.X) =
      (Polynomial.C (-2 * y) * q) ^ l := by
    dsimp [H]
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    rw [hquad]
  have hcoefTaylor := coeff_comp_C_mul_X_aux (H.taylor x) (-y) n
  have hcoef : (-y) ^ n * ((Polynomial.derivative^[n] H).eval x / (n.factorial : ℝ)) =
      (-2 * y) ^ l * (q ^ l).coeff n := by
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff n) hTaylor
    rw [hcoefTaylor, taylor_coeff_derivative_aux] at hc
    rw [hHcomp] at hc
    simp only [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul] at hc
    rw [← mul_pow] at hc
    exact hc
  have hprod :
      (Polynomial.C c * Polynomial.X + Polynomial.C s) ^ l *
        (Polynomial.C (-s) * Polynomial.X + Polynomial.C c) ^ l = q ^ l := by
    rw [← mul_pow]
  have hD : Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l) =
      Polynomial.C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) *
        Polynomial.derivative^[n] H := by
    rw [SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Value.legendre_rodrigues l]
    rw [SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity.h3ev_iterate_derivative_C_mul]
    congr 1
    calc
      Polynomial.derivative^[m] (Polynomial.derivative^[l] H) =
          Polynomial.derivative^[m + l] H :=
        (Function.iterate_add_apply (f := Polynomial.derivative) m l H).symm
      _ = Polynomial.derivative^[l + m] H := by rw [Nat.add_comm m l]
      _ = Polynomial.derivative^[n] H := by dsimp [n]
  have hEq : (-y) ^ n * ((Polynomial.derivative^[n] H).eval x / (n.factorial : ℝ)) =
      (-2 * y) ^ l * ((Polynomial.C c * Polynomial.X + Polynomial.C s) ^ l *
        (Polynomial.C (-s) * Polynomial.X + Polynomial.C c) ^ l).coeff n := by
    rw [hprod]
    exact hcoef
  have hy : y ≠ 0 := by simpa [y] using hβ
  have hpow1 : (-y) ^ n = (-y) ^ l * ((-1 : ℝ) ^ m * y ^ m) := by
    dsimp [n]
    rw [pow_add, neg_pow]
    ring
  have hpow2 : (-2 * y) ^ l = (-y) ^ l * (2 : ℝ) ^ l := by
    rw [show -2 * y = (-y) * 2 by ring, mul_pow]
  have hEq' : (-y) ^ l * (((-1 : ℝ) ^ m * y ^ m) *
      ((Polynomial.derivative^[n] H).eval x / (n.factorial : ℝ))) =
      (-y) ^ l * ((2 : ℝ) ^ l *
        ((Polynomial.C c * Polynomial.X + Polynomial.C s) ^ l *
          (Polynomial.C (-s) * Polynomial.X + Polynomial.C c) ^ l).coeff n) := by
    calc
      _ = (-y) ^ n * ((Polynomial.derivative^[n] H).eval x / (n.factorial : ℝ)) := by
        rw [hpow1]
        ring
      _ = _ := hEq
      _ = _ := by rw [hpow2]; ring
  have hEq2 := mul_left_cancel₀ (pow_ne_zero l (neg_ne_zero.mpr hy)) hEq'
  have hDval : (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x =
      (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ))) * (Polynomial.derivative^[n] H).eval x := by
    rw [hD]
    simp
  have hpow2ne : (2 : ℝ) ^ l ≠ 0 := by positivity
  have hfacl : (l.factorial : ℝ) ≠ 0 := by positivity
  have hDrel : (Polynomial.derivative^[n] H).eval x =
      (2 : ℝ) ^ l * (l.factorial : ℝ) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x := by
    have h := hDval
    field_simp [hpow2ne, hfacl] at h
    nlinarith [h]
  have hfacn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hresult : (q ^ l).coeff n =
      (-1 : ℝ) ^ m * ((l.factorial : ℝ) / (n.factorial : ℝ)) * y ^ m *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x := by
    rw [hprod] at hEq2
    rw [hDrel] at hEq2
    field_simp [hpow2ne, hfacn] at hEq2 ⊢
    nlinarith [hEq2]
  rw [hprod, hresult]

theorem main : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := by
  intro l m β hml hβ hβπ
  by_cases hzero : β = 0
  · subst β
    by_cases hmzero : m = 0
    · subst m
      have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
      simp [SphereLib.Slepian.Internal.CapGram.t1_endpoint, hfac]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hmzero
      simp [Real.sin_zero, Real.cos_zero, hmzero]
  · by_cases hpi : β = Real.pi
    · subst β
      have hpneg : (SphereLib.Slepian.legendrePoly l).eval (-1) = (-1 : ℝ) ^ l := by
        have hbd : |(0 : ℤ)| ≤ (l : ℤ) := by simp
        have hzonal := SphereLib.Wigner.Internal.LegendreLink.Proof.main l Real.pi
        have hsmall : SphereLib.Wigner.smallD l 0 0 Real.pi = (-1 : ℝ) ^ l := by
          simpa using SphereLib.Wigner.smallD_pi l 0 0 hbd hbd
        rw [Real.cos_pi] at hzonal
        exact hzonal.symm.trans hsmall
      by_cases hmzero : m = 0
      · subst m
        have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
        have hpower : (-(Polynomial.X : Polynomial ℝ)) ^ l =
            Polynomial.C ((-1 : ℝ) ^ l) * Polynomial.X ^ l := by
          have hx : -(Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
          rw [hx, mul_pow, Polynomial.C_pow]
        have hcoeff0 : ((-(Polynomial.X : Polynomial ℝ)) ^ l).coeff l = (-1 : ℝ) ^ l := by
          rw [hpower, Polynomial.coeff_C_mul_X_pow]
          simp
        have hleft :
            ((Polynomial.C (Real.cos (Real.pi / 2)) * Polynomial.X + Polynomial.C (Real.sin (Real.pi / 2))) ^ l *
              (Polynomial.C (-Real.sin (Real.pi / 2)) * Polynomial.X + Polynomial.C (Real.cos (Real.pi / 2))) ^ l).coeff (l + 0) =
              (-1 : ℝ) ^ l := by
          simpa [Real.cos_pi, Real.sin_pi] using hcoeff0
        rw [hleft]
        simp [Real.cos_pi, Real.sin_pi, hpneg, hfac]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hmzero
        have hcoeff : (((-(Polynomial.X : Polynomial ℝ)) ^ l).coeff (l + m) : ℝ) = 0 := by
          have hpower : (-(Polynomial.X : Polynomial ℝ)) ^ l =
              Polynomial.C ((-1 : ℝ) ^ l) * Polynomial.X ^ l := by
            have hx : -(Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
            rw [hx, mul_pow, Polynomial.C_pow]
          rw [hpower, Polynomial.coeff_C_mul_X_pow]
          have hne : l + m ≠ l := by omega
          simp [hne]
          exact hmzero
        have hleft :
            ((Polynomial.C (Real.cos (Real.pi / 2)) * Polynomial.X + Polynomial.C (Real.sin (Real.pi / 2))) ^ l *
              (Polynomial.C (-Real.sin (Real.pi / 2)) * Polynomial.X + Polynomial.C (Real.cos (Real.pi / 2))) ^ l).coeff (l + m) = 0 := by
          simpa [Real.cos_pi, Real.sin_pi] using hcoeff
        rw [hleft]
        simp [Real.cos_pi, Real.sin_pi, hmzero]
    · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hzero)
      have hβlt : β < Real.pi := lt_of_le_of_ne hβπ hpi
      have hsinpos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβpos hβlt
      have hsinpow : (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) = Real.sin β ^ m := by
        have hbase : 1 - Real.cos β ^ 2 = Real.sin β ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq β]
        rw [hbase]
        have hbase' : Real.sin β ^ (2 : ℝ) = Real.sin β ^ 2 := by
          convert Real.rpow_natCast (Real.sin β) 2 using 1 <;> norm_num
        rw [← hbase']
        calc
          (Real.sin β ^ (2 : ℝ)) ^ ((m : ℝ) / 2) =
              Real.sin β ^ (2 * ((m : ℝ) / 2)) := by
                symm
                exact Real.rpow_mul (le_of_lt hsinpos) 2 ((m : ℝ) / 2)
          _ = Real.sin β ^ (m : ℝ) := by congr 1 <;> push_cast <;> ring
          _ = Real.sin β ^ m := by
                convert Real.rpow_natCast (Real.sin β) m using 1 <;> norm_num
      have hcoef := coeff_product_deriv_aux l m β (ne_of_gt hsinpos)
      have hfacl : (l.factorial : ℝ) ≠ 0 := by positivity
      have hfacp : ((l + m).factorial : ℝ) ≠ 0 := by positivity
      have hargL : 0 ≤
          (((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
            ((l.factorial * l.factorial : ℕ) : ℝ) := by positivity
      have hargR : 0 ≤ (((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ) := by
        positivity
      have hAB :
          Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
            ((l.factorial * l.factorial : ℕ) : ℝ))) *
            ((l.factorial : ℝ) / ((l + m).factorial : ℝ)) =
          Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) := by
        have hnonneg : 0 ≤ Real.sqrt
              (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
                ((l.factorial * l.factorial : ℕ) : ℝ))) *
              ((l.factorial : ℝ) / ((l + m).factorial : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) (by positivity))
        have hsq :
            (Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
              ((l.factorial * l.factorial : ℕ) : ℝ))) *
              ((l.factorial : ℝ) / ((l + m).factorial : ℝ))) ^ 2 =
              (Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hargL, Real.sq_sqrt hargR]
          push_cast
          field_simp [hfacl, hfacp]
          <;> ring
        have hrightnonneg : 0 ≤ Real.sqrt
            ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) := Real.sqrt_nonneg _
        nlinarith [hsq]
      calc
        _ = Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
              ((l.factorial * l.factorial : ℕ) : ℝ))) *
              (((-1 : ℝ) ^ m) * ((l.factorial : ℝ) / ((l + m).factorial : ℝ)) *
                Real.sin β ^ m *
                (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β)) := by
                rw [hcoef]
        _ = (-1 : ℝ) ^ m *
              Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
                (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
                (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := by
                rw [← hsinpow, ← hAB]
                ring


end SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.AssocIdentity.Proof
