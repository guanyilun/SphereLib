import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality

/-! leaf SPINLADDER_whole of blueprint SPINLADDER -/

namespace SphereLib.Internal.Spin.WignerSmallDLadderDerivative.WignerSmallDLadderFormula

noncomputable def dmon (p q : ℕ) (z : ℝ) : ℝ := Real.cos (z / 2) ^ p * Real.sin (z / 2) ^ q

noncomputable def dmonD (p q : ℕ) (z : ℝ) : ℝ :=
  ((p : ℝ) * Real.cos (z / 2) ^ (p - 1) * (-Real.sin (z / 2) * (1 / 2))) * Real.sin (z / 2) ^ q +
    Real.cos (z / 2) ^ p * ((q : ℝ) * Real.sin (z / 2) ^ (q - 1) * (Real.cos (z / 2) * (1 / 2)))

theorem dmon_deriv (p q : ℕ) (z : ℝ) :
    HasDerivAt (fun x => dmon p q x) (dmonD p q z) z := by
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (z / 2) * (1 / 2)) z := by
    have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id' z).div_const 2
    simpa using h.cos
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (z / 2) * (1 / 2)) z := by
    have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id' z).div_const 2
    simpa using h.sin
  have hpow : HasDerivAt (fun x => Real.cos (x / 2) ^ p)
      ((p : ℝ) * Real.cos (z / 2) ^ (p - 1) * (-Real.sin (z / 2) * (1 / 2))) z :=
    hcos.pow p
  have hsq : HasDerivAt (fun x => Real.sin (x / 2) ^ q)
      ((q : ℝ) * Real.sin (z / 2) ^ (q - 1) * (Real.cos (z / 2) * (1 / 2))) z :=
    hsin.pow q
  have h := hpow.mul hsq
  refine h.congr_deriv ?_
  rfl

theorem scaled_deriv (p q : ℕ) (z : ℝ) :
    (2 * Real.cos (z / 2) * Real.sin (z / 2)) * dmonD p q z
      = -((p : ℝ)) * Real.cos (z / 2) ^ p * Real.sin (z / 2) ^ (q + 2)
          + ((q : ℝ)) * Real.cos (z / 2) ^ (p + 2) * Real.sin (z / 2) ^ q := by
  rcases p with _ | p <;> rcases q with _ | q <;>
    simp only [dmonD, Nat.add_sub_cancel, pow_succ, pow_zero] <;> push_cast <;> ring


noncomputable def wAf (m' m : ℤ) (j : ℕ) (t : ℤ) : ℝ :=
  ((SphereLib.Wigner.invFacZ ((j : ℤ) + m - t) * SphereLib.Wigner.invFacZ t *
      SphereLib.Wigner.invFacZ (m' - m + t) * SphereLib.Wigner.invFacZ ((j : ℤ) - m' - t) : ℚ) : ℝ)

noncomputable def sAf (m' m : ℤ) (j : ℕ) (t : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + t).natAbs * wAf m' m j t

noncomputable def sMon (m' m : ℤ) (z : ℝ) (j : ℕ) (t : ℤ) : ℝ :=
  Real.cos (z / 2) ^ (2 * (j : ℤ) + m - m' - 2 * t).toNat *
    Real.sin (z / 2) ^ (m' - m + 2 * t).toNat

noncomputable def KDf (m' m : ℤ) (j : ℕ) : ℝ :=
  Real.sqrt (((SphereLib.Wigner.facZ ((j : ℤ) + m') * SphereLib.Wigner.facZ ((j : ℤ) - m') *
    SphereLib.Wigner.facZ ((j : ℤ) + m) * SphereLib.Wigner.facZ ((j : ℤ) - m) : ℚ) : ℝ))

theorem sMon_eq (m' m : ℤ) (z : ℝ) (j : ℕ) (t : ℤ) :
    sMon m' m z j t = dmon ((2 * (j : ℤ) + m - m' - 2 * t).toNat) ((m' - m + 2 * t).toNat) z := rfl

theorem smallD_sum (l : ℕ) (m' m : ℤ) (z : ℝ) :
    SphereLib.Wigner.smallD l m' m z =
      KDf m' m l * ∑ t ∈ Finset.range (2 * l + 1), sAf m' m l t * sMon m' m z l t := by
  exact SphereLib.Wigner.Internal.Recursion.Proof.smallD_eq_sum l m' m z


theorem toNat_sub_one (X : ℤ) : (X - 1).toNat = X.toNat - 1 := by omega

theorem toNat_add_one (X : ℤ) (h : 0 ≤ X) : (X + 1).toNat = X.toNat + 1 := by omega

theorem toNat_of_nonneg (X : ℤ) (h : 0 ≤ X) : ((X.toNat : ℕ) : ℝ) = ((X : ℤ) : ℝ) := by
  have h1 : ((X.toNat : ℕ) : ℤ) = X := Int.toNat_of_nonneg h
  exact_mod_cast h1

theorem invFacZ_scale_first (z : ℤ) (b c d : ℚ) :
    ((z : ℤ) : ℚ) * (SphereLib.Wigner.invFacZ z * b * c * d)
      = SphereLib.Wigner.invFacZ (z - 1) * b * c * d := by
  have h : SphereLib.Wigner.invFacZ (z - 1) = ((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z :=
    SphereLib.Wigner.Internal.Recursion.Proof.invFacZ_pred z
  calc ((z : ℤ) : ℚ) * (SphereLib.Wigner.invFacZ z * b * c * d)
      = (((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z) * (b * c * d) := by ring
    _ = SphereLib.Wigner.invFacZ (z - 1) * (b * c * d) := by rw [h]
    _ = SphereLib.Wigner.invFacZ (z - 1) * b * c * d := by ring

theorem invFacZ_scale_third (a b : ℚ) (z : ℤ) (d : ℚ) :
    ((z : ℤ) : ℚ) * (a * b * SphereLib.Wigner.invFacZ z * d)
      = a * b * SphereLib.Wigner.invFacZ (z - 1) * d := by
  have h : SphereLib.Wigner.invFacZ (z - 1) = ((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z :=
    SphereLib.Wigner.Internal.Recursion.Proof.invFacZ_pred z
  calc ((z : ℤ) : ℚ) * (a * b * SphereLib.Wigner.invFacZ z * d)
      = (a * b) * (((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z) * d := by ring
    _ = (a * b) * SphereLib.Wigner.invFacZ (z - 1) * d := by rw [h]
    _ = a * b * SphereLib.Wigner.invFacZ (z - 1) * d := by ring

theorem invFacZ_nonneg_of_ne_zero {z : ℤ} (h : SphereLib.Wigner.invFacZ z ≠ 0) : 0 ≤ z := by
  by_contra hc
  exact h (SphereLib.Wigner.invFacZ_neg (by omega))

theorem sAf_eq_zero_or (m' m : ℤ) (j : ℕ) (t : ℤ) :
    sAf m' m j t = 0 ∨
      (0 ≤ (j : ℤ) + m - t ∧ 0 ≤ t ∧ 0 ≤ m' - m + t ∧ 0 ≤ (j : ℤ) - m' - t) := by
  by_cases h1 : SphereLib.Wigner.invFacZ ((j : ℤ) + m - t) = 0
  · left
    simp only [sAf, wAf]
    rw [h1]
    simp
  by_cases h2 : SphereLib.Wigner.invFacZ t = 0
  · left
    simp only [sAf, wAf]
    rw [h2]
    simp
  by_cases h3 : SphereLib.Wigner.invFacZ (m' - m + t) = 0
  · left
    simp only [sAf, wAf]
    rw [h3]
    simp
  by_cases h4 : SphereLib.Wigner.invFacZ ((j : ℤ) - m' - t) = 0
  · left
    simp only [sAf, wAf]
    rw [h4]
    simp
  right
  exact ⟨invFacZ_nonneg_of_ne_zero h1, invFacZ_nonneg_of_ne_zero h2,
    invFacZ_nonneg_of_ne_zero h3, invFacZ_nonneg_of_ne_zero h4⟩

theorem coeffA (l : ℕ) (m n : ℤ) (t : ℕ) :
    (((((l : ℤ) + n - (t : ℤ)) : ℤ)) : ℝ) * sAf m n l (t : ℤ)
      = -(((m - n + 1 + (t : ℤ)) : ℤ) : ℝ) * sAf m (n - 1) l (t : ℤ) := by
  have hsign : (-1 : ℝ) ^ (m - n + t).natAbs = -(-1 : ℝ) ^ (m - (n - 1) + t).natAbs := by
    have h := SphereLib.Wigner.Internal.Recursion.Proof.sgn_pow_pred (m - n + 1 + t)
    have e1 : m - n + 1 + (t : ℤ) - 1 = m - n + (t : ℤ) := by ring
    rw [e1] at h
    have e2 : m - (n - 1) + (t : ℤ) = m - n + 1 + (t : ℤ) := by ring
    rw [e2]
    exact h
  have hq : (((((l : ℤ) + n - (t : ℤ)) : ℤ)) : ℚ) *
      (SphereLib.Wigner.invFacZ ((l : ℤ) + n - (t : ℤ)) * SphereLib.Wigner.invFacZ (t : ℤ) *
        SphereLib.Wigner.invFacZ (m - n + (t : ℤ)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m - (t : ℤ)))
      = (((m - n + 1 + (t : ℤ)) : ℤ) : ℚ) *
      (SphereLib.Wigner.invFacZ ((l : ℤ) + n - 1 - (t : ℤ)) * SphereLib.Wigner.invFacZ (t : ℤ) *
        SphereLib.Wigner.invFacZ (m - n + 1 + (t : ℤ)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m - (t : ℤ))) := by
    have e1 : (l : ℤ) + n - (t : ℤ) - 1 = (l : ℤ) + n - 1 - (t : ℤ) := by ring
    have e2 : m - n + 1 + (t : ℤ) - 1 = m - n + (t : ℤ) := by ring
    rw [invFacZ_scale_first, invFacZ_scale_third, e1, e2]
  have hqR : (((((l : ℤ) + n - (t : ℤ)) : ℤ)) : ℝ) *
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + n - (t : ℤ)) * SphereLib.Wigner.invFacZ (t : ℤ) *
        SphereLib.Wigner.invFacZ (m - n + (t : ℤ)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m - (t : ℤ)) : ℚ) : ℝ)
      = (((m - n + 1 + (t : ℤ)) : ℤ) : ℝ) *
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + n - 1 - (t : ℤ)) * SphereLib.Wigner.invFacZ (t : ℤ) *
        SphereLib.Wigner.invFacZ (m - n + 1 + (t : ℤ)) * SphereLib.Wigner.invFacZ ((l : ℤ) - m - (t : ℤ)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  simp only [sAf, wAf]
  rw [hsign]
  have e1 : (l : ℤ) + (n - 1) - (t : ℤ) = (l : ℤ) + n - 1 - (t : ℤ) := by ring
  have e2 : m - (n - 1) + (t : ℤ) = m - n + 1 + (t : ℤ) := by ring
  rw [e1, e2]
  linear_combination -hqR * ((-1 : ℝ) ^ (m - n + 1 + (t : ℤ)).natAbs)


theorem invFacZ_scale_second (a : ℚ) (z : ℤ) (c d : ℚ) :
    ((z : ℤ) : ℚ) * (a * SphereLib.Wigner.invFacZ z * c * d)
      = a * SphereLib.Wigner.invFacZ (z - 1) * c * d := by
  have h : SphereLib.Wigner.invFacZ (z - 1) = ((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z :=
    SphereLib.Wigner.Internal.Recursion.Proof.invFacZ_pred z
  calc ((z : ℤ) : ℚ) * (a * SphereLib.Wigner.invFacZ z * c * d)
      = a * (((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z) * (c * d) := by ring
    _ = a * SphereLib.Wigner.invFacZ (z - 1) * (c * d) := by rw [h]
    _ = a * SphereLib.Wigner.invFacZ (z - 1) * c * d := by ring

theorem invFacZ_scale_fourth (a b c : ℚ) (z : ℤ) :
    ((z : ℤ) : ℚ) * (a * b * c * SphereLib.Wigner.invFacZ z)
      = a * b * c * SphereLib.Wigner.invFacZ (z - 1) := by
  have h : SphereLib.Wigner.invFacZ (z - 1) = ((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z :=
    SphereLib.Wigner.Internal.Recursion.Proof.invFacZ_pred z
  calc ((z : ℤ) : ℚ) * (a * b * c * SphereLib.Wigner.invFacZ z)
      = (a * b * c) * (((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z) := by ring
    _ = (a * b * c) * SphereLib.Wigner.invFacZ (z - 1) := by rw [h]
    _ = a * b * c * SphereLib.Wigner.invFacZ (z - 1) := by ring

theorem coeffB (l : ℕ) (m n : ℤ) (u : ℕ) :
    (((((u + 1 : ℕ) : ℤ)) : ℝ)) * sAf m n l ((u + 1 : ℕ) : ℤ)
      = (((((l : ℤ) - m - (u : ℤ)) : ℤ)) : ℝ) * sAf m (n - 1) l ((u : ℕ) : ℤ) := by
  have hsign : (-1 : ℝ) ^ (m - n + ((u + 1 : ℕ) : ℤ)).natAbs
      = (-1 : ℝ) ^ (m - (n - 1) + (u : ℤ)).natAbs := by
    have e : m - n + ((u + 1 : ℕ) : ℤ) = m - (n - 1) + (u : ℤ) := by omega
    rw [e]
  have hq : (((((u + 1 : ℕ) : ℤ)) : ℚ)) *
      (SphereLib.Wigner.invFacZ ((l : ℤ) + n - ((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ (((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ (m - n + ((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m - ((u + 1 : ℕ) : ℤ)))
      = (((((l : ℤ) - m - (u : ℤ)) : ℤ)) : ℚ) *
      (SphereLib.Wigner.invFacZ ((l : ℤ) + (n - 1) - (u : ℤ)) *
        SphereLib.Wigner.invFacZ ((u : ℕ) : ℤ) *
        SphereLib.Wigner.invFacZ (m - (n - 1) + (u : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m - (u : ℤ))) := by
    have e0 : ((u + 1 : ℕ) : ℤ) - 1 = (u : ℤ) := by omega
    have e1 : (l : ℤ) + n - ((u + 1 : ℕ) : ℤ) = (l : ℤ) + n - 1 - (u : ℤ) := by omega
    have e2 : m - n + ((u + 1 : ℕ) : ℤ) = m - n + 1 + (u : ℤ) := by omega
    have e3 : (l : ℤ) - m - ((u + 1 : ℕ) : ℤ) = (l : ℤ) - m - (u : ℤ) - 1 := by omega
    have e4 : (l : ℤ) + (n - 1) - (u : ℤ) = (l : ℤ) + n - 1 - (u : ℤ) := by ring
    have e5 : m - (n - 1) + (u : ℤ) = m - n + 1 + (u : ℤ) := by ring
    rw [invFacZ_scale_second, invFacZ_scale_fourth, e0, e1, e2, e3, e4, e5]
  have hqR : (((((u + 1 : ℕ) : ℤ)) : ℝ)) *
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + n - ((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ (((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ (m - n + ((u + 1 : ℕ) : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m - ((u + 1 : ℕ) : ℤ)) : ℚ) : ℝ)
      = (((((l : ℤ) - m - (u : ℤ)) : ℤ)) : ℝ) *
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + (n - 1) - (u : ℤ)) *
        SphereLib.Wigner.invFacZ ((u : ℕ) : ℤ) *
        SphereLib.Wigner.invFacZ (m - (n - 1) + (u : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m - (u : ℤ)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  simp only [sAf, wAf]
  rw [hsign]
  linear_combination hqR * ((-1 : ℝ) ^ (m - (n - 1) + (u : ℤ)).natAbs)



theorem mon1_id (l : ℕ) (m n : ℤ) (t : ℕ) (z : ℝ)
    (hX : 0 ≤ 2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ))
    (hY : 0 ≤ m - n + 2 * ((t : ℕ) : ℤ)) :
    sMon m (n - 1) z l ((t : ℕ) : ℤ)
      = Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat - 1)
        * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat + 1) := by
  have e1 : 2 * (l : ℤ) + (n - 1) - m - 2 * ((t : ℕ) : ℤ)
      = 2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ) - 1 := by ring
  have e2 : m - (n - 1) + 2 * ((t : ℕ) : ℤ) = m - n + 2 * ((t : ℕ) : ℤ) + 1 := by ring
  rw [sMon_eq, e1, e2, toNat_sub_one, toNat_add_one _ hY, dmon]

theorem mon2_id (l : ℕ) (m n : ℤ) (t : ℕ) (z : ℝ)
    (hX : 0 ≤ 2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ))
    (hY : 0 ≤ m - n + 2 * ((t : ℕ) : ℤ)) :
    (((((t : ℕ) : ℤ)) : ℝ)) * sMon m (n - 1) z l (((t : ℕ) : ℤ) - 1)
      = (((((t : ℕ) : ℤ)) : ℝ)) * (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat + 1)
          * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat - 1)) := by
  have e1 : 2 * (l : ℤ) + (n - 1) - m - 2 * (((t : ℕ) : ℤ) - 1)
      = 2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ) + 1 := by ring
  have e2 : m - (n - 1) + 2 * (((t : ℕ) : ℤ) - 1) = m - n + 2 * ((t : ℕ) : ℤ) - 1 := by ring
  rw [sMon_eq, e1, e2, toNat_add_one _ hX, toNat_sub_one, dmon]

theorem piece3_core (A : ℝ) (p : ℕ) (x : ℝ) (h : p = 0 → A = 0) :
    A * (x * x ^ (p - 1)) = A * x ^ p := by
  rcases p with _ | p
  · rw [h rfl] <;> try ring
  · rw [Nat.add_sub_cancel, pow_succ] <;> try ring

theorem piece4_core (A : ℝ) (q : ℕ) (x : ℝ) (h : q = 0 → A = 0) :
    A * (x ^ (q - 1) * x) = A * x ^ q := by
  rcases q with _ | q
  · rw [h rfl] <;> try ring
  · rw [Nat.add_sub_cancel, pow_succ] <;> try ring

noncomputable def tkey (l : ℕ) (m n : ℤ) (t : ℕ) (z : ℝ) : ℝ :=
  dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) z
    + ((n : ℝ) * Real.cos z - m) / Real.sin z * sMon m n z l ((t : ℕ) : ℤ)
    + (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sMon m (n - 1) z l ((t : ℕ) : ℤ)
    - (((((t : ℕ) : ℤ)) : ℝ)) * sMon m (n - 1) z l (((t : ℕ) : ℤ) - 1)

theorem term_key (l : ℕ) (m n : ℤ) (t : ℕ) (z : ℝ) (hz0 : 0 < z) (hzpi : z < Real.pi) :
    sAf m n l ((t : ℕ) : ℤ) * tkey l m n t z = 0 := by
  have hcos2 : Real.cos z = Real.cos (z / 2) ^ 2 - Real.sin (z / 2) ^ 2 := by
    have hz : z = 2 * (z / 2) := by ring
    conv_lhs => rw [hz]
    rw [Real.cos_two_mul']
  have hsin2 : Real.sin z = 2 * Real.cos (z / 2) * Real.sin (z / 2) := by
    have hz : z = 2 * (z / 2) := by ring
    conv_lhs => rw [hz]
    rw [Real.sin_two_mul]
    ring
  have hsineq : Real.sin z ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hz0 hzpi).ne'
  have hsq : Real.cos (z / 2) ^ 2 + Real.sin (z / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rcases sAf_eq_zero_or m n l ((t : ℕ) : ℤ) with hz | hargs
  · rw [hz]; ring
  · obtain ⟨ha, _, hb, hc⟩ := hargs
    have hX : 0 ≤ 2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ) := by omega
    have hY : 0 ≤ m - n + 2 * ((t : ℕ) : ℤ) := by omega
    have hA0 : (2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat = 0 → (l : ℤ) + n - ((t : ℕ) : ℤ) = 0 := by
      intro hh
      have : (2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)) = 0 := by omega
      omega
    have hB0 : (m - n + 2 * ((t : ℕ) : ℤ)).toNat = 0 → ((t : ℕ) : ℤ) = 0 := by
      intro hh
      have : m - n + 2 * ((t : ℕ) : ℤ) = 0 := by omega
      omega
    have hpR : ((((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat : ℕ)) : ℝ)
        = (((((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)) : ℤ)) : ℝ)) := toNat_of_nonneg _ hX
    have hqR : ((((m - n + 2 * ((t : ℕ) : ℤ)).toNat : ℕ)) : ℝ)
        = (((((m - n + 2 * ((t : ℕ) : ℤ)) : ℤ)) : ℝ)) := toNat_of_nonneg _ hY
    have hcoef1 : (((m - n + 2 * ((t : ℕ) : ℤ) : ℤ)) : ℝ) + ((n : ℝ)) - 2 * (((((t : ℕ) : ℤ)) : ℝ)) = ((m : ℝ)) := by
      push_cast
      ring
    have hcoef2 : -((((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)) : ℤ)) : ℝ) - ((n : ℝ))
        + 2 * (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) = ((m : ℝ)) := by
      push_cast
      ring
    have hkey : (2 * Real.cos (z / 2) * Real.sin (z / 2)) * tkey l m n t z = 0 := by
      have h1 : (2 * Real.cos (z / 2) * Real.sin (z / 2)) * tkey l m n t z
          = (2 * Real.cos (z / 2) * Real.sin (z / 2)) * dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) z
              + (2 * Real.cos (z / 2) * Real.sin (z / 2)) * (((n : ℝ) * Real.cos z - m) / Real.sin z * sMon m n z l ((t : ℕ) : ℤ))
              + (2 * Real.cos (z / 2) * Real.sin (z / 2)) * ((((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sMon m (n - 1) z l ((t : ℕ) : ℤ))
              - (2 * Real.cos (z / 2) * Real.sin (z / 2)) * ((((((t : ℕ) : ℤ)) : ℝ)) * sMon m (n - 1) z l (((t : ℕ) : ℤ) - 1)) := by
        rw [tkey]
        ring
      rw [h1, mon1_id l m n t z hX hY, mon2_id l m n t z hX hY]
      have hpow1 : Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat + 2)
          = Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) * Real.cos (z / 2) ^ 2 :=
        (pow_add _ _ _)
      have hpow2 : Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat + 2)
          = Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) * Real.sin (z / 2) ^ 2 :=
        (pow_add _ _ _)
      have hcore3 : (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) *
          (Real.cos (z / 2) * Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat - 1))
          = (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) *
            Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) :=
        piece3_core _ _ _ (fun hh => by rw [hA0 hh]; push_cast; ring)
      have hpiece3 : (2 * Real.cos (z / 2) * Real.sin (z / 2)) *
          ((((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) *
            (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat - 1) *
              Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat + 1)))
          = 2 * (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) *
            (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) *
              Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat + 2)) := by
        rw [pow_succ]
        linear_combination hcore3 *
          (2 * Real.sin (z / 2) * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat + 1))
      have hcore4 : (((((t : ℕ) : ℤ)) : ℝ)) *
          (Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat - 1) * Real.sin (z / 2))
          = (((((t : ℕ) : ℤ)) : ℝ)) * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) :=
        piece4_core _ _ _ (fun hh => by rw [hB0 hh]; push_cast; ring)
      have hpiece4 : (2 * Real.cos (z / 2) * Real.sin (z / 2)) *
          ((((((t : ℕ) : ℤ)) : ℝ)) *
            (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat + 1) *
              Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat - 1)))
          = 2 * (((((t : ℕ) : ℤ)) : ℝ)) *
            (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat + 2) *
              Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat)) := by
        rw [pow_succ]
        linear_combination hcore4 *
          (2 * Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat + 1) * Real.cos (z / 2))
      have hQ : (2 * Real.cos (z / 2) * Real.sin (z / 2)) *
          (((n : ℝ) * Real.cos z - m) / Real.sin z * sMon m n z l ((t : ℕ) : ℤ))
          = (((n : ℝ) * (Real.cos (z / 2) ^ 2 - Real.sin (z / 2) ^ 2) - m)) *
            (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
              * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat)) := by
        rw [sMon_eq, dmon, ← hsin2, hcos2]
        try field_simp
        try ring
      rw [scaled_deriv, hQ, hpiece3, hpiece4]
      rw [hpow1, hpow2, hpR, hqR]
      linear_combination hcoef1 *
          (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) * Real.cos (z / 2) ^ 2)
        + hcoef2 *
          (Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) * Real.sin (z / 2) ^ 2)
        + hsq *
          (((m : ℝ)) * Real.cos (z / 2) ^ ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) * Real.sin (z / 2) ^ ((m - n + 2 * ((t : ℕ) : ℤ)).toNat))
    have hne : (2 * Real.cos (z / 2) * Real.sin (z / 2)) ≠ 0 := by
      rw [← hsin2]; exact hsineq
    have htkey : tkey l m n t z = 0 := (mul_eq_zero.mp hkey).resolve_left hne
    rw [htkey]; ring


theorem edge_id (l : ℕ) (m n : ℤ) :
    (((((l : ℤ) + m) : ℤ)) : ℝ) * sAf m (n - 1) l (((2 * l : ℕ) : ℕ) : ℤ) = 0 := by
  by_cases h1 : SphereLib.Wigner.invFacZ ((l : ℤ) + (n - 1) - ((2 * l : ℕ) : ℤ)) = 0
  · have hz : sAf m (n - 1) l ((2 * l : ℕ) : ℤ) = 0 := by
      simp only [sAf, wAf]
      rw [h1]
      simp
    rw [hz]; ring
  by_cases h3 : SphereLib.Wigner.invFacZ (m - (n - 1) + ((2 * l : ℕ) : ℤ)) = 0
  · have hz : sAf m (n - 1) l ((2 * l : ℕ) : ℤ) = 0 := by
      simp only [sAf, wAf]
      rw [h3]
      simp
    rw [hz]; ring
  by_cases h4 : SphereLib.Wigner.invFacZ ((l : ℤ) - m - ((2 * l : ℕ) : ℤ)) = 0
  · have hz : sAf m (n - 1) l ((2 * l : ℕ) : ℤ) = 0 := by
      simp only [sAf, wAf]
      rw [h4]
      simp
    rw [hz]; ring
  have g1 : 0 ≤ (l : ℤ) + (n - 1) - ((2 * l : ℕ) : ℤ) := invFacZ_nonneg_of_ne_zero h1
  have g3 : 0 ≤ m - (n - 1) + ((2 * l : ℕ) : ℤ) := invFacZ_nonneg_of_ne_zero h3
  have g4 : 0 ≤ (l : ℤ) - m - ((2 * l : ℕ) : ℤ) := invFacZ_nonneg_of_ne_zero h4
  have hsum : (l : ℤ) + m = 0 := by omega
  rw [hsum]
  norm_num







theorem factorial_id (A B c d : ℕ) (hc : 1 ≤ c) :
    ((((d + 1) ^ 2 * (A * B * c.factorial * d.factorial) : ℕ)) : ℝ)
      = ((((c : ℕ) * (d + 1) * (A * B * (c - 1).factorial * (d + 1).factorial) : ℕ)) : ℝ) := by
  have h1 : c.factorial = c * (c - 1).factorial := by
    rw [← Nat.sub_add_cancel hc, Nat.factorial_succ, Nat.add_sub_cancel]
  have h2 : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
  rw [h1, h2]
  push_cast
  ring

theorem facZ_nonneg_of_ne_zero {z : ℤ} (h : SphereLib.Wigner.facZ z ≠ 0) : 0 ≤ z := by
  by_contra hc
  apply h
  exact SphereLib.Wigner.Internal.NegAngle.WDfacZ_zero_neg z (by omega)

theorem pref_id (l : ℕ) (m n : ℤ) (u : ℤ) :
    KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ) * sAf m (n - 1) l u
      = Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l * sAf m (n - 1) l u := by
  by_cases hs : sAf m (n - 1) l u = 0
  · rw [hs]; ring
  · have hargs : 0 ≤ (l : ℤ) + (n - 1) - u ∧ 0 ≤ u ∧ 0 ≤ m - (n - 1) + u ∧ 0 ≤ (l : ℤ) - m - u := by
      rcases sAf_eq_zero_or m (n - 1) l u with h | h
      · exact absurd h hs
      · exact h
    obtain ⟨ha, _, hb, hc⟩ := hargs
    have hln1 : 0 ≤ (l : ℤ) - n + 1 := by omega
    have hln : 1 ≤ (l : ℤ) + n := by omega
    have hcast1 : (((((l : ℤ) - n + 1) : ℤ)) : ℝ) = ((l : ℝ) - n + 1) := by push_cast <;> try rfl
    have hcast2 : (((l : ℝ) + n) * ((l : ℝ) - n + 1)) = (((((l : ℤ) + n) * ((l : ℤ) - n + 1) : ℤ)) : ℝ) := by
      push_cast <;> try rfl
    by_cases hnl : n ≤ (l : ℤ)
    · by_cases hml : -(l : ℤ) ≤ m ∧ m ≤ (l : ℤ)
      · obtain ⟨hml1, hml2⟩ := hml
        have ha1 : 0 ≤ (l : ℤ) + m := by omega
        have ha2 : 0 ≤ (l : ℤ) - m := by omega
        have ha3 : 0 ≤ (l : ℤ) + n := by omega
        have ha4 : 0 ≤ (l : ℤ) - n := by omega
        have ha5 : 0 ≤ (l : ℤ) + n - 1 := by omega
        have ha6 : 0 ≤ (l : ℤ) - n + 1 := by omega
        have hfac : ∀ z : ℤ, 0 ≤ z → (SphereLib.Wigner.facZ z : ℚ) = ((z.toNat.factorial : ℕ) : ℚ) := by
          intro z hz
          rw [SphereLib.Wigner.facZ_nonneg hz]
        have hP : ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n) * SphereLib.Wigner.facZ ((l : ℤ) - n) : ℚ) : ℝ)
            = ((((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial *
                ((l : ℤ) + n).toNat.factorial * ((l : ℤ) - n).toNat.factorial : ℕ) : ℚ)) : ℝ) := by
          rw [hfac ((l : ℤ) + m) ha1, hfac ((l : ℤ) - m) ha2,
            hfac ((l : ℤ) + n) ha3, hfac ((l : ℤ) - n) ha4]
          push_cast <;> try rfl
        have hP' : ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n - 1) * SphereLib.Wigner.facZ ((l : ℤ) - n + 1) : ℚ) : ℝ)
            = ((((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial *
                ((l : ℤ) + n - 1).toNat.factorial * ((l : ℤ) - n + 1).toNat.factorial : ℕ) : ℚ)) : ℝ) := by
          rw [hfac ((l : ℤ) + m) ha1, hfac ((l : ℤ) - m) ha2,
            hfac ((l : ℤ) + n - 1) ha5, hfac ((l : ℤ) - n + 1) ha6]
          push_cast <;> try rfl
        have hQ : (((((l : ℤ) - n + 1) : ℤ)) : ℝ) ^ 2 *
            ((((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial *
                ((l : ℤ) + n).toNat.factorial * ((l : ℤ) - n).toNat.factorial : ℕ)) : ℝ))
          = (((l : ℝ) + n) * ((l : ℝ) - n + 1)) *
            ((((((l : ℤ) + m).toNat.factorial * ((l : ℤ) - m).toNat.factorial *
                ((l : ℤ) + n - 1).toNat.factorial * ((l : ℤ) - n + 1).toNat.factorial : ℕ)) : ℝ)) := by
          have hbase := factorial_id (((l : ℤ) + m).toNat.factorial) (((l : ℤ) - m).toNat.factorial)
            (((l : ℤ) + n).toNat) (((l : ℤ) - n).toNat) (by omega)
          have gE : (((((l : ℤ) - n + 1).toNat : ℕ) : ℝ)) = (((((l : ℤ) - n + 1) : ℤ)) : ℝ) :=
            toNat_of_nonneg _ hln1
          have gC : (((((l : ℤ) + n).toNat : ℕ) : ℝ)) = (((((l : ℤ) + n) : ℤ)) : ℝ) :=
            toNat_of_nonneg _ ha3
          have gM : ((l : ℝ) + n) = (((((l : ℤ) + n) : ℤ)) : ℝ) := by push_cast <;> try rfl
          have gN : ((l : ℝ) - n + 1) = (((((l : ℤ) - n + 1) : ℤ)) : ℝ) := by push_cast <;> try rfl
          have eC : ((l : ℤ) + n - 1).toNat = ((l : ℤ) + n).toNat - 1 := toNat_sub_one _
          have eD : ((l : ℤ) - n + 1).toNat = ((l : ℤ) - n).toNat + 1 := toNat_add_one _ (by omega)
          rw [gM, gN, ← gE, ← gC, eC, eD]
          exact_mod_cast hbase
        have he : 0 ≤ (((((l : ℤ) - n + 1) : ℤ)) : ℝ) := by exact_mod_cast hln1
        have hX : 0 ≤ (((l : ℝ) + n) * ((l : ℝ) - n + 1)) := by
          rw [hcast2]
          exact_mod_cast mul_nonneg ha3 ha6
        have hkey : (((((l : ℤ) - n + 1) : ℤ)) : ℝ) ^ 2 *
            ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n) * SphereLib.Wigner.facZ ((l : ℤ) - n) : ℚ) : ℝ)
          = (((l : ℝ) + n) * ((l : ℝ) - n + 1)) *
            ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n - 1) * SphereLib.Wigner.facZ ((l : ℤ) - n + 1) : ℚ) : ℝ) := by
          rw [hP, hP']
          exact hQ
        have hL : KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ)
            = Real.sqrt (((((((l : ℤ) - n + 1) : ℤ)) : ℝ) ^ 2 *
              ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
                SphereLib.Wigner.facZ ((l : ℤ) + n) * SphereLib.Wigner.facZ ((l : ℤ) - n) : ℚ) : ℝ))) := by
          rw [KDf]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg he]
          ring
        have hR : Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l
            = Real.sqrt (((((l : ℝ) + n) * ((l : ℝ) - n + 1)) *
              ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
                SphereLib.Wigner.facZ ((l : ℤ) + n - 1) * SphereLib.Wigner.facZ ((l : ℤ) - n + 1) : ℚ) : ℝ))) := by
          rw [KDf]
          rw [show (l : ℤ) + (n - 1) = (l : ℤ) + n - 1 by ring,
            show (l : ℤ) - (n - 1) = (l : ℤ) - n + 1 by ring]
          rw [Real.sqrt_mul hX]
        have hnn1 : 0 ≤ ((((((l : ℤ) - n + 1) : ℤ)) : ℝ) ^ 2 *
            ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n) * SphereLib.Wigner.facZ ((l : ℤ) - n) : ℚ) : ℝ)) := by
          rw [hP]
          push_cast
          positivity
        have hnn2 : 0 ≤ ((((l : ℝ) + n) * ((l : ℝ) - n + 1)) *
            ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
              SphereLib.Wigner.facZ ((l : ℤ) + n - 1) * SphereLib.Wigner.facZ ((l : ℤ) - n + 1) : ℚ) : ℝ)) := by
          rw [hP']
          push_cast
          positivity
        have hscalar : KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ)
            = Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l := by
          rw [hL, hR]
          exact (Real.sqrt_inj hnn1 hnn2).mpr hkey
        rw [hscalar]
      · have hz1 : SphereLib.Wigner.facZ ((l : ℤ) + m) = 0 ∨ SphereLib.Wigner.facZ ((l : ℤ) - m) = 0 := by
          by_contra hc
          rw [not_or] at hc
          have h1 : 0 ≤ (l : ℤ) + m := facZ_nonneg_of_ne_zero hc.1
          have h2 : 0 ≤ (l : ℤ) - m := facZ_nonneg_of_ne_zero hc.2
          omega
        have hk1 : KDf m n l = 0 := by
          simp only [KDf]
          rcases hz1 with h | h <;> rw [h] <;> simp
        have hk2 : KDf m (n - 1) l = 0 := by
          simp only [KDf]
          rcases hz1 with h | h <;> rw [h] <;> simp
        rw [hk1, hk2]
        ring
    · have hz : (((((l : ℤ) - n + 1) : ℤ)) : ℝ) = 0 := by
        have : (l : ℤ) - n + 1 = 0 := by omega
        rw [this]
        norm_num
      have hz2 : Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) = 0 := by
        rw [← hcast1, hz]
        simp
      rw [hz, hz2]
      ring


noncomputable def dsum (l : ℕ) (m n : ℤ) (z : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
    dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat) ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) z

noncomputable def msum (l : ℕ) (m n : ℤ) (z : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) * sMon m n z l ((t : ℕ) : ℤ)

noncomputable def psum (l : ℕ) (m n : ℤ) (z : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * l + 1), sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) z l ((t : ℕ) : ℤ)

noncomputable def b1sum (l : ℕ) (m n : ℤ) (z : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * l + 1),
    (((((m - n + 1 + ((t : ℕ) : ℤ)) : ℤ)) : ℝ)) * sAf m (n - 1) l ((t : ℕ) : ℤ) *
      sMon m (n - 1) z l ((t : ℕ) : ℤ)

noncomputable def b2sum (l : ℕ) (m n : ℤ) (z : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * l),
    (((((l : ℤ) - m - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sAf m (n - 1) l ((t : ℕ) : ℤ) *
      sMon m (n - 1) z l ((t : ℕ) : ℤ)

theorem main : ∀ (l : ℕ) (m n : ℤ) (β : ℝ), 0 < β → β < Real.pi →
  HasDerivAt (fun b => SphereLib.Wigner.smallD l m n b)
    (Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * SphereLib.Wigner.smallD l m (n - 1) β -
      ((n : ℝ) * Real.cos β - m) / Real.sin β * SphereLib.Wigner.smallD l m n β) β := by
  intro l m n β hβ hβπ
  have hterm : ∀ t ∈ Finset.range (2 * l + 1),
      HasDerivAt (fun x => sAf m n l ((t : ℕ) : ℤ) * sMon m n x l ((t : ℕ) : ℤ))
        (sAf m n l ((t : ℕ) : ℤ) * dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β) β := by
    intro t ht
    have h1 : HasDerivAt (fun x => sMon m n x l ((t : ℕ) : ℤ))
        (dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β) β := by
      show HasDerivAt
        (fun x => dmon ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) x) _ β
      exact dmon_deriv _ _ _
    exact h1.const_mul _
  have hsum : HasDerivAt
      (fun x => ∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) * sMon m n x l ((t : ℕ) : ℤ))
      (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
        dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β) β :=
    HasDerivAt.fun_sum hterm
  have hK : HasDerivAt
      (fun x => KDf m n l * ∑ t ∈ Finset.range (2 * l + 1),
        sAf m n l ((t : ℕ) : ℤ) * sMon m n x l ((t : ℕ) : ℤ))
      (KDf m n l * ∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
        dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β) β :=
    hsum.const_mul _
  have heq : (fun x => KDf m n l * ∑ t ∈ Finset.range (2 * l + 1),
        sAf m n l ((t : ℕ) : ℤ) * sMon m n x l ((t : ℕ) : ℤ))
      = (fun b => SphereLib.Wigner.smallD l m n b) :=
    funext (fun x => (smallD_sum l m n x).symm)
  rw [heq] at hK
  have hval : KDf m n l * (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
        dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
          ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β)
      = Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * SphereLib.Wigner.smallD l m (n - 1) β
        - ((n : ℝ) * Real.cos β - m) / Real.sin β * SphereLib.Wigner.smallD l m n β := by
    show KDf m n l * dsum l m n β = _
    have htk : (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) * tkey l m n t β) = 0 :=
      Finset.sum_eq_zero (fun t _ => term_key l m n t β hβ hβπ)
    have hexp : (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) * tkey l m n t β)
        = (dsum l m n β)
          + (∑ t ∈ Finset.range (2 * l + 1),
              (((n : ℝ) * Real.cos β - m) / Real.sin β) *
                (sAf m n l ((t : ℕ) : ℤ) * sMon m n β l ((t : ℕ) : ℤ)))
          + (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
              (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sMon m (n - 1) β l ((t : ℕ) : ℤ))
          - (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
              (((((t : ℕ) : ℤ)) : ℝ)) * sMon m (n - 1) β l (((t : ℕ) : ℤ) - 1)) := by
      have h1 : (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) * tkey l m n t β)
          = (∑ t ∈ Finset.range (2 * l + 1),
              (sAf m n l ((t : ℕ) : ℤ) * dmonD ((2 * (l : ℤ) + n - m - 2 * ((t : ℕ) : ℤ)).toNat)
                  ((m - n + 2 * ((t : ℕ) : ℤ)).toNat) β
                + (((n : ℝ) * Real.cos β - m) / Real.sin β) *
                    (sAf m n l ((t : ℕ) : ℤ) * sMon m n β l ((t : ℕ) : ℤ))
                + sAf m n l ((t : ℕ) : ℤ) * (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) *
                    sMon m (n - 1) β l ((t : ℕ) : ℤ)
                - sAf m n l ((t : ℕ) : ℤ) * (((((t : ℕ) : ℤ)) : ℝ)) *
                    sMon m (n - 1) β l (((t : ℕ) : ℤ) - 1))) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [tkey]
        ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rfl
    rw [hexp] at htk
    rw [← Finset.mul_sum] at htk
    have hz0 : (sAf m n l (((0 : ℕ) : ℤ)) * (((((0 : ℕ) : ℤ)) : ℝ)) *
        sMon m (n - 1) β l (((0 : ℕ) : ℤ) - 1)) = 0 := by
      norm_num
    have hshift : (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
          (((((t : ℕ) : ℤ)) : ℝ)) * sMon m (n - 1) β l (((t : ℕ) : ℤ) - 1))
        = b2sum l m n β := by
      rw [Finset.sum_range_succ', hz0, add_zero]
      show _ = b2sum l m n β
      simp only [b2sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have e : ((((t + 1 : ℕ) : ℤ)) - 1) = (((t : ℕ) : ℤ)) := by omega
      rw [e]
      have h := coeffB l m n t
      linear_combination h * sMon m (n - 1) β l ((t : ℕ) : ℤ)
    have hb1 : (∑ t ∈ Finset.range (2 * l + 1), sAf m n l ((t : ℕ) : ℤ) *
          (((((l : ℤ) + n - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sMon m (n - 1) β l ((t : ℕ) : ℤ))
        = -b1sum l m n β := by
      simp only [b1sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have h := coeffA l m n t
      linear_combination h * sMon m (n - 1) β l ((t : ℕ) : ℤ)
    rw [hshift, hb1] at htk
    have hcombb1 : b1sum l m n β + b2sum l m n β
        = (((((l : ℤ) - n + 1) : ℤ)) : ℝ) * psum l m n β := by
      simp only [b1sum, b2sum, psum]
      have hp : ∀ t : ℕ, 2 * l ≤ t → t < 2 * l + 1 →
          (((((l : ℤ) - m - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sAf m (n - 1) l ((t : ℕ) : ℤ) *
            sMon m (n - 1) β l ((t : ℕ) : ℤ) = 0 := by
        intro t ht1 ht2
        have ht : t = 2 * l := by omega
        subst ht
        have e : (((((l : ℤ) - m - ((2 * l : ℕ) : ℤ)) : ℤ)) : ℝ)
            = -((((((l : ℤ) + m) : ℤ)) : ℝ)) := by
          push_cast
          ring
        rw [e]
        linear_combination -edge_id l m n * sMon m (n - 1) β l ((2 * l : ℕ) : ℤ)
      rw [show (∑ t ∈ Finset.range (2 * l),
              (((((l : ℤ) - m - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sAf m (n - 1) l ((t : ℕ) : ℤ) *
                sMon m (n - 1) β l ((t : ℕ) : ℤ))
          = (∑ t ∈ Finset.range (2 * l + 1),
              (((((l : ℤ) - m - ((t : ℕ) : ℤ)) : ℤ)) : ℝ) * sAf m (n - 1) l ((t : ℕ) : ℤ) *
                sMon m (n - 1) β l ((t : ℕ) : ℤ)) from SphereLib.Wigner.Internal.Recursion.Proof.sum_pad (by omega) _ hp]
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have e : (((((m - n + 1 + ((t : ℕ) : ℤ)) : ℤ)) : ℝ))
          + (((((l : ℤ) - m - ((t : ℕ) : ℤ)) : ℤ)) : ℝ)
        = (((((l : ℤ) - n + 1) : ℤ)) : ℝ) := by
        push_cast
        ring
      linear_combination e *
        (sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ))
    have hg : (dsum l m n β) + (((n : ℝ) * Real.cos β - m) / Real.sin β) * msum l m n β
        + (-b1sum l m n β) - b2sum l m n β = 0 := by
      exact htk
    have hrearr : dsum l m n β
        = (((((l : ℤ) - n + 1) : ℤ)) : ℝ) * psum l m n β
          - (((n : ℝ) * Real.cos β - m) / Real.sin β) * msum l m n β := by
      have : (((((l : ℤ) - n + 1) : ℤ)) : ℝ) * psum l m n β = b1sum l m n β + b2sum l m n β :=
        hcombb1.symm
      rw [this]
      linarith
    have hKDf : KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ) * psum l m n β
        = Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l * psum l m n β := by
      simp only [psum]
      have h1 : KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ) *
          (∑ t ∈ Finset.range (2 * l + 1), sAf m (n - 1) l ((t : ℕ) : ℤ) *
            sMon m (n - 1) β l ((t : ℕ) : ℤ))
          = ∑ t ∈ Finset.range (2 * l + 1),
              KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ) *
                (sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ)) :=
      Finset.mul_sum (Finset.range (2 * l + 1))
        (fun t => sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ))
        (KDf m n l * (((((l : ℤ) - n + 1) : ℤ)) : ℝ))
      have h2 : Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l *
          (∑ t ∈ Finset.range (2 * l + 1), sAf m (n - 1) l ((t : ℕ) : ℤ) *
            sMon m (n - 1) β l ((t : ℕ) : ℤ))
          = ∑ t ∈ Finset.range (2 * l + 1),
              Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l *
                (sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ)) :=
      Finset.mul_sum (Finset.range (2 * l + 1))
        (fun t => sAf m (n - 1) l ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ))
        (Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * KDf m (n - 1) l)
      rw [h1, h2]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      linear_combination pref_id l m n ((t : ℕ) : ℤ) * sMon m (n - 1) β l ((t : ℕ) : ℤ)
    have hsmall : KDf m (n - 1) l * psum l m n β = SphereLib.Wigner.smallD l m (n - 1) β := by
      simp only [psum]
      exact (smallD_sum l m (n - 1) β).symm
    have hsmall2 : KDf m n l * msum l m n β = SphereLib.Wigner.smallD l m n β := by
      simp only [msum]
      exact (smallD_sum l m n β).symm
    linear_combination hrearr * KDf m n l + hKDf
      + hsmall * Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1))
      - hsmall2 * (((n : ℝ) * Real.cos β - m) / Real.sin β)
  rw [hval] at hK
  exact hK



end SphereLib.Internal.Spin.WignerSmallDLadderDerivative.WignerSmallDLadderFormula
