import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.SpinBlocks
import SphereLib.Internal.Service.lean_service.SMALLCAP_whole

/-! leaf SPINPOLY_whole of blueprint SPINPOLY -/

namespace SphereLib.Internal.Service.lean_service.SPINPOLY_whole

-- SPINPOLY_whole: spin block functions are sin/cos half-angle factors times a
-- polynomial in cos θ of exact degree l - spinStart s m.

def spGood (l : ℕ) (a b : ℤ) (j : ℕ) : Prop :=
  0 ≤ (l : ℤ) + b - j ∧ 0 ≤ (j : ℤ) ∧ 0 ≤ a - b + j ∧ 0 ≤ (l : ℤ) - a - j

noncomputable def spU (l : ℕ) (a b : ℤ) (j : ℕ) : ℕ :=
  ((l : ℤ) + b - j - max 0 (a + b)).toNat

noncomputable def spV (l : ℕ) (a b : ℤ) (j : ℕ) : ℕ :=
  ((j : ℤ) + min 0 (a - b)).toNat

noncomputable def spHalfMinus : Polynomial ℝ :=
  Polynomial.C (1 / 2) * ((1 : Polynomial ℝ) - Polynomial.X)

noncomputable def spHalfPlus : Polynomial ℝ :=
  Polynomial.C (1 / 2) * ((1 : Polynomial ℝ) + Polynomial.X)

noncomputable def spK (l : ℕ) (a b : ℤ) : ℝ :=
  Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_C l b a

noncomputable def spPos (l : ℕ) (a b : ℤ) (j : ℕ) : ℝ :=
  ((SphereLib.Wigner.invFacZ ((l : ℤ) + b - j) * SphereLib.Wigner.invFacZ (j : ℤ) *
      SphereLib.Wigner.invFacZ (a - b + j) *
      SphereLib.Wigner.invFacZ ((l : ℤ) - a - j) : ℚ) : ℝ)

noncomputable def spTerm (l : ℕ) (a b : ℤ) (j : ℕ) : Polynomial ℝ := by
  classical
  exact if spGood l a b j then
    Polynomial.C
        (spK l a b * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j) *
      spHalfMinus ^ spV l a b j * spHalfPlus ^ spU l a b j
  else 0

noncomputable def spP (l : ℕ) (a b : ℤ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (2 * l + 1), spTerm l a b j

theorem sp_halves (θ : ℝ) :
    (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 ∧
      (1 + Real.cos θ) / 2 = Real.cos (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show (2 : ℝ) * (θ / 2) = θ by ring] at h
  constructor <;> linarith

theorem sp_exp (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j) :
    (2 * (l : ℤ) + b - a - 2 * (j : ℤ)).toNat = (a + b).natAbs + 2 * spU l a b j ∧
      (a - b + 2 * (j : ℤ)).toNat = (a - b).natAbs + 2 * spV l a b j ∧
      spU l a b j + spV l a b j = l - max a.natAbs b.natAbs :=
  SphereLib.Internal.Service.lean_service.SMALLCAP_whole.scExp l a b j hg

theorem sp_invFacZ_pos {z : ℤ} (hz : 0 ≤ z) : 0 < SphereLib.Wigner.invFacZ z := by
  rw [SphereLib.Wigner.invFacZ_nonneg hz]
  positivity

theorem sp_kk_eq (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j) :
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j =
      (-1 : ℝ) ^ (a - b + (j : ℤ)).natAbs * spPos l a b j ∧
      0 < spPos l a b j := by
  have hg' := hg
  simp only [spGood] at hg'
  obtain ⟨h1, h2, h3, h4⟩ := hg'
  have p1 := sp_invFacZ_pos h1
  have p2 := sp_invFacZ_pos h2
  have p3 := sp_invFacZ_pos h3
  have p4 := sp_invFacZ_pos h4
  have hpq : (0 : ℚ) <
      SphereLib.Wigner.invFacZ ((l : ℤ) + b - j) * SphereLib.Wigner.invFacZ (j : ℤ) *
        SphereLib.Wigner.invFacZ (a - b + j) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - a - j) := by
    positivity
  have hp : 0 < spPos l a b j := by
    simp only [spPos]
    exact_mod_cast hpq
  refine ⟨?_, hp⟩
  simp only [SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk,
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kkz, spPos]

theorem sp_signexp (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j) :
    (-1 : ℝ) ^ ((a - b + (j : ℤ)).natAbs + spV l a b j) =
      (-1 : ℝ) ^ (max 0 (a - b)).toNat := by
  have hg' := hg
  simp only [spGood] at hg'
  obtain ⟨_, _, h3, _⟩ := hg'
  simp only [spV]
  rcases le_total 0 (a - b) with h | h
  · rw [min_eq_left h]
    have he : ((a - b + (j : ℤ)).natAbs + ((j : ℤ) + 0).toNat) =
        (max 0 (a - b)).toNat + 2 * (j : ℕ) := by omega
    rw [he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · rw [min_eq_right h]
    have he : ((a - b + (j : ℤ)).natAbs + ((j : ℤ) + (a - b)).toNat) =
        (max 0 (a - b)).toNat + 2 * (a - b + (j : ℤ)).natAbs := by omega
    rw [he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem sp_oneSubX_data :
    ((1 : Polynomial ℝ) - Polynomial.X).natDegree = 1 ∧
      ((1 : Polynomial ℝ) - Polynomial.X).leadingCoeff = -1 := by
  have hX : ((1 : Polynomial ℝ) - Polynomial.X) =
      -(Polynomial.X + Polynomial.C (-(1 : ℝ))) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  refine ⟨?_, ?_⟩
  · rw [hX, Polynomial.natDegree_neg, Polynomial.natDegree_X_add_C]
  · rw [hX, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_add_C]
    try norm_num

theorem sp_oneAddX_data :
    ((1 : Polynomial ℝ) + Polynomial.X).natDegree = 1 ∧
      ((1 : Polynomial ℝ) + Polynomial.X).leadingCoeff = 1 := by
  have hX : ((1 : Polynomial ℝ) + Polynomial.X) =
      Polynomial.X + Polynomial.C (1 : ℝ) := by
    rw [Polynomial.C_1]
    ring
  refine ⟨?_, ?_⟩
  · rw [hX, Polynomial.natDegree_X_add_C]
  · rw [hX, Polynomial.leadingCoeff_X_add_C]

theorem sp_halfMinus_data :
    spHalfMinus.natDegree = 1 ∧ spHalfMinus.leadingCoeff = -(1 / 2 : ℝ) := by
  have h1 := sp_oneSubX_data
  refine ⟨?_, ?_⟩
  · have hne : (Polynomial.C (1 / 2 : ℝ)).leadingCoeff *
        ((1 : Polynomial ℝ) - Polynomial.X).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_C, h1.2]
      norm_num
    rw [spHalfMinus, Polynomial.natDegree_mul' hne, Polynomial.natDegree_C, h1.1]
    try simp
  · rw [spHalfMinus, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h1.2]
    norm_num

theorem sp_halfPlus_data :
    spHalfPlus.natDegree = 1 ∧ spHalfPlus.leadingCoeff = 1 / 2 := by
  have h1 := sp_oneAddX_data
  refine ⟨?_, ?_⟩
  · have hne : (Polynomial.C (1 / 2 : ℝ)).leadingCoeff *
        ((1 : Polynomial ℝ) + Polynomial.X).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_C, h1.2]
      norm_num
    rw [spHalfPlus, Polynomial.natDegree_mul' hne, Polynomial.natDegree_C, h1.1]
    try simp
  · rw [spHalfPlus, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h1.2]
    norm_num

theorem sp_powMinus_data (v : ℕ) :
    (spHalfMinus ^ v).natDegree = v ∧
      (spHalfMinus ^ v).leadingCoeff = (-(1 / 2 : ℝ)) ^ v := by
  have h1 := sp_halfMinus_data
  have hne : spHalfMinus.leadingCoeff ^ v ≠ 0 := by
    rw [h1.2]
    exact pow_ne_zero v (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_pow' hne, h1.1]
    simp
  · rw [Polynomial.leadingCoeff_pow' hne, h1.2]

theorem sp_powPlus_data (u : ℕ) :
    (spHalfPlus ^ u).natDegree = u ∧
      (spHalfPlus ^ u).leadingCoeff = (1 / 2 : ℝ) ^ u := by
  have h1 := sp_halfPlus_data
  have hne : spHalfPlus.leadingCoeff ^ u ≠ 0 := by
    rw [h1.2]
    exact pow_ne_zero u (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_pow' hne, h1.1]
    simp
  · rw [Polynomial.leadingCoeff_pow' hne, h1.2]

theorem spK_pos (l : ℕ) (a b : ℤ) (hl : max a.natAbs b.natAbs ≤ l) :
    0 < spK l a b := by
  have ha : |a| ≤ (l : ℤ) := by
    have h := le_trans (le_max_left a.natAbs b.natAbs) hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hb : |b| ≤ (l : ℤ) := by
    have h := le_trans (le_max_right a.natAbs b.natAbs) hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hC : 0 < SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_C l b a := by
    simp only [SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_C]
    have f1 : 0 ≤ (l : ℤ) + a := by omega
    have f2 : 0 ≤ (l : ℤ) - a := by omega
    have f3 : 0 ≤ (l : ℤ) + b := by omega
    have f4 : 0 ≤ (l : ℤ) - b := by omega
    have q1 := SphereLib.Wigner.facZ_pos f1
    have q2 := SphereLib.Wigner.facZ_pos f2
    have q3 := SphereLib.Wigner.facZ_pos f3
    have q4 := SphereLib.Wigner.facZ_pos f4
    have hq : (0 : ℚ) <
        SphereLib.Wigner.facZ ((l : ℤ) + a) * SphereLib.Wigner.facZ ((l : ℤ) - a) *
          SphereLib.Wigner.facZ ((l : ℤ) + b) * SphereLib.Wigner.facZ ((l : ℤ) - b) := by
      positivity
    have hc : (0 : ℝ) < ((SphereLib.Wigner.facZ ((l : ℤ) + a) *
        SphereLib.Wigner.facZ ((l : ℤ) - a) * SphereLib.Wigner.facZ ((l : ℤ) + b) *
        SphereLib.Wigner.facZ ((l : ℤ) - b) : ℚ) : ℝ) := by exact_mod_cast hq
    exact Real.sqrt_pos.mpr hc
  have h1 : 0 < Real.sqrt ((2 * (l : ℝ) + 1) / 2) := by positivity
  exact mul_pos h1 hC

theorem sp_scalar (u v : ℕ) :
    ((-(1 / 2 : ℝ)) ^ v * (1 / 2 : ℝ) ^ u) =
      (-1 : ℝ) ^ v * (1 / 2 : ℝ) ^ (u + v) := by
  rw [show (-(1 / 2 : ℝ)) = (-1) * (1 / 2) by ring, mul_pow, mul_assoc, ← pow_add,
    Nat.add_comm]

theorem spTerm_data (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j)
    (hl : max a.natAbs b.natAbs ≤ l) :
    (spTerm l a b j).natDegree = spU l a b j + spV l a b j ∧
      (spTerm l a b j).leadingCoeff =
        spK l a b *
          (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j *
            ((-(1 / 2 : ℝ)) ^ spV l a b j * (1 / 2 : ℝ) ^ spU l a b j)) := by
  have hK : 0 < spK l a b := spK_pos l a b hl
  have hkk := sp_kk_eq l a b j hg
  have hkk0 : SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j ≠ 0 := by
    rw [hkk.1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hkk.2)
  have hKK : spK l a b *
      SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j ≠ 0 :=
    mul_ne_zero (ne_of_gt hK) hkk0
  have dm := sp_powMinus_data (spV l a b j)
  have dp := sp_powPlus_data (spU l a b j)
  simp only [spTerm, if_pos hg]
  have lcA : (Polynomial.C
        (spK l a b * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j) *
      spHalfMinus ^ spV l a b j).leadingCoeff =
      spK l a b * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j *
        (-(1 / 2 : ℝ)) ^ spV l a b j := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, dm.2]
  have nA : (Polynomial.C
        (spK l a b * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j) *
      spHalfMinus ^ spV l a b j).natDegree = spV l a b j := by
    have hne : (Polynomial.C
          (spK l a b *
            SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j)).leadingCoeff *
        (spHalfMinus ^ spV l a b j).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_C, dm.2]
      exact mul_ne_zero hKK (pow_ne_zero _ (by norm_num))
    rw [Polynomial.natDegree_mul' hne, Polynomial.natDegree_C, dm.1]
    simp
  have hne2 : (Polynomial.C
        (spK l a b * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j) *
      spHalfMinus ^ spV l a b j).leadingCoeff *
      (spHalfPlus ^ spU l a b j).leadingCoeff ≠ 0 := by
    rw [lcA, dp.2]
    exact mul_ne_zero (mul_ne_zero hKK (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_mul' hne2, nA, dp.1]
    omega
  · rw [Polynomial.leadingCoeff_mul, lcA, dp.2]
    ring

theorem sp_coeff_data (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j)
    (hl : max a.natAbs b.natAbs ≤ l) :
    (spTerm l a b j).coeff (l - max a.natAbs b.natAbs) =
      spK l a b *
        (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b a j *
          ((-(1 / 2 : ℝ)) ^ spV l a b j * (1 / 2 : ℝ) ^ spU l a b j)) := by
  have hd := spTerm_data l a b j hg hl
  have he := sp_exp l a b j hg
  rw [← he.2.2, ← hd.1, Polynomial.coeff_natDegree]
  exact hd.2

theorem sp_coeff_eq (l : ℕ) (a b : ℤ) (j : ℕ) (hg : spGood l a b j)
    (hl : max a.natAbs b.natAbs ≤ l) :
    (-1 : ℝ) ^ (max 0 (a - b)).toNat *
      (spTerm l a b j).coeff (l - max a.natAbs b.natAbs) =
      spK l a b * spPos l a b j * (1 / 2 : ℝ) ^ (l - max a.natAbs b.natAbs) := by
  have hd := sp_coeff_data l a b j hg hl
  have hkk := sp_kk_eq l a b j hg
  have hs := sp_signexp l a b j hg
  have he := sp_exp l a b j hg
  have hsc := sp_scalar (spU l a b j) (spV l a b j)
  rw [hd, hkk.1, hsc, ← he.2.2]
  have key : ((-1 : ℝ) ^ (max 0 (a - b)).toNat *
      ((-1 : ℝ) ^ (a - b + (j : ℤ)).natAbs * (-1 : ℝ) ^ spV l a b j)) = 1 := by
    rw [← pow_add, hs]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hre : (-1 : ℝ) ^ (max 0 (a - b)).toNat *
        (spK l a b *
          ((-1 : ℝ) ^ (a - b + (j : ℤ)).natAbs * spPos l a b j *
            ((-1 : ℝ) ^ spV l a b j * (1 / 2 : ℝ) ^ (spU l a b j + spV l a b j)))) =
      spK l a b * spPos l a b j * (1 / 2 : ℝ) ^ (spU l a b j + spV l a b j) *
        ((-1 : ℝ) ^ (max 0 (a - b)).toNat *
          ((-1 : ℝ) ^ (a - b + (j : ℤ)).natAbs * (-1 : ℝ) ^ spV l a b j)) := by
    ac_rfl
  rw [hre, key, mul_one]

theorem sp_good_exists (l : ℕ) (a b : ℤ) (hl : max a.natAbs b.natAbs ≤ l) :
    ∃ j ∈ Finset.range (2 * l + 1), spGood l a b j := by
  have ha : |a| ≤ (l : ℤ) := by
    have h := le_trans (le_max_left a.natAbs b.natAbs) hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hb : |b| ≤ (l : ℤ) := by
    have h := le_trans (le_max_right a.natAbs b.natAbs) hl
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  refine ⟨(max 0 (b - a)).toNat, ?_, ?_⟩
  · simp only [Finset.mem_range]
    omega
  · simp only [spGood]
    omega

theorem sp_coeff_nonzero (l : ℕ) (a b : ℤ) (hl : max a.natAbs b.natAbs ≤ l) :
    (spP l a b).coeff (l - max a.natAbs b.natAbs) ≠ 0 := by
  classical
  have hs : (spP l a b).coeff (l - max a.natAbs b.natAbs) =
      ∑ j ∈ Finset.range (2 * l + 1),
        (spTerm l a b j).coeff (l - max a.natAbs b.natAbs) := by
    simp only [spP]
    exact Polynomial.finsetSum_coeff _ _ _
  have hnonneg : ∀ j ∈ Finset.range (2 * l + 1),
      0 ≤ (-1 : ℝ) ^ (max 0 (a - b)).toNat *
        (spTerm l a b j).coeff (l - max a.natAbs b.natAbs) := by
    intro j hj
    by_cases hg : spGood l a b j
    · rw [sp_coeff_eq l a b j hg hl]
      have hK := spK_pos l a b hl
      have hp := (sp_kk_eq l a b j hg).2
      positivity
    · simp only [spTerm, if_neg hg, Polynomial.coeff_zero, mul_zero]
      exact le_rfl
  obtain ⟨j0, hj0, hg0⟩ := sp_good_exists l a b hl
  have hpos : 0 < (-1 : ℝ) ^ (max 0 (a - b)).toNat *
      (spTerm l a b j0).coeff (l - max a.natAbs b.natAbs) := by
    rw [sp_coeff_eq l a b j0 hg0 hl]
    have hK := spK_pos l a b hl
    have hp := (sp_kk_eq l a b j0 hg0).2
    positivity
  have hle : (-1 : ℝ) ^ (max 0 (a - b)).toNat *
      (spTerm l a b j0).coeff (l - max a.natAbs b.natAbs) ≤
      ∑ j ∈ Finset.range (2 * l + 1),
        (-1 : ℝ) ^ (max 0 (a - b)).toNat *
          (spTerm l a b j).coeff (l - max a.natAbs b.natAbs) :=
    Finset.single_le_sum hnonneg hj0
  have hsum : 0 < (-1 : ℝ) ^ (max 0 (a - b)).toNat *
      (spP l a b).coeff (l - max a.natAbs b.natAbs) := by
    rw [hs, Finset.mul_sum]
    exact lt_of_lt_of_le hpos hle
  intro hz
  rw [hz, mul_zero] at hsum
  exact lt_irrefl 0 hsum

theorem sp_degree_bound (l : ℕ) (a b : ℤ) (hl : max a.natAbs b.natAbs ≤ l) :
    (spP l a b).natDegree ≤ l - max a.natAbs b.natAbs := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  by_cases hg : spGood l a b j
  · rw [(spTerm_data l a b j hg hl).1]
    exact (sp_exp l a b j hg).2.2.le
  · simp only [spTerm, if_neg hg, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem sp_value_per (s : ℕ) (m : ℤ) (l : ℕ) (j : ℕ) (θ : ℝ) :
    spK l m (-(s : ℤ)) *
        (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l (-(s : ℤ)) m j *
          SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape
            (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l (-(s : ℤ)) m j)
            (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l (-(s : ℤ)) m j) θ) =
      Real.sin (θ / 2) ^ (m + s).natAbs * Real.cos (θ / 2) ^ (m - s).natAbs *
        (spTerm l m (-(s : ℤ)) j).eval (Real.cos θ) := by
  classical
  have hcb := (sp_halves θ).1
  have hcc := (sp_halves θ).2
  have e1 : (m + (-(s : ℤ))).natAbs = (m - (s : ℤ)).natAbs := rfl
  have e2 : (m - (-(s : ℤ))).natAbs = (m + (s : ℤ)).natAbs := by simp
  by_cases hg : spGood l m (-(s : ℤ)) j
  · obtain ⟨ha, hb, hc⟩ := sp_exp l m (-(s : ℤ)) j hg
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l (-(s : ℤ)) m j =
      (m + (-(s : ℤ))).natAbs + 2 * spU l m (-(s : ℤ)) j at ha
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l (-(s : ℤ)) m j =
      (m - (-(s : ℤ))).natAbs + 2 * spV l m (-(s : ℤ)) j at hb
    rw [ha, hb, e1, e2]
    simp only [SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    simp only [spTerm, if_pos hg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    have hm : spHalfMinus.eval (Real.cos θ) = (1 - Real.cos θ) / 2 := by
      simp only [spHalfMinus, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      ring
    have hp : spHalfPlus.eval (Real.cos θ) = (1 + Real.cos θ) / 2 := by
      simp only [spHalfPlus, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X]
      ring
    rw [hm, hp, hcb, hcc]
    ac_rfl
  · have hz := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kkz_zero_of_notgood
        l (-(s : ℤ)) m j hg
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l (-(s : ℤ)) m j = 0 at hz
    simp only [spTerm, if_neg hg, Polynomial.eval_zero]
    rw [hz]
    simp

theorem sp_value (s : ℕ) (m : ℤ) (l : ℕ) (θ : ℝ) :
    SphereLib.Slepian.spinFun s m l θ =
      Real.sin (θ / 2) ^ (m + s).natAbs * Real.cos (θ / 2) ^ (m - s).natAbs *
        (spP l m (-(s : ℤ))).eval (Real.cos θ) := by
  classical
  have hper := sp_value_per s m l
  have hmul : Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
        (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_C l (-(s : ℤ)) m *
          ∑ j ∈ Finset.range (2 * l + 1),
            SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l (-(s : ℤ)) m j *
              SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape
                (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l (-(s : ℤ)) m j)
                (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l (-(s : ℤ)) m j) θ) =
      ∑ j ∈ Finset.range (2 * l + 1),
        spK l m (-(s : ℤ)) *
          (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l (-(s : ℤ)) m j *
            SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape
              (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l (-(s : ℤ)) m j)
              (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l (-(s : ℤ)) m j) θ) := by
    rw [← mul_assoc, Finset.mul_sum]
    rfl
  have hsum : (∑ j ∈ Finset.range (2 * l + 1),
        spK l m (-(s : ℤ)) *
          (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l (-(s : ℤ)) m j *
            SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape
              (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l (-(s : ℤ)) m j)
              (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l (-(s : ℤ)) m j) θ)) =
      ∑ j ∈ Finset.range (2 * l + 1),
        Real.sin (θ / 2) ^ (m + s).natAbs * Real.cos (θ / 2) ^ (m - s).natAbs *
          (spTerm l m (-(s : ℤ)) j).eval (Real.cos θ) :=
    Finset.sum_congr rfl (fun j _ => hper j θ)
  simp only [SphereLib.Slepian.spinFun,
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_smallD_eq]
  rw [hmul, hsum, ← Finset.mul_sum, ← Polynomial.eval_finsetSum]
  rfl

theorem main : ∀ (s : ℕ) (m : ℤ) (l : ℕ), SphereLib.Slepian.spinStart s m ≤ l →
  ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.natDegree = l - SphereLib.Slepian.spinStart s m ∧
    ∀ θ : ℝ, SphereLib.Slepian.spinFun s m l θ =
      Real.sin (θ / 2) ^ (m + s).natAbs * Real.cos (θ / 2) ^ (m - s).natAbs *
        p.eval (Real.cos θ) := by
  intro s m l hstart
  classical
  change max m.natAbs s ≤ l at hstart
  have hl : max m.natAbs (-(s : ℤ)).natAbs ≤ l := by simpa using hstart
  refine ⟨spP l m (-(s : ℤ)), ?_, ?_, ?_⟩
  · intro hz
    have h := sp_coeff_nonzero l m (-(s : ℤ)) hl
    simp only [hz, Polynomial.coeff_zero] at h
    exact h rfl
  · have h1 := sp_degree_bound l m (-(s : ℤ)) hl
    have h2 := sp_coeff_nonzero l m (-(s : ℤ)) hl
    have h3 := Polynomial.le_natDegree_of_ne_zero h2
    have h4 : (spP l m (-(s : ℤ))).natDegree = l - max m.natAbs s :=
      le_antisymm (by simpa using h1) (by simpa using h3)
    change (spP l m (-(s : ℤ))).natDegree = l - max m.natAbs s
    exact h4
  · intro θ
    exact sp_value s m l θ


end SphereLib.Internal.Service.lean_service.SPINPOLY_whole
