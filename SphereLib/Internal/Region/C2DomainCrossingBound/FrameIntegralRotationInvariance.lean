import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2f_left of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralRotationInvariance

/-! ## 1. The elementary rotation Rz -/

noncomputable def Rz (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![![Real.cos a, Real.sin a, 0], ![-Real.sin a, Real.cos a, 0], ![0, 0, 1]] j) i

theorem Rz_mul (a b : ℝ) : Rz a * Rz b = Rz (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Real.cos_add, Real.sin_add] <;> ring

theorem Rz_trans_mul (a : ℝ) : (Rz a) ᵀ * Rz a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.transpose_apply] <;>
    try { linear_combination (Real.sin_sq_add_cos_sq a) } <;> ring

theorem Rz_det (a : ℝ) : (Rz a).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [Rz, Matrix.of_apply, Fin.sum_univ_three] <;> linear_combination (Real.sin_sq_add_cos_sq a)

theorem Rz_mem (a : ℝ) : Rz a ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨Rz_trans_mul a, Rz_det a⟩

theorem Rz_period (a : ℝ) : Rz (a + 2 * Real.pi) = Rz a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.of_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem Rz_zero : Rz 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.one_apply]

theorem Rz_col2 (i : Fin 3) : Rz 0 i 2 = (![0, 0, 1] i) := by
  fin_cases i <;> simp [Rz]

/-! ## 2. SO(3) closure facts -/

theorem so3_mul_mem (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A * B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hA hB ⊢
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff] at hA hB ⊢
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.1, Matrix.one_mul, hA.1]
  · rw [Matrix.det_mul, hA.2, hB.2, one_mul]

theorem so3_transpose_mem (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    A ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hA ⊢
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff'] at hA
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hA.1
  · rw [Matrix.det_transpose]
    exact hA.2

theorem so3_det (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff (A := A)).mp hA |>.2

theorem so3_orth_R (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A * A ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := A)).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := A)).mp hA |>.1)

theorem so3_orth_L (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : A ᵀ * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := A)).mp
    ((Matrix.mem_specialOrthogonalGroup_iff (A := A)).mp hA |>.1)

/-! ## 3. Structure of c2fR -/

theorem c2fR_mul_rz (θ φ a : ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 * Rz a := by
  ext i j
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Rz,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW,
      Matrix.of_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      Pi.smul_apply, Pi.add_apply] <;> ring

theorem c2fR_zero_col0 (θ φ : ℝ) (i : Fin 3) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 i 0
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i := by
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW, Matrix.of_apply,
    Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

theorem c2fR_zero_col1 (θ φ : ℝ) (i : Fin 3) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 i 1
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i := by
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW, Matrix.of_apply,
    Real.cos_zero, Real.sin_zero, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    one_smul, zero_smul, add_zero]

theorem c2fR_zero_col2 (θ φ : ℝ) (i : Fin 3) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 i 2
      = SphereLib.Slepian.toSphere θ φ i := by
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR, Matrix.of_apply]

theorem c2fR_zero_orth (θ φ : ℝ) :
    (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0) ᵀ
      * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      c2fR_zero_col0, c2fR_zero_col1, c2fR_zero_col2]
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_e1_e1 θ φ
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_e1_e2 θ φ
  · exact Eq.trans (dotProduct_comm _ _) (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_x_e1 θ φ)
  · exact Eq.trans (dotProduct_comm _ _) (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_e1_e2 θ φ)
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_e2_e2 θ φ
  · exact Eq.trans (dotProduct_comm _ _) (SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_x_e2 θ φ)
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_x_e1 θ φ
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.c2p_dot_x_e2 θ φ
  · exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.toSphere_norm θ φ

theorem c2fR_zero_det (θ φ : ℝ) :
    (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [Fin.sum_univ_three,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2,
      SphereLib.Slepian.toSphere,
      Matrix.of_apply, Real.cos_zero, Real.sin_zero, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, one_smul, zero_smul, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

theorem c2fR_zero_mem (θ φ : ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0
      ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact c2fR_zero_orth θ φ
  · exact c2fR_zero_det θ φ

theorem c2fR_third_col (θ φ : ℝ) (i : Fin 3) :
    (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0 *ᵥ ![0, 0, 1]) i
      = SphereLib.Slepian.toSphere θ φ i := by
  simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR, Matrix.of_apply,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW]

theorem c2fR_period (θ φ a : ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ (a + 2 * Real.pi)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a := by
  rw [c2fR_mul_rz θ φ (a + 2 * Real.pi), c2fR_mul_rz θ φ a, Rz_period]

/-! ## 4. A rotation fixing e3 is an Rz -/

theorem mul_e3 (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (P *ᵥ ![0, 0, 1]) i = P i 2 := by
  simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three]

theorem Rz_eq_of_fix (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : P *ᵥ ![0, 0, 1] = ![0, 0, 1]) :
    ∃ α : ℝ, P = Rz α := by
  have hPdet : P.det = 1 := so3_det P hP
  have horth : P ᵀ * P = 1 := so3_orth_L P hP
  have hPt : ∀ i j : Fin 3, (P ᵀ * P) i j = ∑ k : Fin 3, P k i * P k j := by
    intro i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have h1ij : ∀ i j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = if i = j then (1:ℝ) else 0 := by
    intro i j
    rw [Matrix.one_apply]
  have heq : ∀ i j : Fin 3, (∑ k : Fin 3, P k i * P k j) = if i = j then (1:ℝ) else 0 := by
    intro i j
    rw [← hPt, horth, h1ij]
  have hfixi : ∀ i : Fin 3, (P *ᵥ ![0, 0, 1]) i = (![0, 0, 1] i) := fun i => congrFun hfix i
  have h02 : P 0 2 = 0 := by
    have h := hfixi 0
    simp [mul_e3] at h
    exact h
  have h12 : P 1 2 = 0 := by
    have h := hfixi 1
    simp [mul_e3] at h
    exact h
  have h22 : P 2 2 = 1 := by
    have h := hfixi 2
    simp [mul_e3] at h
    exact h
  have hsum : ∀ i j : Fin 3, P 0 i * P 0 j + P 1 i * P 1 j + P 2 i * P 2 j
      = if i = j then (1:ℝ) else 0 := by
    intro i j
    have h := heq i j
    simp only [Fin.sum_univ_three] at h
    exact h
  have h20 : P 2 0 = 0 := by
    have h := hsum 0 2
    rw [h02, h12, h22] at h
    simp at h
    exact h
  have h21 : P 2 1 = 0 := by
    have h := hsum 1 2
    rw [h02, h12, h22] at h
    simp at h
    exact h
  have hsq : P 0 0 ^ 2 + P 1 0 ^ 2 = 1 := by
    have h := hsum 0 0
    rw [h20] at h
    simp at h
    nlinarith
  have hsq2 : P 0 1 ^ 2 + P 1 1 ^ 2 = 1 := by
    have h := hsum 1 1
    rw [h21] at h
    simp at h
    nlinarith
  have hcross : P 0 0 * P 0 1 + P 1 0 * P 1 1 = 0 := by
    have h := hsum 0 1
    rw [h20, h21] at h
    simp at h
    exact h
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    rw [Matrix.det_fin_three] at hPdet
    rw [h02, h12, h20, h21, h22] at hPdet
    simp at hPdet
    nlinarith
  have hu : P 1 1 = P 0 0 := by
    have h1 := congrArg (fun z : ℝ => z * (P 1 0)) hcross
    have h2 := congrArg (fun z : ℝ => z * (P 0 0)) hdet
    nlinarith
  have ht : P 0 1 = - P 1 0 := by
    have h1 := congrArg (fun z : ℝ => z * (P 0 0)) hcross
    have h2 := congrArg (fun z : ℝ => z * (-(P 1 0))) hdet
    nlinarith
  rcases le_or_gt 0 (P 1 0) with hs | hs
  · refine ⟨Real.arccos (P 0 0), ?_⟩
    have hcl : |P 0 0| ≤ 1 := (sq_le_one_iff_abs_le_one (P 0 0)).mp (by nlinarith [sq_nonneg (P 1 0)])
    have hcl' := abs_le.mp hcl
    have hcos : Real.cos (Real.arccos (P 0 0)) = P 0 0 := Real.cos_arccos hcl'.1 hcl'.2
    have hsin : Real.sin (Real.arccos (P 0 0)) = Real.sqrt (1 - P 0 0 ^ 2) := Real.sin_arccos (P 0 0)
    have h1msq : 1 - P 0 0 ^ 2 = P 1 0 ^ 2 := by nlinarith
    have hsineq : Real.sin (Real.arccos (P 0 0)) = P 1 0 := by
      rw [hsin, h1msq, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.of_apply, h02, h12, h20, h21, h22, hcos, hsineq, hu, ht] <;> ring
  · refine ⟨-Real.arccos (P 0 0), ?_⟩
    have hcl : |P 0 0| ≤ 1 := (sq_le_one_iff_abs_le_one (P 0 0)).mp (by nlinarith [sq_nonneg (P 1 0)])
    have hcl' := abs_le.mp hcl
    have hcos : Real.cos (Real.arccos (P 0 0)) = P 0 0 := Real.cos_arccos hcl'.1 hcl'.2
    have hsin : Real.sin (Real.arccos (P 0 0)) = Real.sqrt (1 - P 0 0 ^ 2) := Real.sin_arccos (P 0 0)
    have h1msq : 1 - P 0 0 ^ 2 = P 1 0 ^ 2 := by nlinarith
    have hsineq : Real.sin (-Real.arccos (P 0 0)) = P 1 0 := by
      rw [Real.sin_neg, hsin, h1msq, Real.sqrt_sq_eq_abs, abs_of_neg hs]
      ring
    have hcos2 : Real.cos (-Real.arccos (P 0 0)) = P 0 0 := by
      rw [Real.cos_neg, hcos]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.of_apply, h02, h12, h20, h21, h22, hcos2, hsineq, hu, ht] <;> ring

theorem frame_shift (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hN : N ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hcol : M *ᵥ ![0, 0, 1] = N *ᵥ ![0, 0, 1]) :
    ∃ α : ℝ, M = N * Rz α := by
  have hNP : (N ᵀ * M) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    so3_mul_mem (N ᵀ) M (so3_transpose_mem N hN) hM
  have hfix : (N ᵀ * M) *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_mulVec, so3_orth_L N hN,
      Matrix.one_mulVec]
  obtain ⟨α, hα⟩ := Rz_eq_of_fix (N ᵀ * M) hNP hfix
  refine ⟨α, ?_⟩
  have hmul : N * (N ᵀ * M) = M := by
    rw [← Matrix.mul_assoc, so3_orth_R N hN, Matrix.one_mul]
  rw [← hmul, hα]

/-! ## 5. The averaged function h -/

noncomputable def hfun (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => ∫ a in (0:ℝ)..(2 * Real.pi),
    F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR p.1 p.2 a)

theorem c2fR_cont :
    Continuous (fun w : (ℝ × ℝ) × ℝ =>
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR w.1.1 w.1.2 w.2) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1,
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2,
    SphereLib.Slepian.toSphere, Matrix.of_apply, Pi.smul_apply, Pi.add_apply]
  fun_prop

theorem hfun_measurable (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hF : Continuous F) :
    Measurable (hfun F) := by
  have hunc : Measurable (Function.uncurry
      (fun p : ℝ × ℝ => fun a : ℝ =>
        F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR p.1 p.2 a))) :=
    (hF.comp c2fR_cont).measurable
  exact SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula.paramMeas
    (fun p : ℝ × ℝ => fun a : ℝ => F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR p.1 p.2 a))
    0 (2 * Real.pi) hunc

theorem abs_c2pE1_le (θ φ : ℝ) (i : Fin 3) :
    |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i| ≤ 1 := by
  fin_cases i <;>
    simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, abs_mul, abs_zero, Real.abs_cos_le_one, Real.abs_sin_le_one]
  · nlinarith [Real.abs_cos_le_one θ, Real.abs_cos_le_one φ,
      abs_nonneg (Real.cos θ), abs_nonneg (Real.cos φ)]
  · nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one φ,
      abs_nonneg (Real.cos θ), abs_nonneg (Real.sin φ)]

theorem abs_c2pE2_le (φ : ℝ) (i : Fin 3) :
    |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 0 φ i| ≤ 1 := by
  fin_cases i <;>
    simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.abs_cos_le_one, Real.abs_sin_le_one, abs_zero]

theorem abs_toSphere_le (θ φ : ℝ) (i : Fin 3) :
    |SphereLib.Slepian.toSphere θ φ i| ≤ 1 := by
  fin_cases i <;>
    simp [SphereLib.Slepian.toSphere, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, abs_mul, abs_zero, Real.abs_cos_le_one, Real.abs_sin_le_one]
  · nlinarith [Real.abs_sin_le_one θ, Real.abs_cos_le_one φ,
      abs_nonneg (Real.sin θ), abs_nonneg (Real.cos φ)]
  · nlinarith [Real.abs_sin_le_one θ, Real.abs_sin_le_one φ,
      abs_nonneg (Real.sin θ), abs_nonneg (Real.sin φ)]

theorem abs_c2fR_le (θ φ a : ℝ) (i j : Fin 3) :
    |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a i j| ≤ 2 := by
  have he1 : |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i| ≤ 1 :=
    abs_c2pE1_le θ φ i
  have he2 : |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| ≤ 1 := by
    simpa [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2] using abs_c2pE2_le φ i
  have hx : |SphereLib.Slepian.toSphere θ φ i| ≤ 1 := abs_toSphere_le θ φ i
  fin_cases j
  · simp only [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply]
    calc |Real.cos a * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i
          + Real.sin a * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i|
        ≤ |Real.cos a * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i|
          + |Real.sin a * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| :=
        abs_add_le _ _
      _ = |Real.cos a| * |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i|
          + |Real.sin a| * |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1:ℝ) * 1 + 1 * 1 := by
          have h1 : |Real.cos a| ≤ 1 := Real.abs_cos_le_one a
          have h2 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
          have h5 : 0 ≤ |Real.cos a| := abs_nonneg _
          have h6 : 0 ≤ |Real.sin a| := abs_nonneg _
          have h7 : 0 ≤ |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i| := abs_nonneg _
          have h8 : 0 ≤ |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| := abs_nonneg _
          nlinarith
      _ = 2 := by ring
  · simp only [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR,
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply]
    calc |Real.cos (a + Real.pi / 2) * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i
          + Real.sin (a + Real.pi / 2) * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i|
        ≤ |Real.cos (a + Real.pi / 2) * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i|
          + |Real.sin (a + Real.pi / 2) * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| :=
        abs_add_le _ _
      _ = |Real.cos (a + Real.pi / 2)| * |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i|
          + |Real.sin (a + Real.pi / 2)| * |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1:ℝ) * 1 + 1 * 1 := by
          have h1 : |Real.cos (a + Real.pi / 2)| ≤ 1 := Real.abs_cos_le_one _
          have h2 : |Real.sin (a + Real.pi / 2)| ≤ 1 := Real.abs_sin_le_one _
          have h5 : 0 ≤ |Real.cos (a + Real.pi / 2)| := abs_nonneg _
          have h6 : 0 ≤ |Real.sin (a + Real.pi / 2)| := abs_nonneg _
          have h7 : 0 ≤ |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ i| := abs_nonneg _
          have h8 : 0 ≤ |SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ i| := abs_nonneg _
          nlinarith
      _ = 2 := by ring
  · change |SphereLib.Slepian.toSphere θ φ i| ≤ 2
    have h4 : 0 ≤ |SphereLib.Slepian.toSphere θ φ i| := abs_nonneg _
    nlinarith

noncomputable def mbox : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  Set.univ.pi (fun _ : Fin 3 => Set.univ.pi (fun _ : Fin 3 => Set.Icc (-2:ℝ) 2))

theorem mbox_compact : IsCompact mbox := by
  unfold mbox
  show IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.univ.pi (fun _ : Fin 3 => Set.Icc (-2:ℝ) 2)))
  exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

theorem c2fR_mem_mbox (θ φ a : ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a ∈ mbox := by
  intro i _
  simp only [Set.mem_pi]
  intro j _
  simp only [Set.mem_Icc]
  have h := abs_c2fR_le θ φ a i j
  rw [abs_le] at h
  exact ⟨h.1, h.2⟩

theorem hfun_bounded (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hF : Continuous F) :
    ∃ B : ℝ, ∀ p : ℝ × ℝ, |hfun F p| ≤ B := by
  have hco : ContinuousOn F mbox := hF.continuousOn
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn mbox_compact hco
  refine ⟨C * (2 * Real.pi), fun p => ?_⟩
  have hball : ∀ a : ℝ, ‖F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR p.1 p.2 a)‖ ≤ C := by
    intro a
    exact hC _ (c2fR_mem_mbox p.1 p.2 a)
  have hle : ‖hfun F p‖ ≤ C * |(2 * Real.pi : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hball x)
  have habs : |hfun F p| = ‖hfun F p‖ := Real.norm_eq_abs _
  rw [habs]
  have h2pi : |(2 * Real.pi : ℝ) - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_nonneg (by positivity)]
  rw [h2pi] at hle
  linarith

/-! ## 6. The fibre identity -/

theorem c2fR_third_col_vec (θ φ : ℝ) :
    (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0) *ᵥ ![0, 0, 1]
      = SphereLib.Slepian.toSphere θ φ := by
  funext i
  exact c2fR_third_col θ φ i

theorem c2fI_unfold (G : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI G
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ a in (0:ℝ)..(2 * Real.pi),
            G (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ := rfl

theorem fibre (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ φ : ℝ) :
    (∫ a in (0:ℝ)..(2 * Real.pi),
        F (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a))
      = hfun F (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau Q ᵀ (θ, φ)) := by
  set c := SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau Q ᵀ (θ, φ) with hc
  have hV : Q ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := so3_transpose_mem Q hQ
  have hthird : SphereLib.Slepian.toSphere c.1 c.2 = Q *ᵥ SphereLib.Slepian.toSphere θ φ := by
    rw [hc]
    have h := SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_tau_sphere Q ᵀ hV (θ, φ)
    rw [Matrix.transpose_transpose] at h
    exact h
  have hcol : (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0) *ᵥ ![0, 0, 1]
      = (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 0) *ᵥ ![0, 0, 1] := by
    rw [c2fR_third_col_vec, ← Matrix.mulVec_mulVec, c2fR_third_col_vec, hthird]
  obtain ⟨α, hα⟩ := frame_shift (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0)
      (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 0)
      (so3_mul_mem Q (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ 0) hQ
        (c2fR_zero_mem θ φ))
      (c2fR_zero_mem c.1 c.2) hcol
  have key : ∀ a : ℝ, Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 (α + a) := by
    intro a
    rw [c2fR_mul_rz θ φ a, c2fR_mul_rz c.1 c.2 (α + a), ← Matrix.mul_assoc, hα,
      Matrix.mul_assoc, Rz_mul, add_comm]
  have hper : Function.Periodic
      (fun u : ℝ => F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 u))
      (2 * Real.pi) := by
    intro u
    show F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 (u + 2 * Real.pi))
      = F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 u)
    rw [c2fR_period]
  have hshift : (∫ a in (0:ℝ)..(2 * Real.pi),
        F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 (α + a)))
      = ∫ a in (0:ℝ)..(2 * Real.pi),
        F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 a) := by
    have h1 : (∫ a in (0:ℝ)..(2 * Real.pi),
          F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 (α + a)))
        = ∫ a in (0:ℝ)..(2 * Real.pi),
          F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 (a + α)) := by
      refine intervalIntegral.integral_congr (fun a _ => ?_)
      rw [add_comm]
    rw [h1, intervalIntegral.integral_comp_add_right
        (fun u : ℝ => F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 u)) α,
      zero_add, add_comm (2 * Real.pi) α]
    simpa [zero_add] using hper.intervalIntegral_add_eq α 0
  have hmain : (∫ a in (0:ℝ)..(2 * Real.pi),
        F (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a))
      = ∫ a in (0:ℝ)..(2 * Real.pi),
        F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR c.1 c.2 a) := by
    rw [← hshift]
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    rw [key]
  rw [hmain, hc]
  rfl

theorem main (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hF : Continuous F)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (fun R => F (Q * R))
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI F := by
  have hV : Q ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := so3_transpose_mem Q hQ
  have hmeas : Measurable (hfun F) := hfun_measurable F hF
  obtain ⟨B, hB⟩ := hfun_bounded F hF
  have hL : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (fun R => F (Q * R))
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          hfun F (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau Q ᵀ (θ, φ))
            * Real.sin θ := by
    show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi),
          F (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ) = _
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    show (∫ a in (0:ℝ)..(2 * Real.pi),
        F (Q * SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ)
      = hfun F (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau Q ᵀ (θ, φ)) * Real.sin θ
    rw [intervalIntegral.integral_mul_const, fibre F Q hQ θ φ]
  have hR : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI F
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          hfun F (θ, φ) * Real.sin θ := by
    show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi),
          F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ) = _
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    show (∫ a in (0:ℝ)..(2 * Real.pi),
        F (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ)
      = hfun F (θ, φ) * Real.sin θ
    rw [intervalIntegral.integral_mul_const]
    rfl
  have hM : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        hfun F (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau Q ᵀ (θ, φ))
          * Real.sin θ)
      = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          hfun F (θ, φ) * Real.sin θ :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_master Q ᵀ hV (hfun F) hmeas B hB
  exact hL.trans (hM.trans hR.symm)


end SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralRotationInvariance
