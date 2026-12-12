import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_sep of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.BoundarySeparation

def V3 (A : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => if i = 0 then -(A 1) else if i = 1 then A 0 else 0

noncomputable def sepArc (A W : Fin 3 → ℝ) (d t : ℝ) : Fin 3 → ℝ :=
  Real.cos (t * d) • A + Real.sin (t * d) • W

theorem dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  show (0:ℝ) ≤ ∑ i : Fin 3, x i * x i
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_three (A : Fin 3 → ℝ) : A ⬝ᵥ A = A 0 * A 0 + A 1 * A 1 + A 2 * A 2 := by
  simp only [dotProduct, Fin.sum_univ_three]

theorem sum_three (A : Fin 3 → ℝ) (hA : A ⬝ᵥ A = 1) :
    A 0 * A 0 + A 1 * A 1 + A 2 * A 2 = 1 := by
  rw [← dot_three A]; exact hA

theorem dot_le_one (A B : Fin 3 → ℝ) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1) :
    -1 ≤ A ⬝ᵥ B ∧ A ⬝ᵥ B ≤ 1 := by
  have e1 : (A - B) ⬝ᵥ (A - B) = 2 - 2 * (A ⬝ᵥ B) := by
    simp only [sub_dotProduct, dotProduct_sub, hA, hB, dotProduct_comm B A]
    ring
  have e2 : (A + B) ⬝ᵥ (A + B) = 2 + 2 * (A ⬝ᵥ B) := by
    simp only [add_dotProduct, dotProduct_add, hA, hB, dotProduct_comm B A]
    ring
  have n1 : 0 ≤ (A - B) ⬝ᵥ (A - B) := dot_self_nonneg _
  have n2 : 0 ≤ (A + B) ⬝ᵥ (A + B) := dot_self_nonneg _
  constructor <;> linarith

theorem V3_dot_left (A : Fin 3 → ℝ) : A ⬝ᵥ V3 A = 0 := by
  show A ⬝ᵥ (fun i : Fin 3 => if i = 0 then -(A 1) else if i = 1 then A 0 else 0) = 0
  simp only [dotProduct, Fin.sum_univ_three]
  norm_num
  ring

theorem V3_dot_self (A : Fin 3 → ℝ) : V3 A ⬝ᵥ V3 A = A 0 * A 0 + A 1 * A 1 := by
  show (fun i : Fin 3 => if i = 0 then -(A 1) else if i = 1 then A 0 else 0) ⬝ᵥ
      (fun i : Fin 3 => if i = 0 then -(A 1) else if i = 1 then A 0 else 0) = _
  simp only [dotProduct, Fin.sum_univ_three]
  norm_num
  ring

theorem pull_sq (s : ℝ) (V : Fin 3 → ℝ) :
    ((1 / s) • V) ⬝ᵥ ((1 / s) • V) = (1 / s) * (1 / s) * (V ⬝ᵥ V) := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem pull_dot (s : ℝ) (A V : Fin 3 → ℝ) :
    A ⬝ᵥ ((1 / s) • V) = (1 / s) * (A ⬝ᵥ V) := by
  simp only [dotProduct_smul, smul_eq_mul]

theorem unit_smul (s r : ℝ) (V : Fin 3 → ℝ) (hs : 0 < s) (hsq : s ^ 2 = r) (hV : V ⬝ᵥ V = r) :
    ((1 / s) • V) ⬝ᵥ ((1 / s) • V) = 1 := by
  rw [pull_sq, hV, ← hsq]
  have hne : s ≠ 0 := ne_of_gt hs
  field_simp [hne]

theorem perp_unit (A : Fin 3 → ℝ) (hA : A ⬝ᵥ A = 1) :
    ∃ W : Fin 3 → ℝ, A ⬝ᵥ W = 0 ∧ W ⬝ᵥ W = 1 := by
  have hsum := sum_three A hA
  by_cases h : A 0 * A 0 + A 1 * A 1 = 0
  · have hA0 : A 0 = 0 := by nlinarith [mul_self_nonneg (A 0), mul_self_nonneg (A 1)]
    refine ⟨Pi.single (0 : Fin 3) (1:ℝ), ?_, ?_⟩
    · rw [dotProduct_single, hA0, zero_mul]
    · simp only [dotProduct_single, Pi.single_eq_same, mul_one]
  · set r : ℝ := A 0 * A 0 + A 1 * A 1 with hr
    have hr0 : 0 < r := lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (Ne.symm h)
    set s : ℝ := Real.sqrt r with hs0
    have hs : s ^ 2 = r := by rw [hs0]; exact Real.sq_sqrt (le_of_lt hr0)
    refine ⟨(1 / s) • V3 A, ?_, ?_⟩
    · simp only [pull_dot, V3_dot_left, mul_zero]
    · have hs0' : 0 < s := by rw [hs0]; exact Real.sqrt_pos.2 hr0
      refine unit_smul s r (V3 A) hs0' hs ?_
      rw [V3_dot_self, hr]

theorem sepArc_zero (A W : Fin 3 → ℝ) (d : ℝ) : sepArc A W d 0 = A := by
  simp [sepArc]

theorem sepArc_one (A W : Fin 3 → ℝ) (d : ℝ) : sepArc A W d 1 = Real.cos d • A + Real.sin d • W := by
  simp only [sepArc, one_mul]

theorem sepArc_dot_left (A W : Fin 3 → ℝ) (d t : ℝ) (hA : A ⬝ᵥ A = 1) (hAW : A ⬝ᵥ W = 0) :
    A ⬝ᵥ sepArc A W d t = Real.cos (t * d) := by
  simp only [sepArc, dotProduct_add, dotProduct_smul, hA, hAW, smul_eq_mul, mul_one, mul_zero,
    add_zero]

theorem sepArc_dot_self (A W : Fin 3 → ℝ) (d t : ℝ) (hA : A ⬝ᵥ A = 1) (hAW : A ⬝ᵥ W = 0)
    (hWW : W ⬝ᵥ W = 1) : sepArc A W d t ⬝ᵥ sepArc A W d t = 1 := by
  simp only [sepArc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    hA, hAW, hWW, dotProduct_comm W A, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (t * d)]

theorem sepArc_dot_right (A W B : Fin 3 → ℝ) (d t : ℝ) (hA : A ⬝ᵥ A = 1) (hAW : A ⬝ᵥ W = 0)
    (hWW : W ⬝ᵥ W = 1) (hrep : Real.cos d • A + Real.sin d • W = B) :
    B ⬝ᵥ sepArc A W d t = Real.cos ((1 - t) * d) := by
  rw [← hrep]
  simp only [sepArc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    hA, hAW, hWW, dotProduct_comm W A, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hkey : Real.cos ((1 - t) * d) = Real.cos (t * d) * Real.cos d + Real.sin (t * d) * Real.sin d := by
    conv_lhs => rw [show (1 - t) * d = -(t * d - d) by ring, Real.cos_neg]
    exact Real.cos_sub (t * d) d
  rw [hkey]

theorem sep_W_pos (A B : Fin 3 → ℝ) (c d : ℝ) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1)
    (hc : c = A ⬝ᵥ B) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hd : d = Real.arccos c)
    (hsd0 : 0 < Real.sin d) :
    ∃ W : Fin 3 → ℝ, A ⬝ᵥ W = 0 ∧ W ⬝ᵥ W = 1 ∧
      Real.cos d • A + Real.sin d • W = B := by
  have hcd : Real.cos d = c := by rw [hd]; exact Real.cos_arccos hc1 hc2
  have hsd : Real.sin d = Real.sqrt (1 - c ^ 2) := by rw [hd]; exact Real.sin_arccos c
  have h12 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc1, hc2]
  set s : ℝ := Real.sqrt (1 - c ^ 2) with hs0
  have hs : s ^ 2 = 1 - c ^ 2 := by rw [hs0]; exact Real.sq_sqrt h12
  have hsin : Real.sin d = s := by rw [hsd, hs0]
  have hsz : s ≠ 0 := by rw [← hsin]; exact ne_of_gt hsd0
  have hs0' : 0 < s := by rw [← hsin]; exact hsd0
  refine ⟨(1 / s) • (B - c • A), ?_, ?_, ?_⟩
  · simp only [dotProduct_sub, dotProduct_smul, hA, ← hc, smul_eq_mul, mul_one,
      mul_zero, sub_self]
  · refine unit_smul s (1 - c ^ 2) (B - c • A) hs0' hs ?_
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hA, hB,
      dotProduct_comm B A, ← hc]
    ring
  · rw [hcd, hsin]
    have key : s • ((1 / s) • (B - c • A)) = B - c • A := by
      rw [smul_smul, mul_one_div_cancel hsz, one_smul]
    rw [key]
    simp only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, add_neg_cancel, add_zero]

theorem sep_W_zero (A B : Fin 3 → ℝ) (c d : ℝ) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1)
    (hc : c = A ⬝ᵥ B) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hd : d = Real.arccos c)
    (hsd0 : Real.sin d = 0) :
    ∃ W : Fin 3 → ℝ, A ⬝ᵥ W = 0 ∧ W ⬝ᵥ W = 1 ∧
      Real.cos d • A + Real.sin d • W = B := by
  obtain ⟨W, hAW, hWW⟩ := perp_unit A hA
  refine ⟨W, hAW, hWW, ?_⟩
  have hd0 : 0 ≤ d := by rw [hd]; exact Real.arccos_nonneg c
  have hdπ : d ≤ Real.pi := by rw [hd]; exact Real.arccos_le_pi c
  have key : d ≤ 0 ∨ Real.pi ≤ d := by
    by_contra H
    have hno := not_or.1 H
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_not_ge hno.1) (lt_of_not_ge hno.2)).ne' hsd0
  have hd01 : d = 0 ∨ d = Real.pi := by
    rcases key with h | h
    · exact Or.inl (le_antisymm h hd0)
    · exact Or.inr (le_antisymm hdπ h)
  simp only [hsd0, zero_smul, add_zero]
  rcases hd01 with h | h
  · have hc' : Real.arccos c = 0 := by rw [← hd, h]
    have h1 : 1 ≤ c := Real.arccos_eq_zero.1 hc'
    have heq : c = 1 := le_antisymm hc2 h1
    have e1 : (A - B) ⬝ᵥ (A - B) = 2 - 2 * c := by
      simp only [sub_dotProduct, dotProduct_sub, hA, hB, dotProduct_comm B A, ← hc]
      ring
    have z : (A - B) ⬝ᵥ (A - B) = 0 := by simp only [e1, heq]; ring
    have hAB : A = B := eq_of_sub_eq_zero (dotProduct_self_eq_zero.1 z)
    simp only [h, Real.cos_zero, one_smul, hAB]
  · have hc' : Real.arccos c = Real.pi := by rw [← hd, h]
    have h1 : c ≤ -1 := Real.arccos_eq_pi.1 hc'
    have heq : c = -1 := le_antisymm h1 hc1
    have e2 : (A + B) ⬝ᵥ (A + B) = 2 + 2 * c := by
      simp only [add_dotProduct, dotProduct_add, hA, hB, dotProduct_comm B A, ← hc]
      ring
    have z : (A + B) ⬝ᵥ (A + B) = 0 := by simp only [e2, heq]; ring
    have hAB : B = -A := eq_neg_of_add_eq_zero_right (dotProduct_self_eq_zero.1 z)
    simp only [h, Real.cos_pi, neg_one_smul, hAB]

theorem sep_W (A B : Fin 3 → ℝ) (c d : ℝ) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1)
    (hc : c = A ⬝ᵥ B) (hd : d = Real.arccos c) :
    ∃ W : Fin 3 → ℝ, A ⬝ᵥ W = 0 ∧ W ⬝ᵥ W = 1 ∧
      Real.cos d • A + Real.sin d • W = B := by
  have h1 := dot_le_one A B hA hB
  rw [← hc] at h1
  by_cases hs : 0 < Real.sin d
  · exact sep_W_pos A B c d hA hB hc h1.1 h1.2 hd hs
  · have hsd0 : Real.sin d = 0 := by
      have hnn : 0 ≤ Real.sin d := by
        rw [hd]; exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
      exact le_antisymm (le_of_not_gt hs) hnn
    exact sep_W_zero A B c d hA hB hc h1.1 h1.2 hd hsd0

theorem sepArc_cont (A W : Fin 3 → ℝ) (d : ℝ) : Continuous (sepArc A W d) := by
  apply continuous_pi
  intro i
  have key : (fun x => sepArc A W d x i) = fun x => Real.cos (x * d) * A i + Real.sin (x * d) * W i := by
    funext x
    simp only [sepArc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [key]
  continuity

theorem arccos_one_of_dot_one (A B : Fin 3 → ℝ) (hA : A ⬝ᵥ A = 1) (hB : B ⬝ᵥ B = 1)
    (h : A ⬝ᵥ B = 1) : A = B := by
  have e1 : (A - B) ⬝ᵥ (A - B) = 2 - 2 * (A ⬝ᵥ B) := by
    simp only [sub_dotProduct, dotProduct_sub, hA, hB, dotProduct_comm B A]
    ring
  have z : (A - B) ⬝ᵥ (A - B) = 0 := by simp only [e1, h]; ring
  exact eq_of_sub_eq_zero (dotProduct_self_eq_zero.1 z)

theorem main : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f →
    SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Separates
      {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}
      {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} := by
  intro f hf p q hp hq
  have hpf : 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2) := hp
  have hqf' : f (SphereLib.Slepian.toSphere q.1 q.2) < 0 := lt_of_not_ge hq
  set A : Fin 3 → ℝ := SphereLib.Slepian.toSphere p.1 p.2 with hAeq
  set B : Fin 3 → ℝ := SphereLib.Slepian.toSphere q.1 q.2 with hBeq
  have hAA : A ⬝ᵥ A = 1 := by rw [hAeq]; exact SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm p.1 p.2
  have hBB : B ⬝ᵥ B = 1 := by rw [hBeq]; exact SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm q.1 q.2
  set c : ℝ := A ⬝ᵥ B with hc
  set d : ℝ := Real.arccos c with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact Real.arccos_nonneg c
  have hdπ : d ≤ Real.pi := by rw [hd]; exact Real.arccos_le_pi c
  have hsd : SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 = d := by
    rw [hd, hc, hAeq, hBeq]
    exact SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot p.1 p.2 q.1 q.2
  obtain ⟨W, hAW, hWW, hrep⟩ := sep_W A B c d hAA hBB hc hd
  have hgA : f (sepArc A W d 0) = f A := by rw [sepArc_zero]
  have hgB : f (sepArc A W d 1) = f B := by rw [sepArc_one, hrep]
  have hcont : Continuous (fun t : ℝ => f (sepArc A W d t)) := hf.comp (sepArc_cont A W d)
  have hsub : Set.Icc (f (sepArc A W d 1)) (f (sepArc A W d 0)) ⊆
      (fun t : ℝ => f (sepArc A W d t)) '' Set.Icc (0:ℝ) 1 :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn
  have hmem : (0:ℝ) ∈ Set.Icc (f (sepArc A W d 1)) (f (sepArc A W d 0)) := by
    constructor
    · rw [hgB, hBeq]; exact le_of_lt hqf'
    · rw [hgA, hAeq]; exact hpf
  obtain ⟨t, ht, hgt⟩ := (Set.mem_image _ _ _).1 (hsub hmem)
  have hfz : f (sepArc A W d t) = 0 := hgt
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have htd0 : 0 ≤ t * d := mul_nonneg ht0 hd0
  have htdπ : t * d ≤ Real.pi :=
    le_trans ((mul_le_mul_of_nonneg_right ht1 hd0).trans_eq (one_mul d)) hdπ
  have h1t0 : 0 ≤ (1 - t) * d := mul_nonneg (by linarith) hd0
  have h1tπ : (1 - t) * d ≤ Real.pi :=
    le_trans ((mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) - t ≤ 1) hd0).trans_eq (one_mul d)) hdπ
  refine ⟨sepArc A W d t, ⟨sepArc_dot_self A W d t hAA hAW hWW, hfz⟩, ?_, ?_⟩
  · show Real.arccos (A ⬝ᵥ sepArc A W d t) ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2
    rw [sepArc_dot_left A W d t hAA hAW, Real.arccos_cos htd0 htdπ, hsd]
    exact (mul_le_mul_of_nonneg_right ht1 hd0).trans_eq (one_mul d)
  · show Real.arccos (sepArc A W d t ⬝ᵥ B) ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2
    rw [dotProduct_comm, sepArc_dot_right A W B d t hAA hAW hWW hrep,
      Real.arccos_cos h1t0 h1tπ, hsd]
    exact (mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) - t ≤ 1) hd0).trans_eq (one_mul d)


end SphereLib.Internal.Region.C2DomainCellCondition.BoundarySeparation
