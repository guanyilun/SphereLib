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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks

/-! Machine-found proof (Lean service goal MOMCOUNT_whole); see PROVENANCE.md. -/

namespace SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof


-- ============================================================ MOMCOUNT_whole
-- The weighted total over blocks m = 0 (weight 1) and 1 <= m <= L (weight 2) is a single
-- Finset sum over Fin ((L+1) * (L+1)) (the pair (a,b) maps to |a-b|, min a b);
-- SphereLib's symmetric method of moments then applies to the flat family.

theorem pairLam_lt (L : ℕ) (a b : Fin (L + 1)) :
    min a.val b.val < L + 1 - Nat.dist a.val b.val := by
  rw [Nat.dist_eq_max_sub_min]
  have ha : a.val ≤ L := Nat.le_of_lt_succ a.is_lt
  have hb : b.val ≤ L := Nat.le_of_lt_succ b.is_lt
  omega

theorem fin_val_lt_zero (L : ℕ) (a : Fin (L + 1)) : a.val < L + 1 - 0 := by
  have h := a.is_lt
  omega

theorem fin_val_lt_zero' (L : ℕ) (i : Fin (L + 1 - 0)) : i.val < L + 1 := by
  have h := i.is_lt
  omega

def pairLam (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (L : ℕ) (a b : Fin (L + 1)) : ℝ :=
  lam L (Nat.dist a.val b.val) ⟨min a.val b.val, pairLam_lt L a b⟩

theorem lam_congr (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (L m₁ m₂ : ℕ)
    (i₁ : Fin (L + 1 - m₁)) (i₂ : Fin (L + 1 - m₂))
    (hm : m₁ = m₂) (hi : i₁.val = i₂.val) : lam L m₁ i₁ = lam L m₂ i₂ := by
  subst hm
  have hij : i₁ = i₂ := Fin.eq_of_val_eq hi
  subst hij
  rfl

theorem pairLam_symm (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (L : ℕ) (a b : Fin (L + 1)) :
    pairLam lam L a b = pairLam lam L b a :=
  lam_congr lam L (Nat.dist a.val b.val) (Nat.dist b.val a.val)
    ⟨min a.val b.val, pairLam_lt L a b⟩ ⟨min b.val a.val, pairLam_lt L b a⟩
    (Nat.dist_comm a.val b.val) (min_comm a.val b.val)

theorem pairLam_diag (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (L : ℕ) (a : Fin (L + 1)) :
    pairLam lam L a a = lam L 0 ⟨a.val, fin_val_lt_zero L a⟩ :=
  lam_congr lam L (Nat.dist a.val a.val) 0
    ⟨min a.val a.val, pairLam_lt L a a⟩ ⟨a.val, fin_val_lt_zero L a⟩
    (Nat.dist_self a.val) (min_self a.val)

def flatLam (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (L : ℕ)
    (k : Fin ((L + 1) * (L + 1))) : ℝ :=
  pairLam lam L ((@finProdFinEquiv (L + 1) (L + 1)).symm k).1
    ((@finProdFinEquiv (L + 1) (L + 1)).symm k).2

theorem flat_diag (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (f : ℝ → ℝ) (L : ℕ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val = p.2.val),
      f (pairLam lam L p.1 p.2)) = ∑ i : Fin (L + 1 - 0), f (lam L 0 i) := by
  have step1 : (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val = p.2.val),
      f (pairLam lam L p.1 p.2)) = ∑ a : Fin (L + 1), f (pairLam lam L a a) := by
    refine Finset.sum_nbij' (fun p : Fin (L + 1) × Fin (L + 1) => p.1)
      (fun a : Fin (L + 1) => (a, a)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_univ _
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      apply Prod.ext
      · rfl
      · exact Fin.eq_of_val_eq hp
    · intro a ha
      rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h : p.1 = p.2 := Fin.eq_of_val_eq hp
      rw [h]
  have step2 : (∑ a : Fin (L + 1), f (pairLam lam L a a)) =
      ∑ a : Fin (L + 1), f (lam L 0 ⟨a.val, fin_val_lt_zero L a⟩) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact congrArg f (pairLam_diag lam L a)
  rw [step1, step2]
  refine Finset.sum_nbij' (fun a : Fin (L + 1) => (⟨a.val, fin_val_lt_zero L a⟩ : Fin (L + 1 - 0)))
    (fun i : Fin (L + 1 - 0) => (⟨i.val, fin_val_lt_zero' L i⟩ : Fin (L + 1))) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_univ _
  · intro i hi
    exact Finset.mem_univ _
  · intro a ha
    exact Fin.eq_of_val_eq rfl
  · intro i hi
    exact Fin.eq_of_val_eq rfl
  · intro a ha
    rfl

theorem flat_lower (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (f : ℝ → ℝ) (L : ℕ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.2.val < p.1.val),
      f (pairLam lam L p.1 p.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val),
        f (pairLam lam L p.1 p.2) := by
  refine Finset.sum_nbij' (fun p : Fin (L + 1) × Fin (L + 1) => (p.2, p.1))
    (fun p : Fin (L + 1) × Fin (L + 1) => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega
  · intro p hp
    simp
  · intro p hp
    simp
  · intro p hp
    exact congrArg f (pairLam_symm lam L p.1 p.2)

theorem flat_upper (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (f : ℝ → ℝ) (L : ℕ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val),
      f (pairLam lam L p.1 p.2)) =
      ∑ m ∈ Finset.Icc 1 L, ∑ i : Fin (L + 1 - m), f (lam L m i) := by
  have hgrp : (∑ m ∈ Finset.Icc 1 L,
        ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val)
          with p.2.val - p.1.val = m, f (pairLam lam L p.1 p.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val),
        f (pairLam lam L p.1 p.2) := by
    refine (Finset.sum_fiberwise_eq_sum_filter
      (Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val))
      (Finset.Icc 1 L) (fun p : Fin (L + 1) × Fin (L + 1) => p.2.val - p.1.val)
      (fun p => f (pairLam lam L p.1 p.2))).trans ?_
    refine Finset.sum_congr (Finset.filter_eq_self.mpr ?_) (fun _ _ => rfl)
    intro p hp
    have hlt : p.1.val < p.2.val := Finset.mem_filter.1 hp |>.2
    have hb : p.2.val ≤ L := Nat.le_of_lt_succ p.2.is_lt
    simp only [Finset.mem_Icc]
    omega
  rw [← hgrp]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hm1 : 1 ≤ m := Finset.mem_Icc.1 hm |>.1
  have hmL : m ≤ L := Finset.mem_Icc.1 hm |>.2
  refine Finset.sum_bij
    (fun (p : Fin (L + 1) × Fin (L + 1)) (hp : p ∈ (Finset.univ.filter
        (fun q : Fin (L + 1) × Fin (L + 1) => q.1.val < q.2.val)).filter
        (fun q => q.2.val - q.1.val = m)) =>
      (⟨p.1.val, by
        have h1 : p.1.val < p.2.val := Finset.mem_filter.1 (Finset.mem_filter.1 hp |>.1) |>.2
        have h2 : p.2.val - p.1.val = m := Finset.mem_filter.1 hp |>.2
        have h3 : p.2.val ≤ L := Nat.le_of_lt_succ p.2.is_lt
        omega⟩ : Fin (L + 1 - m))) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1a : p₁.1.val < p₁.2.val :=
      Finset.mem_filter.1 (Finset.mem_filter.1 hp₁ |>.1) |>.2
    have h1b : p₁.2.val - p₁.1.val = m := Finset.mem_filter.1 hp₁ |>.2
    have h2a : p₂.1.val < p₂.2.val :=
      Finset.mem_filter.1 (Finset.mem_filter.1 hp₂ |>.1) |>.2
    have h2b : p₂.2.val - p₂.1.val = m := Finset.mem_filter.1 hp₂ |>.2
    have hval0 := congrArg Fin.val heq
    have hval : p₁.1.val = p₂.1.val := hval0
    apply Prod.ext
    · exact Fin.eq_of_val_eq hval
    · apply Fin.eq_of_val_eq
      omega
  · intro b hb
    refine ⟨(⟨⟨b.val, by
        have hb1 : b.val < L + 1 - m := b.is_lt
        omega⟩, ⟨b.val + m, by
        have hb1 : b.val < L + 1 - m := b.is_lt
        omega⟩⟩ : Fin (L + 1) × Fin (L + 1)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb1 : b.val < L + 1 - m := b.is_lt
      constructor
      · omega
      · omega
    · exact Fin.eq_of_val_eq rfl
  · intro p hp
    have h1 : p.1.val < p.2.val := Finset.mem_filter.1 (Finset.mem_filter.1 hp |>.1) |>.2
    have h2 : p.2.val - p.1.val = m := Finset.mem_filter.1 hp |>.2
    have hd : Nat.dist p.1.val p.2.val = m := by
      rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt h1)]
      omega
    have hmn : min p.1.val p.2.val = p.1.val := min_eq_left (Nat.le_of_lt h1)
    exact congrArg f (lam_congr lam L (Nat.dist p.1.val p.2.val) m
      ⟨min p.1.val p.2.val, pairLam_lt L p.1 p.2⟩
      ⟨p.1.val, by
        have h3 : p.2.val ≤ L := Nat.le_of_lt_succ p.2.is_lt
        omega⟩ hd hmn)

theorem flat_sum (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (f : ℝ → ℝ) (L : ℕ) :
    (∑ k : Fin ((L + 1) * (L + 1)), f (flatLam lam L k)) =
      (∑ i : Fin (L + 1 - 0), f (lam L 0 i)) +
        2 * ∑ m ∈ Finset.Icc 1 L, ∑ i : Fin (L + 1 - m), f (lam L m i) := by
  have h1 : (∑ k : Fin ((L + 1) * (L + 1)), f (flatLam lam L k)) =
      ∑ p : Fin (L + 1) × Fin (L + 1), f (pairLam lam L p.1 p.2) :=
    Fintype.sum_equiv (@finProdFinEquiv (L + 1) (L + 1)).symm
      (fun k => f (flatLam lam L k)) (fun p => f (pairLam lam L p.1 p.2)) (fun _ => rfl)
  have h2 : (∑ p : Fin (L + 1) × Fin (L + 1), f (pairLam lam L p.1 p.2)) =
      ∑ a : Fin (L + 1), ∑ b : Fin (L + 1), f (pairLam lam L a b) :=
    Fintype.sum_prod_type' (fun a b => f (pairLam lam L a b))
  have h3 : (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), f (pairLam lam L a b)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val < p.2.val),
        f (pairLam lam L p.1 p.2)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1.val < p.2.val),
          f (pairLam lam L p.1 p.2) := by
    symm
    rw [← h2]
    exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1)))
      (fun p => p.1.val < p.2.val) (fun p => f (pairLam lam L p.1 p.2))
  have h4 : (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1.val < p.2.val),
      f (pairLam lam L p.1 p.2)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.2.val < p.1.val),
        f (pairLam lam L p.1 p.2)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val = p.2.val),
          f (pairLam lam L p.1 p.2) := by
    have haux1 : (Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1.val < p.2.val)).filter
        (fun p => p.2.val < p.1.val) =
        Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.2.val < p.1.val) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have haux2 : (Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1.val < p.2.val)).filter
        (fun p => ¬ p.2.val < p.1.val) =
        Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1.val = p.2.val) := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    symm
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1.val < p.2.val))
      (fun p => p.2.val < p.1.val) (fun p => f (pairLam lam L p.1 p.2)), haux1, haux2]
  rw [h1, h2, h3, h4]
  rw [flat_lower lam f L, flat_upper lam f L, flat_diag lam f L]
  ring

theorem card_sum_ite {ι : Type} [Fintype ι] (g : ι → ℝ) (ε : ℝ) :
    ((Finset.univ.filter (fun i : ι => ε < g i ∧ g i < 1 - ε)).card : ℝ)
      = ∑ i : ι, (if ε < g i ∧ g i < 1 - ε then (1 : ℝ) else 0) := by
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : ι => ε < g i ∧ g i < 1 - ε), (1 : ℝ))
      = ∑ i : ι, (if ε < g i ∧ g i < 1 - ε then (1 : ℝ) else 0) :=
    Finset.sum_filter (fun i : ι => ε < g i ∧ g i < 1 - ε) (fun _ => (1 : ℝ))
  have h2 : ((Finset.univ.filter (fun i : ι => ε < g i ∧ g i < 1 - ε)).card : ℝ)
      = ∑ i ∈ Finset.univ.filter (fun i : ι => ε < g i ∧ g i < 1 - ε), (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2]
  exact h1

theorem flat_card (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (ε : ℝ) (L : ℕ) :
    (Finset.univ.filter (fun i : Fin ((L + 1) * (L + 1)) => ε < flatLam lam L i ∧
      flatLam lam L i < 1 - ε)).card =
      (Finset.univ.filter (fun i : Fin (L + 1 - 0) => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
        2 * ∑ m ∈ Finset.Icc 1 L,
          (Finset.univ.filter (fun i : Fin (L + 1 - m) => ε < lam L m i ∧ lam L m i < 1 - ε)).card := by
  have hs := flat_sum lam (fun x => if ε < x ∧ x < 1 - ε then (1 : ℝ) else 0) L
  have A : ((Finset.univ.filter (fun i : Fin ((L + 1) * (L + 1)) => ε < flatLam lam L i ∧
        flatLam lam L i < 1 - ε)).card : ℝ)
      = ∑ i : Fin ((L + 1) * (L + 1)),
        (if ε < flatLam lam L i ∧ flatLam lam L i < 1 - ε then (1 : ℝ) else 0) :=
    card_sum_ite (fun i : Fin ((L + 1) * (L + 1)) => flatLam lam L i) ε
  have B : ((Finset.univ.filter (fun i : Fin (L + 1 - 0) => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card : ℝ)
      = ∑ i : Fin (L + 1 - 0), (if ε < lam L 0 i ∧ lam L 0 i < 1 - ε then (1 : ℝ) else 0) :=
    card_sum_ite (fun i : Fin (L + 1 - 0) => lam L 0 i) ε
  have C : ∀ m : ℕ,
      ((Finset.univ.filter (fun i : Fin (L + 1 - m) => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℝ)
        = ∑ i : Fin (L + 1 - m), (if ε < lam L m i ∧ lam L m i < 1 - ε then (1 : ℝ) else 0) :=
    fun m => card_sum_ite (fun i : Fin (L + 1 - m) => lam L m i) ε
  have hcast : (((Finset.univ.filter (fun i : Fin (L + 1 - 0) => ε < lam L 0 i ∧
          lam L 0 i < 1 - ε)).card +
        2 * ∑ m ∈ Finset.Icc 1 L,
          (Finset.univ.filter (fun i : Fin (L + 1 - m) => ε < lam L m i ∧
            lam L m i < 1 - ε)).card : ℕ) : ℝ) =
      (∑ i : Fin (L + 1 - 0), (if ε < lam L 0 i ∧ lam L 0 i < 1 - ε then (1 : ℝ) else 0)) +
        2 * ∑ m ∈ Finset.Icc 1 L,
          ∑ i : Fin (L + 1 - m), (if ε < lam L m i ∧ lam L m i < 1 - ε then (1 : ℝ) else 0) := by
    push_cast
    simp only [B, C]
  have hzz : ((Finset.univ.filter (fun i : Fin ((L + 1) * (L + 1)) => ε < flatLam lam L i ∧
        flatLam lam L i < 1 - ε)).card : ℝ)
      = (((Finset.univ.filter (fun i : Fin (L + 1 - 0) => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
        2 * ∑ m ∈ Finset.Icc 1 L,
          (Finset.univ.filter (fun i : Fin (L + 1 - m) => ε < lam L m i ∧
            lam L m i < 1 - ε)).card : ℕ) : ℝ) :=
    Eq.trans A (Eq.trans hs hcast.symm)
  exact Nat.cast_inj.1 hzz

theorem main (lam : (L : ℕ) → (m : ℕ) → Fin (L + 1 - m) → ℝ) (K : ℝ)
    (hbound : ∀ (L m : ℕ) (i : Fin (L + 1 - m)), 0 ≤ lam L m i ∧ lam L m i ≤ 1)
    (hmom : ∀ n : ℕ, 1 ≤ n → Filter.Tendsto
      (fun L : ℕ => (∑ i, (lam L 0 i * (1 - lam L 0 i)) ^ n +
        2 * ∑ m ∈ Finset.Icc 1 L, ∑ i, (lam L m i * (1 - lam L m i)) ^ n) / (L * Real.log L))
      Filter.atTop (nhds (K * SphereLib.Slepian.symMomentConstant n)))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Filter.Tendsto
      (fun L : ℕ => (((Finset.univ.filter (fun i => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
        2 * ∑ m ∈ Finset.Icc 1 L,
          (Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℕ) : ℝ) /
        (L * Real.log L))
      Filter.atTop (nhds (K / Real.pi ^ 2 * Real.log ((1 - ε) / ε))) := by
  set c : ℝ := K / (2 * Real.pi ^ 2) with hc
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h2c : 2 * c = K / Real.pi ^ 2 := by
    rw [hc]
    field_simp [hpi]
    first | ring | rfl | skip
  have hflat : ∀ n : ℕ, 1 ≤ n → Filter.Tendsto
      (fun L : ℕ => (∑ i : Fin ((L + 1) * (L + 1)),
        (flatLam lam L i * (1 - flatLam lam L i)) ^ n) / ((L : ℝ) * Real.log (L : ℝ)))
      Filter.atTop (nhds (K * SphereLib.Slepian.symMomentConstant n)) := by
    intro n hn
    have h := hmom n hn
    have hsum : ∀ L : ℕ,
        (∑ i : Fin ((L + 1) * (L + 1)), (flatLam lam L i * (1 - flatLam lam L i)) ^ n) =
          (∑ i, (lam L 0 i * (1 - lam L 0 i)) ^ n) +
            2 * ∑ m ∈ Finset.Icc 1 L, ∑ i, (lam L m i * (1 - lam L m i)) ^ n := by
      intro L
      exact flat_sum lam (fun x => (x * (1 - x)) ^ n) L
    have hconv : (fun L : ℕ => (∑ i : Fin ((L + 1) * (L + 1)),
          (flatLam lam L i * (1 - flatLam lam L i)) ^ n) / ((L : ℝ) * Real.log (L : ℝ))) =
        fun L : ℕ => (∑ i, (lam L 0 i * (1 - lam L 0 i)) ^ n +
          2 * ∑ m ∈ Finset.Icc 1 L, ∑ i, (lam L m i * (1 - lam L m i)) ^ n) / (L * Real.log L) := by
      funext L
      rw [hsum L]
    rw [hconv]
    exact h
  have h3 : ∀ (j : ℕ), ∀ η > 0, ∀ᶠ (L : ℕ) in Filter.atTop, ∀ (m : ℕ), m = 0 →
      |(∑ i : Fin ((L + 1) * (L + 1)),
          (flatLam lam L i * (1 - flatLam lam L i)) ^ (j + 1)) / ((L : ℝ) * Real.log (L : ℝ))
        - c * ∫ (t : ℝ) in (0 : ℝ)..1, (t * (1 - t)) ^ j| ≤ η := by
    intro j η hη
    have hT := (Metric.tendsto_atTop).1 (hflat (j + 1) (by omega)) η hη
    have hconst : K * SphereLib.Slepian.symMomentConstant (j + 1)
        = c * ∫ (t : ℝ) in (0 : ℝ)..1, (t * (1 - t)) ^ j := by
      have heq : SphereLib.Slepian.symMomentConstant (j + 1)
          = 1 / (2 * Real.pi ^ 2) * ∫ (t : ℝ) in (0 : ℝ)..1, (t * (1 - t)) ^ ((j + 1) - 1) := rfl
      rw [heq, Nat.add_sub_cancel j 1, hc]
      field_simp [hpi]
      first | ring | rfl | skip
    obtain ⟨N, hN⟩ := hT
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro L hL m hm
    have hbase := hN L hL
    rw [Real.dist_eq] at hbase
    rw [hconst] at hbase
    exact le_of_lt hbase
  have msym := SphereLib.Analysis.Internal.SymmetricMomentsToCount.main
    (fun (L m : ℕ) => (L + 1) * (L + 1)) (fun (L m : ℕ) => flatLam lam L)
    (fun (_ m : ℕ) => m = 0) (fun L : ℕ => (L : ℝ) * Real.log (L : ℝ)) c
  have hH1 : ∀ (L m : ℕ) (i : Fin ((L + 1) * (L + 1))),
      0 ≤ flatLam lam L i ∧ flatLam lam L i ≤ 1 := by
    intro L m i
    exact hbound L _ _
  have hH2 : ∀ᶠ (L : ℕ) in Filter.atTop, 0 < (L : ℝ) * Real.log (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hL1 : (1 : ℝ) < L := by
      exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hL)
    exact mul_pos (by exact_mod_cast (by omega : (0 : ℕ) < L)) (Real.log_pos hL1)
  have hfin := msym hH1 hH2 h3 ε hε hε'
  refine (Metric.tendsto_atTop).2 ?_
  intro ξ hξ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hfin (ξ / 2) (half_pos hξ))
  refine ⟨N, ?_⟩
  intro L hL
  have hL0 := hN L hL 0 rfl
  rw [Real.dist_eq]
  have hcard := flat_card lam ε L
  have key : (((Finset.univ.filter (fun i => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
        2 * ∑ m ∈ Finset.Icc 1 L,
          (Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℕ) : ℝ) =
      ((Finset.univ.filter (fun i : Fin ((L + 1) * (L + 1)) =>
        ε < flatLam lam L i ∧ flatLam lam L i < 1 - ε)).card : ℝ) :=
    (congrArg ((↑) : ℕ → ℝ) hcard).symm
  have hL0' : |(((Finset.univ.filter (fun i => ε < lam L 0 i ∧ lam L 0 i < 1 - ε)).card +
            2 * ∑ m ∈ Finset.Icc 1 L,
              (Finset.univ.filter (fun i => ε < lam L m i ∧ lam L m i < 1 - ε)).card : ℕ) : ℝ) /
          (L * Real.log L) - K / Real.pi ^ 2 * Real.log ((1 - ε) / ε)| ≤ ξ / 2 := by
    rw [key, ← h2c]
    exact hL0
  exact lt_of_le_of_lt hL0' (half_lt_self hξ)


end SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof
