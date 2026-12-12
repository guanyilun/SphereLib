import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping
import SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity
open Matrix

/-! leaf DECOUPLE_whole of blueprint DECOUPLE -/

namespace SphereLib.Internal.Region.RegionMomentDecoupling

-- DECOUPLE_whole: helpers (part 1: HS norms and contractions)

def cN {r s : ℕ} (T : Matrix (Fin r) (Fin s) ℂ) : Prop :=
  ∀ z : Fin s → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re

noncomputable def hsN {r s : ℕ} (T : Matrix (Fin r) (Fin s) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin r, ∑ j : Fin s, ‖T i j‖ ^ 2)

theorem hs_nonneg {r s : ℕ} (T : Matrix (Fin r) (Fin s) ℂ) : 0 ≤ hsN T :=
  Real.sqrt_nonneg _

theorem hs_conjTranspose {r s : ℕ} (T : Matrix (Fin r) (Fin s) ℂ) :
    hsN T.conjTranspose = hsN T := by
  unfold hsN
  congr 1
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm.symm

theorem cN_bound {r s : ℕ} {T : Matrix (Fin r) (Fin s) ℂ} (hT : cN T) (z : Fin s → ℂ) :
    ∑ i : Fin r, ‖(T *ᵥ z) i‖ ^ 2 ≤ ∑ i : Fin s, ‖z i‖ ^ 2 := by
  have h := hT z
  rw [SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.norm2_eq,
      SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.norm2_eq] at h
  exact h

theorem cN_adjoint {r s : ℕ} {T : Matrix (Fin r) (Fin s) ℂ} (hT : cN T) :
    cN T.conjTranspose :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_adjoint hT

theorem cN_mul {r s t : ℕ} {A : Matrix (Fin r) (Fin s) ℂ} {B : Matrix (Fin s) (Fin t) ℂ}
    (hA : cN A) (hB : cN B) : cN (A * B) :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_mul hA hB

theorem hs_mul_left {r s t : ℕ} (T : Matrix (Fin r) (Fin s) ℂ) (hT : cN T)
    (M : Matrix (Fin s) (Fin t) ℂ) : hsN (T * M) ≤ hsN M := by
  unfold hsN
  apply Real.sqrt_le_sqrt
  calc (∑ i : Fin r, ∑ j : Fin t, ‖(T * M) i j‖ ^ 2)
      = ∑ j : Fin t, ∑ i : Fin r, ‖(T * M) i j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin t, ∑ i : Fin r, ‖(T *ᵥ (fun k : Fin s => M k j)) i‖ ^ 2 := rfl
    _ ≤ ∑ j : Fin t, ∑ i : Fin s, ‖M i j‖ ^ 2 :=
        Finset.sum_le_sum (fun j _ => cN_bound hT (fun k => M k j))
    _ = ∑ i : Fin s, ∑ j : Fin t, ‖M i j‖ ^ 2 := Finset.sum_comm

theorem cs_tr {r s : ℕ} (U : Matrix (Fin s) (Fin r) ℂ) (V : Matrix (Fin r) (Fin s) ℂ) :
    ‖(U * V).trace‖ ≤ hsN U * hsN V :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cs_tr U V

theorem hs_list_le {q t : ℕ} (l : List (Matrix (Fin q) (Fin q) ℂ)) (V : Matrix (Fin q) (Fin t) ℂ)
    (hc : ∀ M ∈ l, cN M) : hsN (l.prod * V) ≤ hsN V := by
  induction l with
  | nil =>
      exact le_of_eq (congrArg hsN (Matrix.one_mul V))
  | cons M l ih =>
      have h1 : (M :: l).prod * V = M * (l.prod * V) :=
        calc (M :: l).prod * V = (M * l.prod) * V := congrArg (fun Z => Z * V) List.prod_cons
          _ = M * (l.prod * V) := Matrix.mul_assoc M l.prod V
      exact le_trans (le_of_eq (congrArg hsN h1))
        (le_trans (hs_mul_left M (hc M (by simp)) (l.prod * V))
          (ih (fun M' hM' => hc M' (by simp [hM']))))

theorem hs_list_prod_le {q : ℕ} (l : List (Matrix (Fin q) (Fin q) ℂ)) (Λ : ℝ)
    (hne : l ≠ []) (hc : ∀ M ∈ l, cN M) (hΛ : ∀ M ∈ l, hsN M ≤ Λ) : hsN l.prod ≤ Λ := by
  induction l with
  | nil => exact absurd rfl hne
  | cons M l ih =>
      by_cases hl : l = []
      · have h1 : (M :: l).prod = M := by
          rw [hl]
          have h2 : (M :: List.nil).prod = M * List.prod List.nil := List.prod_cons
          rw [h2]
          have h3 : List.prod List.nil = (1 : Matrix (Fin q) (Fin q) ℂ) := List.prod_nil
          rw [h3]
          exact Matrix.mul_one M
        exact le_trans (le_of_eq (congrArg hsN h1)) (hΛ M (by simp))
      · have h1 : (M :: l).prod = M * l.prod := List.prod_cons
        exact le_trans (le_of_eq (congrArg hsN h1))
          (le_trans (hs_mul_left M (hc M (by simp)) l.prod)
            (ih hl (fun M' hM' => hc M' (by simp [hM'])) (fun M' hM' => hΛ M' (by simp [hM']))))


-- part 2: products of words

theorem trace_split {r : ℕ} (L : List (Matrix (Fin r) (Fin r) ℂ)) (v : ℕ) (hv : v < L.length) :
    L.prod.trace = (L[v] * ((L.drop (v + 1) ++ L.take v).prod)).trace := by
  have hdrop : L.drop v = L[v] :: L.drop (v + 1) := List.drop_eq_getElem_cons hv
  have htake : L.take v ++ L.drop v = L := List.take_append_drop v L
  have hprod : L.prod = (L.take v).prod * (L[v] * (L.drop (v + 1)).prod) :=
    calc L.prod = ((L.take v) ++ (L.drop v)).prod := congrArg List.prod htake.symm
      _ = (L.take v).prod * (L.drop v).prod := List.prod_append
      _ = (L.take v).prod * ((L[v] :: L.drop (v + 1)).prod) :=
          congrArg (fun Z => (L.take v).prod * Z) (congrArg List.prod hdrop)
      _ = (L.take v).prod * (L[v] * (L.drop (v + 1)).prod) :=
          congrArg (fun Z => (L.take v).prod * Z) List.prod_cons
  have h3 : (L[v] * (L.drop (v + 1)).prod) * (L.take v).prod
      = L[v] * ((L.drop (v + 1) ++ L.take v).prod) :=
    calc (L[v] * (L.drop (v + 1)).prod) * (L.take v).prod
        = L[v] * ((L.drop (v + 1)).prod * (L.take v).prod) := Matrix.mul_assoc _ _ _
      _ = L[v] * ((L.drop (v + 1) ++ L.take v).prod) :=
          congrArg (fun Z => L[v] * Z) List.prod_append.symm
  calc L.prod.trace = ((L.take v).prod * (L[v] * (L.drop (v + 1)).prod)).trace := congrArg _ hprod
    _ = ((L[v] * (L.drop (v + 1)).prod) * (L.take v).prod).trace := Matrix.trace_mul_comm _ _
    _ = (L[v] * ((L.drop (v + 1) ++ L.take v).prod)).trace := congrArg _ h3

def fac {p q k : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (c : Fin k × Fin k) :
    Matrix (Fin q) (Fin q) ℂ :=
  (X c.1)ᴴ * X c.2

def wordProd {p q k n : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (w : Fin n → Fin k × Fin k) :
    Matrix (Fin q) (Fin q) ℂ :=
  (List.ofFn (fun i : Fin n => fac X (w i))).prod

theorem wordProd_succ {p q k n : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ)
    (c : Fin k × Fin k) (w : Fin n → Fin k × Fin k) :
    wordProd X (Fin.cons c w) = fac X c * wordProd X w := by
  unfold wordProd
  have h1 : List.ofFn (fun i : Fin (n + 1) => fac X (@Fin.cons n (fun _ => Fin k × Fin k) c w i))
      = fac X c :: List.ofFn (fun i : Fin n => fac X (w i)) := by
    have h1a : fac X (@Fin.cons n (fun _ => Fin k × Fin k) c w 0) = fac X c := rfl
    have h1b : (fun i : Fin n => fac X (@Fin.cons n (fun _ => Fin k × Fin k) c w i.succ))
        = (fun i : Fin n => fac X (w i)) := by
      funext i
      rfl
    rw [List.ofFn_succ, h1a, h1b]
  calc List.prod (List.ofFn (fun i : Fin (n + 1) => fac X (@Fin.cons n (fun _ => Fin k × Fin k) c w i)))
      = List.prod (fac X c :: List.ofFn (fun i : Fin n => fac X (w i))) := congrArg List.prod h1
    _ = fac X c * List.prod (List.ofFn (fun i : Fin n => fac X (w i))) := List.prod_cons

theorem sum_cons_fn {k n : ℕ} {M : Type} [AddCommMonoid M] (f : (Fin (n + 1) → Fin k × Fin k) → M) :
    (∑ w : Fin (n + 1) → Fin k × Fin k, f w)
      = ∑ c : Fin k × Fin k, ∑ w : Fin n → Fin k × Fin k, f (Fin.cons c w) :=
  SphereLib.Internal.Foundations.CapKernelMomentTraceIdentity.kform_sum_cons n f

theorem expansion {p q k : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (n : ℕ) :
    (((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) ^ n) = ∑ w : Fin n → Fin k × Fin k, wordProd X w := by
  have hM : ((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) = ∑ c : Fin k × Fin k, fac X c :=
    calc ((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) = (∑ a : Fin k, (X a)ᴴ) * (∑ b : Fin k, X b) :=
        congrArg (fun Z => Z * (∑ b : Fin k, X b)) (Matrix.conjTranspose_sum Finset.univ (fun a => X a))
      _ = ∑ a : Fin k, ((X a)ᴴ * (∑ b : Fin k, X b)) :=
          Matrix.sum_mul Finset.univ (fun a => (X a)ᴴ) (∑ b : Fin k, X b)
      _ = ∑ a : Fin k, ∑ b : Fin k, (X a)ᴴ * X b :=
          Finset.sum_congr rfl (fun a _ => Matrix.mul_sum Finset.univ (fun b => X b) ((X a)ᴴ))
      _ = ∑ c : Fin k × Fin k, fac X c :=
          (Fintype.sum_prod_type (fun c : Fin k × Fin k => fac X c)).symm
  induction n with
  | zero =>
      rw [pow_zero]
      have h1 : ∀ w : Fin 0 → Fin k × Fin k, wordProd X w = 1 := by
        intro w
        unfold wordProd
        rw [List.ofFn_zero, List.prod_nil]
      have h2 : (∑ w : Fin 0 → Fin k × Fin k, wordProd X w) = 1 := by
        conv_lhs => simp only [h1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, pow_zero, one_nsmul]
      exact h2.symm
  | succ n ih =>
      have hstep : ((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) ^ (n + 1)
          = (∑ c : Fin k × Fin k, fac X c) * (∑ w : Fin n → Fin k × Fin k, wordProd X w) := by
        rw [pow_succ', ih, hM]
      rw [hstep]
      have hmul : (∑ c : Fin k × Fin k, fac X c) * (∑ w : Fin n → Fin k × Fin k, wordProd X w)
          = ∑ c : Fin k × Fin k, ∑ w : Fin n → Fin k × Fin k, fac X c * wordProd X w := by
        rw [Matrix.sum_mul]
        congr 1
        funext c
        exact Matrix.mul_sum Finset.univ (fun w => wordProd X w) (fac X c)
      rw [hmul]
      have hkey : (∑ c : Fin k × Fin k, ∑ w : Fin n → Fin k × Fin k, fac X c * wordProd X w)
          = ∑ c : Fin k × Fin k, ∑ w : Fin n → Fin k × Fin k, wordProd X (Fin.cons c w) := by
        congr 1
        funext c
        congr 1
        funext w
        exact (wordProd_succ X c w).symm
      rw [hkey]
      exact (sum_cons_fn (fun w : Fin (n + 1) → Fin k × Fin k => wordProd X w)).symm


-- part 3: per-word bounds

theorem trace_regroup {r s : ℕ} (a a' : Matrix (Fin r) (Fin s) ℂ) (b b' : Matrix (Fin s) (Fin r) ℂ)
    (T : Matrix (Fin r) (Fin r) ℂ) :
    ((a * b) * ((a' * b') * T)).trace = ((b * a') * (b' * T * a)).trace := by
  have h1 : (a * b) * ((a' * b') * T) = a * (b * ((a' * b') * T)) :=
    Matrix.mul_assoc a b ((a' * b') * T)
  have h2 : (a * (b * ((a' * b') * T))).trace = ((b * ((a' * b') * T)) * a).trace :=
    Matrix.trace_mul_comm (a) (b * ((a' * b') * T))
  have h3 : (b * ((a' * b') * T)) * a = (b * a') * (b' * T * a) := by
    simp only [Matrix.mul_assoc]
  calc ((a * b) * ((a' * b') * T)).trace = (a * (b * ((a' * b') * T))).trace := congrArg _ h1
    _ = ((b * ((a' * b') * T)) * a).trace := h2
    _ = ((b * a') * (b' * T * a)).trace := congrArg _ h3

theorem boundA {p q k n : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (η Λ : ℝ)
    (hcontr : ∀ a : Fin k, cN (X a)) (hhs : ∀ a : Fin k, hsN (X a) ≤ Λ)
    (hcross : ∀ a b : Fin k, a ≠ b → hsN ((X a)ᴴ * X b) ≤ η)
    (w : Fin n → Fin k × Fin k) (i : Fin n) (hne : (w i).1 ≠ (w i).2) (hn : 2 ≤ n) :
    ‖(wordProd X w).trace‖ ≤ η * Λ := by
  have hcF : ∀ t : Fin n, cN (fac X (w t)) := fun t =>
    cN_mul (cN_adjoint (hcontr (w t).1)) (hcontr (w t).2)
  have hΛF : ∀ t : Fin n, hsN (fac X (w t)) ≤ Λ := fun t =>
    le_trans (hs_mul_left ((X (w t).1)ᴴ) (cN_adjoint (hcontr (w t).1)) (X (w t).2)) (hhs (w t).2)
  set L : List (Matrix (Fin q) (Fin q) ℂ) := List.ofFn (fun t : Fin n => fac X (w t)) with hL
  have hlen : L.length = n := by rw [hL, List.length_ofFn]
  have hv : i.val < L.length := by rw [hlen]; exact i.isLt
  have hsplit := trace_split L i.val hv
  have hget : L[i.val] = fac X (w i) := by
    simp only [hL, List.getElem_ofFn]
  set R : List (Matrix (Fin q) (Fin q) ℂ) := L.drop (i.val + 1) ++ L.take i.val with hR
  have hRlen : R.length = n - 1 := by
    rw [hR, List.length_append, List.length_drop, List.length_take, hlen]
    omega
  have hRne : R ≠ [] := by
    intro he
    rw [he, List.length_nil] at hRlen
    omega
  have hRmem : ∀ M ∈ R, M ∈ L := by
    intro M hM
    rw [hR, List.mem_append] at hM
    cases hM with
    | inl h => exact List.mem_of_mem_drop h
    | inr h => exact List.mem_of_mem_take h
  have hRL : ∀ M ∈ L, ∃ t : Fin n, M = fac X (w t) := by
    intro M hM
    rw [hL, List.mem_ofFn] at hM
    obtain ⟨t, ht⟩ := hM
    exact ⟨t, ht.symm⟩
  have hRΛ : hsN R.prod ≤ Λ :=
    hs_list_prod_le R Λ hRne
      (fun M hM => by obtain ⟨t, ht⟩ := hRL M (hRmem M hM); rw [ht]; exact hcF t)
      (fun M hM => by obtain ⟨t, ht⟩ := hRL M (hRmem M hM); rw [ht]; exact hΛF t)
  have hword : (wordProd X w).trace = ((fac X (w i)) * R.prod).trace := by
    unfold wordProd
    rw [← hL, hsplit, hget]
  rw [hword]
  refine le_trans (cs_tr (fac X (w i)) R.prod) ?_
  have hη0 : 0 ≤ η := le_trans (hs_nonneg (fac X (w i))) (hcross (w i).1 (w i).2 hne)
  exact mul_le_mul (hcross (w i).1 (w i).2 hne) hRΛ (hs_nonneg R.prod) hη0

theorem boundB {p q k n : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (η Λ : ℝ)
    (hcontr : ∀ a : Fin k, cN (X a)) (hhs : ∀ a : Fin k, hsN (X a) ≤ Λ)
    (hcross : ∀ a b : Fin k, a ≠ b → hsN (X a * (X b)ᴴ) ≤ η)
    (c : Fin n → Fin k) (i i' : Fin n) (hadj : i.val + 1 = i'.val) (hne : c i ≠ c i') :
    ‖(wordProd X (fun t => (c t, c t))).trace‖ ≤ η * Λ := by
  set w : Fin n → Fin k × Fin k := fun t => (c t, c t) with hw
  have hcF : ∀ t : Fin n, cN (fac X (w t)) := fun t =>
    cN_mul (cN_adjoint (hcontr (c t))) (hcontr (c t))
  set L : List (Matrix (Fin q) (Fin q) ℂ) := List.ofFn (fun t : Fin n => fac X (w t)) with hL
  have hlen : L.length = n := by rw [hL, List.length_ofFn]
  have hv : i.val < L.length := by rw [hlen]; exact i.isLt
  have hsplit := trace_split L i.val hv
  have hget : L[i.val] = fac X (w i) := by
    simp only [hL, List.getElem_ofFn]
  have hip1 : i.val + 1 < L.length := by
    rw [hlen]
    have := i'.isLt
    omega
  have hdrop1 : L.drop (i.val + 1) = L[i.val + 1] :: L.drop (i.val + 2) :=
    List.drop_eq_getElem_cons hip1
  have hfin : (⟨i.val + 1, by have := i'.isLt; omega⟩ : Fin n) = i' := Fin.ext hadj
  have hget2 : L[i.val + 1] = fac X (w i') := by
    simp only [hL, List.getElem_ofFn]
    rw [hfin]
  set R : List (Matrix (Fin q) (Fin q) ℂ) := L.drop (i.val + 1) ++ L.take i.val with hR
  set T : List (Matrix (Fin q) (Fin q) ℂ) := L.drop (i.val + 2) ++ L.take i.val with hT
  have hRprod : R.prod = fac X (w i') * T.prod := by
    have hcons : (L[i.val + 1] :: L.drop (i.val + 2)) ++ L.take i.val
        = L[i.val + 1] :: (L.drop (i.val + 2) ++ L.take i.val) :=
      List.cons_append
    have hcalc : (L.drop (i.val + 1) ++ L.take i.val).prod
        = fac X (w i') * T.prod :=
      calc (L.drop (i.val + 1) ++ L.take i.val).prod
          = ((L[i.val + 1] :: L.drop (i.val + 2)) ++ L.take i.val).prod :=
            congrArg (fun Z => (Z ++ L.take i.val).prod) hdrop1
        _ = (L[i.val + 1] :: (L.drop (i.val + 2) ++ L.take i.val)).prod :=
            congrArg List.prod hcons
        _ = fac X (w i') * ((L.drop (i.val + 2) ++ L.take i.val)).prod := by
            rw [hget2]
            exact List.prod_cons
        _ = fac X (w i') * T.prod :=
            congrArg (fun Z => fac X (w i') * Z) (congrArg List.prod hT.symm)
    rw [hR]
    exact hcalc
  have hTmem : ∀ M ∈ T, M ∈ L := by
    intro M hM
    rw [hT, List.mem_append] at hM
    cases hM with
    | inl h => exact List.mem_of_mem_drop h
    | inr h => exact List.mem_of_mem_take h
  have hRL : ∀ M ∈ L, ∃ t : Fin n, M = fac X (w t) := by
    intro M hM
    rw [hL, List.mem_ofFn] at hM
    obtain ⟨t, ht⟩ := hM
    exact ⟨t, ht.symm⟩
  have hTcN : ∀ M ∈ T, cN M := fun M hM => by
    obtain ⟨t, ht⟩ := hRL M (hTmem M hM)
    rw [ht]
    exact hcF t
  have hword : (wordProd X w).trace
      = ((X (c i) * (X (c i'))ᴴ) * ((X (c i')) * T.prod * (X (c i))ᴴ)).trace := by
    unfold wordProd
    rw [← hL, hsplit, hget, hR, hRprod]
    exact trace_regroup ((X (c i))ᴴ) ((X (c i'))ᴴ) (X (c i)) (X (c i')) T.prod
  have hM' : hsN (X (c i) * (X (c i'))ᴴ) ≤ η := hcross (c i) (c i') hne
  have hR'' : hsN ((X (c i')) * T.prod * (X (c i))ᴴ) ≤ Λ := by
    have e1 : (X (c i')) * T.prod * (X (c i))ᴴ
        = (X (c i')) * (T.prod * (X (c i))ᴴ) :=
      Matrix.mul_assoc (X (c i')) T.prod ((X (c i))ᴴ)
    refine le_trans (le_of_eq (congrArg hsN e1)) ?_
    refine le_trans (hs_mul_left (X (c i')) (hcontr (c i')) (T.prod * (X (c i))ᴴ)) ?_
    refine le_trans (hs_list_le T ((X (c i))ᴴ) hTcN) ?_
    rw [hs_conjTranspose]
    exact hhs (c i)
  rw [hw, hword]
  refine le_trans (cs_tr (X (c i) * (X (c i'))ᴴ)
      ((X (c i')) * T.prod * (X (c i))ᴴ)) ?_
  have hη0 : 0 ≤ η := le_trans (hs_nonneg (X (c i) * (X (c i'))ᴴ)) hM'
  exact mul_le_mul hM' hR'' (hs_nonneg _) hη0


-- part 4: counting and assembly

abbrev Good (k n : ℕ) (w : Fin n → Fin k × Fin k) : Prop := ∃ a : Fin k, w = fun _ => (a, a)

theorem sum_good {k n : ℕ} (hn : 0 < n) {M : Type} [AddCommMonoid M]
    (f : (Fin n → Fin k × Fin k) → M) :
    ∑ w ∈ Finset.univ.filter (Good k n), f w = ∑ a : Fin k, f (fun _ => (a, a)) := by
  symm
  refine Finset.sum_bij (fun (a : Fin k) (_ : a ∈ Finset.univ) => (fun _ : Fin n => (a, a))) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, rfl⟩
  · intro a₁ _ a₂ _ h
    have h0 := congrFun h ⟨0, hn⟩
    exact (Prod.ext_iff.mp h0).1
  · intro w hw
    have hw' : Good k n w := by simpa using hw
    obtain ⟨a, ha⟩ := hw'
    exact ⟨a, Finset.mem_univ a, ha.symm⟩
  · intro a ha
    rfl

theorem wordProd_const {p q k n : ℕ} (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (a : Fin k) :
    wordProd X (fun _ : Fin n => (a, a)) = ((X a)ᴴ * X a) ^ n := by
  unfold wordProd
  show (List.ofFn (fun i : Fin n => fac X ((fun _ : Fin n => (a, a)) i))).prod = ((X a)ᴴ * X a) ^ n
  have h1 : (fun i : Fin n => fac X ((fun _ : Fin n => (a, a)) i))
      = (fun _ : Fin n => (X a)ᴴ * X a) := by
    funext i
    rfl
  rw [h1, List.ofFn_const, List.prod_replicate]

theorem const_of_linear {k n : ℕ} (c : Fin n → Fin k) (hn : 0 < n)
    (h : ∀ (m : ℕ) (hm : m + 1 < n), c ⟨m, Nat.lt_of_succ_lt hm⟩ = c ⟨m + 1, hm⟩) :
    ∀ i : Fin n, c i = c ⟨0, hn⟩ := by
  have hi : ∀ (m : ℕ) (hm : m < n), c ⟨m, hm⟩ = c ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero =>
        intro hm
        rfl
    | succ m ih =>
        intro hm
        rw [(h m hm).symm]
        exact ih (Nat.lt_of_succ_lt hm)
  intro i
  exact hi i.val i.isLt

theorem main :
∀ (p q k n : ℕ) (X : Fin k → Matrix (Fin p) (Fin q) ℂ) (η Λ : ℝ), 2 ≤ n →
  let Contr : Matrix (Fin p) (Fin q) ℂ → Prop := fun T =>
    ∀ z : Fin q → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  let hsq : Matrix (Fin q) (Fin q) ℂ → ℝ := fun T => Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)
  let hsp : Matrix (Fin p) (Fin p) ℂ → ℝ := fun T => Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)
  let hs : Matrix (Fin p) (Fin q) ℂ → ℝ := fun T => Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)
  (∀ a, Contr (X a)) →
  (∀ a b, a ≠ b → hsq ((X a)ᴴ * X b) ≤ η ∧ hsp (X a * (X b)ᴴ) ≤ η) → (∀ a, hs (X a) ≤ Λ) →
  ‖(((∑ a, X a)ᴴ * ∑ a, X a) ^ n).trace - ∑ a, (((X a)ᴴ * X a) ^ n).trace‖ ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ := by
  intro p q k n X η Λ hn Contr hsq hsp hs hContr hCross hHS
  have hcontr' : ∀ a : Fin k, cN (X a) := fun a => hContr a
  have hhs' : ∀ a : Fin k, hsN (X a) ≤ Λ := fun a => hHS a
  have hcross1 : ∀ a b : Fin k, a ≠ b → hsN ((X a)ᴴ * X b) ≤ η := fun a b hab => (hCross a b hab).1
  have hcross2 : ∀ a b : Fin k, a ≠ b → hsN (X a * (X b)ᴴ) ≤ η := fun a b hab => (hCross a b hab).2
  have wordBound : ∀ w : Fin n → Fin k × Fin k, ¬ Good k n w → ‖(wordProd X w).trace‖ ≤ η * Λ := by
    intro w hng
    by_cases hA : ∃ i : Fin n, (w i).1 ≠ (w i).2
    · obtain ⟨i, hi⟩ := hA
      exact boundA X η Λ hcontr' hhs' hcross1 w i hi hn
    · have hall : ∀ i : Fin n, (w i).1 = (w i).2 := by
        intro i
        by_contra hc
        exact hA ⟨i, hc⟩
      have hex : ∃ i i' : Fin n, i.val + 1 = i'.val ∧ (w i).1 ≠ (w i').1 := by
        by_contra h2
        have h2' : ∀ i i' : Fin n, i.val + 1 = i'.val → (w i).1 = (w i').1 := by
          intro i i' hij
          by_contra hc
          exact h2 ⟨i, i', hij, hc⟩
        have hconst : ∀ t : Fin n, (w t).1 = (w ⟨0, by omega⟩).1 :=
          const_of_linear (fun t => (w t).1) (by omega)
            (fun (m : ℕ) (hm : m + 1 < n) => h2' ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ rfl)
        apply hng
        refine ⟨(w ⟨0, by omega⟩).1, ?_⟩
        funext t
        calc w t = ((w t).1, (w t).2) := rfl
          _ = ((w ⟨0, by omega⟩).1, (w ⟨0, by omega⟩).1) := by
              rw [hconst t, (hall t).symm, hconst t]
      obtain ⟨i, i', hadj, hne⟩ := hex
      have hweq : w = fun t => ((w t).1, (w t).1) := by
        funext t
        calc w t = ((w t).1, (w t).2) := rfl
          _ = ((w t).1, (w t).1) := by rw [(hall t).symm]
      rw [hweq]
      exact boundB X η Λ hcontr' hhs' hcross2 (fun t => (w t).1) i i' hadj hne
  have htr : (((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) ^ n).trace
      = ∑ w : Fin n → Fin k × Fin k, (wordProd X w).trace := by
    rw [expansion X n, Matrix.trace_sum]
  have hdiag : (∑ w ∈ Finset.univ.filter (Good k n), (wordProd X w).trace)
      = ∑ a : Fin k, (((X a)ᴴ * X a) ^ n).trace := by
    rw [sum_good (by omega : 0 < n) (fun w => (wordProd X w).trace)]
    congr 1
    funext a
    exact congrArg (fun Z => Z.trace) (wordProd_const X a)
  have hsum : (∑ w : Fin n → Fin k × Fin k, (wordProd X w).trace)
      = (∑ w ∈ Finset.univ.filter (Good k n), (wordProd X w).trace)
        + ∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (wordProd X w).trace :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (Good k n) (fun w => (wordProd X w).trace)).symm
  have hdiff : (((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) ^ n).trace
        - ∑ a : Fin k, (((X a)ᴴ * X a) ^ n).trace
      = ∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (wordProd X w).trace := by
    rw [htr, hsum, hdiag]
    abel
  rw [hdiff]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun w hw => wordBound w (by simpa using hw)) ?_
  have hcount : (∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (η * Λ : ℝ))
      = ((k : ℝ) ^ (2 * n) - k) * η * Λ := by
    have hconst : (∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (η * Λ : ℝ))
        = ((Finset.univ.filter (fun w => ¬ Good k n w)).card : ℝ) * (η * Λ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hs1 : ((Finset.univ.filter (fun w => ¬ Good k n w)).card : ℝ)
        = ∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hs1]
    have hsplit1 : (∑ w ∈ Finset.univ.filter (Good k n), (1:ℝ))
        + ∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (1:ℝ)
        = ∑ w : Fin n → Fin k × Fin k, (1:ℝ) :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (Good k n) (fun w : Fin n → Fin k × Fin k => (1:ℝ))
    have htotal : (∑ w : Fin n → Fin k × Fin k, (1:ℝ)) = (((k * k : ℕ) ^ n : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hgood : (∑ w ∈ Finset.univ.filter (Good k n), (1:ℝ)) = k := by
      rw [sum_good (by omega : 0 < n) (fun w : Fin n → Fin k × Fin k => (1:ℝ))]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [htotal, hgood] at hsplit1
    have h2 : (∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (1:ℝ))
        = (k : ℝ) ^ (2 * n) - k := by
      have hre : (k : ℝ) + (∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w),
          (1:ℝ)) = (((k * k : ℕ) ^ n : ℕ) : ℝ) := hsplit1
      have hre2 : (∑ w ∈ Finset.univ.filter (fun w => ¬ Good k n w), (1:ℝ))
          = (((k * k : ℕ) ^ n : ℕ) : ℝ) - k := by linarith
      have hpow : (((k * k : ℕ) ^ n : ℕ) : ℝ) = (k : ℝ) ^ (2 * n) := by
        rw [Nat.cast_pow, Nat.cast_mul]
        have hsq : ((k : ℝ) * k) = (k : ℝ) ^ 2 := by ring
        rw [hsq, ← pow_mul]
      rw [hre2, hpow]
    rw [h2, mul_assoc]
  rw [hcount]


end SphereLib.Internal.Region.RegionMomentDecoupling
