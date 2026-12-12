import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
open Matrix

/-! leaf ECTEL2_whole of blueprint ECTEL2 -/

namespace SphereLib.Internal.Interval.ContractionTraceTelescoping.ContractiveTraceTelescoping

def contr {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re

theorem contr_one (m : ℕ) : contr (1 : Matrix (Fin m) (Fin m) ℂ) := by
  intro z
  rw [Matrix.one_mulVec]

theorem contr_mul {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : contr X) (hY : contr Y) : contr (X * Y) := by
  intro z
  rw [← Matrix.mulVec_mulVec]
  exact le_trans (hX (Y *ᵥ z)) (hY z)

theorem contr_prod {m : ℕ} :
    ∀ (ℓ : List (Matrix (Fin m) (Fin m) ℂ)), (∀ S ∈ ℓ, contr S) → contr ℓ.prod
  | [], _ => by
      intro z
      simp
  | S :: ℓ, h => by
      have hsplit := List.forall_mem_cons.mp h
      have hS : contr S := hsplit.1
      have hℓ : ∀ T ∈ ℓ, contr T := hsplit.2
      intro z
      have hprod : contr (S * ℓ.prod) := contr_mul hS (contr_prod ℓ hℓ)
      simpa [List.prod_cons] using hprod z

theorem contr_map_fst {m : ℕ}
    (ps : List (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ))
    (h : ∀ q ∈ ps, contr q.1) : contr (ps.map Prod.fst).prod := by
  apply contr_prod
  intro S hS
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hS
  rw [← he]
  exact h q hq

theorem contr_map_snd {m : ℕ}
    (ps : List (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ))
    (h : ∀ q ∈ ps, contr q.2) : contr (ps.map Prod.snd).prod := by
  apply contr_prod
  intro S hS
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hS
  rw [← he]
  exact h q hq

theorem trace_cyc3 {m : ℕ} (X Y T : Matrix (Fin m) (Fin m) ℂ) :
    ((X * Y) * T).trace = ((Y * T) * X).trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]

theorem trace_cyc3a {m : ℕ} (X Y T : Matrix (Fin m) (Fin m) ℂ) :
    ((X * Y) * T).trace = (Y * (T * X)).trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.trace_mul_comm]

theorem ectel_pairs (m : ℕ) (Q : ℝ) :
    ∀ (ps : List (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ))
      (T : Matrix (Fin m) (Fin m) ℂ),
      (∀ q ∈ ps, contr q.1) → (∀ q ∈ ps, contr q.2) →
      (∀ q ∈ ps, ∀ S : Matrix (Fin m) (Fin m) ℂ, contr S → ‖(S * (q.1 - q.2)).trace‖ ≤ Q) →
      contr T →
      ‖(((ps.map Prod.fst).prod - (ps.map Prod.snd).prod) * T).trace‖ ≤ (ps.length : ℝ) * Q := by
  intro ps
  induction ps with
  | nil =>
      intro T h1 h2 h3 hT
      simp
  | cons p ps ih =>
      intro T h1 h2 h3 hT
      have hmem : p ∈ p :: ps := List.mem_cons.mpr (Or.inl rfl)
      have hp1 : contr p.1 := (List.forall_mem_cons.mp h1).1
      have hp2 : contr p.2 := (List.forall_mem_cons.mp h2).1
      have h1' : ∀ q ∈ ps, contr q.1 := (List.forall_mem_cons.mp h1).2
      have h2' : ∀ q ∈ ps, contr q.2 := (List.forall_mem_cons.mp h2).2
      have h3' : ∀ q ∈ ps, ∀ S : Matrix (Fin m) (Fin m) ℂ, contr S →
          ‖(S * (q.1 - q.2)).trace‖ ≤ Q := (List.forall_mem_cons.mp h3).2
      have hmapf : ((p :: ps).map Prod.fst).prod = p.1 * (ps.map Prod.fst).prod := by
        simp [List.map_cons, List.prod_cons]
      have hmaps : ((p :: ps).map Prod.snd).prod = p.2 * (ps.map Prod.snd).prod := by
        simp [List.map_cons, List.prod_cons]
      have hdec : (((p :: ps).map Prod.fst).prod - ((p :: ps).map Prod.snd).prod) * T =
          (p.1 * ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod)) * T +
            ((p.1 - p.2) * (ps.map Prod.snd).prod) * T := by
        rw [hmapf, hmaps]
        noncomm_ring
      rw [hdec, Matrix.trace_add]
      have h1t : ((p.1 * ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod)) * T).trace =
          (((ps.map Prod.fst).prod - (ps.map Prod.snd).prod) * (T * p.1)).trace :=
        trace_cyc3a p.1 ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod) T
      have h2t : (((p.1 - p.2) * (ps.map Prod.snd).prod) * T).trace =
          (((ps.map Prod.snd).prod * T) * (p.1 - p.2)).trace :=
        trace_cyc3 (p.1 - p.2) (ps.map Prod.snd).prod T
      have hTA : contr (T * p.1) := contr_mul hT hp1
      have hPS : contr ((ps.map Prod.snd).prod * T) := contr_mul (contr_map_snd ps h2') hT
      have hb1 : ‖((p.1 * ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod)) * T).trace‖
          ≤ (ps.length : ℝ) * Q := by
        rw [h1t]
        exact ih (T * p.1) h1' h2' h3' hTA
      have hb2 : ‖(((p.1 - p.2) * (ps.map Prod.snd).prod) * T).trace‖ ≤ Q := by
        rw [h2t]
        exact h3 p hmem ((ps.map Prod.snd).prod * T) hPS
      have htri := norm_add_le
        ((p.1 * ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod)) * T).trace
        (((p.1 - p.2) * (ps.map Prod.snd).prod) * T).trace
      have hall : ‖((p.1 * ((ps.map Prod.fst).prod - (ps.map Prod.snd).prod)) * T).trace‖ +
          ‖(((p.1 - p.2) * (ps.map Prod.snd).prod) * T).trace‖ ≤ ((p :: ps).length : ℝ) * Q := by
        rw [List.length_cons]
        push_cast
        linarith
      exact le_trans htri hall

theorem main : ∀ (m k : ℕ) (Q : ℝ) (A B : Fin k → Matrix (Fin m) (Fin m) ℂ),
  let Contr : Matrix (Fin m) (Fin m) ℂ → Prop := fun T =>
    ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  (∀ j, Contr (A j)) → (∀ j, Contr (B j)) →
  (∀ j, ∀ T : Matrix (Fin m) (Fin m) ℂ, Contr T → ‖(T * (A j - B j)).trace‖ ≤ Q) →
  ‖(List.ofFn A).prod.trace - (List.ofFn B).prod.trace‖ ≤ k * Q := by
  intro m k Q A B Contr hA hB hD
  set ps : List (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ) :=
    List.ofFn (fun i : Fin k => (A i, B i)) with hps
  have h1ps : ∀ q ∈ ps, contr q.1 := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hq
    rw [← hi]
    exact hA i
  have h2ps : ∀ q ∈ ps, contr q.2 := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hq
    rw [← hi]
    exact hB i
  have h3ps : ∀ q ∈ ps, ∀ S : Matrix (Fin m) (Fin m) ℂ, contr S →
      ‖(S * (q.1 - q.2)).trace‖ ≤ Q := by
    intro q hq S hS
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hq
    rw [← hi]
    exact hD i S hS
  have hkey : ‖(((ps.map Prod.fst).prod - (ps.map Prod.snd).prod) *
      (1 : Matrix (Fin m) (Fin m) ℂ)).trace‖ ≤ (ps.length : ℝ) * Q :=
    ectel_pairs m Q ps 1 h1ps h2ps h3ps (contr_one m)
  have hmapf : (ps.map Prod.fst).prod = (List.ofFn A).prod := by
    rw [hps, List.map_ofFn]
    rfl
  have hmaps : (ps.map Prod.snd).prod = (List.ofFn B).prod := by
    rw [hps, List.map_ofFn]
    rfl
  have hlen : (ps.length : ℝ) = k := by
    rw [hps]
    simp
  rw [hmapf, hmaps, hlen] at hkey
  simpa [Matrix.mul_one, Matrix.trace_sub] using hkey


end SphereLib.Internal.Interval.ContractionTraceTelescoping.ContractiveTraceTelescoping
