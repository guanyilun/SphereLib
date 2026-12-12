import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.MomentsToCount
open Matrix

/-! leaf COUNTADAPT_whole of blueprint COUNTADAPT -/

namespace SphereLib.Internal.Region.AdaptiveMomentCountLaw.MomentCountConvergenceTransfer

noncomputable def caPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.C 1
  | k + 2 => caPoly (k + 1) - Polynomial.X * caPoly k

theorem caPoly_eval (k : ℕ) (t : ℝ) : (caPoly k).eval (t * (1 - t)) = t ^ k + (1 - t) ^ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [caPoly]; ring
    · simp [caPoly]
    · have ih1 : (caPoly (k + 1)).eval (t * (1 - t)) = t ^ (k + 1) + (1 - t) ^ (k + 1) := ih (k + 1) (by omega)
      have ih2 : (caPoly k).eval (t * (1 - t)) = t ^ k + (1 - t) ^ k := ih k (by omega)
      have h2 : (caPoly (k + 1 + 1)).eval (t * (1 - t))
          = (caPoly (k + 1)).eval (t * (1 - t)) - (t * (1 - t)) * (caPoly k).eval (t * (1 - t)) := by
        have e : k + 1 + 1 = k + 2 := by omega
        conv_lhs => rw [e]
        simp only [caPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [h2, ih1, ih2]
      simp only [pow_add, pow_one]
      ring

theorem caPair (k : ℕ) (t : ℝ) :
    t ^ (k + 1) * (1 - t) + (1 - t) ^ (k + 1) * t = (t * (1 - t)) * (t ^ k + (1 - t) ^ k) := by
  simp only [pow_succ']
  ring

noncomputable def caLamD {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (L : ℕ) : Fin (N L + N L) → ℝ :=
  fun i => Sum.elim (lam L) (fun j => 1 - lam L j) (finSumFinEquiv.symm i)

theorem caSumSplit {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (L : ℕ) (f : ℝ → ℝ) :
    (∑ i : Fin (N L + N L), f (caLamD lam L i)) = ∑ i : Fin (N L), (f (lam L i) + f (1 - lam L i)) := by
  rw [← Equiv.sum_comp (M := ℝ) (finSumFinEquiv (m := N L) (n := N L))
        (fun y : Fin (N L + N L) => f (caLamD lam L y)),
      Fintype.sum_sum_type]
  simp only [caLamD, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  exact Finset.sum_add_distrib.symm

theorem caDouble {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (L : ℕ) (k : ℕ) :
    (∑ i : Fin (N L + N L), caLamD lam L i ^ (k + 1) * (1 - caLamD lam L i))
      = ∑ i : Fin (N L), (lam L i * (1 - lam L i)) * (caPoly k).eval (lam L i * (1 - lam L i)) := by
  have h := caSumSplit lam L (fun x => x ^ (k + 1) * (1 - x))
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h1 : (lam L i) ^ (k + 1) * (1 - lam L i) + (1 - lam L i) ^ (k + 1) * (1 - (1 - lam L i))
      = (lam L i * (1 - lam L i)) * ((lam L i) ^ k + (1 - lam L i) ^ k) := by
    rw [sub_sub_cancel, caPair]
  rw [h1, caPoly_eval]

theorem caMulPow (x : ℝ) (c : ℝ) (j : ℕ) : x * (c * x ^ j) = c * x ^ (j + 1) := by
  have e : x ^ (j + 1) = x * x ^ j := pow_succ' x j
  rw [e]
  ring

theorem caExpand {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (L : ℕ) (k : ℕ) :
    (∑ i : Fin (N L), (lam L i * (1 - lam L i)) * (caPoly k).eval (lam L i * (1 - lam L i)))
      = ∑ j ∈ (caPoly k).support, (caPoly k).coeff j *
          (∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) := by
  have heval : ∀ x : ℝ, (caPoly k).eval x = ∑ j ∈ (caPoly k).support, (caPoly k).coeff j * x ^ j := by
    intro x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hterm : ∀ (i : Fin (N L)),
      (lam L i * (1 - lam L i)) * (caPoly k).eval (lam L i * (1 - lam L i))
        = ∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (lam L i * (1 - lam L i)) ^ (j + 1) := by
    intro i
    rw [heval, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact caMulPow (lam L i * (1 - lam L i)) ((caPoly k).coeff j) j
  calc (∑ i : Fin (N L), (lam L i * (1 - lam L i)) * (caPoly k).eval (lam L i * (1 - lam L i)))
      = ∑ i : Fin (N L), ∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (lam L i * (1 - lam L i)) ^ (j + 1) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ j ∈ (caPoly k).support, ∑ i : Fin (N L), (caPoly k).coeff j * (lam L i * (1 - lam L i)) ^ (j + 1) :=
        Finset.sum_comm
    _ = ∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) :=
        Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])

theorem caPolyInt (p : Polynomial ℝ) :
    (∑ j ∈ p.support, p.coeff j * (∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j))
      = ∫ t in (0:ℝ)..1, p.eval (t * (1 - t)) := by
  have heval : ∀ x : ℝ, p.eval x = ∑ j ∈ p.support, p.coeff j * x ^ j := by
    intro x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [heval]
  have h : ∫ t in (0:ℝ)..1, ∑ j ∈ p.support, p.coeff j * (t * (1 - t)) ^ j
      = ∑ j ∈ p.support, ∫ t in (0:ℝ)..1, p.coeff j * (t * (1 - t)) ^ j := by
    refine intervalIntegral.integral_finsetSum (fun j hj => ?_)
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact (intervalIntegral.integral_const_mul ((p.coeff j)) (fun t : ℝ => (t * (1 - t)) ^ j)).symm

theorem caIntPow (k : ℕ) : (∫ t in (0:ℝ)..1, t ^ k) = 1 / (k + 1) := by
  rw [integral_pow]
  have h1 : (1:ℝ) ^ (k + 1) = 1 := one_pow _
  have h2 : (0:ℝ) ^ (k + 1) = 0 := zero_pow (by omega)
  rw [h1, h2, sub_zero]

theorem caConst (k : ℕ) :
    (∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j)) = 2 / (k + 1) := by
  rw [caPolyInt]
  simp only [caPoly_eval]
  have hadd : ∫ t in (0:ℝ)..1, (t ^ k + (1 - t) ^ k)
      = (∫ t in (0:ℝ)..1, t ^ k) + (∫ t in (0:ℝ)..1, (1 - t) ^ k) := by
    refine intervalIntegral.integral_add ?_ ?_
    · exact Continuous.intervalIntegrable (by fun_prop) 0 1
    · exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hsub : (∫ t in (0:ℝ)..1, (1 - t) ^ k) = ∫ x in (0:ℝ)..1, x ^ k := by
    have e : (∫ x in (0:ℝ)..1, (1 - x) ^ k) = ∫ x in (1 - 1)..(1 - 0), x ^ k :=
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) 1
    simpa using e
  rw [hadd, hsub, caIntPow]
  rw [← add_div]
  norm_num

theorem caTendstoSum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (y : ι → ℝ) :
    (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (y i))) →
      Filter.Tendsto (fun L : ℕ => ∑ i ∈ s, f i L) Filter.atTop (nhds (∑ i ∈ s, y i)) := by
  classical
  induction s using Finset.induction with
  | empty => intro _; simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact Filter.Tendsto.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem caMoment {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ)
    (hmom : ∀ j : ℕ, Filter.Tendsto
      (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
      (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)))
    (k : ℕ) :
    Filter.Tendsto
      (fun L : ℕ => (∑ i : Fin (N L + N L), caLamD lam L i ^ (k + 1) * (1 - caLamD lam L i)) / (L * Real.log L))
      Filter.atTop (nhds (2 * C / (k + 1))) := by
  have h1 : ∀ L : ℕ, (∑ i : Fin (N L + N L), caLamD lam L i ^ (k + 1) * (1 - caLamD lam L i))
      = ∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) := by
    intro L
    rw [caDouble, caExpand]
  have hseq : (fun L : ℕ => (∑ i : Fin (N L + N L), caLamD lam L i ^ (k + 1) * (1 - caLamD lam L i)) / (L * Real.log L))
      = (fun L : ℕ => ∑ j ∈ (caPoly k).support, (caPoly k).coeff j *
          ((∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L))) := by
    funext L
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_div]
  have hconst : (∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (C * ∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j))
      = 2 * C / (k + 1) := by
    have hterm : ∀ j ∈ (caPoly k).support,
        (caPoly k).coeff j * (C * ∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j)
          = C * ((caPoly k).coeff j * (∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j)) := by
      intro j _; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, caConst]
    rw [mul_div, mul_comm C 2]
  have key : Filter.Tendsto
      (fun L : ℕ => ∑ j ∈ (caPoly k).support, (caPoly k).coeff j *
          ((∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)))
      Filter.atTop (nhds (∑ j ∈ (caPoly k).support, (caPoly k).coeff j * (C * ∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j))) :=
    caTendstoSum (caPoly k).support
      (fun j L => (caPoly k).coeff j * ((∑ i : Fin (N L), (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)))
      (fun j => (caPoly k).coeff j * (C * ∫ t in (0:ℝ)..1, (t * (1 - t)) ^ j))
      (fun j _ => Filter.Tendsto.const_mul ((caPoly k).coeff j) (hmom j))
  rw [hconst] at key
  rw [hseq]
  exact key

theorem caLamD_bound {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (hbound : ∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1)
    (L : ℕ) (i : Fin (N L + N L)) : 0 ≤ caLamD lam L i ∧ caLamD lam L i ≤ 1 := by
  have h : ∀ x : Fin (N L) ⊕ Fin (N L),
      0 ≤ Sum.elim (lam L) (fun j => 1 - lam L j) x ∧ Sum.elim (lam L) (fun j => 1 - lam L j) x ≤ 1 := by
    intro x
    rcases x with j | j
    · exact hbound L j
    · have h2 := hbound L j
      simp only [Sum.elim_inr]
      constructor <;> linarith
  exact h (finSumFinEquiv.symm i)

theorem caCard {N : ℕ → ℕ} (lam : (L : ℕ) → Fin (N L) → ℝ) (ε : ℝ) (hε : ε < 1 / 2) (L : ℕ) :
    ((Finset.univ.filter (fun i : Fin (N L + N L) => ε < caLamD lam L i ∧ caLamD lam L i < 1 - ε)).card : ℝ)
      = 2 * ((Finset.univ.filter (fun i : Fin (N L) => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) := by
  have hiff : ∀ t : ℝ, (ε < 1 - t ∧ 1 - t < 1 - ε) ↔ (ε < t ∧ t < 1 - ε) := by
    intro t
    constructor <;> intro h <;> constructor <;> linarith
  have hb2 : ((Finset.univ.filter (fun i : Fin (N L + N L) => ε < caLamD lam L i ∧ caLamD lam L i < 1 - ε)).card : ℝ)
      = ∑ i : Fin (N L + N L), (if ε < caLamD lam L i ∧ caLamD lam L i < 1 - ε then (1:ℝ) else 0) :=
    (Finset.sum_boole (fun i => ε < caLamD lam L i ∧ caLamD lam L i < 1 - ε) Finset.univ).symm
  have hb1 : ((Finset.univ.filter (fun i : Fin (N L) => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ)
      = ∑ i : Fin (N L), (if ε < lam L i ∧ lam L i < 1 - ε then (1:ℝ) else 0) :=
    (Finset.sum_boole (fun i => ε < lam L i ∧ lam L i < 1 - ε) Finset.univ).symm
  have hsplit : (∑ i : Fin (N L + N L), (if ε < caLamD lam L i ∧ caLamD lam L i < 1 - ε then (1:ℝ) else 0))
      = ∑ i : Fin (N L), ((if ε < lam L i ∧ lam L i < 1 - ε then (1:ℝ) else 0)
          + (if ε < 1 - lam L i ∧ 1 - lam L i < 1 - ε then (1:ℝ) else 0)) :=
    caSumSplit lam L (fun x => if ε < x ∧ x < 1 - ε then (1:ℝ) else 0)
  rw [hb2, hb1, hsplit]
  have hper : ∀ i : Fin (N L),
      (if ε < 1 - lam L i ∧ 1 - lam L i < 1 - ε then (1:ℝ) else 0) = (if ε < lam L i ∧ lam L i < 1 - ε then 1 else 0) := by
    intro i
    simp only [hiff]
  have h2 : ∀ i : Fin (N L),
      (if ε < lam L i ∧ lam L i < 1 - ε then (1:ℝ) else 0) + (if ε < 1 - lam L i ∧ 1 - lam L i < 1 - ε then 1 else 0)
        = 2 * (if ε < lam L i ∧ lam L i < 1 - ε then 1 else 0) := by
    intro i
    rw [hper, two_mul]
  rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.mul_sum]

theorem main : ∀ (N : ℕ → ℕ) (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ),
  (∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1) →
  (∀ j : ℕ, Filter.Tendsto
    (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
    (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j))) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun L : ℕ => ((Finset.univ.filter (fun i => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) / (L * Real.log L))
      Filter.atTop (nhds (2 * C * Real.log ((1 - ε) / ε))) := by
  intro N lam C hbound hmom ε hε hε'
  have hpos : ∀ᶠ L : ℕ in Filter.atTop, 0 < (L : ℝ) * Real.log L := by
    filter_upwards [Filter.eventually_gt_atTop 1] with L hL
    exact mul_pos (Nat.cast_pos.mpr (by omega : 0 < L)) (Real.log_pos (by exact_mod_cast hL))
  have hdouble : ∀ k : ℕ, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, True →
      |(∑ i, caLamD lam L i ^ (k + 1) * (1 - caLamD lam L i)) / (L * Real.log L) - 2 * C / (k + 1)| ≤ η := by
    intro k η hη
    have hk := caMoment lam C hmom k
    rw [Metric.tendsto_atTop] at hk
    obtain ⟨M, hM⟩ := hk η hη
    refine Filter.eventually_atTop.mpr ⟨M, fun L hL m _ => ?_⟩
    have h1 := hM L hL
    rw [Real.dist_eq] at h1
    exact le_of_lt h1
  have key := SphereLib.Analysis.count_of_moments
    (fun L _m => N L + N L) (fun L _m i => caLamD lam L i) (fun _ _ => True)
    (fun L : ℕ => (L : ℝ) * Real.log L) (2 * C)
    (fun L _m i => caLamD_bound lam hbound L i) hpos hdouble ε hε hε'
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (key δ hδ)
  refine ⟨M, fun L hL => ?_⟩
  have hcount := hM L hL 0 trivial
  have hcard := caCard lam ε hε' L
  rw [hcard] at hcount
  have hs : (2 * ((Finset.univ.filter (fun i : Fin (N L) => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ))
      / ((L : ℝ) * Real.log L)
      = 2 * (((Finset.univ.filter (fun i : Fin (N L) => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ)
      / ((L : ℝ) * Real.log L)) := by
    rw [mul_div]
  have ha : 2 * (2 * C) * Real.log ((1 - ε) / ε) = 2 * ((2 * C) * Real.log ((1 - ε) / ε)) := by ring
  rw [hs, ha, ← mul_sub, abs_mul, abs_two] at hcount
  rw [Real.dist_eq]
  have h2 : |((Finset.univ.filter (fun i : Fin (N L) => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ)
      / ((L : ℝ) * Real.log L) - 2 * C * Real.log ((1 - ε) / ε)| ≤ δ / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith
  exact lt_of_le_of_lt h2 (half_lt_self hδ)


end SphereLib.Internal.Region.AdaptiveMomentCountLaw.MomentCountConvergenceTransfer
