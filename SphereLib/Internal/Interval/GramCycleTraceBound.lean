import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs

/-! leaf GSCYC_whole of blueprint GSCYC -/

namespace SphereLib.Internal.Interval.GramCycleTraceBound

-- ===================== Cauchy-Schwarz for finite sums =====================

theorem gs_cs2 {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    |∑ i, x i * y i| ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
  have h1 : |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := by
    have hn : ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i * y i‖ := norm_sum_le Finset.univ (fun i => x i * y i)
    simpa only [Real.norm_eq_abs] using hn
  have h2 : ∑ i, |x i * y i| = ∑ i, |x i| * |y i| := by simp only [abs_mul]
  have h3 : ∑ i, |x i| * |y i| ≤ Real.sqrt (∑ i, |x i| ^ 2) * Real.sqrt (∑ i, |y i| ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)
  have h4 : (∑ i, |x i| ^ 2) = ∑ i, x i ^ 2 := by simp only [sq_abs]
  have h5 : (∑ i, |y i| ^ 2) = ∑ i, y i ^ 2 := by simp only [sq_abs]
  rw [h4, h5] at h3
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

theorem gs_cs2_sq {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * (∑ i, y i ^ 2) := by
  have h := gs_cs2 x y
  have hsq : (Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2)) ^ 2 =
      (∑ i, x i ^ 2) * (∑ i, y i ^ 2) := by
    rw [mul_pow, Real.sq_sqrt, Real.sq_sqrt]
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : |∑ i, x i * y i| ^ 2 ≤
      (Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  rw [hsq] at h2
  exact h2

theorem gs_cs2_pair {m k : ℕ} (X Y : Matrix (Fin m) (Fin k) ℝ) :
    |∑ a : Fin m, ∑ b : Fin k, X a b * Y a b| ≤
      Real.sqrt (∑ a, ∑ b, (X a b) ^ 2) * Real.sqrt (∑ a, ∑ b, (Y a b) ^ 2) := by
  rw [← Fintype.sum_prod_type' (fun a b => X a b * Y a b),
    ← Fintype.sum_prod_type' (fun a b => (X a b) ^ 2),
    ← Fintype.sum_prod_type' (fun a b => (Y a b) ^ 2)]
  exact gs_cs2 (fun p : Fin m × Fin k => X p.1 p.2) (fun p : Fin m × Fin k => Y p.1 p.2)

-- ===================== basic sum identities =====================

theorem gs_sum_swap {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) (u : Fin m → ℝ)
    (w : Fin k → ℝ) :
    ∑ i, u i * (∑ j, G i j * w j) = ∑ j, (∑ i, G i j * u i) * w j := by
  have h1 : ∑ i, u i * (∑ j, G i j * w j) = ∑ i, ∑ j, u i * (G i j * w j) :=
    Finset.sum_congr rfl (fun i _ => Finset.mul_sum Finset.univ (fun j => G i j * w j) (u i))
  have h2 : ∑ i, ∑ j, u i * (G i j * w j) = ∑ j, ∑ i, u i * (G i j * w j) := Finset.sum_comm
  have h3 : ∑ j, ∑ i, u i * (G i j * w j) = ∑ j, ∑ i, (G i j * u i) * w j :=
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  have h4 : ∑ j, ∑ i, (G i j * u i) * w j = ∑ j, (∑ i, G i j * u i) * w j :=
    Finset.sum_congr rfl (fun j _ => (Finset.sum_mul Finset.univ (fun i => G i j * u i) (w j)).symm)
  rw [h1, h2, h3, h4]

-- ===================== Gram identity and contractions =====================

theorem gs_dot {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  have h : v ⬝ᵥ v = ∑ i, v i * v i := by simp only [dotProduct]
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => (sq (v i)).symm)

theorem gs_gram {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ (G * G.transpose).mulVec v = ∑ j : Fin k, (G.transpose.mulVec v) j ^ 2 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, ← Matrix.mulVec_transpose G v]
  have h : dotProduct (Matrix.vecMul (G.transpose.mulVec v) G.transpose) v
      = dotProduct (G.transpose.mulVec v) (G.transpose.mulVec v) := by
    rw [← Matrix.dotProduct_mulVec]
  rw [h]
  have h2 : dotProduct (G.transpose.mulVec v) (G.transpose.mulVec v)
      = ∑ j, (G.transpose.mulVec v) j * (G.transpose.mulVec v) j := by
    simp only [dotProduct]
  rw [h2]
  exact Finset.sum_congr rfl (fun j _ => (sq ((G.transpose.mulVec v) j)).symm)

theorem gs_dual {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ)
    (h : ∀ v : Fin m → ℝ, ∑ j : Fin k, (G.transpose.mulVec v) j ^ 2 ≤ ∑ i : Fin m, v i ^ 2)
    (w : Fin k → ℝ) : ∑ i : Fin m, (G.mulVec w) i ^ 2 ≤ ∑ j : Fin k, w j ^ 2 := by
  have hU : ∀ i : Fin m, (G.mulVec w) i = ∑ j : Fin k, G i j * w j :=
    fun i => Matrix.mulVec_apply_eq_sum G w i
  have hX : ∀ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j = ∑ i : Fin m, G i j * (G.mulVec w) i := by
    intro j
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
  have hA : ∑ i : Fin m, (G.mulVec w) i ^ 2
      = ∑ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j * w j := by
    have e1 : ∑ i, (G.mulVec w) i ^ 2 = ∑ i, (G.mulVec w) i * (G.mulVec w) i :=
      Finset.sum_congr rfl (fun i _ => sq _)
    rw [e1]
    have e2 : ∑ i, (G.mulVec w) i * (G.mulVec w) i
        = ∑ i, (G.mulVec w) i * (∑ j, G i j * w j) :=
      Finset.sum_congr rfl (fun i _ => by rw [hU i])
    rw [e2, gs_sum_swap G (G.mulVec w) w]
    exact Finset.sum_congr rfl (fun j _ => by rw [hX j])
  have hCS : (∑ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j * w j) ^ 2
      ≤ (∑ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j ^ 2) * (∑ j : Fin k, w j ^ 2) :=
    gs_cs2_sq (fun j => (G.transpose.mulVec (G.mulVec w)) j) w
  have hXS : (∑ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j ^ 2)
      ≤ ∑ i : Fin m, (G.mulVec w) i ^ 2 := h (G.mulVec w)
  have hAB : (∑ i : Fin m, (G.mulVec w) i ^ 2) * (∑ i : Fin m, (G.mulVec w) i ^ 2)
      ≤ (∑ i : Fin m, (G.mulVec w) i ^ 2) * (∑ j : Fin k, w j ^ 2) := by
    have t1 : (∑ i : Fin m, (G.mulVec w) i ^ 2) * (∑ i : Fin m, (G.mulVec w) i ^ 2)
        = (∑ j : Fin k, (G.transpose.mulVec (G.mulVec w)) j * w j) ^ 2 := by
      rw [← hA, ← sq]
    rw [t1]
    refine le_trans hCS ?_
    exact mul_le_mul_of_nonneg_right hXS (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hA0 : 0 ≤ ∑ i : Fin m, (G.mulVec w) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ j : Fin k, w j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra hc
  push Not at hc
  rcases eq_or_lt_of_le hA0 with he | hl
  · linarith
  · have hcontr := mul_lt_mul_of_pos_left hc hl
    linarith

theorem gs_quad {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ)
    (h : ∀ v : Fin m → ℝ, ∑ j : Fin k, (G.transpose.mulVec v) j ^ 2 ≤ ∑ i : Fin m, v i ^ 2)
    (v : Fin m → ℝ) : ∑ i : Fin m, ((G * G.transpose).mulVec v) i ^ 2 ≤ ∑ i : Fin m, v i ^ 2 := by
  have h1 : (G * G.transpose).mulVec v = G.mulVec (G.transpose.mulVec v) :=
    (Matrix.mulVec_mulVec v G G.transpose).symm
  rw [h1]
  exact le_trans (gs_dual G h (G.transpose.mulVec v)) (h v)

theorem gs_contr {m k : ℕ} (G : Matrix (Fin m) (Fin k) ℝ)
    (h : ∀ v : Fin m → ℝ, ∑ j : Fin k, (G.transpose.mulVec v) j ^ 2 ≤ ∑ i : Fin m, v i ^ 2)
    (X : Matrix (Fin m) (Fin k) ℝ) :
    ∑ i : Fin m, ∑ j : Fin k, ((G * G.transpose) * X) i j ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin k, (X i j) ^ 2 := by
  have hstep : ∀ j : Fin k, ∑ i : Fin m, ((G * G.transpose) * X) i j ^ 2
      ≤ ∑ t : Fin m, (X t j) ^ 2 := by
    intro j
    have he : ∀ i : Fin m, ((G * G.transpose) * X) i j
        = (G * G.transpose).mulVec (fun t => X t j) i := by
      intro i
      simp only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
    calc ∑ i, ((G * G.transpose) * X) i j ^ 2
        = ∑ i, ((G * G.transpose).mulVec (fun t => X t j)) i ^ 2 :=
          Finset.sum_congr rfl (fun i _ => by rw [he i])
      _ ≤ ∑ t, (X t j) ^ 2 := gs_quad G h (fun t => X t j)
  calc ∑ i : Fin m, ∑ j : Fin k, ((G * G.transpose) * X) i j ^ 2
      = ∑ j : Fin k, ∑ i : Fin m, ((G * G.transpose) * X) i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : Fin k, ∑ t : Fin m, (X t j) ^ 2 := Finset.sum_le_sum (fun j _ => hstep j)
    _ = ∑ t : Fin m, ∑ j : Fin k, (X t j) ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin k, (X i j) ^ 2 := rfl

-- ===================== trace pairings =====================

theorem gs_trace_pair {m k : ℕ} (X Y : Matrix (Fin m) (Fin k) ℝ) :
    (X * Y.transpose).trace = ∑ a : Fin m, ∑ b : Fin k, X a b * Y a b := by
  have h : (X * Y.transpose).trace = ∑ a : Fin m, (X * Y.transpose) a a := by
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [h]
  exact Finset.sum_congr rfl (fun a _ => by simp only [Matrix.mul_apply, Matrix.transpose_apply])

-- ===================== telescoping =====================

theorem gs_tel_mat {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) :
    ∀ n : ℕ, P ^ n - Q ^ n = ∑ j ∈ Finset.range n, (P ^ j * (P - Q)) * Q ^ (n - 1 - j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : P ^ (n + 1) - Q ^ (n + 1) = P * (P ^ n - Q ^ n) + (P - Q) * Q ^ n := by
      rw [pow_succ' P, pow_succ' Q]
      noncomm_ring
    rw [h1, ih, Finset.mul_sum, Finset.sum_range_succ']
    have hA : (P - Q) * Q ^ n = P ^ 0 * (P - Q) * Q ^ (n + 1 - 1 - 0) := by
      have he : (n + 1) - 1 - 0 = n := by omega
      rw [he, pow_zero, Matrix.one_mul]
    have hB : ∑ j ∈ Finset.range n, P * ((P ^ j * (P - Q)) * Q ^ (n - 1 - j))
        = ∑ j ∈ Finset.range n, (P ^ (j + 1) * (P - Q)) * Q ^ (n + 1 - 1 - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (n + 1) - 1 - (j + 1) = n - 1 - j := by omega
      rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have hpp : P * P ^ j = P ^ (j + 1) := (pow_succ' P j).symm
      rw [hpp]
    rw [hA, hB]

theorem gs_tel {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    (P ^ n - Q ^ n).trace
      = ∑ j ∈ Finset.range n, ((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace := by
  rw [gs_tel_mat P Q n, Matrix.trace_sum]

-- ===================== per-term bound and core =====================

theorem gs_term_bound {m k : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ)
    (D G G' : Matrix (Fin m) (Fin k) ℝ)
    (hPQ : P - Q = D * G.transpose + G' * D.transpose)
    (hPc : ∀ (e : ℕ) (X : Matrix (Fin m) (Fin k) ℝ),
      ∑ i, ∑ l, ((P ^ e * X) i l) ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2)
    (hQc : ∀ (e : ℕ) (X : Matrix (Fin m) (Fin k) ℝ),
      ∑ i, ∑ l, ((Q ^ e * X) i l) ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2)
    (j r : ℕ) :
    |((P ^ j * (P - Q)) * Q ^ r).trace| ≤
      Real.sqrt (∑ i, ∑ l, (D i l) ^ 2) *
        (Real.sqrt (∑ i, ∑ l, (G i l) ^ 2) + Real.sqrt (∑ i, ∑ l, (G' i l) ^ 2)) := by
  have he : ((P ^ j * (P - Q)) * Q ^ r).trace
      = ((P ^ j * D) * G.transpose * Q ^ r).trace
        + ((P ^ j * G') * D.transpose * Q ^ r).trace := by
    rw [hPQ, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.add_mul,
      Matrix.trace_add]
  have ht1 : ((P ^ j * D) * G.transpose * Q ^ r).trace
      = ∑ a : Fin m, ∑ b : Fin k, (Q ^ r * (P ^ j * D)) a b * G a b := by
    rw [Matrix.trace_mul_cycle, gs_trace_pair]
  have ht2 : ((P ^ j * G') * D.transpose * Q ^ r).trace
      = ∑ a : Fin m, ∑ b : Fin k, (Q ^ r * (P ^ j * G')) a b * D a b := by
    rw [Matrix.trace_mul_cycle, gs_trace_pair]
  have hsD : 0 ≤ Real.sqrt (∑ i, ∑ l, (D i l) ^ 2) := Real.sqrt_nonneg _
  have hsG : 0 ≤ Real.sqrt (∑ i, ∑ l, (G i l) ^ 2) := Real.sqrt_nonneg _
  have hsG' : 0 ≤ Real.sqrt (∑ i, ∑ l, (G' i l) ^ 2) := Real.sqrt_nonneg _
  have hc1 : ∑ i, ∑ l, ((Q ^ r * (P ^ j * D)) i l) ^ 2 ≤ ∑ i, ∑ l, (D i l) ^ 2 :=
    le_trans (hQc r (P ^ j * D)) (hPc j D)
  have hc2 : ∑ i, ∑ l, ((Q ^ r * (P ^ j * G')) i l) ^ 2 ≤ ∑ i, ∑ l, (G' i l) ^ 2 :=
    le_trans (hQc r (P ^ j * G')) (hPc j G')
  have h1 : |((P ^ j * D) * G.transpose * Q ^ r).trace| ≤
      Real.sqrt (∑ i, ∑ l, (D i l) ^ 2) * Real.sqrt (∑ i, ∑ l, (G i l) ^ 2) := by
    rw [ht1]
    refine (gs_cs2_pair (Q ^ r * (P ^ j * D)) G).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc1) hsG
  have h2 : |((P ^ j * G') * D.transpose * Q ^ r).trace| ≤
      Real.sqrt (∑ i, ∑ l, (D i l) ^ 2) * Real.sqrt (∑ i, ∑ l, (G' i l) ^ 2) := by
    rw [ht2]
    refine (gs_cs2_pair (Q ^ r * (P ^ j * G')) D).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc2) hsD) ?_
    exact le_of_eq (mul_comm _ _)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add h1 h2) ?_
  exact le_of_eq (mul_add _ _ _).symm

theorem gs_pow_contract {m k : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ X : Matrix (Fin m) (Fin k) ℝ,
      ∑ i, ∑ l, (P * X) i l ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2) :
    ∀ (e : ℕ) (X : Matrix (Fin m) (Fin k) ℝ),
      ∑ i, ∑ l, ((P ^ e * X) i l) ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2 := by
  intro e
  induction e with
  | zero => intro X; rw [pow_zero, Matrix.one_mul]
  | succ e ih =>
    intro X
    have he : P ^ (e + 1) * X = P * (P ^ e * X) := by rw [pow_succ', Matrix.mul_assoc]
    rw [he]
    exact le_trans (hP (P ^ e * X)) (ih X)

theorem gs_core {m k : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ)
    (D G G' : Matrix (Fin m) (Fin k) ℝ)
    (hPQ : P - Q = D * G.transpose + G' * D.transpose)
    (hP : ∀ X : Matrix (Fin m) (Fin k) ℝ, ∑ i, ∑ j, (P * X) i j ^ 2 ≤ ∑ i, ∑ j, (X i j) ^ 2)
    (hQ : ∀ X : Matrix (Fin m) (Fin k) ℝ, ∑ i, ∑ j, (Q * X) i j ^ 2 ≤ ∑ i, ∑ j, (X i j) ^ 2)
    (n : ℕ) :
    |(P ^ n).trace - (Q ^ n).trace| ≤
      (n : ℝ) * Real.sqrt (∑ i, ∑ j, (D i j) ^ 2) *
        (Real.sqrt (∑ i, ∑ j, (G i j) ^ 2) + Real.sqrt (∑ i, ∑ j, (G' i j) ^ 2)) := by
  have hdiff : (P ^ n).trace - (Q ^ n).trace = (P ^ n - Q ^ n).trace :=
    (Matrix.trace_sub _ _).symm
  rw [hdiff, gs_tel P Q n]
  have hPc : ∀ (e : ℕ) (X : Matrix (Fin m) (Fin k) ℝ),
      ∑ i, ∑ l, ((P ^ e * X) i l) ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2 := gs_pow_contract P hP
  have hQc : ∀ (e : ℕ) (X : Matrix (Fin m) (Fin k) ℝ),
      ∑ i, ∑ l, ((Q ^ e * X) i l) ^ 2 ≤ ∑ i, ∑ l, (X i l) ^ 2 := gs_pow_contract Q hQ
  have hterm : ∀ j : ℕ, |((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace| ≤
      Real.sqrt (∑ i, ∑ j, (D i j) ^ 2) *
        (Real.sqrt (∑ i, ∑ j, (G i j) ^ 2) + Real.sqrt (∑ i, ∑ j, (G' i j) ^ 2)) :=
    fun j => gs_term_bound P Q D G G' hPQ hPc hQc j (n - 1 - j)
  have h1 : |∑ j ∈ Finset.range n, ((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace|
      ≤ ∑ j ∈ Finset.range n, |((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace| := by
    have hn : ‖∑ j ∈ Finset.range n, ((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace‖
        ≤ ∑ j ∈ Finset.range n, ‖((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace‖ :=
      norm_sum_le _ _
    simpa only [Real.norm_eq_abs] using hn
  have h2 : ∑ j ∈ Finset.range n, |((P ^ j * (P - Q)) * Q ^ (n - 1 - j)).trace|
      ≤ ∑ j ∈ Finset.range n,
          Real.sqrt (∑ i, ∑ j, (D i j) ^ 2) *
            (Real.sqrt (∑ i, ∑ j, (G i j) ^ 2) + Real.sqrt (∑ i, ∑ j, (G' i j) ^ 2)) :=
    Finset.sum_le_sum (fun j _ => hterm j)
  have h3 : (∑ j ∈ Finset.range n,
          Real.sqrt (∑ i, ∑ j, (D i j) ^ 2) *
            (Real.sqrt (∑ i, ∑ j, (G i j) ^ 2) + Real.sqrt (∑ i, ∑ j, (G' i j) ^ 2)))
      = (n : ℝ) *
          (Real.sqrt (∑ i, ∑ j, (D i j) ^ 2) *
            (Real.sqrt (∑ i, ∑ j, (G i j) ^ 2) + Real.sqrt (∑ i, ∑ j, (G' i j) ^ 2))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_trans h1 (le_trans h2 ?_)
  rw [h3]
  exact le_of_eq (mul_assoc _ _ _).symm

-- ===================== main =====================

theorem main : ∀ (m k n : ℕ) (G G' : Matrix (Fin m) (Fin k) ℝ), 1 ≤ n →
  (∀ v : Fin m → ℝ, v ⬝ᵥ (G * G.transpose).mulVec v ≤ v ⬝ᵥ v) →
  (∀ v : Fin m → ℝ, v ⬝ᵥ (G' * G'.transpose).mulVec v ≤ v ⬝ᵥ v) →
  |((G * G.transpose) ^ n).trace - ((G' * G'.transpose) ^ n).trace| ≤
    n * Real.sqrt (∑ i, ∑ j, (G i j - G' i j) ^ 2) *
      (Real.sqrt (∑ i, ∑ j, G i j ^ 2) + Real.sqrt (∑ i, ∑ j, G' i j ^ 2)) := by
  intro m k n G G' _hn hG hG'
  have hGv : ∀ v : Fin m → ℝ, ∑ j : Fin k, (G.transpose.mulVec v) j ^ 2 ≤ ∑ i : Fin m, v i ^ 2 := by
    intro v
    have h := hG v
    rwa [gs_gram G v, gs_dot v] at h
  have hG'v : ∀ v : Fin m → ℝ, ∑ j : Fin k, (G'.transpose.mulVec v) j ^ 2 ≤ ∑ i : Fin m, v i ^ 2 := by
    intro v
    have h := hG' v
    rwa [gs_gram G' v, gs_dot v] at h
  have hPQ : (G * G.transpose) - (G' * G'.transpose)
      = (G - G') * G.transpose + G' * (G - G').transpose := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hkey : ∀ t : Fin k,
        (G i t - G' i t) * G j t + G' i t * (G j t - G' j t) = G i t * G j t - G' i t * G' j t :=
      fun t => by ring
    have hR : (∑ t, (G i t - G' i t) * G j t) + (∑ t, G' i t * (G j t - G' j t))
        = (∑ t, G i t * G j t) - (∑ t, G' i t * G' j t) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => hkey t),
        Finset.sum_sub_distrib]
    rw [hR]
  have hcore := gs_core (G * G.transpose) (G' * G'.transpose) (G - G') G G' hPQ
    (gs_contr G hGv) (gs_contr G' hG'v) n
  simpa only [Matrix.sub_apply] using hcore


end SphereLib.Internal.Interval.GramCycleTraceBound
