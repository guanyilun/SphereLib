import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping
open Matrix

/-! leaf PINCH_whole of blueprint PINCH -/

namespace SphereLib.Internal.Region.TraceMomentPinchBound

-- Section A: contractions and Hilbert--Schmidt norms (wrapping the established HSTEL toolkit)

def cn {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) : Prop :=
  ∀ z : Fin b → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re

noncomputable def hsN {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin a, ∑ j : Fin b, ‖T i j‖ ^ 2)

theorem edot_eq {b : ℕ} (u : Fin b → ℂ) : (star u ⬝ᵥ u).re = ∑ i : Fin b, ‖u i‖ ^ 2 :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.norm2_eq u

theorem cn_eq {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) :
    cn T = SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN T := rfl

theorem hsN_eq {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) :
    hsN T = SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.hsN T := rfl

theorem cn_bound {a b : ℕ} {T : Matrix (Fin a) (Fin b) ℂ} (hT : cn T) (z : Fin b → ℂ) :
    ∑ i : Fin a, ‖(T *ᵥ z) i‖ ^ 2 ≤ ∑ i : Fin b, ‖z i‖ ^ 2 := by
  have hT' : SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN T := by rwa [cn_eq] at hT
  exact SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_bound hT' z

theorem cn_id {a : ℕ} : cn (1 : Matrix (Fin a) (Fin a) ℂ) :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_one

theorem cn_mul {a b c : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} {B : Matrix (Fin b) (Fin c) ℂ}
    (hA : cn A) (hB : cn B) : cn (A * B) :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_mul hA hB

theorem cn_pow {a : ℕ} {A : Matrix (Fin a) (Fin a) ℂ} (hA : cn A) (k : ℕ) : cn (A ^ k) :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_pow hA k

theorem cn_conjTranspose {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} (hA : cn A) : cn Aᴴ :=
  SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping.cN_adjoint hA

theorem abs_sum_le2 {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ‖(∑ i : ι, x i * star (y i))‖ ≤
      Real.sqrt (∑ i : ι, ‖x i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖y i‖ ^ 2) := by
  have h1 : ‖(∑ i : ι, x i * star (y i))‖ ≤ ∑ i : ι, ‖x i * star (y i)‖ :=
    norm_sum_le Finset.univ (fun i : ι => x i * star (y i))
  have h2 : (∑ i : ι, ‖x i * star (y i)‖) = ∑ i : ι, ‖x i‖ * ‖y i‖ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, norm_star]
  have h3 : (∑ i : ι, ‖x i‖ * ‖y i‖) ≤
      Real.sqrt (∑ i : ι, ‖x i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : ι => ‖x i‖) (fun i : ι => ‖y i‖)
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

theorem abs_sum_le2' {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    ‖(∑ i : ι, x i * y i)‖ ≤
      Real.sqrt (∑ i : ι, ‖x i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖y i‖ ^ 2) := by
  have h := abs_sum_le2 x (fun i : ι => star (y i))
  have hz : (∑ i : ι, x i * y i) = ∑ i : ι, x i * star (star (y i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_star]
  have hy : (∑ i : ι, ‖star (y i)‖ ^ 2) = ∑ i : ι, ‖y i‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_star]
  rw [← hz, hy] at h
  exact h

theorem hs_sq {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) :
    hsN T ^ 2 = ∑ i : Fin a, ∑ j : Fin b, ‖T i j‖ ^ 2 := by
  simp only [hsN]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem hs_conjTranspose {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) : hsN Tᴴ = hsN T := by
  simp only [hsN]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_apply, norm_star]

theorem norm_trace_mul_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin a) ℂ) :
    ‖(M * N).trace‖ ≤ hsN M * hsN N := by
  have hp : (∑ i : Fin a, ∑ j : Fin b, M i j * N j i)
      = ∑ p : Fin a × Fin b, M p.1 p.2 * N p.2 p.1 :=
    (Fintype.sum_prod_type' (fun i j => M i j * N j i)).symm
  have h1 : (M * N).trace = ∑ i : Fin a, ∑ j : Fin b, M i j * N j i := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [h1, hp]
  have h2 : ‖(∑ p : Fin a × Fin b, M p.1 p.2 * N p.2 p.1)‖
      ≤ Real.sqrt (∑ p : Fin a × Fin b, ‖M p.1 p.2‖ ^ 2)
          * Real.sqrt (∑ p : Fin a × Fin b, ‖N p.2 p.1‖ ^ 2) :=
    abs_sum_le2' (fun p : Fin a × Fin b => M p.1 p.2) (fun p : Fin a × Fin b => N p.2 p.1)
  refine le_trans h2 ?_
  have hsM : (∑ p : Fin a × Fin b, ‖M p.1 p.2‖ ^ 2) = ∑ i : Fin a, ∑ j : Fin b, ‖M i j‖ ^ 2 :=
    Fintype.sum_prod_type' (fun i j => ‖M i j‖ ^ 2)
  have hsN1 : (∑ p : Fin a × Fin b, ‖N p.2 p.1‖ ^ 2) = ∑ i : Fin a, ∑ j : Fin b, ‖N j i‖ ^ 2 :=
    Fintype.sum_prod_type' (fun i j => ‖N j i‖ ^ 2)
  have hsN2 : (∑ i : Fin a, ∑ j : Fin b, ‖N j i‖ ^ 2) = ∑ j : Fin b, ∑ i : Fin a, ‖N j i‖ ^ 2 :=
    Finset.sum_comm
  rw [hsM, hsN1, hsN2]
  show Real.sqrt (∑ i : Fin a, ∑ j : Fin b, ‖M i j‖ ^ 2)
        * Real.sqrt (∑ j : Fin b, ∑ i : Fin a, ‖N j i‖ ^ 2) ≤ hsN M * hsN N
  simp only [hsN]
  exact le_of_eq rfl

theorem hs_mul_le_left {a b c : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} (hA : cn A)
    (V : Matrix (Fin b) (Fin c) ℂ) : hsN (A * V) ≤ hsN V := by
  have hcol : ∀ j : Fin c, ∑ i : Fin a, ‖(A * V) i j‖ ^ 2 ≤ ∑ i : Fin b, ‖V i j‖ ^ 2 := by
    intro j
    have key : ∀ i : Fin a, ‖(A * V) i j‖ ^ 2 = ‖(A *ᵥ (fun k : Fin b => V k j)) i‖ ^ 2 := by
      intro i
      show ‖(∑ k : Fin b, A i k * V k j)‖ ^ 2 = ‖(∑ k : Fin b, A i k * V k j)‖ ^ 2
      rfl
    have hz := @cn_bound a b A hA (fun k : Fin b => V k j)
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    refine le_trans hz ?_
    refine le_of_eq ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rfl
  have hsum : (∑ i : Fin a, ∑ j : Fin c, ‖(A * V) i j‖ ^ 2) ≤ ∑ i : Fin b, ∑ j : Fin c, ‖V i j‖ ^ 2 := by
    have e1 : (∑ i : Fin a, ∑ j : Fin c, ‖(A * V) i j‖ ^ 2) = ∑ j : Fin c, ∑ i : Fin a, ‖(A * V) i j‖ ^ 2 :=
      @Finset.sum_comm (Fin c) ℝ (Fin a) _ Finset.univ Finset.univ (fun i j => ‖(A * V) i j‖ ^ 2)
    have e2 : (∑ i : Fin b, ∑ j : Fin c, ‖V i j‖ ^ 2) = ∑ j : Fin c, ∑ i : Fin b, ‖V i j‖ ^ 2 :=
      @Finset.sum_comm (Fin c) ℝ (Fin b) _ Finset.univ Finset.univ (fun i j => ‖V i j‖ ^ 2)
    rw [e1, e2]
    refine Finset.sum_le_sum ?_
    intro j _
    exact hcol j
  simp only [hsN]
  exact Real.sqrt_le_sqrt hsum

theorem hs_mul_le_right {a b c : ℕ} (V : Matrix (Fin a) (Fin b) ℂ) {B : Matrix (Fin b) (Fin c) ℂ}
    (hB : cn Bᴴ) : hsN (V * B) ≤ hsN V := by
  have hrow : ∀ i : Fin a, ∑ j : Fin c, ‖(V * B) i j‖ ^ 2 ≤ ∑ j : Fin b, ‖V i j‖ ^ 2 := by
    intro i
    have key : ∀ j : Fin c, ‖(V * B) i j‖ ^ 2 = ‖(Bᴴ *ᵥ (fun k : Fin b => star (V i k))) j‖ ^ 2 := by
      intro j
      have hs : star ((V * B) i j) = (Bᴴ *ᵥ (fun k : Fin b => star (V i k))) j := by
        show star (∑ k : Fin b, V i k * B k j) = ∑ k : Fin b, star (B k j) * star (V i k)
        simp only [star_sum, star_mul]
      rw [show ‖(V * B) i j‖ = ‖star ((V * B) i j)‖ from (norm_star _).symm, hs]
    have hz := @cn_bound c b Bᴴ hB (fun k : Fin b => star (V i k))
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    refine le_trans hz ?_
    refine le_of_eq ?_
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [norm_star]
  have hsum : (∑ i : Fin a, ∑ j : Fin c, ‖(V * B) i j‖ ^ 2) ≤ ∑ i : Fin a, ∑ j : Fin b, ‖V i j‖ ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact hrow i
  simp only [hsN]
  exact Real.sqrt_le_sqrt hsum

theorem hs_mul_le_sandwich {a b c d : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} {V : Matrix (Fin b) (Fin c) ℂ}
    {B : Matrix (Fin c) (Fin d) ℂ} (hA : cn A) (hB : cn Bᴴ) : hsN (A * V * B) ≤ hsN V := by
  rw [Matrix.mul_assoc]
  exact le_trans (hs_mul_le_left hA (V * B)) (hs_mul_le_right V hB)
-- Section B: block structure of the pinching

def blk {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ) (M : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ a b : Fin k, a ≠ b → Qs a * M * Qs b = 0

theorem blk_self {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Qs i * Qs j = if i = j then Qs i else 0) (c : Fin k) :
    Qs c * Qs c = Qs c := by
  have h := hQ2 c c
  simpa using h

theorem blk_one {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Qs i * Qs j = if i = j then Qs i else 0) : blk Qs 1 := by
  intro a b hab
  have h := hQ2 a b
  have h2 : ¬a = b := hab
  rw [if_neg h2] at h
  simpa using h

theorem blk_mul {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Qs i * Qs j = if i = j then Qs i else 0)
    (hsum : ∑ i : Fin k, Qs i = 1)
    {M N : Matrix (Fin q) (Fin q) ℂ} (hM : blk Qs M) (hN : blk Qs N) : blk Qs (M * N) := by
  intro a b hab
  have hcc : ∀ c : Fin k, Qs c * Qs c = Qs c := blk_self Qs hQ2
  have hterm : ∀ c : Fin k, (Qs a * M * Qs c) * (Qs c * N * Qs b) = Qs a * M * Qs c * N * Qs b := by
    intro c
    calc (Qs a * M * Qs c) * (Qs c * N * Qs b)
        = Qs a * M * (Qs c * Qs c) * N * Qs b := by noncomm_ring
      _ = Qs a * M * Qs c * N * Qs b := by rw [hcc c]
  have hkey : Qs a * (M * N) * Qs b = ∑ c : Fin k, (Qs a * M * Qs c) * (Qs c * N * Qs b) := by
    have hA : (∑ c : Fin k, (Qs a * M * Qs c) * (Qs c * N * Qs b))
        = ∑ c : Fin k, (Qs a * M) * (Qs c * N * Qs b) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hterm c]
      noncomm_ring
    have hB : (∑ c : Fin k, (Qs a * M) * (Qs c * N * Qs b))
        = (Qs a * M) * (∑ c : Fin k, Qs c * N * Qs b) :=
      (Finset.mul_sum Finset.univ (fun c : Fin k => Qs c * N * Qs b) (Qs a * M)).symm
    have hC : (∑ c : Fin k, Qs c * N * Qs b) = (∑ c : Fin k, Qs c) * N * Qs b := by
      have hC1 : (∑ c : Fin k, Qs c * N * Qs b) = (∑ c : Fin k, Qs c * N) * Qs b :=
        (Finset.sum_mul Finset.univ (fun c : Fin k => Qs c * N) (Qs b)).symm
      have hC2 : (∑ c : Fin k, Qs c * N) = (∑ c : Fin k, Qs c) * N :=
        (Finset.sum_mul Finset.univ (fun c : Fin k => Qs c) N).symm
      rw [hC1, hC2]
    rw [hA, hB, hC, hsum]
    noncomm_ring
  rw [hkey]
  refine Finset.sum_eq_zero ?_
  intro c _
  by_cases hac : c = a
  · rw [hac]
    have h := hN a b hab
    rw [h]
    noncomm_ring
  · have h := hM a c (Ne.symm hac)
    rw [h]
    noncomm_ring

theorem blk_pow {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Qs i * Qs j = if i = j then Qs i else 0)
    (hsum : ∑ i : Fin k, Qs i = 1)
    {M : Matrix (Fin q) (Fin q) ℂ} (hM : blk Qs M) (r : ℕ) : blk Qs (M ^ r) := by
  induction r with
  | zero => exact blk_one Qs hQ2
  | succ r ih => exact blk_mul Qs hQ2 hsum ih hM

theorem blk_sum_eq {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hsum : ∑ i : Fin k, Qs i = 1)
    {M : Matrix (Fin q) (Fin q) ℂ} (hM : blk Qs M) : ∑ a : Fin k, Qs a * M * Qs a = M := by
  have hA : (∑ a : Fin k, ∑ b : Fin k, Qs a * M * Qs b) = ∑ a : Fin k, Qs a * M * Qs a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_eq_single a ?_ ?_
    · intro b _ hb
      rw [hM a b (Ne.symm hb)]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hB : (∑ a : Fin k, ∑ b : Fin k, Qs a * (M * Qs b)) = ∑ a : Fin k, ∑ b : Fin k, Qs a * M * Qs b := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    noncomm_ring
  have hC : (∑ a : Fin k, Qs a) * (∑ b : Fin k, M * Qs b)
      = ∑ a : Fin k, ∑ b : Fin k, Qs a * (M * Qs b) :=
    Finset.sum_mul_sum Finset.univ Finset.univ (fun a : Fin k => Qs a) (fun b : Fin k => M * Qs b)
  have hD : M * (∑ b : Fin k, Qs b) = ∑ b : Fin k, M * Qs b :=
    Finset.mul_sum Finset.univ (fun b : Fin k => Qs b) M
  calc ∑ a : Fin k, Qs a * M * Qs a
      = ∑ a : Fin k, ∑ b : Fin k, Qs a * M * Qs b := hA.symm
    _ = ∑ a : Fin k, ∑ b : Fin k, Qs a * (M * Qs b) := hB.symm
    _ = (∑ a : Fin k, Qs a) * (∑ b : Fin k, M * Qs b) := hC.symm
    _ = (∑ a : Fin k, Qs a) * (M * (∑ b : Fin k, Qs b)) := by rw [hD]
    _ = M := by rw [hsum]; noncomm_ring

theorem trace_vanish {q k : ℕ} (Qs : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hsum : ∑ i : Fin k, Qs i = 1)
    {M N : Matrix (Fin q) (Fin q) ℂ} (hM : blk Qs M) (hN : ∀ a : Fin k, Qs a * N * Qs a = 0) :
    (M * N).trace = 0 := by
  have h : M = ∑ a : Fin k, Qs a * M * Qs a := (blk_sum_eq Qs hsum hM).symm
  rw [h]
  have h2 : ((∑ a : Fin k, Qs a * M * Qs a) * N).trace
      = (∑ a : Fin k, (Qs a * M * Qs a) * N).trace := by
    rw [Matrix.sum_mul Finset.univ (fun a : Fin k => Qs a * M * Qs a) N]
  rw [h2, Matrix.trace_sum Finset.univ (fun a => (Qs a * M * Qs a) * N)]
  refine Finset.sum_eq_zero ?_
  intro a _
  have hcyc : ((Qs a * M * Qs a) * N).trace = (M * (Qs a * N * Qs a)).trace := by
    have e1 : (Qs a * M * Qs a) * N = (Qs a * M) * (Qs a * N) :=
      Matrix.mul_assoc (Qs a * M) (Qs a) N
    have e2 : (Qs a * N) * (Qs a * M) = (Qs a * N * Qs a) * M :=
      (Matrix.mul_assoc (Qs a * N) (Qs a) M).symm
    rw [e1, Matrix.trace_mul_comm (Qs a * M) (Qs a * N), e2, Matrix.trace_mul_comm]
  rw [hcyc, hN a, mul_zero, Matrix.trace_zero]
-- Section B2: concrete pinching facts for Y = sum_i P i * X * Q i, Z = X - Y

theorem pinch_YH {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i)
    (X : Matrix (Fin p) (Fin q) ℂ) :
    (∑ i : Fin k, P i * X * Q i)ᴴ = ∑ i : Fin k, Q i * (Xᴴ * P i) := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : (P i * X * Q i)ᴴ = (Q i)ᴴ * (P i * X)ᴴ :=
    Matrix.conjTranspose_mul (P i * X) (Q i)
  have h2 : (P i * X)ᴴ = Xᴴ * (P i)ᴴ :=
    Matrix.conjTranspose_mul (P i) X
  rw [h1, h2, hQ1 i, hP1 i]

theorem pinch_QYH {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i) (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (X : Matrix (Fin p) (Fin q) ℂ) (a : Fin k) :
    Q a * (∑ i : Fin k, P i * X * Q i)ᴴ = Q a * (Xᴴ * P a) := by
  rw [pinch_YH P Q hP1 hQ1 X, Matrix.mul_sum]
  have hstep : (∑ i : Fin k, Q a * (Q i * (Xᴴ * P i))) = ∑ i : Fin k, (Q a * Q i) * (Xᴴ * P i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (Matrix.mul_assoc (Q a) (Q i) (Xᴴ * P i)).symm
  have hterm : ∀ i : Fin k, i ∈ Finset.univ → i ≠ a → (Q a * Q i) * (Xᴴ * P i) = 0 := by
    intro i _ hi
    have h1 : Q a * Q i = (0 : Matrix (Fin q) (Fin q) ℂ) := by
      rw [hQ2 a i, if_neg (Ne.symm hi)]
    rw [h1]
    simp only [Matrix.zero_mul]
  have hout : a ∉ Finset.univ → (Q a * Q a) * (Xᴴ * P a) = 0 := by
    intro ha
    exact absurd (Finset.mem_univ a) ha
  have hsingle : (∑ i : Fin k, (Q a * Q i) * (Xᴴ * P i)) = (Q a * Q a) * (Xᴴ * P a) :=
    Finset.sum_eq_single a hterm hout
  have hqa : Q a * Q a = Q a := blk_self Q hQ2 a
  calc ∑ i : Fin k, Q a * (Q i * (Xᴴ * P i))
      = ∑ i : Fin k, (Q a * Q i) * (Xᴴ * P i) := hstep
    _ = (Q a * Q a) * (Xᴴ * P a) := hsingle
    _ = Q a * (Xᴴ * P a) := by rw [hqa]

theorem pinch_YQ {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (X : Matrix (Fin p) (Fin q) ℂ) (b : Fin k) :
    (∑ i : Fin k, P i * X * Q i) * Q b = P b * (X * Q b) := by
  rw [Matrix.sum_mul]
  have hstep : (∑ i : Fin k, (P i * X * Q i) * Q b) = ∑ i : Fin k, (P i * X) * (Q i * Q b) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact Matrix.mul_assoc (P i * X) (Q i) (Q b)
  have hterm : ∀ i : Fin k, i ∈ Finset.univ → i ≠ b → (P i * X) * (Q i * Q b) = 0 := by
    intro i _ hi
    have h1 : Q i * Q b = (0 : Matrix (Fin q) (Fin q) ℂ) := by
      rw [hQ2 i b, if_neg hi]
    rw [h1]
    simp only [Matrix.mul_zero]
  have hout : b ∉ Finset.univ → (P b * X) * (Q b * Q b) = 0 := by
    intro ha
    exact absurd (Finset.mem_univ b) ha
  have hsingle : (∑ i : Fin k, (P i * X) * (Q i * Q b)) = (P b * X) * (Q b * Q b) :=
    Finset.sum_eq_single b hterm hout
  have hqb : Q b * Q b = Q b := blk_self Q hQ2 b
  calc ∑ i : Fin k, (P i * X * Q i) * Q b
      = ∑ i : Fin k, (P i * X) * (Q i * Q b) := hstep
    _ = (P b * X) * (Q b * Q b) := hsingle
    _ = P b * (X * Q b) := by rw [hqb, ← Matrix.mul_assoc]

theorem pinch_YHY_blk {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i) (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (hY : Y = ∑ i : Fin k, P i * X * Q i) :
    blk Q (Yᴴ * Y) := by
  intro a b hab
  have hA : Q a * (Yᴴ * Y) * Q b = (Q a * Yᴴ) * (Y * Q b) := by
    try simp only [← Matrix.mul_assoc]
  have hB : Q a * Yᴴ = Q a * (Xᴴ * P a) := by
    rw [hY]
    exact pinch_QYH P Q hP1 hP2 hQ1 hQ2 X a
  have hC : Y * Q b = P b * (X * Q b) := by
    rw [hY]
    exact pinch_YQ P Q hP2 hQ2 X b
  have hp : P a * P b = (0 : Matrix (Fin p) (Fin p) ℂ) := by
    rw [hP2 a b, if_neg hab]
  have key : (Q a * (Xᴴ * P a)) * (P b * (X * Q b))
      = Q a * (Xᴴ * (P a * P b)) * (X * Q b) := by
    try simp only [← Matrix.mul_assoc]
  rw [hA, hB, hC, key, hp]
  simp only [Matrix.mul_zero, Matrix.zero_mul]

theorem pinch_YHZ_zero {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i) (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (hY : Y = ∑ i : Fin k, P i * X * Q i)
    (a : Fin k) : Q a * (Yᴴ * (X - Y)) * Q a = 0 := by
  have hB : Q a * Yᴴ = Q a * (Xᴴ * P a) := by
    rw [hY]
    exact pinch_QYH P Q hP1 hP2 hQ1 hQ2 X a
  have hC : Y * Q a = P a * (X * Q a) := by
    rw [hY]
    exact pinch_YQ P Q hP2 hQ2 X a
  have hp : P a * P a = P a := by
    have h := hP2 a a
    simpa using h
  have h1 : Q a * (Yᴴ * (X - Y)) * Q a
      = Q a * (Yᴴ * X) * Q a - Q a * (Yᴴ * Y) * Q a := by
    rw [Matrix.mul_sub Yᴴ X Y, Matrix.mul_sub (Q a) (Yᴴ * X) (Yᴴ * Y),
      Matrix.sub_mul (Q a * (Yᴴ * X)) (Q a * (Yᴴ * Y)) (Q a)]
    try simp only [← Matrix.mul_assoc]
  have h2 : Q a * (Yᴴ * X) * Q a = (Q a * (Xᴴ * P a)) * (X * Q a) := by
    have e : Q a * (Yᴴ * X) * Q a = (Q a * Yᴴ) * (X * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hB]
    try simp only [← Matrix.mul_assoc]
  have h3 : Q a * (Yᴴ * Y) * Q a = (Q a * (Xᴴ * P a)) * (P a * (X * Q a)) := by
    have e : Q a * (Yᴴ * Y) * Q a = (Q a * Yᴴ) * (Y * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hB, hC]
  have h4 : (Q a * (Xᴴ * P a)) * (X * Q a) = (Q a * (Xᴴ * P a)) * (P a * (X * Q a)) := by
    have e : (Q a * (Xᴴ * P a)) * (P a * (X * Q a))
        = Q a * (Xᴴ * (P a * P a)) * (X * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hp, ← Matrix.mul_assoc]
  rw [h1, h2, h3, h4, sub_self]

theorem pinch_ZHY_zero {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i) (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (hY : Y = ∑ i : Fin k, P i * X * Q i)
    (a : Fin k) : Q a * ((X - Y)ᴴ * Y) * Q a = 0 := by
  have hB : Q a * Yᴴ = Q a * (Xᴴ * P a) := by
    rw [hY]
    exact pinch_QYH P Q hP1 hP2 hQ1 hQ2 X a
  have hC : Y * Q a = P a * (X * Q a) := by
    rw [hY]
    exact pinch_YQ P Q hP2 hQ2 X a
  have hp : P a * P a = P a := by
    have h := hP2 a a
    simpa using h
  have hconj : (X - Y)ᴴ = Xᴴ - Yᴴ := Matrix.conjTranspose_sub X Y
  have h1 : Q a * ((X - Y)ᴴ * Y) * Q a = Q a * (Xᴴ * Y) * Q a - Q a * (Yᴴ * Y) * Q a := by
    simp only [hconj, Matrix.sub_mul, Matrix.mul_sub]
  have h2 : Q a * (Xᴴ * Y) * Q a = (Q a * (Xᴴ * P a)) * (X * Q a) := by
    have e : Q a * (Xᴴ * Y) * Q a = (Q a * Xᴴ) * (Y * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hC]
    try simp only [← Matrix.mul_assoc]
  have h3 : Q a * (Yᴴ * Y) * Q a = (Q a * (Xᴴ * P a)) * (P a * (X * Q a)) := by
    have e : Q a * (Yᴴ * Y) * Q a = (Q a * Yᴴ) * (Y * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hB, hC]
  have h4 : (Q a * (Xᴴ * P a)) * (X * Q a) = (Q a * (Xᴴ * P a)) * (P a * (X * Q a)) := by
    have e : (Q a * (Xᴴ * P a)) * (P a * (X * Q a))
        = Q a * (Xᴴ * (P a * P a)) * (X * Q a) := by
      try simp only [← Matrix.mul_assoc]
    rw [e, hp, ← Matrix.mul_assoc]
  rw [h1, h2, h3, h4, sub_self]
-- Section C: contractions of the pinching Y and of the path A t = Y + t • (X - Y)

theorem pin_dot_mv {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (z : Fin b → ℂ) (w : Fin a → ℂ) :
    star (M *ᵥ z) ⬝ᵥ w = star z ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, ← dotProduct_mulVec]

theorem pin_dot_mv_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (z : Fin b → ℂ) :
    star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = star z ⬝ᵥ ((Mᴴ * M) *ᵥ z) := by
  rw [pin_dot_mv, Matrix.mulVec_mulVec]

theorem pin_edot {b : ℕ} (u : Fin b → ℂ) : (star u ⬝ᵥ u).re = ∑ i : Fin b, ‖u i‖ ^ 2 := edot_eq u

theorem pin_dot_zero_right {b : ℕ} (x : Fin b → ℂ) : star x ⬝ᵥ (fun _ : Fin b => (0 : ℂ)) = 0 :=
  dotProduct_zero' (star x)

theorem pin_dot_zero_left {b : ℕ} (z : Fin b → ℂ) :
    star (fun _ : Fin b => (0 : ℂ)) ⬝ᵥ z = 0 := by
  simp only [dotProduct, Pi.star_apply, star_zero, zero_mul, Finset.sum_const_zero]

theorem pin_star_sum {b k : ℕ} (v : Fin k → (Fin b → ℂ)) :
    star (∑ c : Fin k, v c) = ∑ c : Fin k, star (v c) := by
  funext i
  simp only [Pi.star_apply, Finset.sum_apply]
  rw [star_sum]

theorem pin_re_sum {k : ℕ} (f : Fin k → ℂ) :
    (∑ c : Fin k, f c).re = ∑ c : Fin k, (f c).re :=
  map_sum Complex.reCLM f Finset.univ

theorem pin_pyth {b k : ℕ} (v : Fin k → (Fin b → ℂ))
    (ho : ∀ i j : Fin k, i ≠ j → star (v i) ⬝ᵥ (v j) = 0) :
    (∑ i : Fin b, ‖(∑ c : Fin k, v c) i‖ ^ 2) = ∑ c : Fin k, (∑ i : Fin b, ‖v c i‖ ^ 2) := by
  have hmain : star (∑ c : Fin k, v c) ⬝ᵥ (∑ c : Fin k, v c)
      = ∑ c : Fin k, (star (v c) ⬝ᵥ (v c)) := by
    rw [pin_star_sum]
    have h2 : (∑ c : Fin k, star (v c)) ⬝ᵥ (∑ d : Fin k, v d)
        = ∑ c : Fin k, star (v c) ⬝ᵥ (∑ d : Fin k, v d) :=
      sum_dotProduct Finset.univ (fun c : Fin k => star (v c)) (∑ d : Fin k, v d)
    rw [h2]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have h3 : star (v c) ⬝ᵥ (∑ d : Fin k, v d) = ∑ d : Fin k, star (v c) ⬝ᵥ v d :=
      dotProduct_sum (star (v c)) Finset.univ (fun d : Fin k => v d)
    rw [h3]
    exact Finset.sum_eq_single c
      (fun d _ hd => by rw [ho c d (Ne.symm hd)])
      (fun hc => absurd (Finset.mem_univ c) hc)
  have e1 : (∑ i : Fin b, ‖(∑ c : Fin k, v c) i‖ ^ 2)
      = (star (∑ c : Fin k, v c) ⬝ᵥ (∑ c : Fin k, v c)).re :=
    (pin_edot (∑ c : Fin k, v c)).symm
  have e2 : (∑ c : Fin k, (∑ i : Fin b, ‖v c i‖ ^ 2))
      = ∑ c : Fin k, (star (v c) ⬝ᵥ (v c)).re := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact (pin_edot (v c)).symm
  rw [e1, e2, hmain, pin_re_sum]

-- scalar convexity of the squared modulus
theorem pin_abs_sq_convex (u v : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(((1 - t : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v)‖ ^ 2
      ≤ (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
  have htri : ‖(((1 - t : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v)‖
      ≤ (1 - t) * ‖u‖ + t * ‖v‖ := by
    have e1 : ‖(((1 - t : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v)‖
        ≤ ‖(((1 - t : ℝ) : ℂ) * u)‖ + ‖(((t : ℝ) : ℂ) * v)‖ := norm_add_le _ _
    have e2 : ‖(((1 - t : ℝ) : ℂ) * u)‖ = (1 - t) * ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    have e3 : ‖(((t : ℝ) : ℂ) * v)‖ = t * ‖v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [e2, e3] at e1
    exact e1
  have hsq : ((1 - t) * ‖u‖ + t * ‖v‖) ^ 2 ≤ (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 := by
    have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht (sub_nonneg.mpr ht1)
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg hnn (sq_nonneg (‖u‖ - ‖v‖))]
  refine le_trans ?_ hsq
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

theorem pin_sq2_convex {b : ℕ} (u v : Fin b → ℂ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ i : Fin b, ‖(((1 - t : ℝ) : ℂ) * u i + ((t : ℝ) : ℂ) * v i)‖ ^ 2)
      ≤ (1 - t) * (∑ i : Fin b, ‖u i‖ ^ 2) + t * (∑ i : Fin b, ‖v i‖ ^ 2) := by
  have h : (∑ i : Fin b, ‖(((1 - t : ℝ) : ℂ) * u i + ((t : ℝ) : ℂ) * v i)‖ ^ 2)
      ≤ (∑ i : Fin b, ((1 - t) * ‖u i‖ ^ 2 + t * ‖v i‖ ^ 2)) :=
    Finset.sum_le_sum (fun i _ => pin_abs_sq_convex (u i) (v i) t ht ht1)
  have h2 : (∑ i : Fin b, ((1 - t) * ‖u i‖ ^ 2 + t * ‖v i‖ ^ 2))
      = (1 - t) * (∑ i : Fin b, ‖u i‖ ^ 2) + t * (∑ i : Fin b, ‖v i‖ ^ 2) := by
    have ha : (∑ i : Fin b, ((1 - t) * ‖u i‖ ^ 2 + t * ‖v i‖ ^ 2))
        = (∑ i : Fin b, (1 - t) * ‖u i‖ ^ 2) + (∑ i : Fin b, t * ‖v i‖ ^ 2) :=
      Finset.sum_add_distrib
    have hb : (∑ i : Fin b, (1 - t) * ‖u i‖ ^ 2) = (1 - t) * (∑ i : Fin b, ‖u i‖ ^ 2) :=
      (Finset.mul_sum Finset.univ (fun i : Fin b => ‖u i‖ ^ 2) (1 - t)).symm
    have hc : (∑ i : Fin b, t * ‖v i‖ ^ 2) = t * (∑ i : Fin b, ‖v i‖ ^ 2) :=
      (Finset.mul_sum Finset.univ (fun i : Fin b => ‖v i‖ ^ 2) t).symm
    rw [ha, hb, hc]
  rw [h2] at h
  exact h

theorem pin_cn_iff {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) :
    cn T ↔ ∀ z : Fin b → ℂ, (∑ i : Fin a, ‖(T *ᵥ z) i‖ ^ 2) ≤ (∑ i : Fin b, ‖z i‖ ^ 2) := by
  constructor
  · intro hT z
    exact cn_bound hT z
  · intro h z
    rw [pin_edot, pin_edot]
    exact h z

theorem pin_cn_convex {p q : ℕ} {X Y : Matrix (Fin p) (Fin q) ℂ}
    (hX : cn X) (hY : cn Y) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    cn (Y + ((t : ℝ) : ℂ) • (X - Y)) := by
  rw [pin_cn_iff]
  intro z
  have hxz := cn_bound hX z
  have hyz := cn_bound hY z
  have hpt : ∀ i : Fin p, ((Y + ((t : ℝ) : ℂ) • (X - Y)) *ᵥ z) i
      = ((1 - t : ℝ) : ℂ) * (Y *ᵥ z) i + ((t : ℝ) : ℂ) * (X *ᵥ z) i := by
    intro i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply]
    simp only [smul_eq_mul]
    push_cast
    ring
  have key := pin_sq2_convex (Y *ᵥ z) (X *ᵥ z) t ht ht1
  have key' : (∑ i : Fin p, ‖((Y + ((t : ℝ) : ℂ) • (X - Y)) *ᵥ z) i‖ ^ 2)
      = (∑ i : Fin p, ‖((1 - t : ℝ) : ℂ) * (Y *ᵥ z) i + ((t : ℝ) : ℂ) * (X *ᵥ z) i‖ ^ 2) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hpt]
  rw [key']
  refine le_trans key ?_
  have h1 : (1 - t) * (∑ i : Fin p, ‖(Y *ᵥ z) i‖ ^ 2) ≤ (1 - t) * (∑ i : Fin q, ‖z i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hyz (sub_nonneg.mpr ht1)
  have h2 : t * (∑ i : Fin p, ‖(X *ᵥ z) i‖ ^ 2) ≤ t * (∑ i : Fin q, ‖z i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hxz ht
  have h3 : (1 - t) * (∑ i : Fin q, ‖z i‖ ^ 2) + t * (∑ i : Fin q, ‖z i‖ ^ 2)
      = ∑ i : Fin q, ‖z i‖ ^ 2 := by ring
  linarith

-- projection facts
theorem pin_proj_sq {a k : ℕ} (S : Fin k → Matrix (Fin a) (Fin a) ℂ)
    (h1 : ∀ i : Fin k, (S i)ᴴ = S i) (h2 : ∀ i j : Fin k, S i * S j = if i = j then S i else 0)
    (c : Fin k) : S c * S c = S c := by
  have h := h2 c c
  simpa using h

theorem pin_orth_pair {a k : ℕ} (S : Fin k → Matrix (Fin a) (Fin a) ℂ)
    (hS1 : ∀ i : Fin k, (S i)ᴴ = S i) (hS2 : ∀ i j : Fin k, S i * S j = if i = j then S i else 0)
    (c d : Fin k) (hcd : c ≠ d) (u v : Fin a → ℂ) :
    star (S c *ᵥ u) ⬝ᵥ (S d *ᵥ v) = 0 := by
  rw [pin_dot_mv, Matrix.mulVec_mulVec]
  have e : (S c) ᴴ * S d = (0 : Matrix (Fin a) (Fin a) ℂ) := by
    rw [hS1 c, hS2 c d, if_neg hcd]
  rw [e, Matrix.zero_mulVec]
  exact pin_dot_zero_right u

theorem pin_sq2_le_proj {a : ℕ} (S : Matrix (Fin a) (Fin a) ℂ)
    (hS : Sᴴ = S) (hSp : S * S = S) (u : Fin a → ℂ) :
    (∑ i : Fin a, ‖(S *ᵥ u) i‖ ^ 2) ≤ (∑ i : Fin a, ‖u i‖ ^ 2) := by
  have e1 : (∑ i : Fin a, ‖(S *ᵥ u) i‖ ^ 2) = (star (S *ᵥ u) ⬝ᵥ (S *ᵥ u)).re :=
    (pin_edot (S *ᵥ u)).symm
  have e2 : (∑ i : Fin a, ‖u i‖ ^ 2) = (star u ⬝ᵥ u).re := (pin_edot u).symm
  rw [e1, e2]
  have hcross1 : star (S *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u) = 0 := by
    rw [pin_dot_mv, Matrix.mulVec_mulVec]
    have e : S ᴴ * (1 - S) = 0 := by
      rw [hS, Matrix.mul_sub, hSp, mul_one, sub_self]
    rw [e, Matrix.zero_mulVec]
    exact pin_dot_zero_right u
  have hcross2 : star ((1 - S) *ᵥ u) ⬝ᵥ (S *ᵥ u) = 0 := by
    rw [pin_dot_mv, Matrix.mulVec_mulVec]
    have e : ((1 - S) ᴴ * S) = ((1 - S) * S) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS]
    rw [e]
    have e2' : (1 - S) * S = 0 := by
      rw [Matrix.sub_mul, hSp, one_mul, sub_self]
    rw [e2', Matrix.zero_mulVec]
    exact pin_dot_zero_right u
  have hsplit : star u ⬝ᵥ u
      = star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) + star ((1 - S) *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u) := by
    have hu : (S *ᵥ u + (1 - S) *ᵥ u) = u := by
      rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    have h1 : star (S *ᵥ u + (1 - S) *ᵥ u) ⬝ᵥ (S *ᵥ u + (1 - S) *ᵥ u)
        = star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) + star (S *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u)
            + star ((1 - S) *ᵥ u) ⬝ᵥ (S *ᵥ u) + star ((1 - S) *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u) := by
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    rw [hu] at h1
    rw [h1, hcross1, hcross2]
    ring
  rw [hsplit]
  have hnn : 0 ≤ (star ((1 - S) *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u)).re := by
    rw [pin_edot]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hre : (star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) + star ((1 - S) *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u)).re
      = (star (S *ᵥ u) ⬝ᵥ (S *ᵥ u)).re + (star ((1 - S) *ᵥ u) ⬝ᵥ ((1 - S) *ᵥ u)).re :=
    Complex.add_re _ _
  rw [hre]
  linarith

theorem pin_sq2_mulVec_sum {a k : ℕ} (S : Fin k → Matrix (Fin a) (Fin a) ℂ)
    (hS1 : ∀ i : Fin k, (S i)ᴴ = S i) (hS2 : ∀ i j : Fin k, S i * S j = if i = j then S i else 0)
    (hsum : ∑ i : Fin k, S i = 1) (z : Fin a → ℂ) :
    ∑ c : Fin k, (∑ i : Fin a, ‖(S c *ᵥ z) i‖ ^ 2) = ∑ i : Fin a, ‖z i‖ ^ 2 := by
  have horth : ∀ c d : Fin k, c ≠ d → star (S c *ᵥ z) ⬝ᵥ (S d *ᵥ z) = 0 :=
    fun c d hcd => pin_orth_pair S hS1 hS2 c d hcd z z
  have hp : (∑ c : Fin k, (∑ i : Fin a, ‖(S c *ᵥ z) i‖ ^ 2))
      = (∑ i : Fin a, ‖(∑ c : Fin k, (S c *ᵥ z)) i‖ ^ 2) :=
    (pin_pyth (fun c : Fin k => S c *ᵥ z) horth).symm
  rw [hp]
  have hs : (∑ c : Fin k, S c *ᵥ z) = z := by
    have e : (∑ c : Fin k, S c) *ᵥ z = ∑ c : Fin k, S c *ᵥ z :=
      Matrix.sum_mulVec Finset.univ (fun c : Fin k => S c) z
    rw [← e, hsum, Matrix.one_mulVec]
  rw [hs]

theorem pin_cn_Y {p q k : ℕ} (P : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i)ᴴ = P i) (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hP3 : ∑ i : Fin k, P i = 1)
    (hQ1 : ∀ i : Fin k, (Q i)ᴴ = Q i) (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (hQ3 : ∑ i : Fin k, Q i = 1)
    (X : Matrix (Fin p) (Fin q) ℂ) (hX : cn X) : cn (∑ i : Fin k, P i * X * Q i) := by
  rw [pin_cn_iff]
  intro z
  have hsum : (∑ i : Fin k, (P i * X * Q i)) *ᵥ z = ∑ i : Fin k, ((P i * X * Q i) *ᵥ z) :=
    Matrix.sum_mulVec Finset.univ (fun i => P i * X * Q i) z
  have hver : ∀ i : Fin k, (P i * X * Q i) *ᵥ z = P i *ᵥ (X *ᵥ (Q i *ᵥ z)) := by
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have horth : ∀ c d : Fin k, c ≠ d →
      star (P c *ᵥ (X *ᵥ (Q c *ᵥ z))) ⬝ᵥ (P d *ᵥ (X *ᵥ (Q d *ᵥ z))) = 0 :=
    fun c d hcd => pin_orth_pair P hP1 hP2 c d hcd (X *ᵥ (Q c *ᵥ z)) (X *ᵥ (Q d *ᵥ z))
  have h1 : (∑ i : Fin p, ‖((∑ c : Fin k, P c * X * Q c) *ᵥ z) i‖ ^ 2)
      = (∑ i : Fin p, ‖(∑ c : Fin k, P c *ᵥ (X *ᵥ (Q c *ᵥ z))) i‖ ^ 2) := by
    have hs : (∑ c : Fin k, P c * X * Q c) *ᵥ z
        = ∑ c : Fin k, P c *ᵥ (X *ᵥ (Q c *ᵥ z)) := by
      rw [hsum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact hver c
    rw [hs]
  have h2 : (∑ i : Fin p, ‖(∑ c : Fin k, P c *ᵥ (X *ᵥ (Q c *ᵥ z))) i‖ ^ 2)
      = ∑ c : Fin k, (∑ i : Fin p, ‖(P c *ᵥ (X *ᵥ (Q c *ᵥ z))) i‖ ^ 2) :=
    pin_pyth (fun c : Fin k => P c *ᵥ (X *ᵥ (Q c *ᵥ z))) horth
  have h3 : ∑ c : Fin k, (∑ i : Fin p, ‖(P c *ᵥ (X *ᵥ (Q c *ᵥ z))) i‖ ^ 2)
      ≤ ∑ c : Fin k, (∑ i : Fin p, ‖(X *ᵥ (Q c *ᵥ z)) i‖ ^ 2) :=
    Finset.sum_le_sum (fun c _ => pin_sq2_le_proj (P c) (hP1 c) (pin_proj_sq P hP1 hP2 c)
      (X *ᵥ (Q c *ᵥ z)))
  have h4 : ∑ c : Fin k, (∑ i : Fin p, ‖(X *ᵥ (Q c *ᵥ z)) i‖ ^ 2)
      ≤ ∑ c : Fin k, (∑ i : Fin q, ‖(Q c *ᵥ z) i‖ ^ 2) :=
    Finset.sum_le_sum (fun c _ => cn_bound hX (Q c *ᵥ z))
  have h5 : ∑ c : Fin k, (∑ i : Fin q, ‖(Q c *ᵥ z) i‖ ^ 2) = ∑ i : Fin q, ‖z i‖ ^ 2 :=
    pin_sq2_mulVec_sum Q hQ1 hQ2 hQ3 z
  rw [h1]
  exact le_trans (le_of_eq h2) (le_trans h3 (le_trans h4 (le_of_eq h5)))
-- Section D: polynomial matrices; derivative of traces of powers

noncomputable def pinpc {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) : Matrix (Fin a) (Fin b) (Polynomial ℂ) :=
  fun i j => Polynomial.C (M i j)

def pinev {a b : ℕ} (x : ℂ) (M : Matrix (Fin a) (Fin b) (Polynomial ℂ)) : Matrix (Fin a) (Fin b) ℂ :=
  fun i j => (M i j).eval x

noncomputable def pinpd {a b : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℂ)) : Matrix (Fin a) (Fin b) (Polynomial ℂ) :=
  fun i j => Polynomial.derivative (M i j)

theorem pin_eval_sum {ι : Type} [Fintype ι] (x : ℂ) (f : ι → Polynomial ℂ) :
    (∑ i : ι, f i).eval x = ∑ i : ι, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f Finset.univ

theorem pin_pinev_add {a b : ℕ} (x : ℂ) (M N : Matrix (Fin a) (Fin b) (Polynomial ℂ)) :
    pinev x (M + N) = pinev x M + pinev x N := by
  funext i j
  simp only [pinev, Pi.add_apply, Matrix.add_apply]
  rw [Polynomial.eval_add]

theorem pin_pinev_mul {a b c : ℕ} (x : ℂ) (M : Matrix (Fin a) (Fin b) (Polynomial ℂ))
    (N : Matrix (Fin b) (Fin c) (Polynomial ℂ)) : pinev x (M * N) = pinev x M * pinev x N := by
  funext i k
  simp only [pinev, Matrix.mul_apply]
  have h : (∑ j : Fin b, (M i j * N j k).eval x) = ∑ j : Fin b, (M i j).eval x * (N j k).eval x := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.eval_mul]
  rw [pin_eval_sum x (fun j : Fin b => M i j * N j k), h]

theorem pin_pinev_pow {a : ℕ} (x : ℂ) (M : Matrix (Fin a) (Fin a) (Polynomial ℂ)) (n : ℕ) :
    pinev x (M ^ n) = (pinev x M) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : pinev x (1 : Matrix (Fin a) (Fin a) (Polynomial ℂ)) = 1 := by
      funext i j
      simp only [pinev, Matrix.one_apply]
      by_cases h : i = j
      · rw [if_pos h, if_pos h, Polynomial.eval_one]
      · rw [if_neg h, if_neg h, Polynomial.eval_zero]
    rw [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ, pin_pinev_mul, ih]

theorem pin_pinev_trace {a : ℕ} (x : ℂ) (M : Matrix (Fin a) (Fin a) (Polynomial ℂ)) :
    (Matrix.trace M).eval x = Matrix.trace (pinev x M) := by
  simp only [Matrix.trace, Matrix.diag_apply, pinev]
  exact pin_eval_sum x (fun i : Fin a => M i i)

theorem pin_pinpd_add {a b : ℕ} (M N : Matrix (Fin a) (Fin b) (Polynomial ℂ)) :
    pinpd (M + N) = pinpd M + pinpd N := by
  funext i j
  simp only [pinpd, Pi.add_apply, Matrix.add_apply]
  rw [Polynomial.derivative_add]

theorem pin_pinpd_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℂ))
    (N : Matrix (Fin b) (Fin c) (Polynomial ℂ)) :
    pinpd (M * N) = pinpd M * N + M * pinpd N := by
  funext i k
  simp only [pinpd, Matrix.mul_apply, Pi.add_apply]
  have h : Polynomial.derivative (∑ j : Fin b, M i j * N j k)
      = ∑ j : Fin b, Polynomial.derivative (M i j * N j k) :=
    Polynomial.derivative_sum
  rw [h]
  have h2 : (∑ j : Fin b, Polynomial.derivative (M i j * N j k))
      = ∑ j : Fin b, (Polynomial.derivative (M i j) * N j k + M i j * Polynomial.derivative (N j k)) :=
    Finset.sum_congr rfl (fun j _ => Polynomial.derivative_mul)
  rw [h2]
  have h3 : (∑ j : Fin b, (Polynomial.derivative (M i j) * N j k + M i j * Polynomial.derivative (N j k)))
      = (∑ j : Fin b, Polynomial.derivative (M i j) * N j k)
          + (∑ j : Fin b, M i j * Polynomial.derivative (N j k)) :=
    Finset.sum_add_distrib
  rw [h3]
  have hr : (pinpd M * N + M * pinpd N) i k
      = (pinpd M * N) i k + (M * pinpd N) i k := by
    rw [Matrix.add_apply]
  rw [hr]
  have hr1 : (pinpd M * N) i k = ∑ j : Fin b, Polynomial.derivative (M i j) * N j k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rfl
  have hr2 : (M * pinpd N) i k = ∑ j : Fin b, M i j * Polynomial.derivative (N j k) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rfl
  rw [hr1, hr2]

theorem pin_pinpd_zero_one {a : ℕ} :
    pinpd (1 : Matrix (Fin a) (Fin a) (Polynomial ℂ)) = 0 := by
  funext i j
  show Polynomial.derivative ((1 : Matrix (Fin a) (Fin a) (Polynomial ℂ)) i j) = 0
  rw [Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h]
    rw [show (1 : Polynomial ℂ) = Polynomial.C 1 from (Polynomial.C_1).symm,
      Polynomial.derivative_C]
  · rw [if_neg h, Polynomial.derivative_zero]

theorem pin_pinpd_pow {a : ℕ} (M : Matrix (Fin a) (Fin a) (Polynomial ℂ)) (n : ℕ) :
    pinpd (M ^ n) = ∑ j ∈ Finset.range n, (M ^ j) * pinpd M * (M ^ (n - 1 - j)) := by
  induction n with
  | zero =>
    rw [pow_zero, pin_pinpd_zero_one]
    rfl
  | succ n ih =>
    have hmain : pinpd (M ^ (n + 1)) = pinpd (M ^ n * M) := by rw [pow_succ]
    rw [hmain, pin_pinpd_mul, ih]
    have hsm : (∑ j ∈ Finset.range n, (M ^ j) * pinpd M * (M ^ (n - 1 - j))) * M
        = ∑ j ∈ Finset.range n, ((M ^ j) * pinpd M * (M ^ (n - 1 - j))) * M :=
      Finset.sum_mul (Finset.range n) (fun j : ℕ => (M ^ j) * pinpd M * (M ^ (n - 1 - j))) M
    rw [hsm]
    have hterm : ∀ j ∈ Finset.range n,
        ((M ^ j) * pinpd M * (M ^ (n - 1 - j))) * M = (M ^ j) * pinpd M * (M ^ ((n + 1) - 1 - j)) := by
      intro j hj
      have hj2 : j < n := Finset.mem_range.mp hj
      have ha : n - 1 - j + 1 = (n + 1) - 1 - j := by omega
      calc ((M ^ j) * pinpd M * (M ^ (n - 1 - j))) * M
          = (M ^ j) * pinpd M * ((M ^ (n - 1 - j)) * M) := Matrix.mul_assoc _ _ _
        _ = (M ^ j) * pinpd M * (M ^ (n - 1 - j + 1)) := by rw [← pow_succ]
        _ = (M ^ j) * pinpd M * (M ^ ((n + 1) - 1 - j)) := by rw [ha]
    have hs : (∑ j ∈ Finset.range n, ((M ^ j) * pinpd M * (M ^ (n - 1 - j))) * M)
        = ∑ j ∈ Finset.range n, (M ^ j) * pinpd M * (M ^ ((n + 1) - 1 - j)) :=
      Finset.sum_congr rfl hterm
    rw [hs]
    have hlast : M ^ n * pinpd M = (M ^ n) * pinpd M * (M ^ ((n + 1) - 1 - n)) := by
      have hz : (n + 1) - 1 - n = 0 := by omega
      rw [hz, pow_zero, Matrix.mul_one]
    rw [hlast]
    exact (Finset.sum_range_succ (fun j : ℕ => (M ^ j) * pinpd M * (M ^ ((n + 1) - 1 - j))) n).symm

theorem pin_pinpd_trace {a : ℕ} (M : Matrix (Fin a) (Fin a) (Polynomial ℂ)) :
    (pinpd M).trace = (Matrix.trace M).derivative := by
  simp only [Matrix.trace, Matrix.diag_apply, pinpd]
  exact Polynomial.derivative_sum.symm
-- Section E: the path A t = Y + t • Z, its Gram matrix and derivatives

def pinA {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) : Matrix (Fin p) (Fin q) ℂ :=
  Y + ((t : ℝ) : ℂ) • Z

def pinW {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  (pinA Y Z t)ᴴ * pinA Y Z t

def pinW1 {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Z ᴴ * pinA Y Z t + (pinA Y Z t)ᴴ * Z

noncomputable def pinWp {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin q) (Fin q) (Polynomial ℂ) := fun i j =>
  Polynomial.C ((Y ᴴ * Y) i j) + Polynomial.C ((Y ᴴ * Z) i j) * Polynomial.X
    + Polynomial.C ((Z ᴴ * Y) i j) * Polynomial.X + Polynomial.C ((Z ᴴ * Z) i j) * Polynomial.X ^ 2

theorem pinA_zero {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) : pinA Y Z 0 = Y := by
  simp only [pinA, Complex.ofReal_zero, zero_smul, add_zero]

theorem pinW_zero {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) : pinW Y Z 0 = Y ᴴ * Y := by
  rw [pinW, pinA_zero]

theorem pinW1_zero {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) :
    pinW1 Y Z 0 = Z ᴴ * Y + Y ᴴ * Z := by
  rw [pinW1, pinA_zero]

theorem pin_star_ofReal (t : ℝ) : star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by simp

theorem pinW_expand {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinW Y Z t = Y ᴴ * Y + ((t : ℝ) : ℂ) • (Y ᴴ * Z) + ((t : ℝ) : ℂ) • (Z ᴴ * Y)
      + (((t : ℝ) : ℂ) * ((t : ℝ) : ℂ)) • (Z ᴴ * Z) := by
  simp only [pinW, pinA]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pin_star_ofReal]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  abel

theorem pinW1_expand {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinW1 Y Z t = Z ᴴ * Y + Y ᴴ * Z + (((2 * t : ℝ) : ℂ)) • (Z ᴴ * Z) := by
  simp only [pinW1, pinA]
  rw [Matrix.mul_add, Matrix.mul_smul]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pin_star_ofReal]
  rw [Matrix.add_mul, Matrix.smul_mul]
  have h2t : (((2 * t : ℝ) : ℂ)) = ((t : ℝ) : ℂ) + ((t : ℝ) : ℂ) := by push_cast; ring
  rw [h2t, add_smul]
  abel

theorem pinW_diff {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinW Y Z t - pinW Y Z 0 = ((t : ℝ) : ℂ) • (Z ᴴ * pinA Y Z t + (pinA Y Z 0) ᴴ * Z) := by
  rw [pinW_expand, pinW_zero, pinA_zero]
  have hz : (((t : ℝ) : ℂ) * ((t : ℝ) : ℂ)) • (Z ᴴ * Z)
      = ((t : ℝ) : ℂ) • (((t : ℝ) : ℂ) • (Z ᴴ * Z)) := by rw [smul_smul]
  rw [hz]
  have hl : Y ᴴ * Y + ((t : ℝ) : ℂ) • (Y ᴴ * Z) + ((t : ℝ) : ℂ) • (Z ᴴ * Y)
        + ((t : ℝ) : ℂ) • (((t : ℝ) : ℂ) • (Z ᴴ * Z)) - Y ᴴ * Y
      = ((t : ℝ) : ℂ) • (Y ᴴ * Z) + ((t : ℝ) : ℂ) • (Z ᴴ * Y)
          + ((t : ℝ) : ℂ) • (((t : ℝ) : ℂ) • (Z ᴴ * Z)) := by abel
  rw [hl]
  have hinner : Z ᴴ * pinA Y Z t + Y ᴴ * Z
      = Z ᴴ * Y + ((t : ℝ) : ℂ) • (Z ᴴ * Z) + Y ᴴ * Z := by
    simp only [pinA]
    rw [Matrix.mul_add, Matrix.mul_smul]
    try abel
  rw [hinner]
  simp only [smul_add]
  abel

theorem pinW1_diff {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinW1 Y Z t - pinW1 Y Z 0 = ((t : ℝ) : ℂ) • (((2 : ℂ) • (Z ᴴ * Z))) := by
  rw [pinW1_expand, pinW1_zero]
  have hs : Z ᴴ * Y + Y ᴴ * Z + (((2 * t : ℝ) : ℂ)) • (Z ᴴ * Z) - (Z ᴴ * Y + Y ᴴ * Z)
      = (((2 * t : ℝ) : ℂ)) • (Z ᴴ * Z) := by abel
  rw [hs]
  have h2t : (((2 * t : ℝ) : ℂ)) = ((t : ℝ) : ℂ) * (2 : ℂ) := by push_cast; ring
  rw [h2t, mul_smul]

theorem pin_eval_Wp {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinev ((t : ℝ) : ℂ) (pinWp Y Z) = pinW Y Z t := by
  rw [pinW_expand]
  funext i j
  simp only [pinev, pinWp, Matrix.add_apply, Matrix.smul_apply, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_zero, Polynomial.eval_one]
  push_cast
  ring

theorem pin_eval_pd_Wp {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) :
    pinev ((t : ℝ) : ℂ) (pinpd (pinWp Y Z)) = pinW1 Y Z t := by
  rw [pinW1_expand]
  funext i j
  simp only [pinev, pinpd, pinWp, Matrix.add_apply, Matrix.smul_apply, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_pow, mul_zero, zero_mul, add_zero,
    one_mul, mul_one, Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, pow_one]
  push_cast
  ring
-- Section F: derivative of the trace polynomial and vanishing of the first variation

theorem pin_eval_sum_f {ι : Type} (s : Finset ι) (x : ℂ) (f : ι → Polynomial ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

theorem pin_trace_cyc {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) (j m : ℕ) (h : j ≤ m) :
    ((A ^ j) * B * (A ^ (m - j))).trace = (B * (A ^ m)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (A ^ j) (B * A ^ (m - j))]
  rw [Matrix.mul_assoc]
  have hE : (A ^ (m - j)) * (A ^ j) = A ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hE]

theorem pin_Gderiv {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (n : ℕ) (t : ℝ) :
    (((pinWp Y Z) ^ n).trace).derivative.eval ((t : ℝ) : ℂ)
      = (n : ℂ) * ((pinW1 Y Z t * (pinW Y Z t) ^ (n - 1)).trace) := by
  have h1 : (((pinWp Y Z) ^ n).trace).derivative = (pinpd ((pinWp Y Z) ^ n)).trace :=
    (pin_pinpd_trace ((pinWp Y Z) ^ n)).symm
  rw [h1, pin_pinpd_pow, trace_sum, pin_eval_sum_f]
  have hterm : ∀ j ∈ Finset.range n,
      (((pinWp Y Z) ^ j * pinpd (pinWp Y Z) * (pinWp Y Z) ^ (n - 1 - j)).trace).eval ((t : ℝ) : ℂ)
        = ((pinW1 Y Z t * (pinW Y Z t) ^ (n - 1)).trace) := by
    intro j hj
    have hjn : j ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    rw [pin_pinev_trace]
    have hp : pinev ((t : ℝ) : ℂ) ((pinWp Y Z) ^ j * pinpd (pinWp Y Z) * (pinWp Y Z) ^ (n - 1 - j))
        = (pinW Y Z t) ^ j * pinW1 Y Z t * (pinW Y Z t) ^ (n - 1 - j) := by
      rw [pin_pinev_mul, pin_pinev_mul, pin_pinev_pow, pin_pinev_pow, pin_eval_Wp, pin_eval_pd_Wp]
    rw [hp]
    exact pin_trace_cyc (pinW Y Z t) (pinW1 Y Z t) j (n - 1) hjn
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]

theorem pin_Gderiv_zero {p q k n : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0) (hQ3 : ∑ i : Fin k, Q i = 1)
    (hYHY : blk Q (Y ᴴ * Y))
    (hYZ : ∀ a : Fin k, Q a * (Y ᴴ * Z) * Q a = 0) (hZY : ∀ a : Fin k, Q a * (Z ᴴ * Y) * Q a = 0) :
    (((pinWp Y Z) ^ n).trace).derivative.eval 0 = 0 := by
  have hg := pin_Gderiv Y Z n 0
  rw [Complex.ofReal_zero] at hg
  rw [hg, pinW1_zero, pinW_zero]
  have hadd : ((Z ᴴ * Y + Y ᴴ * Z) * (Y ᴴ * Y) ^ (n - 1)).trace
      = ((Z ᴴ * Y) * (Y ᴴ * Y) ^ (n - 1)).trace + ((Y ᴴ * Z) * (Y ᴴ * Y) ^ (n - 1)).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
  rw [hadd]
  have hb1 : ((Z ᴴ * Y) * (Y ᴴ * Y) ^ (n - 1)).trace = 0 := by
    rw [trace_mul_comm]
    exact trace_vanish Q hQ3 (blk_pow Q hQ2 hQ3 hYHY (n - 1)) hZY
  have hb2 : ((Y ᴴ * Z) * (Y ᴴ * Y) ^ (n - 1)).trace = 0 := by
    rw [trace_mul_comm]
    exact trace_vanish Q hQ3 (blk_pow Q hQ2 hQ3 hYHY (n - 1)) hYZ
  rw [hb1, hb2, add_zero]
  ring

theorem pin_pow_sub {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ) (m : ℕ) :
    A ^ m - B ^ m = ∑ j ∈ Finset.range m, (A ^ j) * (A - B) * (B ^ (m - 1 - j)) := by
  induction m with
  | zero => simp only [pow_zero, sub_self]; rfl
  | succ m ih =>
    have hAB : A ^ (m + 1) - B ^ (m + 1) = A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
      rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hAB, ih]
    have hsum : A * (∑ j ∈ Finset.range m, (A ^ j) * (A - B) * (B ^ (m - 1 - j)))
        = ∑ j ∈ Finset.range m, A * ((A ^ j) * (A - B) * (B ^ (m - 1 - j))) :=
      Finset.mul_sum (Finset.range m) (fun j : ℕ => (A ^ j) * (A - B) * (B ^ (m - 1 - j))) A
    rw [hsum]
    have hterm : ∀ j ∈ Finset.range m,
        A * ((A ^ j) * (A - B) * (B ^ (m - 1 - j)))
          = (A ^ (j + 1)) * (A - B) * (B ^ ((m + 1) - 1 - (j + 1))) := by
      intro j hj
      have hE : (m + 1) - 1 - (j + 1) = m - 1 - j := by omega
      have hA : A * (A ^ j) = A ^ (j + 1) := (pow_succ' A j).symm
      calc A * ((A ^ j) * (A - B) * (B ^ (m - 1 - j)))
          = (A * (A ^ j * (A - B))) * (B ^ (m - 1 - j)) := by rw [← Matrix.mul_assoc]
        _ = (A * (A ^ j) * (A - B)) * (B ^ (m - 1 - j)) := by rw [← Matrix.mul_assoc]
        _ = (A ^ (j + 1)) * (A - B) * (B ^ (m - 1 - j)) := by rw [hA]
        _ = (A ^ (j + 1)) * (A - B) * (B ^ ((m + 1) - 1 - (j + 1))) := by rw [hE]
    rw [Finset.sum_congr rfl hterm]
    have htail : (A - B) * (B ^ m) = (A ^ 0) * (A - B) * (B ^ ((m + 1) - 1 - 0)) := by
      have hE : (m + 1) - 1 - 0 = m := by omega
      rw [hE, pow_zero, Matrix.one_mul]
    rw [htail]
    have hsA : (∑ j ∈ Finset.range (m + 1), (A ^ j) * (A - B) * (B ^ ((m + 1) - 1 - j)))
        = (∑ j ∈ Finset.range m, (A ^ (j + 1)) * (A - B) * (B ^ ((m + 1) - 1 - (j + 1))))
            + (A ^ 0) * (A - B) * (B ^ ((m + 1) - 1 - 0)) :=
      Finset.sum_range_succ' (fun l : ℕ => (A ^ l) * (A - B) * (B ^ ((m + 1) - 1 - l))) m
    rw [← hsA]
-- Section G: word bounds, derivative bound, integration, master theorem
-- (full rewrite of an earlier draft of this section)

theorem hs_nonneg {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℂ) : 0 ≤ hsN T :=
  Real.sqrt_nonneg _

theorem pin_word_trace_le {q : ℕ} (U V : Matrix (Fin q) (Fin q) ℂ) (hz : ℝ)
    (hU : hsN U ≤ hz) (hV : hsN V ≤ hz) : ‖(U * V).trace‖ ≤ hz ^ 2 := by
  refine le_trans (norm_trace_mul_le U V) ?_
  have h1 : hsN U * hsN V ≤ hz * hz :=
    mul_le_mul hU hV (hs_nonneg V) (le_trans (hs_nonneg U) hU)
  rw [pow_two]
  exact h1

theorem pin_hs_ZA {p q : ℕ} (Z A : Matrix (Fin p) (Fin q) ℂ) (hA : cn A)
    (V : Matrix (Fin q) (Fin q) ℂ) (hV : cn V) : hsN ((Z ᴴ * A) * V) ≤ hsN Z := by
  refine le_trans (hs_mul_le_right (Z ᴴ * A) ?_) ?_
  · exact cn_conjTranspose hV
  · refine le_trans (hs_mul_le_right (Z ᴴ) ?_) ?_
    · exact cn_conjTranspose hA
    · exact le_of_eq (hs_conjTranspose Z)

theorem pin_hs_AZ {p q : ℕ} (A Z : Matrix (Fin p) (Fin q) ℂ) (hA : cn A)
    (V : Matrix (Fin q) (Fin q) ℂ) (hV : cn V) : hsN ((A ᴴ * Z) * V) ≤ hsN Z := by
  refine le_trans (hs_mul_le_right (A ᴴ * Z) ?_) ?_
  · exact cn_conjTranspose hV
  · exact hs_mul_le_left (cn_conjTranspose hA) Z

theorem pin_hs_ZV {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ)
    (V : Matrix (Fin q) (Fin q) ℂ) (hV : cn V) : hsN (Z * V) ≤ hsN Z :=
  hs_mul_le_right Z (cn_conjTranspose hV)

theorem pin_quad_bound {p q : ℕ} (Z A B : Matrix (Fin p) (Fin q) ℂ) (hA : cn A) (hB : cn B)
    (W W0 : Matrix (Fin q) (Fin q) ℂ) (hW : cn W) (hW0 : cn W0) (j m : ℕ) :
    ‖((((Z ᴴ * A) + (A ᴴ * Z)) * W ^ j * ((Z ᴴ * A) + (B ᴴ * Z)) * W0 ^ m)).trace‖
      ≤ 4 * hsN Z ^ 2 := by
  have hWj : cn (W ^ j) := cn_pow hW j
  have hW0m : cn (W0 ^ m) := cn_pow hW0 m
  have b1 : ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖ ≤ hsN Z ^ 2 := by
    have h : ((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m)
        = ((Z ᴴ * A) * W ^ j) * ((Z ᴴ * A) * W0 ^ m) := by noncomm_ring
    rw [h]
    exact pin_word_trace_le ((Z ᴴ * A) * W ^ j) ((Z ᴴ * A) * W0 ^ m) (hsN Z)
      (pin_hs_ZA Z A hA (W ^ j) hWj) (pin_hs_ZA Z A hA (W0 ^ m) hW0m)
  have b2 : ‖((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖ ≤ hsN Z ^ 2 := by
    have h : ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m)
        = ((Z ᴴ * A) * W ^ j) * ((B ᴴ * Z) * W0 ^ m) := by noncomm_ring
    rw [h]
    exact pin_word_trace_le ((Z ᴴ * A) * W ^ j) ((B ᴴ * Z) * W0 ^ m) (hsN Z)
      (pin_hs_ZA Z A hA (W ^ j) hWj) (pin_hs_AZ B Z hB (W0 ^ m) hW0m)
  have b3 : ‖((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖ ≤ hsN Z ^ 2 := by
    have h : ((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m)
        = ((A ᴴ * Z) * W ^ j) * ((Z ᴴ * A) * W0 ^ m) := by noncomm_ring
    rw [h]
    exact pin_word_trace_le ((A ᴴ * Z) * W ^ j) ((Z ᴴ * A) * W0 ^ m) (hsN Z)
      (pin_hs_AZ A Z hA (W ^ j) hWj) (pin_hs_ZA Z A hA (W0 ^ m) hW0m)
  have b4 : ‖((A ᴴ * Z) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖ ≤ hsN Z ^ 2 := by
    have h : ((A ᴴ * Z) * W ^ j * (B ᴴ * Z) * W0 ^ m)
        = ((A ᴴ * Z) * W ^ j) * ((B ᴴ * Z) * W0 ^ m) := by noncomm_ring
    rw [h]
    exact pin_word_trace_le ((A ᴴ * Z) * W ^ j) ((B ᴴ * Z) * W0 ^ m) (hsN Z)
      (pin_hs_AZ A Z hA (W ^ j) hWj) (pin_hs_AZ B Z hB (W0 ^ m) hW0m)
  have hexp : (((Z ᴴ * A) + (A ᴴ * Z)) * W ^ j * ((Z ᴴ * A) + (B ᴴ * Z)) * W0 ^ m)
      = ((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m) + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m)
          + ((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m) + ((A ᴴ * Z) * W ^ j * (B ᴴ * Z) * W0 ^ m) := by
    noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hnorm : ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
        + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace
        + ((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
        + ((A ᴴ * Z) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖
      ≤ ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
          + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace
          + ((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖
          + ‖((A ᴴ * Z) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖ :=
    norm_add_le _ _
  have hnorm2 : ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
        + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace
        + ((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖
      ≤ ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
          + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖
          + ‖((A ᴴ * Z) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖ :=
    norm_add_le _ _
  have hnorm3 : ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace
        + ((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖
      ≤ ‖((Z ᴴ * A) * W ^ j * (Z ᴴ * A) * W0 ^ m).trace‖
          + ‖((Z ᴴ * A) * W ^ j * (B ᴴ * Z) * W0 ^ m).trace‖ :=
    norm_add_le _ _
  refine le_trans hnorm ?_
  have h4 : (4 : ℝ) * hsN Z ^ 2
      = hsN Z ^ 2 + hsN Z ^ 2 + hsN Z ^ 2 + hsN Z ^ 2 := by ring
  rw [h4]
  linarith

theorem pin_cont_eval (p : Polynomial ℂ) : Continuous (fun y : ℝ => p.eval ((y : ℝ) : ℂ)) := by
  apply continuous_iff_continuousAt.2
  intro x
  exact (Polynomial.hasDerivAt p ((x : ℝ) : ℂ)).comp_ofReal.continuousAt

theorem pin_ftc (G : Polynomial ℂ) :
    (∫ t in (0 : ℝ)..1, G.derivative.eval ((t : ℝ) : ℂ))
      = G.eval ((1 : ℝ) : ℂ) - G.eval ((0 : ℝ) : ℂ) := by
  have hd : ∀ x : ℝ, x ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (fun y : ℝ => G.eval ((y : ℝ) : ℂ))
        ((fun y : ℝ => G.derivative.eval ((y : ℝ) : ℂ)) x) x := by
    intro x _
    exact (Polynomial.hasDerivAt G ((x : ℝ) : ℂ)).comp_ofReal
  have hint : IntervalIntegrable (fun y : ℝ => G.derivative.eval ((y : ℝ) : ℂ))
      MeasureTheory.volume (0:ℝ) 1 :=
    (pin_cont_eval G.derivative).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

theorem pin_half : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by
  have hd : ∀ x : ℝ, x ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((fun y : ℝ => y) x) x := by
    intro x _
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => y) MeasureTheory.volume (0:ℝ) 1 :=
    (continuous_id : Continuous (fun y : ℝ => y)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simpa using h

theorem pin_G_eval {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (n : ℕ) (t : ℝ) :
    (((pinWp Y Z) ^ n).trace).eval ((t : ℝ) : ℂ) = (((pinW Y Z t) ^ n).trace) := by
  rw [pin_pinev_trace, pin_pinev_pow, pin_eval_Wp]

theorem pin_W10_trace {p q k : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0) (hQ3 : ∑ i : Fin k, Q i = 1)
    (hYHY : blk Q (Y ᴴ * Y)) (hYZ : ∀ a : Fin k, Q a * (Y ᴴ * Z) * Q a = 0)
    (hZY : ∀ a : Fin k, Q a * (Z ᴴ * Y) * Q a = 0) (m : ℕ) :
    ((pinW1 Y Z 0) * (pinW Y Z 0) ^ m).trace = 0 := by
  have hw : pinW1 Y Z 0 * (pinW Y Z 0) ^ m
      = (Z ᴴ * Y + Y ᴴ * Z) * (Y ᴴ * Y) ^ m := by
    rw [pinW1_zero, pinW_zero]
  rw [hw, Matrix.add_mul, Matrix.trace_add]
  have hb1 : ((Z ᴴ * Y) * (Y ᴴ * Y) ^ m).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_vanish Q hQ3 (blk_pow Q hQ2 hQ3 hYHY m) hZY
  have hb2 : ((Y ᴴ * Z) * (Y ᴴ * Y) ^ m).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_vanish Q hQ3 (blk_pow Q hQ2 hQ3 hYHY m) hYZ
  rw [hb1, hb2, add_zero]

theorem pin_word_quad {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hY : cn Y) (hAt : cn (pinA Y Z t)) (hWt : cn (pinW Y Z t)) (hW0 : cn (pinW Y Z 0))
    (j m : ℕ) :
    ‖(pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0) * (pinW Y Z 0) ^ m)).trace‖
      ≤ 4 * t * hsN Z ^ 2 := by
  have hassoc : pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0) * (pinW Y Z 0) ^ m)
      = (pinW1 Y Z t * (pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)) * (pinW Y Z 0) ^ m := by
    noncomm_ring
  have hmain : (pinW1 Y Z t * (pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)) * (pinW Y Z 0) ^ m
      = ((t : ℝ) : ℂ) • ((((Z ᴴ * pinA Y Z t) + ((pinA Y Z t) ᴴ * Z)) * (pinW Y Z t) ^ j
            * ((Z ᴴ * pinA Y Z t) + ((pinA Y Z 0) ᴴ * Z))) * (pinW Y Z 0) ^ m) := by
    rw [pinW_diff, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [hassoc, hmain, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht]
  have hquad : ‖((((Z ᴴ * pinA Y Z t) + ((pinA Y Z t) ᴴ * Z)) * (pinW Y Z t) ^ j
        * ((Z ᴴ * pinA Y Z t) + ((pinA Y Z 0) ᴴ * Z)) * (pinW Y Z 0) ^ m)).trace‖
      ≤ 4 * hsN Z ^ 2 := by
    have hB : cn (pinA Y Z 0) := by
      rw [pinA_zero]
      exact hY
    exact pin_quad_bound Z (pinA Y Z t) (pinA Y Z 0) hAt hB (pinW Y Z t) (pinW Y Z 0) hWt hW0 j m
  refine le_trans (mul_le_mul_of_nonneg_left hquad ht) ?_
  exact le_of_eq (by ring)

theorem pin_word_lin {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hW0 : cn (pinW Y Z 0)) (m : ℕ) :
    ‖((pinW1 Y Z t - pinW1 Y Z 0) * (pinW Y Z 0) ^ m).trace‖ ≤ 2 * t * hsN Z ^ 2 := by
  have hmain : (pinW1 Y Z t - pinW1 Y Z 0) * (pinW Y Z 0) ^ m
      = (((t : ℝ) : ℂ) * (2 : ℂ)) • ((Z ᴴ * Z) * (pinW Y Z 0) ^ m) := by
    rw [pinW1_diff, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have hzz : ‖((Z ᴴ * Z) * (pinW Y Z 0) ^ m).trace‖ ≤ hsN Z ^ 2 := by
    have he : (Z ᴴ * Z) * (pinW Y Z 0) ^ m = Z ᴴ * (Z * (pinW Y Z 0) ^ m) := by
      rw [← Matrix.mul_assoc]
    rw [he]
    refine le_trans (norm_trace_mul_le (Z ᴴ) (Z * (pinW Y Z 0) ^ m)) ?_
    have h1 : hsN (Z ᴴ) * hsN (Z * (pinW Y Z 0) ^ m) ≤ hsN Z * hsN Z :=
      mul_le_mul (le_of_eq (hs_conjTranspose Z))
        (pin_hs_ZV Z ((pinW Y Z 0) ^ m) (cn_pow hW0 m)) (hs_nonneg _) (hs_nonneg _)
    rw [pow_two]
    exact h1
  rw [hmain, Matrix.trace_smul, norm_smul]
  have hsc : ‖(((t : ℝ) : ℂ) * (2 : ℂ))‖ = t * 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hsc]
  refine le_trans (mul_le_mul_of_nonneg_left hzz (mul_nonneg ht (by norm_num))) ?_
  exact le_of_eq (by ring)

theorem pin_word_sum {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hY : cn Y) (hAt : cn (pinA Y Z t)) (hWt : cn (pinW Y Z t)) (hW0 : cn (pinW Y Z 0))
    (n : ℕ) :
    ‖(pinW1 Y Z t * ((pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1))).trace‖
      ≤ ((4 * (n - 1) : ℕ) : ℝ) * t * hsN Z ^ 2 := by
  have hsub : (pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1)
      = ∑ j ∈ Finset.range (n - 1),
          ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0) * (pinW Y Z 0) ^ ((n - 1) - 1 - j)) :=
    pin_pow_sub (pinW Y Z t) (pinW Y Z 0) (n - 1)
  have hmul : pinW1 Y Z t * ((pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1))
      = ∑ j ∈ Finset.range (n - 1),
          (pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
            * (pinW Y Z 0) ^ ((n - 1) - 1 - j))) := by
    rw [hsub]
    exact Finset.mul_sum (Finset.range (n - 1))
      (fun j : ℕ => (pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
        * (pinW Y Z 0) ^ ((n - 1) - 1 - j)) (pinW1 Y Z t)
  have htrace : (pinW1 Y Z t * ((pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1))).trace
      = ∑ j ∈ Finset.range (n - 1),
          (pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
            * (pinW Y Z 0) ^ ((n - 1) - 1 - j))).trace := by
    rw [hmul, Matrix.trace_sum]
  rw [htrace]
  have hnorm : ‖∑ j ∈ Finset.range (n - 1),
        (pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
          * (pinW Y Z 0) ^ ((n - 1) - 1 - j))).trace‖
      ≤ ∑ j ∈ Finset.range (n - 1),
        ‖(pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
          * (pinW Y Z 0) ^ ((n - 1) - 1 - j))).trace‖ :=
    norm_sum_le (Finset.range (n - 1)) _
  refine le_trans hnorm ?_
  have hterm : ∀ j ∈ Finset.range (n - 1),
      ‖(pinW1 Y Z t * ((pinW Y Z t) ^ j * (pinW Y Z t - pinW Y Z 0)
          * (pinW Y Z 0) ^ ((n - 1) - 1 - j))).trace‖ ≤ 4 * t * hsN Z ^ 2 := by
    intro j _
    exact pin_word_quad Y Z t ht hY hAt hWt hW0 j ((n - 1) - 1 - j)
  have hsum := Finset.sum_le_sum hterm
  have hconst : (∑ j ∈ Finset.range (n - 1), (4 * t * hsN Z ^ 2))
      = ((n - 1 : ℕ) : ℝ) * (4 * t * hsN Z ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_trans hsum ?_
  rw [hconst]
  exact le_of_eq (by push_cast; ring)

theorem pin_tr_split {q : ℕ} (W1 W10 W W0 : Matrix (Fin q) (Fin q) ℂ) (m : ℕ)
    (h10 : (W10 * W0 ^ m).trace = 0) :
    (W1 * W ^ m).trace = (W1 * (W ^ m - W0 ^ m)).trace + ((W1 - W10) * W0 ^ m).trace := by
  have e1 : W1 * W ^ m = W1 * (W ^ m - W0 ^ m) + W1 * W0 ^ m := by
    rw [Matrix.mul_sub]
    abel
  have e2 : W1 * W0 ^ m = (W1 - W10) * W0 ^ m + W10 * W0 ^ m := by
    rw [Matrix.sub_mul]
    abel
  rw [e1, Matrix.trace_add, e2, Matrix.trace_add, h10, add_zero]

theorem pin_key_bound {p q : ℕ} (Y Z : Matrix (Fin p) (Fin q) ℂ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hY : cn Y) (hAt : cn (pinA Y Z t)) (hWt : cn (pinW Y Z t)) (hW0 : cn (pinW Y Z 0))
    (h10 : ((pinW1 Y Z 0) * (pinW Y Z 0) ^ (n - 1)).trace = 0) :
    ‖(pinW1 Y Z t * (pinW Y Z t) ^ (n - 1)).trace‖
      ≤ ((4 * (n - 1) + 2 : ℕ) : ℝ) * t * hsN Z ^ 2 := by
  have hsplit : (pinW1 Y Z t * (pinW Y Z t) ^ (n - 1)).trace
      = (pinW1 Y Z t * ((pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1))).trace
          + ((pinW1 Y Z t - pinW1 Y Z 0) * (pinW Y Z 0) ^ (n - 1)).trace :=
    pin_tr_split (pinW1 Y Z t) (pinW1 Y Z 0) (pinW Y Z t) (pinW Y Z 0) (n - 1) h10
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hA : ‖(pinW1 Y Z t * ((pinW Y Z t) ^ (n - 1) - (pinW Y Z 0) ^ (n - 1))).trace‖
      ≤ ((4 * (n - 1) : ℕ) : ℝ) * t * hsN Z ^ 2 :=
    pin_word_sum Y Z t ht hY hAt hWt hW0 n
  have hB : ‖((pinW1 Y Z t - pinW1 Y Z 0) * (pinW Y Z 0) ^ (n - 1)).trace‖
      ≤ 2 * t * hsN Z ^ 2 :=
    pin_word_lin Y Z t ht hW0 (n - 1)
  refine le_trans (add_le_add hA hB) ?_
  exact le_of_eq (by push_cast; ring)

theorem pin_Gderiv_bound {p q k : ℕ} (n : ℕ) (Y Z : Matrix (Fin p) (Fin q) ℂ) (t : ℝ)
    (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0) (hQ3 : ∑ i : Fin k, Q i = 1)
    (hYHY : blk Q (Y ᴴ * Y)) (hYZ : ∀ a : Fin k, Q a * (Y ᴴ * Z) * Q a = 0)
    (hZY : ∀ a : Fin k, Q a * (Z ᴴ * Y) * Q a = 0)
    (hY : cn Y) (hAt : cn (pinA Y Z t)) (hWt : cn (pinW Y Z t)) (hW0 : cn (pinW Y Z 0))
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(((pinWp Y Z) ^ n).trace).derivative.eval ((t : ℝ) : ℂ)‖
      ≤ ((n * (4 * n - 2) : ℕ) : ℝ) * t * hsN Z ^ 2 := by
  have h10 : ((pinW1 Y Z 0) * (pinW Y Z 0) ^ (n - 1)).trace = 0 :=
    pin_W10_trace Y Z Q hQ2 hQ3 hYHY hYZ hZY (n - 1)
  have hkey : ‖(pinW1 Y Z t * (pinW Y Z t) ^ (n - 1)).trace‖
      ≤ ((4 * (n - 1) + 2 : ℕ) : ℝ) * t * hsN Z ^ 2 :=
    pin_key_bound Y Z n t ht hY hAt hWt hW0 h10
  have hg := pin_Gderiv Y Z n t
  rw [hg, norm_mul, Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg n)) ?_
  have hcast : ((n : ℝ)) * (((4 * (n - 1) + 2 : ℕ) : ℝ))
      = ((n * (4 * (n - 1) + 2) : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
  have harith : ((n : ℝ)) * (((4 * (n - 1) + 2 : ℕ) : ℝ) * t * hsN Z ^ 2)
      = ((n * (4 * (n - 1) + 2) : ℕ) : ℝ) * t * hsN Z ^ 2 := by
    calc ((n : ℝ)) * (((4 * (n - 1) + 2 : ℕ) : ℝ) * t * hsN Z ^ 2)
        = (((n : ℝ)) * (((4 * (n - 1) + 2 : ℕ) : ℝ))) * t * hsN Z ^ 2 := by ring
      _ = ((n * (4 * (n - 1) + 2) : ℕ) : ℝ) * t * hsN Z ^ 2 := by rw [hcast]
  rw [harith]
  have keyN : n * (4 * (n - 1) + 2) = n * (4 * n - 2) := by
    rcases n with _ | m
    · rfl
    · have e1 : (m + 1) - 1 = m := by omega
      have e2 : 4 * (m + 1) - 2 = 4 * m + 2 := by omega
      rw [e1, e2]
  rw [keyN]
  try exact le_rfl

theorem pin_master {p q n k : ℕ} (X : Matrix (Fin p) (Fin q) ℂ)
    (P : Fin k → Matrix (Fin p) (Fin p) ℂ) (Q : Fin k → Matrix (Fin q) (Fin q) ℂ)
    (hP1 : ∀ i : Fin k, (P i) ᴴ = P i)
    (hP2 : ∀ i j : Fin k, P i * P j = if i = j then P i else 0)
    (hP3 : ∑ i : Fin k, P i = 1)
    (hQ1 : ∀ i : Fin k, (Q i) ᴴ = Q i)
    (hQ2 : ∀ i j : Fin k, Q i * Q j = if i = j then Q i else 0)
    (hQ3 : ∑ i : Fin k, Q i = 1)
    (hX : cn X) (Y : Matrix (Fin p) (Fin q) ℂ) (hY : Y = ∑ i : Fin k, P i * X * Q i) :
    ‖((X ᴴ * X) ^ n).trace - ((Y ᴴ * Y) ^ n).trace‖ ≤ n * (2 * n - 1) * hsN (X - Y) ^ 2 := by
  have hYcn : cn Y := by
    rw [hY]
    exact pin_cn_Y P Q hP1 hP2 hP3 hQ1 hQ2 hQ3 X hX
  have hAone : pinA Y (X - Y) 1 = X := by
    show Y + ((1 : ℝ) : ℂ) • (X - Y) = X
    rw [Complex.ofReal_one, one_smul, add_sub_cancel]
  have hcnA : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → cn (pinA Y (X - Y) t) := by
    intro t ht
    exact pin_cn_convex hX hYcn t ht.1 ht.2
  have hWt : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → cn (pinW Y (X - Y) t) := by
    intro t ht
    exact cn_mul (cn_conjTranspose (hcnA t ht)) (hcnA t ht)
  have hW0 : cn (pinW Y (X - Y) 0) := by
    rw [pinW_zero]
    exact cn_mul (cn_conjTranspose hYcn) hYcn
  have hYHY : blk Q (Y ᴴ * Y) := pinch_YHY_blk P Q hP1 hP2 hQ1 hQ2 X Y hY
  have hYZ : ∀ a : Fin k, Q a * (Y ᴴ * (X - Y)) * Q a = 0 :=
    fun a => pinch_YHZ_zero P Q hP1 hP2 hQ1 hQ2 X Y hY a
  have hZY : ∀ a : Fin k, Q a * ((X - Y) ᴴ * Y) * Q a = 0 :=
    fun a => pinch_ZHY_zero P Q hP1 hP2 hQ1 hQ2 X Y hY a
  have hderiv : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖(((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((t : ℝ) : ℂ)‖
        ≤ ((n * (4 * n - 2) : ℕ) : ℝ) * t * hsN (X - Y) ^ 2 := by
    intro t ht
    exact pin_Gderiv_bound n Y (X - Y) t Q hQ2 hQ3 hYHY hYZ hZY hYcn (hcnA t ht)
      (hWt t ht) hW0 ht.1 ht.2
  have hG1 : (((pinWp Y (X - Y)) ^ n).trace).eval ((1 : ℝ) : ℂ) = ((X ᴴ * X) ^ n).trace := by
    rw [pin_G_eval]
    have hw : pinW Y (X - Y) 1 = X ᴴ * X := by
      show (pinA Y (X - Y) 1) ᴴ * pinA Y (X - Y) 1 = X ᴴ * X
      rw [hAone]
    rw [hw]
  have hG0 : (((pinWp Y (X - Y)) ^ n).trace).eval ((0 : ℝ) : ℂ) = ((Y ᴴ * Y) ^ n).trace := by
    rw [pin_G_eval, pinW_zero]
  have hftc : (∫ t in (0 : ℝ)..1, (((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((t : ℝ) : ℂ))
      = (((pinWp Y (X - Y)) ^ n).trace).eval ((1 : ℝ) : ℂ)
          - (((pinWp Y (X - Y)) ^ n).trace).eval ((0 : ℝ) : ℂ) :=
    pin_ftc (((pinWp Y (X - Y)) ^ n).trace)
  have hnorm : ‖(∫ t in (0 : ℝ)..1,
        (((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((t : ℝ) : ℂ))‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((t : ℝ) : ℂ)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
  have hmono : (∫ t in (0 : ℝ)..1,
        ‖(((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((t : ℝ) : ℂ)‖)
      ≤ ∫ t in (0 : ℝ)..1, (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * t := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ ?_
    · have hc : Continuous (fun y : ℝ =>
          (((pinWp Y (X - Y)) ^ n).trace).derivative.eval ((y : ℝ) : ℂ)) :=
        pin_cont_eval _
      exact (continuous_norm.comp hc).intervalIntegrable _ _
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · intro x hx
      have hb := hderiv x ⟨hx.1, hx.2⟩
      have hr : ((n * (4 * n - 2) : ℕ) : ℝ) * x * hsN (X - Y) ^ 2
          = (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * x := by ring
      rw [← hr]
      exact hb
  have hconst : (∫ t in (0 : ℝ)..1, (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * t)
      = (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * (1 / 2) := by
    have h1 : (∫ t in (0 : ℝ)..1, (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * t)
        = (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * (∫ t in (0 : ℝ)..1, t) :=
      intervalIntegral.integral_const_mul _ (fun t : ℝ => t)
    rw [h1, pin_half]
  have hchain : ‖(((pinWp Y (X - Y)) ^ n).trace).eval ((1 : ℝ) : ℂ)
        - (((pinWp Y (X - Y)) ^ n).trace).eval ((0 : ℝ) : ℂ)‖
      ≤ (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * (1 / 2) := by
    rw [← hftc]
    exact le_trans hnorm (le_trans hmono (le_of_eq hconst))
  have keyN2 : n * (4 * n - 2) = 2 * (n * (2 * n - 1)) := by
    rcases n with _ | m
    · rfl
    · have e1 : 4 * (m + 1) - 2 = 4 * m + 2 := by omega
      have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [e1, e2]
      ring
  have hfinal : (((n * (4 * n - 2) : ℕ) : ℝ) * hsN (X - Y) ^ 2) * (1 / 2)
      = ((n * (2 * n - 1) : ℕ) : ℝ) * hsN (X - Y) ^ 2 := by
    rw [keyN2]
    push_cast
    ring
  have hres : ‖((X ᴴ * X) ^ n).trace - ((Y ᴴ * Y) ^ n).trace‖
      ≤ ((n * (2 * n - 1) : ℕ) : ℝ) * hsN (X - Y) ^ 2 := by
    rw [← hG1, ← hG0]
    exact le_trans hchain (le_of_eq hfinal)
  have heq : ((n * (2 * n - 1) : ℕ) : ℝ) * hsN (X - Y) ^ 2
      = n * (2 * n - 1) * hsN (X - Y) ^ 2 := by
    rcases n with _ | m
    · norm_num
    · have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [e1]
      push_cast
      ring
  exact le_trans hres (le_of_eq heq)

theorem main : ∀ (p q n k : ℕ) (X : Matrix (Fin p) (Fin q) ℂ) (P : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (Q : Fin k → Matrix (Fin q) (Fin q) ℂ),
  let Contr : Matrix (Fin p) (Fin q) ℂ → Prop := fun T =>
    ∀ z : Fin q → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  let hs : Matrix (Fin p) (Fin q) ℂ → ℝ := fun T => Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)
  (∀ i, (P i) ᴴ = P i) → (∀ i j, P i * P j = if i = j then P i else 0) → ∑ i, P i = 1 →
  (∀ i, (Q i) ᴴ = Q i) → (∀ i j, Q i * Q j = if i = j then Q i else 0) → ∑ i, Q i = 1 →
  Contr X →
  let Y : Matrix (Fin p) (Fin q) ℂ := ∑ i, P i * X * Q i
  ‖((X ᴴ * X) ^ n).trace - ((Y ᴴ * Y) ^ n).trace‖ ≤ n * (2 * n - 1) * hs (X - Y) ^ 2 := by
  intro p q n k X P Q Contr hs hP1 hP2 hP3 hQ1 hQ2 hQ3 hX Y
  exact pin_master X P Q hP1 hP2 hP3 hQ1 hQ2 hQ3 hX Y rfl


end SphereLib.Internal.Region.TraceMomentPinchBound
