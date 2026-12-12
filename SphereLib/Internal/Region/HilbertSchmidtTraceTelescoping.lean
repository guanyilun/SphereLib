import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
open Matrix

/-! leaf HSTEL_whole of blueprint HSTEL -/

namespace SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping

def cN {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) : Prop :=
  ∀ z : Fin q → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re

noncomputable def hsN {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)

theorem norm2_eq {q : ℕ} (v : Fin q → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  show (∑ i, star (v i) * v i).re = _
  rw [Complex.re_sum]
  have hterm : ∀ i : Fin q, star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
    intro i
    rw [Complex.star_def, mul_comm]
    exact Complex.mul_conj _
  simp only [hterm, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem two_mul_re_le (x y : ℂ) : 2 * (star x * y).re ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h : 0 ≤ Complex.normSq (y - x) := Complex.normSq_nonneg _
  have hsub := Complex.normSq_sub y x
  simp only [Complex.normSq_eq_norm_sq] at h hsub
  have hxy : (star x * y).re = (y * starRingEnd ℂ x).re := by rw [mul_comm, starRingEnd_apply]
  linarith

theorem cN_bound {p q : ℕ} {T : Matrix (Fin p) (Fin q) ℂ} (hT : cN T) (z : Fin q → ℂ) :
    ∑ i, ‖(T *ᵥ z) i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
  have := hT z
  rw [norm2_eq, norm2_eq] at this
  exact this

theorem cN_one {q : ℕ} : cN (1 : Matrix (Fin q) (Fin q) ℂ) := by
  intro z
  rw [Matrix.one_mulVec]

theorem cN_mul {q r s : ℕ} {X : Matrix (Fin q) (Fin r) ℂ} {Y : Matrix (Fin r) (Fin s) ℂ}
    (hX : cN X) (hY : cN Y) : cN (X * Y) := by
  intro z
  rw [← Matrix.mulVec_mulVec]
  exact le_trans (hX (Y *ᵥ z)) (hY z)

theorem cN_pow {q : ℕ} {X : Matrix (Fin q) (Fin q) ℂ} (hX : cN X) (k : ℕ) : cN (X ^ k) := by
  induction k with
  | zero => exact cN_one
  | succ k ih => rw [pow_succ]; exact cN_mul ih hX

theorem hvj {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) (w : Fin p → ℂ) (j : Fin q) :
    (T.conjTranspose *ᵥ w) j = ∑ i, star (T i j) * w i := by
  simp [Matrix.mulVec_apply_eq_sum, Matrix.conjTranspose_apply]

theorem adjointness_gen {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) (w : Fin p → ℂ) (V : Fin q → ℂ)
    (hV : ∀ j, V j = ∑ i, star (T i j) * w i) :
    (∑ i, star (w i) * (∑ j, T i j * V j)) = ∑ j, star (V j) * V j := by
  have h1 : (∑ i, star (w i) * (∑ j, T i j * V j)) = ∑ i, ∑ j, star (w i) * (T i j * V j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h2 : (∑ i, star (w i) * (T i j * V j)) = (∑ i, star (w i) * T i j) * V j := by
    have h3 : (∑ i, star (w i) * (T i j * V j)) = ∑ i, (star (w i) * T i j) * V j :=
      Finset.sum_congr rfl (fun i _ => (mul_assoc (star (w i)) (T i j) (V j)).symm)
    rw [h3, ← Finset.sum_mul]
  rw [h2]
  have h4 : (∑ i, star (w i) * T i j) = star (V j) := by
    rw [hV, star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, star_star, mul_comm]
  rw [h4]

theorem adjointness {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) (w : Fin p → ℂ) :
    star w ⬝ᵥ (T *ᵥ (T.conjTranspose *ᵥ w)) = star (T.conjTranspose *ᵥ w) ⬝ᵥ (T.conjTranspose *ᵥ w) := by
  show (∑ i, star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i) =
    (∑ j, star ((T.conjTranspose *ᵥ w) j) * (T.conjTranspose *ᵥ w) j)
  have hA : (∑ i, star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i) =
      ∑ i, star (w i) * (∑ j, T i j * (T.conjTranspose *ᵥ w) j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_apply_eq_sum]
  rw [hA]
  exact adjointness_gen T w (T.conjTranspose *ᵥ w) (hvj T w)

theorem adj_bound {p q : ℕ} {T : Matrix (Fin p) (Fin q) ℂ} (hT : cN T) (w : Fin p → ℂ) :
    ∑ j, ‖(T.conjTranspose *ᵥ w) j‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  have hadj := adjointness T w
  have hre : (star w ⬝ᵥ (T *ᵥ (T.conjTranspose *ᵥ w))).re =
      ∑ i, (star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i).re := by
    show (∑ i, star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i).re = _
    rw [Complex.re_sum]
  have hterm : ∀ i : Fin p,
      2 * (star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i).re ≤ ‖w i‖ ^ 2 + ‖(T *ᵥ (T.conjTranspose *ᵥ w)) i‖ ^ 2 :=
    fun i => two_mul_re_le (w i) ((T *ᵥ (T.conjTranspose *ᵥ w)) i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have htwo : 2 * (star w ⬝ᵥ (T *ᵥ (T.conjTranspose *ᵥ w))).re =
      ∑ i, 2 * (star (w i) * (T *ᵥ (T.conjTranspose *ᵥ w)) i).re := by
    rw [hre, Finset.mul_sum]
  rw [← htwo, Finset.sum_add_distrib] at hsum
  have hcontr := cN_bound hT (T.conjTranspose *ᵥ w)
  have hkey := congrArg Complex.re hadj
  simp only [norm2_eq] at hkey
  linarith

theorem cN_adjoint {p q : ℕ} {T : Matrix (Fin p) (Fin q) ℂ} (hT : cN T) : cN T.conjTranspose := by
  intro w
  rw [norm2_eq, norm2_eq]
  exact adj_bound hT w

theorem hs_nonneg {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) : 0 ≤ hsN T :=
  Real.sqrt_nonneg _

theorem hs_conjTranspose {p q : ℕ} (T : Matrix (Fin p) (Fin q) ℂ) :
    hsN T.conjTranspose = hsN T := by
  unfold hsN
  congr 1
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm.symm

theorem hs_left {q r : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (hM : cN M) (X : Matrix (Fin q) (Fin r) ℂ) :
    hsN (M * X) ≤ hsN X := by
  unfold hsN
  apply Real.sqrt_le_sqrt
  calc (∑ i, ∑ j, ‖(M * X) i j‖ ^ 2) = ∑ j, ∑ i, ‖(M * X) i j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ‖(M *ᵥ (fun k => X k j)) i‖ ^ 2 := rfl
    _ ≤ ∑ j, ∑ i, ‖X i j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact cN_bound hM (fun k => X k j)
    _ = ∑ i, ∑ j, ‖X i j‖ ^ 2 := Finset.sum_comm

theorem cs_tr {p q : ℕ} (U : Matrix (Fin q) (Fin p) ℂ) (V : Matrix (Fin p) (Fin q) ℂ) :
    ‖(U * V).trace‖ ≤ hsN U * hsN V := by
  have hprodU : (∑ x : Fin q × Fin p, ‖U x.1 x.2‖ ^ 2) = ∑ i, ∑ j, ‖U i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hprodV : (∑ x : Fin q × Fin p, ‖V x.2 x.1‖ ^ 2) = ∑ i, ∑ j, ‖V i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have h1 : (U * V).trace = ∑ i : Fin q, ∑ j : Fin p, U i j * V j i := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [h1]
  have h2 : ‖(∑ i : Fin q, ∑ j : Fin p, U i j * V j i)‖
      ≤ ∑ x : Fin q × Fin p, ‖U x.1 x.2 * V x.2 x.1‖ := by
    rw [← Fintype.sum_prod_type (fun x : Fin q × Fin p => U x.1 x.2 * V x.2 x.1)]
    exact norm_sum_le _ _
  have h3 : (∑ x : Fin q × Fin p, ‖U x.1 x.2 * V x.2 x.1‖)
      ≤ ∑ x : Fin q × Fin p, ‖U x.1 x.2‖ * ‖V x.2 x.1‖ :=
    Finset.sum_le_sum (fun x _ => norm_mul_le _ _)
  have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x : Fin q × Fin p => ‖U x.1 x.2‖) (fun x : Fin q × Fin p => ‖V x.2 x.1‖)
  refine le_trans (le_trans h2 h3) (le_trans h4 ?_)
  unfold hsN
  rw [hprodU, hprodV]

theorem term_bound {p q : ℕ} (R : Matrix (Fin q) (Fin q) ℂ) (hR : cN R)
    (X : Matrix (Fin q) (Fin p) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) :
    ‖((R * X) * Y).trace‖ ≤ hsN X * hsN Y := by
  refine le_trans (cs_tr (R * X) Y) ?_
  exact mul_le_mul_of_nonneg_right (hs_left R hR X) (hs_nonneg Y)

theorem trace_cyc_form {p q : ℕ} (P Q : Matrix (Fin q) (Fin q) ℂ) (X : Matrix (Fin q) (Fin p) ℂ)
    (Y : Matrix (Fin p) (Fin q) ℂ) :
    ((P * (X * Y)) * Q).trace = ((Q * P) * X * Y).trace := by
  rw [Matrix.trace_mul_comm (P * (X * Y)) Q]
  congr 1
  calc Q * (P * (X * Y)) = (Q * P) * (X * Y) := (Matrix.mul_assoc Q P (X * Y)).symm
    _ = ((Q * P) * X) * Y := (Matrix.mul_assoc (Q * P) X Y).symm

theorem tel {q : ℕ} (M N : Matrix (Fin q) (Fin q) ℂ) :
    ∀ n : ℕ, M ^ n - N ^ n = ∑ k ∈ Finset.range n, (M ^ k * (M - N)) * N ^ (n - (k + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ k ∈ Finset.range (n + 1), (M ^ k * (M - N)) * N ^ ((n + 1) - (k + 1)))
        = (∑ k ∈ Finset.range n, (M ^ (k + 1) * (M - N)) * N ^ ((n + 1) - ((k + 1) + 1)))
          + ((M ^ 0 * (M - N)) * N ^ ((n + 1) - (0 + 1))) :=
      Finset.sum_range_succ' (fun k : ℕ => (M ^ k * (M - N)) * N ^ ((n + 1) - (k + 1))) n
    have hz : ((M ^ 0 * (M - N)) * N ^ ((n + 1) - (0 + 1))) = (M - N) * N ^ n := by simp
    have hk : ∀ k ∈ Finset.range n,
        (M ^ (k + 1) * (M - N)) * N ^ ((n + 1) - ((k + 1) + 1))
          = M * ((M ^ k * (M - N)) * N ^ (n - (k + 1))) := by
      intro k _
      have he : (n + 1) - ((k + 1) + 1) = n - (k + 1) := by omega
      have hp : M ^ (k + 1) = M * M ^ k := pow_succ' M k
      rw [he, hp]
      noncomm_ring
    have hsum2 : (∑ k ∈ Finset.range n, (M ^ (k + 1) * (M - N)) * N ^ ((n + 1) - ((k + 1) + 1)))
        = ∑ k ∈ Finset.range n, M * ((M ^ k * (M - N)) * N ^ (n - (k + 1))) :=
      Finset.sum_congr rfl hk
    rw [hsplit, hz, hsum2, ← Finset.mul_sum, ← ih]
    have h1 : M ^ (n + 1) = M * M ^ n := pow_succ' M n
    have h2 : N ^ (n + 1) = N * N ^ n := pow_succ' N n
    rw [h1, h2]
    noncomm_ring

theorem core {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℂ) (n : ℕ) (hA : cN A) (hB : cN B) :
    ‖((A.conjTranspose * A) ^ n).trace - ((B.conjTranspose * B) ^ n).trace‖
      ≤ (n : ℝ) * (hsN A + hsN B) * hsN (A - B) := by
  set D : Matrix (Fin p) (Fin q) ℂ := A - B
  set M : Matrix (Fin q) (Fin q) ℂ := A.conjTranspose * A
  set N : Matrix (Fin q) (Fin q) ℂ := B.conjTranspose * B
  have hMc : cN M := cN_mul (cN_adjoint hA) hA
  have hNc : cN N := cN_mul (cN_adjoint hB) hB
  have hMN : M - N = A.conjTranspose * D + D.conjTranspose * B := by
    show (A.conjTranspose * A) - (B.conjTranspose * B)
      = A.conjTranspose * D + D.conjTranspose * B
    have hD : D = A - B := rfl
    rw [hD, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    noncomm_ring
  have htel : M ^ n - N ^ n = ∑ k ∈ Finset.range n, (M ^ k * (M - N)) * N ^ (n - (k + 1)) := tel M N n
  rw [hMN] at htel
  have htrace : (M ^ n).trace - (N ^ n).trace
      = ∑ k ∈ Finset.range n, (((M ^ k * (A.conjTranspose * D + D.conjTranspose * B)) * N ^ (n - (k + 1))).trace) := by
    rw [← Matrix.trace_sub, htel, Matrix.trace_sum]
  have hterm : ∀ k ∈ Finset.range n,
      ‖(((M ^ k * (A.conjTranspose * D + D.conjTranspose * B)) * N ^ (n - (k + 1))).trace)‖
        ≤ (hsN A + hsN B) * hsN D := by
    intro k hk
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have hR : cN (N ^ (n - (k + 1)) * M ^ k) := cN_mul (cN_pow hNc (n - (k + 1))) (cN_pow hMc k)
    have h1 : ‖(((M ^ k * (A.conjTranspose * D)) * N ^ (n - (k + 1))).trace)‖ ≤ hsN A * hsN D := by
      rw [trace_cyc_form (M ^ k) (N ^ (n - (k + 1))) A.conjTranspose D]
      have h := term_bound (N ^ (n - (k + 1)) * M ^ k) hR A.conjTranspose D
      rw [hs_conjTranspose] at h
      exact h
    have h2 : ‖(((M ^ k * (D.conjTranspose * B)) * N ^ (n - (k + 1))).trace)‖ ≤ hsN D * hsN B := by
      rw [trace_cyc_form (M ^ k) (N ^ (n - (k + 1))) D.conjTranspose B]
      have h := term_bound (N ^ (n - (k + 1)) * M ^ k) hR D.conjTranspose B
      rw [hs_conjTranspose] at h
      exact h
    have htri := norm_add_le (((M ^ k * (A.conjTranspose * D)) * N ^ (n - (k + 1))).trace)
      (((M ^ k * (D.conjTranspose * B)) * N ^ (n - (k + 1))).trace)
    have hD0 : 0 ≤ hsN D := hs_nonneg D
    have hA0 : 0 ≤ hsN A := hs_nonneg A
    have hB0 : 0 ≤ hsN B := hs_nonneg B
    linarith
  have h1 : ‖(M ^ n).trace - (N ^ n).trace‖
      ≤ ∑ k ∈ Finset.range n, ‖(((M ^ k * (A.conjTranspose * D + D.conjTranspose * B)) * N ^ (n - (k + 1))).trace)‖ := by
    rw [htrace]
    exact norm_sum_le _ _
  have h2 : ∑ k ∈ Finset.range n, (hsN A + hsN B) * hsN D = (n : ℝ) * (hsN A + hsN B) * hsN D := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h3 := Finset.sum_le_sum hterm
  linarith

theorem main : ∀ (p q n : ℕ) (A B : Matrix (Fin p) (Fin q) ℂ),
  let Contr : Matrix (Fin p) (Fin q) ℂ → Prop := fun T =>
    ∀ z : Fin q → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re
  let hs : Matrix (Fin p) (Fin q) ℂ → ℝ := fun T => Real.sqrt (∑ i, ∑ j, ‖T i j‖ ^ 2)
  Contr A → Contr B →
    ‖((Aᴴ * A) ^ n).trace - ((Bᴴ * B) ^ n).trace‖ ≤ n * (hs A + hs B) * hs (A - B) := by
  intro p q n A B Contr hs hA hB
  exact core A B n hA hB


end SphereLib.Internal.Region.HilbertSchmidtTraceTelescoping
