import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.MASKTN_whole
import SphereLib.Internal.Service.lean_service.ECTRACE2_whole
import SphereLib.Internal.Service.lean_service.CUTPINCH_whole
import SphereLib.Internal.Service.lean_service.CAPVAR_whole
import SphereLib.Internal.Service.lean_service.CAPREGMOM_whole
import SphereLib.Internal.Service.lean_service.DECOUPLE_whole
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_trace
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble

-- generic helpers (chunk 1): complex dot products, contractions, PSD trace facts

abbrev sdM {m : Type} [Fintype m] (A : Matrix m m ℂ) : Prop :=
  SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd A

theorem sd_star_dot_self (m : Type) [Fintype m] (z : m → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : m, ‖z i‖ ^ 2 := by
  have h2 : ∀ i : m, star (z i) * z i = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    exact SphereLib.Internal.Service.lean_service.ECTRACE2_whole.star_mul_self (z i)
  have h1 : star z ⬝ᵥ z = ∑ i : m, (star (z i) * z i) := by
    simp only [dotProduct, Pi.star_apply]
  rw [h1]
  simp only [Complex.re_sum, h2, Complex.ofReal_re]

theorem sd_vecMul_assoc (m : Type) [Fintype m] (A B : Matrix m m ℂ) (x : m → ℂ) :
    x ᵥ* (A * B) = (x ᵥ* A) ᵥ* B := by
  funext j
  simp only [Matrix.vecMul_apply, Matrix.col_apply, Matrix.mul_apply, dotProduct]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sd_mv_dot (m : Type) [Fintype m] (M : Matrix m m ℂ) (z : m → ℂ) :
    star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = star z ⬝ᵥ ((M ᴴ * M) *ᵥ z) := by
  have hv : star (M *ᵥ z) ᵥ* M = star z ᵥ* (M ᴴ * M) := by
    have h2 : star z ᵥ* M ᴴ = star (M *ᵥ star (star z)) :=
      vecMul_conjTranspose M (star z)
    rw [sd_vecMul_assoc, h2]
    simp only [star_star]
  have hl : star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = (star (M *ᵥ z) ᵥ* M) ⬝ᵥ z :=
    dotProduct_mulVec (star (M *ᵥ z)) M z
  have hr : star z ⬝ᵥ ((M ᴴ * M) *ᵥ z) = (star z ᵥ* (M ᴴ * M)) ⬝ᵥ z :=
    dotProduct_mulVec (star z) (M ᴴ * M) z
  rw [hl, hr, hv]

theorem sd_contr_of_psd (m : Type) [Fintype m] [DecidableEq m] (X : Matrix m m ℂ)
    (h : sdM (1 - X ᴴ * X)) :
    ∀ z : m → ℂ, (star (X *ᵥ z) ⬝ᵥ (X *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  intro z
  have hz := Matrix.PosSemidef.dotProduct_mulVec_nonneg (M := 1 - X ᴴ * X) h (x := z)
  have heq : (X ᴴ * X) *ᵥ z = z - (1 - X ᴴ * X) *ᵥ z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [sub_sub_cancel]
  have key : star z ⬝ᵥ ((X ᴴ * X) *ᵥ z) = star z ⬝ᵥ z - star z ⬝ᵥ ((1 - X ᴴ * X) *ᵥ z) := by
    rw [heq, dotProduct_sub]
  rw [sd_mv_dot, key]
  have hre : (0 : ℝ) ≤ (star z ⬝ᵥ ((1 - X ᴴ * X) *ᵥ z)).re :=
    (RCLike.nonneg_iff.mp hz).1
  have hz2 : (star z ⬝ᵥ z - star z ⬝ᵥ ((1 - X ᴴ * X) *ᵥ z)).re
      = (star z ⬝ᵥ z).re - (star z ⬝ᵥ ((1 - X ᴴ * X) *ᵥ z)).re := by
    simp only [Complex.sub_re]
  rw [hz2]
  linarith

theorem sd_tr_nonneg (m : Type) [Fintype m] (A : Matrix m m ℂ) (h : sdM A) :
    (0 : ℝ) ≤ A.trace.re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  exact (RCLike.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg h)).1

theorem sd_tr_mul_nonneg (m : Type) [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : sdM A) (hB : sdM B) : 0 ≤ (A * B).trace.re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  obtain ⟨U, hU⟩ := SphereLib.Internal.Service.lean_service.CUTPINCH_whole.cpFact (b := m) B hB
  have h1 : A * (U ᴴ * U) = (A * U ᴴ) * U := by rw [← mul_assoc]
  have hcycle : (A * B).trace = (U * A * U ᴴ).trace := by
    conv_lhs => rw [← hU]
    rw [h1, Matrix.trace_mul_cycle]
  have hpsd : sdM (U * A * U ᴴ) :=
    Matrix.PosSemidef.mul_mul_conjTranspose_same hA U
  rw [hcycle]
  exact sd_tr_nonneg m _ hpsd

theorem sd_tr_mono (m : Type) [Fintype m] [DecidableEq m] {A B Z : Matrix m m ℂ}
    (hd : sdM (B - A)) (hZ : sdM Z) :
    (A * Z).trace.re ≤ (B * Z).trace.re := by
  have h := sd_tr_mul_nonneg m hd hZ
  have heq : ((B - A) * Z).trace.re = (B * Z).trace.re - (A * Z).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  linarith

theorem sd_tr_sq_le (m : Type) [Fintype m] [DecidableEq m] {F Z : Matrix m m ℂ}
    (hFd : sdM (F - F * F)) (hZ : sdM Z) : ((F * F * Z).trace).re ≤ ((F * Z).trace).re := by
  have h1 : (F - F * F) * Z = F * Z - F * F * Z := by
    rw [Matrix.sub_mul]
  have key : ((F * Z).trace).re - ((F * F * Z).trace).re = (((F - F * F) * Z).trace).re := by
    rw [h1, Matrix.trace_sub, Complex.sub_re]
  have h := sd_tr_mul_nonneg m hFd hZ
  linarith



/-! generic transport of DECOUPLE_whole.main to arbitrary Fintype indices -/

theorem sd_sub_add {p q : Type} [Fintype p] [Fintype q]
    (A B : Matrix p q ℂ) (e : p ≃ Fin (Fintype.card p)) (f : q ≃ Fin (Fintype.card q)) :
    (A + B).submatrix e.symm f.symm = A.submatrix e.symm f.symm + B.submatrix e.symm f.symm := by
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply]

theorem sd_sub_sum {p q : Type} [Fintype p] [Fintype q]
    (k : ℕ) (X : Fin k → Matrix p q ℂ) (e : p ≃ Fin (Fintype.card p)) (f : q ≃ Fin (Fintype.card q)) :
    (∑ a : Fin k, X a).submatrix e.symm f.symm = ∑ a : Fin k, (X a).submatrix e.symm f.symm := by
  classical
  have h : ∀ s : Finset (Fin k),
      (∑ a ∈ s, X a).submatrix e.symm f.symm = ∑ a ∈ s, (X a).submatrix e.symm f.symm := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, sd_sub_add, ih]
  simpa using h Finset.univ

theorem sd_mul_sub {p q r : Type} [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix p q ℂ) (B : Matrix q r ℂ) (e : p ≃ Fin (Fintype.card p)) (f : q ≃ Fin (Fintype.card q))
    (g : r ≃ Fin (Fintype.card r)) :
    (A.submatrix e.symm f.symm * B.submatrix f.symm g.symm) = (A * B).submatrix e.symm g.symm :=
  Matrix.submatrix_mul_equiv A B e.symm f.symm g.symm

theorem sd_conj_sub {p q : Type} [Fintype p] [Fintype q]
    (A : Matrix p q ℂ) (e : p ≃ Fin (Fintype.card p)) (f : q ≃ Fin (Fintype.card q)) :
    (A.submatrix e.symm f.symm) ᴴ = (A ᴴ).submatrix f.symm e.symm :=
  conjTranspose_submatrix A e.symm f.symm

theorem sd_hs_reindex {p q : Type} [Fintype p] [Fintype q] (e : p ≃ Fin (Fintype.card p))
    (f : q ≃ Fin (Fintype.card q)) (A : Matrix p q ℂ) :
    (∑ i : Fin (Fintype.card p), ∑ j : Fin (Fintype.card q), ‖A.submatrix e.symm f.symm i j‖ ^ 2)
      = ∑ x : p, ∑ y : q, ‖A x y‖ ^ 2 := by
  classical
  have h1 : ∀ i : Fin (Fintype.card p),
      (∑ j : Fin (Fintype.card q), ‖A.submatrix e.symm f.symm i j‖ ^ 2)
        = ∑ y : q, ‖A (e.symm i) y‖ ^ 2 := by
    intro i
    exact Equiv.sum_comp (f.symm : Fin (Fintype.card q) ≃ q)
      (fun y : q => ‖A (e.symm i) y‖ ^ 2)
  simp only [h1]
  exact Equiv.sum_comp (e.symm : Fin (Fintype.card p) ≃ p)
    (fun x : p => ∑ y : q, ‖A x y‖ ^ 2)

theorem sd_trace_sub {q : Type} [Fintype q] [DecidableEq q] (f : q ≃ Fin (Fintype.card q))
    (A : Matrix q q ℂ) : (A.submatrix f.symm f.symm).trace = A.trace :=
  SphereLib.Internal.Service.lean_service.CAPVAR_whole.capvar_trace_submatrix A f.symm

theorem sd_pow_sub {q : Type} [Fintype q] [DecidableEq q] (f : q ≃ Fin (Fintype.card q))
    (A : Matrix q q ℂ) (m : ℕ) :
    (A.submatrix f.symm f.symm) ^ m = (A ^ m).submatrix f.symm f.symm :=
  SphereLib.Internal.Service.lean_service.CAPREGMOM_whole.capreg_submatrix_pow A f.symm m

theorem sd_decouple {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (k n : ℕ) (X : Fin k → Matrix p q ℂ) (η Λ : ℝ) (hn : 2 ≤ n)
    (hContr : ∀ (a : Fin k) (z : q → ℂ), (star (X a *ᵥ z) ⬝ᵥ (X a *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    (hCross : ∀ a b : Fin k, a ≠ b →
        Real.sqrt (∑ i : q, ∑ j : q, ‖((X a)ᴴ * X b) i j‖ ^ 2) ≤ η ∧
        Real.sqrt (∑ i : p, ∑ j : p, ‖(X a * (X b)ᴴ) i j‖ ^ 2) ≤ η)
    (hHS : ∀ a : Fin k, Real.sqrt (∑ i : p, ∑ j : q, ‖(X a) i j‖ ^ 2) ≤ Λ) :
    ‖(((∑ a : Fin k, X a)ᴴ * ∑ a : Fin k, X a) ^ n).trace
        - ∑ a : Fin k, (((X a)ᴴ * X a) ^ n).trace‖
      ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ := by
  classical
  set e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p with he
  set f : q ≃ Fin (Fintype.card q) := Fintype.equivFin q with hf
  set Y : Fin k → Matrix (Fin (Fintype.card p)) (Fin (Fintype.card q)) ℂ :=
    (fun a => (X a).submatrix e.symm f.symm) with hY
  have hyconj : ∀ a b : Fin k, ((Y a) ᴴ * Y b) = ((X a) ᴴ * X b).submatrix f.symm f.symm := by
    intro a b
    change ((X a).submatrix e.symm f.symm) ᴴ * ((X b).submatrix e.symm f.symm)
      = ((X a) ᴴ * X b).submatrix f.symm f.symm
    rw [sd_conj_sub]
    exact sd_mul_sub ((X a) ᴴ) (X b) f e f
  have hyconj2 : ∀ a b : Fin k, (Y a * (Y b) ᴴ) = (X a * (X b) ᴴ).submatrix e.symm e.symm := by
    intro a b
    change ((X a).submatrix e.symm f.symm) * (((X b).submatrix e.symm f.symm)) ᴴ
      = (X a * (X b) ᴴ).submatrix e.symm e.symm
    rw [sd_conj_sub]
    exact sd_mul_sub (X a) ((X b) ᴴ) e f e
  have hysum : (∑ a : Fin k, Y a) = ((∑ a : Fin k, X a).submatrix e.symm f.symm) := by
    change (∑ a : Fin k, (X a).submatrix e.symm f.symm) = _
    exact (sd_sub_sum k X e f).symm
  have hY1 : ∀ (a : Fin k) (z : Fin (Fintype.card q) → ℂ),
      (star (Y a *ᵥ z) ⬝ᵥ (Y a *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
    intro a z
    set w : q → ℂ := (fun y : q => z (f y)) with hw0
    have heq : ∀ i : Fin (Fintype.card p),
        (Y a *ᵥ z) i = ((X a) *ᵥ w) (e.symm i) := by
      intro i
      change (∑ j : Fin (Fintype.card q), (X a).submatrix e.symm f.symm i j * z j)
        = (∑ y : q, (X a) (e.symm i) y * w y)
      simp only [Matrix.submatrix_apply]
      rw [hw0]
      rw [← Equiv.sum_comp f.symm (fun y : q => (X a) (e.symm i) y * z (f y))]
      exact Finset.sum_congr rfl (fun j _ => by rw [Equiv.apply_symm_apply f j])
    have hnorm : (∑ i : Fin (Fintype.card p), ‖(Y a *ᵥ z) i‖ ^ 2)
        = ∑ x : p, ‖((X a) *ᵥ w) x‖ ^ 2 :=
      calc (∑ i : Fin (Fintype.card p), ‖(Y a *ᵥ z) i‖ ^ 2)
          = (∑ i : Fin (Fintype.card p), ‖((X a) *ᵥ w) (e.symm i)‖ ^ 2) :=
            Finset.sum_congr rfl (fun i _ => by rw [heq i])
        _ = ∑ x : p, ‖((X a) *ᵥ w) x‖ ^ 2 :=
            Equiv.sum_comp e.symm (fun x : p => ‖((X a) *ᵥ w) x‖ ^ 2)
    have hzn : (∑ j : Fin (Fintype.card q), ‖z j‖ ^ 2) = ∑ y : q, ‖w y‖ ^ 2 := by
      rw [hw0]
      exact (Equiv.sum_comp f (fun j : Fin (Fintype.card q) => ‖z j‖ ^ 2)).symm
    rw [sd_star_dot_self, sd_star_dot_self, hnorm, hzn,
      ← sd_star_dot_self p ((X a) *ᵥ w), ← sd_star_dot_self q w]
    exact hContr a w
  have hY2 : ∀ a b : Fin k, a ≠ b →
      Real.sqrt (∑ i : Fin (Fintype.card q), ∑ j : Fin (Fintype.card q), ‖((Y a) ᴴ * Y b) i j‖ ^ 2) ≤ η ∧
      Real.sqrt (∑ i : Fin (Fintype.card p), ∑ j : Fin (Fintype.card p), ‖(Y a * (Y b) ᴴ) i j‖ ^ 2) ≤ η := by
    intro a b hab
    obtain ⟨h1, h2⟩ := hCross a b hab
    constructor
    · rw [hyconj]
      simpa only [sd_hs_reindex] using h1
    · rw [hyconj2]
      simpa only [sd_hs_reindex] using h2
  have hY3 : ∀ a : Fin k,
      Real.sqrt (∑ i : Fin (Fintype.card p), ∑ j : Fin (Fintype.card q), ‖Y a i j‖ ^ 2) ≤ Λ := by
    intro a
    change Real.sqrt (∑ i : Fin (Fintype.card p), ∑ j : Fin (Fintype.card q),
      ‖(X a).submatrix e.symm f.symm i j‖ ^ 2) ≤ Λ
    simpa only [sd_hs_reindex] using hHS a
  have hres := SphereLib.Internal.Service.lean_service.DECOUPLE_whole.main
    (Fintype.card p) (Fintype.card q) k n Y η Λ hn hY1 hY2 hY3
  have hbig : (((∑ a : Fin k, X a) ᴴ * ∑ a : Fin k, X a) ^ n).trace
      = ((((∑ a : Fin k, Y a) ᴴ * ∑ a : Fin k, Y a) ^ n).trace) := by
    rw [hysum]
    have h1 : (((∑ a : Fin k, X a).submatrix e.symm f.symm) ᴴ
        * (∑ a : Fin k, X a).submatrix e.symm f.symm)
        = (((∑ a : Fin k, X a) ᴴ * ∑ a : Fin k, X a).submatrix f.symm f.symm) := by
      rw [sd_conj_sub]
      exact sd_mul_sub ((∑ a : Fin k, X a) ᴴ) (∑ a : Fin k, X a) f e f
    rw [h1, sd_pow_sub, sd_trace_sub]
  have hsmall : ∀ a : Fin k, (((X a) ᴴ * X a) ^ n).trace = (((Y a) ᴴ * Y a) ^ n).trace := by
    intro a
    have h1 : ((Y a) ᴴ * Y a) = (((X a) ᴴ * X a).submatrix f.symm f.symm) := by
      change ((X a).submatrix e.symm f.symm) ᴴ * ((X a).submatrix e.symm f.symm) = _
      rw [sd_conj_sub]
      exact sd_mul_sub ((X a) ᴴ) (X a) f e f
    rw [h1, sd_pow_sub, sd_trace_sub]
  have hs : (∑ a : Fin k, (((X a) ᴴ * X a) ^ n).trace)
      = (∑ a : Fin k, (((Y a) ᴴ * Y a) ^ n).trace) :=
    Finset.sum_congr rfl (fun a _ => hsmall a)
  rw [hbig, hs]
  exact hres


/-! ## diagonal / star / contraction helpers (chunk B) -/

theorem dd_star_ofReal (r : ℝ) : star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
  rw [RCLike.star_def]
  exact RCLike.conj_ofReal (K := ℂ) r

theorem dd_norm_ofReal (r : ℝ) : ‖((r : ℝ) : ℂ)‖ = |r| :=
  RCLike.norm_ofReal (K := ℂ) r

theorem dd_star_diag {m : Type} [DecidableEq m] (d : m → ℝ) :
    star (Matrix.diagonal fun t => (d t : ℂ)) = Matrix.diagonal fun t => (d t : ℂ) := by
  rw [show star (Matrix.diagonal fun t => (d t : ℂ))
      = Matrix.conjTranspose (Matrix.diagonal fun t => (d t : ℂ)) from rfl]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp [dd_star_ofReal]
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h']

theorem dd_diag_zero {m : Type} [Fintype m] [DecidableEq m] (d e : m → ℝ)
    (h : ∀ i, d i * e i = 0) :
    Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (e i : ℂ)) = 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h2 : (fun i => (d i : ℂ) * (e i : ℂ)) = (fun _ => (0 : ℂ)) := by
    funext i
    rw [← Complex.ofReal_mul, h i, Complex.ofReal_zero]
  rw [h2, Matrix.diagonal_zero]

theorem dd_sum_diag {m : Type} [Fintype m] [DecidableEq m] (k : ℕ) (d : Fin k → m → ℝ) :
    Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) = ∑ a, Matrix.diagonal (fun i => (d a i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.diagonal_apply_eq, Matrix.sum_apply]
  · have h' : j ≠ i := fun e => h e.symm
    simp [Matrix.diagonal_apply_ne, h, h', Matrix.sum_apply]

theorem dd_mulVec_diag {m : Type} [Fintype m] [DecidableEq m] (d : m → ℝ) (z : m → ℂ) :
    (Matrix.diagonal fun t => (d t : ℂ)) *ᵥ z = fun i => (d i : ℂ) * z i := by
  funext i
  rw [Matrix.mulVec_diagonal]

theorem dd_contr_diag {m : Type} [Fintype m] [DecidableEq m] (d : m → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ∀ z : m → ℂ, (star ((Matrix.diagonal fun t => (d t : ℂ)) *ᵥ z) ⬝ᵥ
      ((Matrix.diagonal fun t => (d t : ℂ)) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  intro z
  rw [dd_mulVec_diag]
  have h1 : (star (fun i => (d i : ℂ) * z i) ⬝ᵥ fun i => (d i : ℂ) * z i).re
      = ∑ i : m, ‖(d i : ℂ) * z i‖ ^ 2 :=
    sd_star_dot_self m (fun i => (d i : ℂ) * z i)
  have h2 : ∀ i : m, ‖(d i : ℂ) * z i‖ ^ 2 = (d i) ^ 2 * ‖z i‖ ^ 2 := by
    intro i
    rw [Complex.norm_mul, dd_norm_ofReal, mul_pow, sq_abs]
  rw [h1]
  simp only [h2]
  have h3 : (star z ⬝ᵥ z).re = ∑ i : m, ‖z i‖ ^ 2 := sd_star_dot_self m z
  rw [h3]
  exact Finset.sum_le_sum fun i _ => by
    have h4 : (d i) ^ 2 ≤ 1 := by nlinarith [(hd i).1, (hd i).2]
    have h5 : (0 : ℝ) ≤ ‖z i‖ ^ 2 := sq_nonneg _
    nlinarith

theorem dd_contr_mul {m : Type} [Fintype m] (A B : Matrix m m ℂ)
    (hA : ∀ z : m → ℂ, (star (A *ᵥ z) ⬝ᵥ (A *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    (hB : ∀ z : m → ℂ, (star (B *ᵥ z) ⬝ᵥ (B *ᵥ z)).re ≤ (star z ⬝ᵥ z).re) :
    ∀ z : m → ℂ, (star ((A * B) *ᵥ z) ⬝ᵥ ((A * B) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  intro z
  have h1 : (A * B) *ᵥ z = A *ᵥ (B *ᵥ z) := by
    rw [Matrix.mulVec_mulVec]
  rw [h1]
  exact le_trans (hA (B *ᵥ z)) (hB z)




/-! ## PSD and Hilbert-Schmidt helpers (chunk C) -/

theorem dd_psd_diag {m : Type} [Fintype m] [DecidableEq m] (d : m → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    sdM (Matrix.diagonal fun i => (d i : ℂ)) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  exact Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).2 (hd i))

theorem dd_psd_sub_sq {m : Type} [Fintype m] [DecidableEq m] (d : m → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    sdM (Matrix.diagonal (fun i => (d i : ℂ))
      - Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))) := by
  have h1 : Matrix.diagonal (fun i => (d i : ℂ))
      - Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))
      = Matrix.diagonal (fun i => ((d i - d i * d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_sub]
    congr 1
    funext i
    push_cast
    rfl
  rw [h1]
  apply dd_psd_diag
  intro i
  nlinarith [(hd i).1, (hd i).2]

theorem dd_psd_sq {m : Type} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    sdM (Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ))) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  have hD : (Matrix.diagonal fun i => (d i : ℂ)) ᴴ = Matrix.diagonal fun i => (d i : ℂ) :=
    dd_star_diag d
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal fun i => (d i : ℂ))
  rw [hD] at h
  exact h

theorem dd_tr_cross_nonneg {m : Type} [Fintype m] [DecidableEq m] (S G P Q : Matrix m m ℂ)
    (hS : star S = S) (hSG : S * S = G) (hP : sdM P) (hQ : sdM Q) :
    (0 : ℝ) ≤ (P * G * Q * G).trace.re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  have hSe : S ᴴ = S := hS
  have hSSadj : S * S ᴴ = G := by rw [hSe, hSG]
  have hPA : sdM (S ᴴ * P * S) := hP.conjTranspose_mul_mul_same S
  have hQB : sdM (S ᴴ * Q * S) := hQ.conjTranspose_mul_mul_same S
  have hnn := sd_tr_mul_nonneg m (hA := hPA) (hB := hQB)
  have h1 : (S ᴴ * P * S) * (S ᴴ * Q * S) = S ᴴ * P * (S * S ᴴ) * Q * S := by noncomm_ring
  have h2 : S ᴴ * P * (S * S ᴴ) * Q * S = S ᴴ * P * G * Q * S := by rw [hSSadj]
  have h3 : (S ᴴ * P * G * Q * S).trace = (P * G * Q * G).trace := by
    have e : S ᴴ * P * G * Q * S = S ᴴ * (P * G * Q * S) := by noncomm_ring
    rw [e, Matrix.trace_mul_comm]
    congr 1
    have e2 : (P * G * Q * S) * S ᴴ = P * G * Q * (S * S ᴴ) := by noncomm_ring
    rw [e2, hSSadj]
  have key : (P * G * Q * G).trace = ((S ᴴ * P * S) * (S ᴴ * Q * S)).trace := by
    rw [← h3, ← h2, ← h1]
  rw [key]
  exact hnn

theorem dd_hs_neg {m : Type} [Fintype m] (M : Matrix m m ℂ) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (-M) = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs M := by
  change Real.sqrt (((-M) * Matrix.conjTranspose (-M)).trace.re)
      = Real.sqrt ((M * Matrix.conjTranspose M).trace.re)
  rw [Matrix.conjTranspose_neg]
  have key : (-M) * (-(M ᴴ)) = M * M ᴴ := by noncomm_ring
  rw [key]

theorem dd_hs_sandwich {m : Type} [Fintype m] [DecidableEq m] (S M : Matrix m m ℂ)
    (hc : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (S * M * S)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs M := by
  have hass : S * M * S = S * (M * S) := by rw [mul_assoc]
  rw [hass]
  exact le_trans (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hc (M * S))
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_right hc M)

theorem dd_contract_S {m : Type} [Fintype m] [DecidableEq m] (S S' G : Matrix m m ℂ)
    (hS : star S = S) (hSG : S * S = G) (hS' : star S' = S') (hS'G : S' * S' = 1 - G) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S ∧
      SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S' := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  have hSe : S ᴴ = S := hS
  have hS'e : S' ᴴ = S' := hS'
  have h1 : (1 : Matrix m m ℂ) - S ᴴ * S = S' * S' ᴴ := by
    rw [hSe, hSG, hS'e, hS'G]
  have h2 : (1 : Matrix m m ℂ) - S * S ᴴ = S' * S' ᴴ := by
    rw [hSe, hSG, hS'e, hS'G]
  have h3 : (1 : Matrix m m ℂ) - S' ᴴ * S' = S ᴴ * S := by
    rw [hS'e, hS'G, hSe, hSG]
    noncomm_ring
  have h4 : (1 : Matrix m m ℂ) - S' * S' ᴴ = S ᴴ * S := by
    rw [hS'e, hS'G, hSe, hSG]
    noncomm_ring
  have a1 : sdM (S' * S' ᴴ) := Matrix.posSemidef_self_mul_conjTranspose S'
  have a2 : sdM (S ᴴ * S) := Matrix.posSemidef_conjTranspose_mul_self S
  constructor
  · constructor
    · rw [h1]; exact a1
    · rw [h2]; exact a1
  · constructor
    · rw [h3]; exact a2
    · rw [h4]; exact a2




/-! ## assembly identities (chunk D) -/

theorem da_conj_sq {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' D : Matrix ι ι ℂ)
    (hS : star S = S) (hS' : star S' = S') (hSG : S * S = G) (hS'G : S' * S' = 1 - G)
    (hD : star D = D) :
    (S' * D * S) ᴴ * (S' * D * S) = S * D * (1 - G) * D * S := by
  have hSe : S ᴴ = S := hS
  have hS'e : S' ᴴ = S' := hS'
  have hDe : D ᴴ = D := hD
  have e1 : (S' * D * S) ᴴ = S * D * S' := by
    simp only [Matrix.conjTranspose_mul]
    rw [hSe, hDe, hS'e]
    noncomm_ring
  rw [e1]
  have e2 : (S * D * S') * (S' * D * S) = S * D * (S' * S') * D * S := by noncomm_ring
  rw [e2, hS'G]

theorem da_cross_left {ι : Type} [Fintype ι] [DecidableEq ι]
    (G S S' Du Dv : Matrix ι ι ℂ)
    (hS : star S = S) (hS' : star S' = S') (hSG : S * S = G) (hS'G : S' * S' = 1 - G)
    (hDu : star Du = Du) (hDv : star Dv = Dv) :
    (S' * Du * S) ᴴ * (S' * Dv * S) = S * Du * (1 - G) * Dv * S := by
  have hSe : S ᴴ = S := hS
  have hS'e : S' ᴴ = S' := hS'
  have hDue : Du ᴴ = Du := hDu
  have e1 : (S' * Du * S) ᴴ = S * Du * S' := by
    simp only [Matrix.conjTranspose_mul]
    rw [hSe, hDue, hS'e]
    noncomm_ring
  rw [e1]
  have e2 : (S * Du * S') * (S' * Dv * S) = S * Du * (S' * S') * Dv * S := by noncomm_ring
  rw [e2, hS'G]

theorem da_cross_right {ι : Type} [Fintype ι] [DecidableEq ι]
    (G S S' Du Dv : Matrix ι ι ℂ)
    (hS : star S = S) (hS' : star S' = S') (hSG : S * S = G) (hS'G : S' * S' = 1 - G)
    (hDu : star Du = Du) (hDv : star Dv = Dv) :
    (S' * Du * S) * (S' * Dv * S) ᴴ = S' * Du * G * Dv * S' := by
  have hSe : S ᴴ = S := hS
  have hS'e : S' ᴴ = S' := hS'
  have hDve : Dv ᴴ = Dv := hDv
  have e1 : (S' * Dv * S) ᴴ = S * Dv * S' := by
    simp only [Matrix.conjTranspose_mul]
    rw [hSe, hDve, hS'e]
    noncomm_ring
  rw [e1]
  have e2 : (S' * Du * S) * (S * Dv * S') = S' * Du * (S * S) * Dv * S' := by noncomm_ring
  rw [e2, hSG]

theorem da_trace_gram {ι : Type} [Fintype ι] [DecidableEq ι] (G S D : Matrix ι ι ℂ)
    (hSG : S * S = G) :
    (S * D * (1 - G) * D * S).trace = (D * (1 - G) * D * G).trace := by
  have e1 : S * D * (1 - G) * D * S = S * (D * (1 - G) * D) * S := by noncomm_ring
  rw [e1]
  have e2 : (S * (D * (1 - G) * D) * S).trace = ((D * (1 - G) * D) * S * S).trace :=
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_tr_rot3
      S (D * (1 - G) * D) S
  have m1 : (D * (1 - G) * D) * S * S = (D * (1 - G) * D) * (S * S) := by noncomm_ring
  have m2 : (D * (1 - G) * D) * (S * S) = D * (1 - G) * D * G := by
    rw [hSG]
  calc (S * (D * (1 - G) * D) * S).trace = ((D * (1 - G) * D) * S * S).trace := e2
    _ = ((D * (1 - G) * D) * (S * S)).trace := congrArg Matrix.trace m1
    _ = (D * (1 - G) * D * G).trace := congrArg Matrix.trace m2

theorem da_hs_sq {p q : Type} [Fintype p] [Fintype q] (A : Matrix p q ℂ) :
    (∑ i : p, ∑ j : q, ‖A i j‖ ^ 2) = (A ᴴ * A).trace.re := by
  have h := SphereLib.Internal.Service.lean_service.CUTPINCH_whole.cpTraceSq A
  rw [h, Complex.ofReal_re]



/-! ## star of a real-entry diagonal (chunk E) -/

theorem da_star_diagSum {m : Type} [DecidableEq m] (kk : ℕ) (r : Fin kk → m → ℝ) :
    star (Matrix.diagonal fun i => ∑ a, (r a i : ℂ))
      = Matrix.diagonal fun i => ∑ a, (r a i : ℂ) := by
  have h : ∀ i : m, star (∑ a : Fin kk, (r a i : ℂ)) = ∑ a : Fin kk, (r a i : ℂ) := by
    intro i
    rw [star_sum]
    simp only [dd_star_ofReal]
  rw [show star (Matrix.diagonal fun i => ∑ a, (r a i : ℂ))
      = (Matrix.diagonal fun i => ∑ a, (r a i : ℂ)) ᴴ from rfl]
  rw [Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal ?_
  funext i
  show star (∑ a : Fin kk, (r a i : ℂ)) = ∑ a : Fin kk, (r a i : ℂ)
  exact h i


theorem main :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (x y : ι → ℝ),
      star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, x i * y i = 0) →
      Real.sqrt (∑ i, ∑ j, ‖(S * Matrix.diagonal (fun i => (x i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (y i : ℂ)) * S) i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re) ∧
        Real.sqrt (∑ i, ∑ j, ‖(S' * Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * S') i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (k n : ℕ) (d : Fin k → ι → ℝ) (η Λ : ℝ),
star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
(∀ a i, 0 ≤ d a i ∧ d a i ≤ 1) → (∀ a b i, a ≠ b → d a i * d b i = 0) → 2 ≤ n → 0 ≤ η → 0 ≤ Λ →
(∀ a b, a ≠ b → (Matrix.diagonal (fun i => (d a i : ℂ)) * G * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re ≤ η ^ 2) →
(∀ a, (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re ≤ Λ ^ 2) →
|((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
    - ∑ a, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re|
  ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ := by
  intro hda
  intro ι _inst1 _inst2 G S S' k n d η Λ
  intro hS hS' hSG hS'G hd hdn hn hη hΛ hcross hblock
  have hSe : S ᴴ = S := hS
  have hS'e : S' ᴴ = S' := hS'
  have hDe : ∀ a : Fin k, star (Matrix.diagonal fun i => (d a i : ℂ))
      = Matrix.diagonal fun i => (d a i : ℂ) := fun a => dd_star_diag (d a)
  have hFe : star (Matrix.diagonal fun i => ∑ a, (d a i : ℂ))
      = Matrix.diagonal fun i => ∑ a, (d a i : ℂ) := da_star_diagSum k d
  -- contraction of the blocks X a = S' * D a * S
  have hctr : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S
      ∧ SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S' :=
    dd_contract_S S S' G hS hSG hS' hS'G
  have hScontr : ∀ z : ι → ℂ, (star (S *ᵥ z) ⬝ᵥ (S *ᵥ z)).re ≤ (star z ⬝ᵥ z).re :=
    sd_contr_of_psd ι S (hctr.1).1
  have hS'contr : ∀ z : ι → ℂ, (star (S' *ᵥ z) ⬝ᵥ (S' *ᵥ z)).re ≤ (star z ⬝ᵥ z).re :=
    sd_contr_of_psd ι S' (hctr.2).1
  have hDcontr : ∀ a : Fin k, ∀ z : ι → ℂ,
      (star (Matrix.diagonal (fun i => (d a i : ℂ)) *ᵥ z) ⬝ᵥ
        (Matrix.diagonal (fun i => (d a i : ℂ)) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re :=
    fun a => dd_contr_diag (d a) (hd a)
  have hContr : ∀ (a : Fin k) (z : ι → ℂ),
      (star ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) *ᵥ z) ⬝ᵥ
        ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
    intro a
    exact dd_contr_mul (S' * Matrix.diagonal (fun i => (d a i : ℂ))) S
      (dd_contr_mul S' (Matrix.diagonal (fun i => (d a i : ℂ))) hS'contr (hDcontr a)) hScontr
  -- cross bounds from the hypothesis `hda`
  have hCross : ∀ a b : Fin k, a ≠ b →
      Real.sqrt (∑ i : ι, ∑ j : ι,
          ‖((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
            * (S' * Matrix.diagonal (fun i => (d b i : ℂ)) * S)) i j‖ ^ 2) ≤ η ∧
      Real.sqrt (∑ i : ι, ∑ j : ι,
          ‖((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)
            * (S' * Matrix.diagonal (fun i => (d b i : ℂ)) * S) ᴴ) i j‖ ^ 2) ≤ η := by
    intro a b hab
    have hx : ∀ i, 0 ≤ d a i ∧ d a i ≤ 1 := fun i => hd a i
    have hy : ∀ i, 0 ≤ d b i ∧ d b i ≤ 1 := fun i => hd b i
    have hxy : ∀ i, d a i * d b i = 0 := fun i => hdn a b i hab
    obtain ⟨hl, hr⟩ := hda G S S' (d a) (d b) hS hS' hSG hS'G hx hy hxy
    have e1 : ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * (S' * Matrix.diagonal (fun i => (d b i : ℂ)) * S))
        = S * Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d b i : ℂ)) * S :=
      da_cross_left G S S' (Matrix.diagonal fun i => (d a i : ℂ))
        (Matrix.diagonal fun i => (d b i : ℂ)) hS hS' hSG hS'G (hDe a) (hDe b)
    have e2 : ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)
        * (S' * Matrix.diagonal (fun i => (d b i : ℂ)) * S) ᴴ)
        = S' * Matrix.diagonal (fun i => (d a i : ℂ)) * G
          * Matrix.diagonal (fun i => (d b i : ℂ)) * S' :=
      da_cross_right G S S' (Matrix.diagonal fun i => (d a i : ℂ))
        (Matrix.diagonal fun i => (d b i : ℂ)) hS hS' hSG hS'G (hDe a) (hDe b)
    have hsq : Real.sqrt ((Matrix.diagonal (fun i => (d a i : ℂ)) * G
        * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re) ≤ η :=
      le_trans (Real.sqrt_le_sqrt (hcross a b hab))
        (by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hη])
    constructor
    · rw [e1]
      exact le_trans hl hsq
    · rw [e2]
      exact le_trans hr hsq
  -- Hilbert--Schmidt size of each block
  have hHS : ∀ a : Fin k,
      Real.sqrt (∑ i : ι, ∑ j : ι, ‖(S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) i j‖ ^ 2) ≤ Λ := by
    intro a
    have g1 : ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * (S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S))
        = S * Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * S :=
      da_conj_sq G S S' (Matrix.diagonal fun i => (d a i : ℂ)) hS hS' hSG hS'G (hDe a)
    have g2 : (S * Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * S).trace
        = (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace :=
      da_trace_gram G S (Matrix.diagonal fun i => (d a i : ℂ)) hSG
    have g3 : (∑ i : ι, ∑ j : ι, ‖(S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) i j‖ ^ 2)
        = (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re := by
      rw [da_hs_sq, g1, g2]
    have g4 : Real.sqrt ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re) ≤ Λ :=
      le_trans (Real.sqrt_le_sqrt (hblock a))
        (by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hΛ])
    rw [g3]
    exact g4
  -- apply the generic decoupling inequality
  have hres : ‖(((∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * ∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ^ n).trace
        - ∑ a : Fin k, (((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
          * (S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)) ^ n).trace‖
      ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ :=
    sd_decouple k n (fun a => S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) η Λ hn
      hContr hCross hHS
  -- rewrite both traces into the statement's shape
  have hsum : (∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)
      = S' * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * S := by
    have s1 : (∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)
        = (∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ))) * S := by
      rw [← Finset.sum_mul]
    have s2 : (∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)))
        = S' * ∑ a : Fin k, Matrix.diagonal (fun i => (d a i : ℂ)) := by
      rw [← Finset.mul_sum]
    rw [s1, s2, ← dd_sum_diag k d]
  have hbiggram : ((S' * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * S) ᴴ
      * (S' * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * S))
      = S * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * S :=
    da_conj_sq G S S' (Matrix.diagonal fun i => ∑ a, (d a i : ℂ)) hS hS' hSG hS'G hFe
  have hbigtrace : (((∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * ∑ a : Fin k, S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ^ n).trace
      = ((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace := by
    rw [hsum, hbiggram]
    exact (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_stmom_gen
      S G (1 - G) (Matrix.diagonal fun i => ∑ a, (d a i : ℂ)) n hSG).symm
  have hsmallgram : ∀ a : Fin k,
      ((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * (S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S))
      = S * Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d a i : ℂ)) * S :=
    fun a => da_conj_sq G S S' (Matrix.diagonal fun i => (d a i : ℂ)) hS hS' hSG hS'G (hDe a)
  have hsmalltrace : ∀ a : Fin k,
      (((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * (S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)) ^ n).trace
      = ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace := by
    intro a
    rw [hsmallgram a]
    exact (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_stmom_gen
      S G (1 - G) (Matrix.diagonal fun i => (d a i : ℂ)) n hSG).symm
  have hsumtrace : (∑ a : Fin k, (((S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S) ᴴ
        * (S' * Matrix.diagonal (fun i => (d a i : ℂ)) * S)) ^ n).trace)
      = ∑ a : Fin k, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace :=
    Finset.sum_congr rfl (fun a _ => hsmalltrace a)
  rw [hbigtrace, hsumtrace] at hres
  -- take real parts
  have hre : ((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
        - ∑ a : Fin k, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re
      = (((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace
        - ∑ a : Fin k, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace).re := by
    rw [Complex.sub_re, Complex.re_sum]
  rw [hre]
  exact le_trans (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_trace.sr_abs_re_le_norm _) hres



end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble
