import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.MASKTN_whole
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1 of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1

-- SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1
-- REUSE of prior_proof.lean (sm_t1): its `have hX1` is exactly this leaf's statement.
-- Split into small lemmas: hs helpers, adjoint facts, trace identities, tail bounds,
-- contraction facts, peel steps, and main.


theorem hs_self {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
      = ((X * Matrix.conjTranspose X).trace).re := by
  change Real.sqrt _ * Real.sqrt _ = _
  have hnn : (0 : ℝ) ≤ ((X * Matrix.conjTranspose X).trace).re :=
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_trace_self_nonneg X
  exact Real.mul_self_sqrt hnn

theorem hs_nonneg {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    (0 : ℝ) ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X :=
  Real.sqrt_nonneg _

theorem hs_le_sqrt {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (a : ℝ)
    (h : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X ≤ a) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X ≤ Real.sqrt a := by
  have hsq : Real.sqrt ((SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X)
      * (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X))
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X :=
    (congrArg Real.sqrt (pow_two (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X)).symm).trans
      (Real.sqrt_sq (hs_nonneg X))
  rw [← hsq]
  exact Real.sqrt_le_sqrt h

theorem hs_neg {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (-X)
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X := by
  have h : (-X) * Matrix.conjTranspose (-X) = X * Matrix.conjTranspose X := by
    rw [Matrix.conjTranspose_neg]
    noncomm_ring
  change Real.sqrt ((-X * Matrix.conjTranspose (-X)).trace.re)
    = Real.sqrt ((X * Matrix.conjTranspose X)).trace.re
  rw [h]

theorem hs_add_le {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (X + Y)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          + SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have hexp : (X + Y) * Matrix.conjTranspose (X + Y)
      = X * Matrix.conjTranspose X + X * Matrix.conjTranspose Y
        + Y * Matrix.conjTranspose X + Y * Matrix.conjTranspose Y := by
    rw [Matrix.conjTranspose_add]
    noncomm_ring
  have hYX : ((Y * Matrix.conjTranspose X).trace).re
      = ((X * Matrix.conjTranspose Y).trace).re := by
    have hh : (X * Matrix.conjTranspose Y).conjTranspose
        = Y * Matrix.conjTranspose X := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have ht := Matrix.trace_conjTranspose (X * Matrix.conjTranspose Y)
    rw [hh] at ht
    rw [ht, Complex.star_def]
    exact Complex.conj_re _
  have hcs : ((X * Matrix.conjTranspose Y).trace).re
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y := by
    have h1 : ((X * Matrix.conjTranspose Y).trace).re
        ≤ ‖((X * Matrix.conjTranspose Y).trace)‖ := Complex.re_le_norm _
    have h2 := SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_cs X (Matrix.conjTranspose Y)
    rw [SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj] at h2
    exact le_trans h1 h2
  have hkey : ((X + Y) * Matrix.conjTranspose (X + Y)).trace.re
      ≤ (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          + SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y) ^ 2 := by
    rw [hexp]
    simp only [Matrix.trace_add, Complex.add_re]
    rw [hYX]
    have h1 := hs_self X
    have h2 := hs_self Y
    nlinarith [mul_nonneg (hs_nonneg X) (hs_nonneg Y), hcs]
  have hsq : Real.sqrt (((X + Y) * Matrix.conjTranspose (X + Y)).trace.re)
      ≤ Real.sqrt ((SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          + SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y) ^ 2) :=
    Real.sqrt_le_sqrt hkey
  have hsq2 : Real.sqrt ((SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
      + SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y) ^ 2)
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          + SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y :=
    Real.sqrt_sq (add_nonneg (hs_nonneg X) (hs_nonneg Y))
  rw [hsq2] at hsq
  change Real.sqrt (((X + Y) * Matrix.conjTranspose (X + Y)).trace.re) ≤ _
  exact hsq

theorem tr_rot1 {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

theorem tr_cyc3 {ι : Type} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    (A * B * C).trace = (B * C * A).trace := by
  have e0 : A * B * C = A * (B * C) := by noncomm_ring
  have e1 : B * C * A = (B * C) * A := by noncomm_ring
  rw [e0, e1]
  exact tr_rot1 A (B * C)

theorem tr_cyc4 {ι : Type} [Fintype ι] (A B C D : Matrix ι ι ℂ) :
    (A * B * C * D).trace = (B * C * D * A).trace := by
  have e0 : A * B * C * D = A * (B * C * D) := by noncomm_ring
  have e1 : B * C * D * A = (B * C * D) * A := by noncomm_ring
  rw [e0, e1]
  exact tr_rot1 A (B * C * D)


theorem lem_adjD {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) ∧
    Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) ∧
    Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      = 1 - Matrix.diagonal (fun i => (d i : ℂ)) ∧
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
  have hDs : Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star ((d i : ℝ) : ℂ) = ((d i : ℝ) : ℂ)
    exact Complex.conj_ofReal (d i)
  have hEs : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (((Real.sqrt (d i) : ℝ) : ℂ)) = (((Real.sqrt (d i) : ℝ) : ℂ))
    exact Complex.conj_ofReal _
  have hFs : Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      = 1 - Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  exact ⟨hDs, hEs, hFs, hDE⟩

theorem lem_com {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ)
    (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P) :
    P * (Q * Q) = (Q * Q) * P ∧
    (P * P) * (Q * Q) = (Q * Q) * (P * P) ∧
    P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P ∧
    (P * P) + (Q * Q) = (1 : Matrix ι ι ℂ) ∧
    G * (1 - G) = (1 - G) * G ∧
    P * (1 - G) = (1 - G) * P := by
  have hPQQ : P * (Q * Q) = (Q * Q) * P := by
    calc P * (Q * Q) = (P * Q) * Q := (Matrix.mul_assoc P Q Q).symm
      _ = (Q * P) * Q := by rw [hPQ]
      _ = Q * (P * Q) := Matrix.mul_assoc Q P Q
      _ = Q * (Q * P) := by rw [hPQ]
      _ = (Q * Q) * P := (Matrix.mul_assoc Q Q P).symm
  have hPPQQ : (P * P) * (Q * Q) = (Q * Q) * (P * P) := by
    calc (P * P) * (Q * Q) = P * (P * (Q * Q)) := Matrix.mul_assoc P P (Q * Q)
      _ = P * ((Q * Q) * P) := by rw [hPQQ]
      _ = (P * (Q * Q)) * P := (Matrix.mul_assoc P (Q * Q) P).symm
      _ = ((Q * Q) * P) * P := by rw [hPQQ]
      _ = (Q * Q) * (P * P) := Matrix.mul_assoc (Q * Q) P P
  have hPQQ4 : P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P := by
    calc P * ((Q * Q) * (Q * Q)) = (P * (Q * Q)) * (Q * Q) := (Matrix.mul_assoc P (Q * Q) (Q * Q)).symm
      _ = ((Q * Q) * P) * (Q * Q) := by rw [hPQQ]
      _ = (Q * Q) * (P * (Q * Q)) := Matrix.mul_assoc (Q * Q) P (Q * Q)
      _ = (Q * Q) * ((Q * Q) * P) := by rw [hPQQ]
      _ = ((Q * Q) * (Q * Q)) * P := (Matrix.mul_assoc (Q * Q) (Q * Q) P).symm
  have h1PP : (P * P) + (Q * Q) = (1 : Matrix ι ι ℂ) := by
    rw [hPG, hQG]
    noncomm_ring
  have hG1G : G * (1 - G) = (1 - G) * G := by
    rw [← hQG, ← hPG]
    exact hPPQQ
  have hP1G : P * (1 - G) = (1 - G) * P := by
    rw [← hQG]
    exact hPQQ
  exact ⟨hPQQ, hPPQQ, hPQQ4, h1PP, hG1G, hP1G⟩

theorem lem_trA {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E) (hDE : E * E = D)
    (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQQ : P * (Q * Q) = (Q * Q) * P) (hG1G : G * (1 - G) = (1 - G) * G) :
    ((E * P * Q) * Matrix.conjTranspose (E * P * Q)).trace.re
      = (D * G * (1 - G)).trace.re := by
  have htr : ((E * P * Q) * Matrix.conjTranspose (E * P * Q)).trace
      = (D * G * (1 - G)).trace := by
    have hconj : Matrix.conjTranspose (E * P * Q) = Q * P * E := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEs, hPs, hQs]
      noncomm_ring
    rw [hconj]
    have r1 : (E * P * Q) * (Q * P * E) = E * (P * (Q * Q) * P) * E := by noncomm_ring
    rw [r1]
    have c1 : (E * (P * (Q * Q) * P) * E).trace = ((P * (Q * Q) * P) * E * E).trace :=
      tr_cyc3 E (P * (Q * Q) * P) E
    rw [c1]
    have m2 : (P * (Q * Q) * P) * E * E = (P * (Q * Q) * P) * (E * E) := by noncomm_ring
    rw [m2, hDE]
    have s2 : ((P * (Q * Q) * P) * D).trace = (D * (P * (Q * Q) * P)).trace :=
      tr_rot1 (P * (Q * Q) * P) D
    rw [s2]
    have hX : P * (Q * Q) * P = G * (1 - G) := by
      have a2 : (P * (Q * Q)) * P = ((Q * Q) * P) * P := by rw [hPQQ]
      have a3 : ((Q * Q) * P) * P = (Q * Q) * (P * P) := by noncomm_ring
      calc P * (Q * Q) * P = (Q * Q) * (P * P) := by rw [a2, a3]
        _ = (1 - G) * G := by rw [hQG, hPG]
        _ = G * (1 - G) := hG1G.symm
    rw [hX]
    have r2 : D * (G * (1 - G)) = D * G * (1 - G) := (Matrix.mul_assoc D G (1 - G)).symm
    rw [r2]
  exact congrArg Complex.re htr

theorem lem_trB {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hDs : Matrix.conjTranspose D = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G) :
    ((P * D * Q) * Matrix.conjTranspose (P * D * Q)).trace.re
      = (D * (1 - G) * D * G).trace.re := by
  have htr : ((P * D * Q) * Matrix.conjTranspose (P * D * Q)).trace
      = (D * (1 - G) * D * G).trace := by
    have hconj : Matrix.conjTranspose (P * D * Q) = Q * D * P := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQs, hDs, hPs]
      noncomm_ring
    rw [hconj]
    have r1 : (P * D * Q) * (Q * D * P) = P * (D * (Q * Q) * D) * P := by noncomm_ring
    rw [r1]
    have c1 : (P * (D * (Q * Q) * D) * P).trace = ((D * (Q * Q) * D) * P * P).trace :=
      tr_cyc3 P (D * (Q * Q) * D) P
    rw [c1]
    have m2 : (D * (Q * Q) * D) * P * P = (D * (Q * Q) * D) * (P * P) := by noncomm_ring
    rw [m2, hQG, hPG]
  exact congrArg Complex.re htr

theorem lem_sq1 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E) (hDE : E * E = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G) :
    ((Q * P * P * E) * Matrix.conjTranspose (Q * P * P * E)).trace.re
      = (D * G * (1 - G) * G).trace.re := by
  have htr : ((Q * P * P * E) * Matrix.conjTranspose (Q * P * P * E)).trace
      = (D * G * (1 - G) * G).trace := by
    have hconj : Matrix.conjTranspose (Q * P * P * E) = E * P * P * Q := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hEs, hPs, hQs]
      noncomm_ring
    rw [hconj]
    have r1 : (Q * P * P * E) * (E * P * P * Q) = Q * ((P * P) * (E * E) * (P * P)) * Q := by
      noncomm_ring
    rw [r1]
    have c1 : (Q * ((P * P) * (E * E) * (P * P)) * Q).trace
        = (((P * P) * (E * E) * (P * P)) * Q * Q).trace :=
      tr_cyc3 Q ((P * P) * (E * E) * (P * P)) Q
    rw [c1]
    have m2 : ((P * P) * (E * E) * (P * P)) * Q * Q = ((P * P) * (E * E) * (P * P)) * (Q * Q) := by
      noncomm_ring
    rw [m2, hDE, hPG, hQG]
    have m3 : ((G * D) * G) * (1 - G) = G * D * G * (1 - G) := by noncomm_ring
    rw [m3]
    have c2 : (G * D * G * (1 - G)).trace = (D * G * (1 - G) * G).trace :=
      tr_cyc4 G D G (1 - G)
    rw [c2]
  exact congrArg Complex.re htr

theorem lem_sq2 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E) (hDE : E * E = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQQ4 : P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P) (hG1G : G * (1 - G) = (1 - G) * G) :
    ((E * P * Q * Q) * Matrix.conjTranspose (E * P * Q * Q)).trace.re
      = (D * G * (1 - G) * (1 - G)).trace.re := by
  have htr : ((E * P * Q * Q) * Matrix.conjTranspose (E * P * Q * Q)).trace
      = (D * G * (1 - G) * (1 - G)).trace := by
    have hconj : Matrix.conjTranspose (E * P * Q * Q) = Q * Q * P * E := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hEs, hPs, hQs]
      noncomm_ring
    rw [hconj]
    have r1 : (E * P * Q * Q) * (Q * Q * P * E) = E * (P * ((Q * Q) * (Q * Q)) * P) * E := by
      noncomm_ring
    rw [r1]
    have c1 : (E * (P * ((Q * Q) * (Q * Q)) * P) * E).trace
        = ((P * ((Q * Q) * (Q * Q)) * P) * E * E).trace :=
      tr_cyc3 E (P * ((Q * Q) * (Q * Q)) * P) E
    rw [c1]
    have m2 : (P * ((Q * Q) * (Q * Q)) * P) * E * E
        = (P * ((Q * Q) * (Q * Q)) * P) * (E * E) := by noncomm_ring
    rw [m2, hDE]
    have s2 : ((P * ((Q * Q) * (Q * Q)) * P) * D).trace
        = (D * (P * ((Q * Q) * (Q * Q)) * P)).trace :=
      tr_rot1 (P * ((Q * Q) * (Q * Q)) * P) D
    rw [s2]
    have hX : P * ((Q * Q) * (Q * Q)) * P = G * ((1 - G) * (1 - G)) := by
      have t2 : (((Q * Q) * (Q * Q)) * P) * P = ((Q * Q) * (Q * Q)) * (P * P) := by noncomm_ring
      calc P * ((Q * Q) * (Q * Q)) * P = ((Q * Q) * (Q * Q)) * (P * P) := by rw [hPQQ4, t2]
        _ = ((1 - G) * (1 - G)) * G := by rw [hQG, hPG]
        _ = G * ((1 - G) * (1 - G)) := by
          have c1 : G * ((1 - G) * (1 - G)) = (G * (1 - G)) * (1 - G) := by noncomm_ring
          have c2 : (G * (1 - G)) * (1 - G) = ((1 - G) * G) * (1 - G) := by rw [hG1G]
          have c3 : ((1 - G) * G) * (1 - G) = (1 - G) * (G * (1 - G)) := by noncomm_ring
          have c4 : (1 - G) * (G * (1 - G)) = (1 - G) * ((1 - G) * G) := by rw [hG1G]
          have c5 : (1 - G) * ((1 - G) * G) = ((1 - G) * (1 - G)) * G := by noncomm_ring
          exact (c1.trans (c2.trans (c3.trans (c4.trans c5)))).symm
    rw [hX]
    have r2 : D * (G * ((1 - G) * (1 - G))) = D * G * (1 - G) * (1 - G) := by noncomm_ring
    rw [r2]
  exact congrArg Complex.re htr

theorem lem_hYle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E) (hDE : E * E = D)
    (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQQ : P * (Q * Q) = (Q * Q) * P) (hG1G : G * (1 - G) = (1 - G) * G) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (E * P * Q)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re) := by
  have h1 := hs_self (E * P * Q)
  have h2 := lem_trA G P Q D E hPs hQs hEs hDE hPG hQG hPQQ hG1G
  rw [h2] at h1
  exact hs_le_sqrt (E * P * Q) _ (le_of_eq h1)

theorem lem_hPDQle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hDs : Matrix.conjTranspose D = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * D * Q)
      ≤ Real.sqrt ((D * (1 - G) * D * G).trace.re) := by
  have h1 := hs_self (P * D * Q)
  have h2 := lem_trB G P Q D hPs hQs hDs hPG hQG
  rw [h2] at h1
  exact hs_le_sqrt (P * D * Q) _ (le_of_eq h1)

theorem lem_hZGle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E) (hDE : E * E = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQQ4 : P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P) (hG1G : G * (1 - G) = (1 - G) * G) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re) := by
  have h1 := hs_self (Q * P * P * E)
  have s1 := lem_sq1 G P Q D E hPs hQs hEs hDE hPG hQG
  rw [s1] at h1
  have h2 := hs_self (E * P * Q * Q)
  have s2 := lem_sq2 G P Q D E hPs hQs hEs hDE hPG hQG hPQQ4 hG1G
  rw [s2] at h2
  have h3 : (0 : ℝ) ≤ (D * G * (1 - G) * (1 - G)).trace.re := by
    nlinarith [h2, mul_self_nonneg (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (E * P * Q * Q))]
  have hsum : ((D * G * (1 - G) * G).trace).re + ((D * G * (1 - G) * (1 - G)).trace).re
      = ((D * G * (1 - G)).trace).re := by
    have ha : ((D * G * (1 - G) * G).trace) + ((D * G * (1 - G) * (1 - G)).trace)
        = ((D * G * (1 - G)).trace) := by
      have m1 : (D * G * (1 - G) * G) + (D * G * (1 - G) * (1 - G))
          = (D * G * (1 - G)) * (G + (1 - G)) := by noncomm_ring
      rw [← Matrix.trace_add, m1]
      have m2 : G + (1 - G) = (1 : Matrix ι ι ℂ) := by noncomm_ring
      rw [m2, mul_one]
    rw [← Complex.add_re, ha]
  have h4 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * E)
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * E)
      ≤ (D * G * (1 - G)).trace.re := by
    nlinarith [h1, hsum, h3,
      mul_self_nonneg (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (E * P * Q * Q))]
  exact hs_le_sqrt (Q * P * P * E) _ h4

theorem lem_hZDle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hDs : Matrix.conjTranspose D = D) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPE : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * E)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * D * P * P * E)
      ≤ Real.sqrt ((D * (1 - G) * D * G).trace.re) := by
  have hfac : Q * D * P * P * E = (Q * D * P) * (P * E) := by noncomm_ring
  rw [hfac]
  have h1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Q * D * P) * (P * E))
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * D * P) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_right hPE (Q * D * P)
  have h2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * D * P)
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * D * Q) := by
    have hc : Matrix.conjTranspose (P * D * Q) = Q * D * P := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQs, hDs, hPs]
      noncomm_ring
    rw [← hc]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj (P * D * Q)
  have h3 := lem_hPDQle G P Q D hPs hQs hDs hPG hQG
  calc SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Q * D * P) * (P * E))
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * D * P) := h1
    _ = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * D * Q) := h2
    _ ≤ Real.sqrt ((D * (1 - G) * D * G).trace.re) := h3

theorem lem_hZFle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E F : Matrix ι ι ℂ)
    (hF : F = 1 - D)
    (hZG : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re))
    (hZD : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * D * P * P * E)
      ≤ Real.sqrt ((D * (1 - G) * D * G).trace.re)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * F * P * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)
          + Real.sqrt ((D * (1 - G) * D * G).trace.re) := by
  have hsplit : Q * F * P * P * E = (Q * P * P * E) + -(Q * D * P * P * E) := by
    rw [hF]
    noncomm_ring
  rw [hsplit]
  have h1 := hs_add_le (Q * P * P * E) (-(Q * D * P * P * E))
  have h2 := hs_neg (Q * D * P * P * E)
  rw [h2] at h1
  exact le_trans h1 (add_le_add hZG hZD)

theorem lem_hZPle {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hEs : Matrix.conjTranspose E = E)
    (hYle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (E * P * Q)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re) := by
  have hconj : Matrix.conjTranspose (E * P * Q) = Q * P * E := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEs, hPs, hQs]
    noncomm_ring
  rw [← hconj, SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj]
  exact hYle

theorem lem_conPQ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ)
    (hPs : Matrix.conjTranspose P = P) (hQs : Matrix.conjTranspose Q = Q)
    (hPG : P * P = G) (hQG : Q * Q = 1 - G) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd G ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - G) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have mG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd G := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [hPs, hPG] at h
    exact h
  have m1G : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - G) := by
    have h := Matrix.posSemidef_self_mul_conjTranspose Q
    rw [hQs, hQG] at h
    exact h
  have cP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P := by
    refine And.intro ?_ ?_
    · rw [hPs, hPG]; exact m1G
    · rw [hPs, hPG]; exact m1G
  have cQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q := by
    refine And.intro ?_ ?_
    · rw [hQs, hQG]; have h2 : (1 : Matrix ι ι ℂ) - (1 - G) = G := by noncomm_ring
      rw [h2]; exact mG
    · rw [hQs, hQG]; have h2 : (1 : Matrix ι ι ℂ) - (1 - G) = G := by noncomm_ring
      rw [h2]; exact mG
  exact ⟨mG, m1G, cP, cQ⟩

theorem lem_conEF {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) ∧
    Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) ∧
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have hEs : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (((Real.sqrt (d i) : ℝ) : ℂ)) = (((Real.sqrt (d i) : ℝ) : ℂ))
    exact Complex.conj_ofReal _
  have hDs : Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star ((d i : ℝ) : ℂ) = ((d i : ℝ) : ℂ)
    exact Complex.conj_ofReal (d i)
  have hFs : Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      = 1 - Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).1]
  have mF : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal (fun i => by
      have h2 : (0 : ℝ) ≤ 1 - d i := by linarith [hd i]
      have hk : ((1 : ℂ) - (d i : ℂ)) = (((1 - d i : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [hk]
      exact RCLike.ofReal_nonneg.mpr h2)
  have cE : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    refine And.intro ?_ ?_
    · rw [hEs, hDE]; exact mF
    · rw [hEs, hDE]; exact mF
  have cF : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract
      (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    refine And.intro ?_ ?_
    · rw [hFs]
      have h1 : (1 : Matrix ι ι ℂ)
          - (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
          = Matrix.diagonal (fun i : ι => (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))) := by
        have hh : (1 : Matrix ι ι ℂ) - (Matrix.diagonal (fun i => (d i : ℂ)))
            = Matrix.diagonal (fun i : ι => (1 : ℂ) - (d i : ℂ)) := by
          rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
        have hmul : (1 - Matrix.diagonal (fun i => (d i : ℂ)))
            * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
            = Matrix.diagonal (fun i : ι => ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))) := by
          rw [hh, Matrix.diagonal_mul_diagonal]
        rw [hmul]
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      rw [h1]
      exact Matrix.PosSemidef.diagonal (fun i => by
        have h2 : (0 : ℝ) ≤ 1 - (1 - d i) * (1 - d i) := by nlinarith [hd i]
        have hk : ((1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ)))
            = ((((1 - (1 - d i) * (1 - d i) : ℝ)) : ℂ)) := by
          push_cast
          ring
        rw [hk]
        exact RCLike.ofReal_nonneg.mpr h2)
    · rw [hFs]
      have h1 : (1 : Matrix ι ι ℂ)
          - (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
          = Matrix.diagonal (fun i : ι => (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))) := by
        have hh : (1 : Matrix ι ι ℂ) - (Matrix.diagonal (fun i => (d i : ℂ)))
            = Matrix.diagonal (fun i : ι => (1 : ℂ) - (d i : ℂ)) := by
          rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
        have hmul : (1 - Matrix.diagonal (fun i => (d i : ℂ)))
            * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
            = Matrix.diagonal (fun i : ι => ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))) := by
          rw [hh, Matrix.diagonal_mul_diagonal]
        rw [hmul]
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
      rw [h1]
      exact Matrix.PosSemidef.diagonal (fun i => by
        have h2 : (0 : ℝ) ≤ 1 - (1 - d i) * (1 - d i) := by nlinarith [hd i]
        have hk : ((1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ)))
            = ((((1 - (1 - d i) * (1 - d i) : ℝ)) : ℂ)) := by
          push_cast
          ring
        rw [hk]
        exact RCLike.ofReal_nonneg.mpr h2)
  exact ⟨hEs, hDs, hDE, cE, cF⟩

theorem lem_conU {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q F : Matrix ι ι ℂ)
    (hQG : Q * Q = 1 - G)
    (cP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P)
    (cQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q)
    (cF : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract F) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - G) * P) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * F * (1 - G) * F * P) := by
  have hU1 : P * (1 - G) * P = (P * Q) * (Q * P) := by
    rw [← hQG]
    noncomm_ring
  have cU1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - G) * P) := by
    rw [hU1]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cQ)
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ cP)
  have hU2 : P * F * (1 - G) * F * P = (P * F * Q) * (Q * F * P) := by
    rw [← hQG]
    noncomm_ring
  have cU2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * F * (1 - G) * F * P) := by
    rw [hU2]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
        (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cF) cQ)
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
        (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ cF) cP)
  exact ⟨cU1, cU2⟩

theorem lem_tail {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (C : ℝ)
    (hX : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract X)
    (hY : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y ≤ C) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (X * Y) ≤ C :=
  le_trans (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hX Y) hY

theorem peel_zero {ι : Type} [Fintype ι] [DecidableEq ι] (P Q E U1 U2 : Matrix ι ι ℂ) :
    Q * U2 ^ 0 * U1 ^ 0 * P * E = Q * P * E := by
  rw [pow_zero, pow_zero]
  simp only [mul_one]

theorem step0 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E : Matrix ι ι ℂ)
    (hZP : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)
          + Real.sqrt ((D * (1 - G) * D * G).trace.re) :=
  le_trans hZP (le_add_of_nonneg_right (Real.sqrt_nonneg ((D * (1 - G) * D * G).trace.re)))

theorem stepK {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E F : Matrix ι ι ℂ) (m k' : ℕ)
    (hU1 : P * (1 - G) * P = P * (Q * Q) * P)
    (cP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P)
    (cQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q)
    (cU1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - G) * P))
    (cU2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * F * (1 - G) * F * P))
    (hZG : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
        (Q * (P * F * (1 - G) * F * P) ^ m * (P * (1 - G) * P) ^ (k' + 1) * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)
          + Real.sqrt ((D * (1 - G) * D * G).trace.re) := by
  have hpeel : Q * (P * F * (1 - G) * F * P) ^ m * (P * (1 - G) * P) ^ (k' + 1) * P * E
      = (Q * (P * F * (1 - G) * F * P) ^ m * (P * (1 - G) * P) ^ k' * P * Q) * (Q * P * P * E) := by
    rw [pow_succ, hU1]
    noncomm_ring
  rw [hpeel]
  have hc1 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cU2 m)
  have hc2 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc1
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cU1 k')
  have hc3 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc2 cP
  have hc := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc3 cQ
  have h1 := lem_tail _ _ _ hc hZG
  exact le_trans h1 (le_add_of_nonneg_right (Real.sqrt_nonneg ((D * (1 - G) * D * G).trace.re)))

theorem stepM {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q D E F : Matrix ι ι ℂ) (m' : ℕ)
    (hU2 : P * F * (1 - G) * F * P = P * F * (Q * Q) * F * P)
    (cP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P)
    (cQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q)
    (cF : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract F)
    (cU2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * F * (1 - G) * F * P))
    (hZF : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * F * P * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)
          + Real.sqrt ((D * (1 - G) * D * G).trace.re)) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
        (Q * (P * F * (1 - G) * F * P) ^ (m' + 1) * (P * (1 - G) * P) ^ 0 * P * E)
      ≤ Real.sqrt ((D * G * (1 - G)).trace.re)
          + Real.sqrt ((D * (1 - G) * D * G).trace.re) := by
  have hpeel : Q * (P * F * (1 - G) * F * P) ^ (m' + 1) * (P * (1 - G) * P) ^ 0 * P * E
      = (Q * (P * F * (1 - G) * F * P) ^ m' * P * F * Q) * (Q * F * P * P * E) := by
    rw [pow_succ, pow_zero, mul_one, hU2]
    noncomm_ring
  rw [hpeel]
  have hc1 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cU2 m')
  have hc2 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc1 cP
  have hc3 := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc2 cF
  have hc := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc3 cQ
  exact lem_tail _ _ _ hc hZF

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ) :
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
  intro hP hQ hPG hQG hPQ hd
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have hPs : Matrix.conjTranspose P = P :=
    (Matrix.star_eq_conjTranspose P).symm.trans hP
  have hQs : Matrix.conjTranspose Q = Q :=
    (Matrix.star_eq_conjTranspose Q).symm.trans hQ
  obtain ⟨hPQQ, hPPQQ, hPQQ4, h1PP, hG1G, hP1G⟩ := lem_com G P Q hPG hQG hPQ
  obtain ⟨hEs, hDs, hDE, cE, cF⟩ := lem_conEF d hd
  obtain ⟨mG, m1G, cP, cQ⟩ := lem_conPQ G P Q hPs hQs hPG hQG
  obtain ⟨cU1, cU2⟩ := lem_conU G P Q (1 - Matrix.diagonal (fun i => (d i : ℂ))) hQG cP cQ cF
  have hU1 : P * (1 - G) * P = P * (Q * Q) * P := by rw [← hQG]
  have hU2 : P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P
      = P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P := by rw [← hQG]
  have hYle := lem_hYle G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) hPs hQs hEs hDE hPG hQG hPQQ hG1G
  have hZG := lem_hZGle G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) hPs hQs hEs hDE hPG hQG hPQQ4 hG1G
  have hZD := lem_hZDle G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) hPs hQs hDs hPG hQG
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cE)
  have hZF := lem_hZFle G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) (1 - Matrix.diagonal (fun i => (d i : ℂ)))
    rfl hZG hZD
  have hZP := lem_hZPle G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) hPs hQs hEs hYle
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hk, hm, peel_zero]
      exact step0 G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
        (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) hZP
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
      rw [hk]
      exact stepM G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
        (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) (1 - Matrix.diagonal (fun i => (d i : ℂ)))
        m' hU2 cP cQ cF cU2 hZF
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
    exact stepK G P Q (Matrix.diagonal (fun i => (d i : ℂ)))
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      m k' hU1 cP cQ cU1 cU2 hZG


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1
