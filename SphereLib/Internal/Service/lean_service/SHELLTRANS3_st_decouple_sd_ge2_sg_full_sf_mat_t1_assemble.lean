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

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble

-- SphereLib matrix leaf: t1_assemble. Helper theorems are verbatim from the prior
-- worker's proof of sm_t1 (state/blueprints/.../sm_t1/prior_proof.lean lines 3-33, 94-142);
-- the hX1, hX2 bounds are supplied as hypotheses here.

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

theorem hs_re_le {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    |((X * Y).trace).re|
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs X
          * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs Y :=
  le_trans (Complex.abs_re_le_norm ((X * Y).trace))
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_cs X Y)


theorem tr_rot1 {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

theorem tr_factor {ι : Type} [Fintype ι] [DecidableEq ι] (P Q Dm Em : Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) (hDmE : Em * Em = Dm) (hPQQ : P * (Q * Q) = (Q * Q) * P) :
    ((A * (P * Dm * (Q * Q) * P)) * B).trace
      = ((Em * P * Q) * (Q * B * A * P * Em)).trace := by
  have hD : P * Dm * (Q * Q) * P = P * Em * Em * (Q * Q) * P := by
    rw [← hDmE]
    noncomm_ring
  rw [hD]
  -- word: A, P, Em, Em, (Q*Q), P, B
  have hr1 : ((A * (P * Em * Em * (Q * Q) * P)) * B).trace
      = ((P * Em * Em * (Q * Q) * P * B) * A).trace := by
    have hg : (A * (P * Em * Em * (Q * Q) * P)) * B
        = A * ((P * Em * Em * (Q * Q) * P) * B) :=
      Matrix.mul_assoc A (P * Em * Em * (Q * Q) * P) B
    rw [hg, tr_rot1 A ((P * Em * Em * (Q * Q) * P) * B)]
  rw [hr1]
  have hr2 : ((P * Em * Em * (Q * Q) * P * B) * A).trace
      = ((Em * Em * (Q * Q) * P * B * A) * P).trace := by
    have hg : (P * Em * Em * (Q * Q) * P * B) * A
        = P * ((Em * Em * (Q * Q) * P * B) * A) := by
      noncomm_ring
    rw [hg, tr_rot1 P (((Em * Em * (Q * Q) * P * B) * A))]
  rw [hr2]
  have hr3 : ((Em * Em * (Q * Q) * P * B * A) * P).trace
      = ((Em * (Q * Q) * P * B * A * P) * Em).trace := by
    have hg : (Em * Em * (Q * Q) * P * B * A) * P
        = Em * ((Em * (Q * Q) * P * B * A) * P) := by
      noncomm_ring
    rw [hg, tr_rot1 Em (((Em * (Q * Q) * P * B * A) * P))]
  rw [hr3]
  have hs1 : (Em * (Q * Q) * P * B * A * P) * Em
      = (Em * (P * (Q * Q)) * B * A * P) * Em := by
    have hg1 : (Em * (Q * Q) * P * B * A * P) * Em
        = Em * ((Q * Q) * P) * (B * A * P * Em) := by
      noncomm_ring
    have hg2 : (Em * (P * (Q * Q)) * B * A * P) * Em
        = Em * (P * (Q * Q)) * (B * A * P * Em) := by
      noncomm_ring
    rw [hg1, hg2, hPQQ]
  rw [hs1]
  have hg3 : ((Em * (P * (Q * Q)) * B * A * P) * Em)
      = (Em * P * Q) * (Q * B * A * P * Em) := by
    noncomm_ring
  rw [hg3]


theorem fact_trA {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQ : P * Q = Q * P) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) *
        Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)).trace.re
      = (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re := by
  have hPs : Matrix.conjTranspose P = P :=
    (Matrix.star_eq_conjTranspose P).symm.trans hP
  have hQs : Matrix.conjTranspose Q = Q :=
    (Matrix.star_eq_conjTranspose Q).symm.trans hQ
  have hEs : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (((Real.sqrt (d i) : ℝ) : ℂ)) = (((Real.sqrt (d i) : ℝ) : ℂ))
    exact Complex.conj_ofReal _
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).1]
  have hPQQ : P * (Q * Q) = (Q * Q) * P := by
    calc P * (Q * Q) = (P * Q) * Q := (Matrix.mul_assoc P Q Q).symm
      _ = (Q * P) * Q := by rw [hPQ]
      _ = Q * (P * Q) := Matrix.mul_assoc Q P Q
      _ = Q * (Q * P) := by rw [hPQ]
      _ = (Q * Q) * P := (Matrix.mul_assoc Q Q P).symm
  have hQPQ : (Q * Q) * P = P * (Q * Q) := hPQQ.symm
  have hYconj : Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) = Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEs, hPs, hQs]
    noncomm_ring
  rw [hYconj]
  have s1 : (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace
      = ((P * Q * Q * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace := by
    have hreg : ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
        = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (P * Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
      noncomm_ring
    rw [hreg, tr_rot1 ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) (P * Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))]
    have hreg2 : (P * Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
        = (P * Q * Q * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
      noncomm_ring
    rw [hreg2]
  rw [s1, hDE]
  have s2 : ((P * Q * Q * P) * (Matrix.diagonal (fun i => (d i : ℂ)))).trace = ((Matrix.diagonal (fun i => (d i : ℂ))) * (P * Q * Q * P)).trace :=
    tr_rot1 (P * Q * Q * P) ((Matrix.diagonal (fun i => (d i : ℂ))))
  rw [s2]
  have s3 : (Matrix.diagonal (fun i => (d i : ℂ))) * (P * Q * Q * P) = (Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q) := by
    have hreg : (Matrix.diagonal (fun i => (d i : ℂ))) * (P * Q * Q * P) = (Matrix.diagonal (fun i => (d i : ℂ))) * P * ((Q * Q) * P) := by
      noncomm_ring
    rw [hreg, hQPQ]
    noncomm_ring
  rw [s3, hPG, hQG]

theorem fact_trB {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQ : P * Q = Q * P) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ((P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) *
        Matrix.conjTranspose (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q)).trace.re
      = (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by
  have hPs : Matrix.conjTranspose P = P :=
    (Matrix.star_eq_conjTranspose P).symm.trans hP
  have hQs : Matrix.conjTranspose Q = Q :=
    (Matrix.star_eq_conjTranspose Q).symm.trans hQ
  have hDs : Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star ((d i : ℝ) : ℂ) = ((d i : ℝ) : ℂ)
    exact Complex.conj_ofReal (d i)
  have hPDQconj : Matrix.conjTranspose (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) = Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs, hDs, hQs]
    noncomm_ring
  rw [hPDQconj]
  have s1 : ((P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) * (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P)).trace
      = (((Matrix.diagonal (fun i => (d i : ℂ))) * Q * Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) * P).trace := by
    have hreg : (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) * (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P)
        = P * ((Matrix.diagonal (fun i => (d i : ℂ))) * Q * Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
      noncomm_ring
    rw [hreg, tr_rot1 P ((Matrix.diagonal (fun i => (d i : ℂ))) * Q * Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P)]
  rw [s1]
  have s2 : (((Matrix.diagonal (fun i => (d i : ℂ))) * Q * Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) * P).trace
      = (((Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * (Matrix.diagonal (fun i => (d i : ℂ)))) * (P * P)).trace := by
    have hreg : (((Matrix.diagonal (fun i => (d i : ℂ))) * Q * Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) * P)
        = ((Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * (Matrix.diagonal (fun i => (d i : ℂ)))) * (P * P) := by
      noncomm_ring
    rw [hreg]
  rw [s2, hPG, hQG]

theorem fact_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hPQ : P * Q = Q * P) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    (0 : ℝ) ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re ∧
    (0 : ℝ) ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
      ≤ Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re := by
  have hA1 := fact_trA G P Q d hP hQ hPG hQG hPQ hd
  have hB1 := fact_trB G P Q d hP hQ hPG hQG hPQ hd
  have hA0 : (0 : ℝ) ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re := by
    have h := hs_self ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
    rw [hA1] at h
    rw [← h]
    exact mul_self_nonneg _
  have hB0 : (0 : ℝ) ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by
    have h := hs_self (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q)
    rw [hB1] at h
    rw [← h]
    exact mul_self_nonneg _
  have hYle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
      ≤ Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re := by
    have h := hs_self ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
    rw [hA1] at h
    exact hs_le_sqrt ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
      (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re (le_of_eq h)
  exact ⟨hA0, hB0, hYle⟩

theorem main :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
|((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
  |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
  intro hX1h hX2h
  intro ι fint deq G P Q d k m hP hQ hPG hQG hPQ hd
  have hX1 := hX1h G P Q d k m hP hQ hPG hQG hPQ hd
  have hX2 := hX2h G P Q d k m hP hQ hPG hQG hPQ hd
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).1]
  have hPQQ : P * (Q * Q) = (Q * Q) * P := by
    calc P * (Q * Q) = (P * Q) * Q := (Matrix.mul_assoc P Q Q).symm
      _ = (Q * P) * Q := by rw [hPQ]
      _ = Q * (P * Q) := Matrix.mul_assoc Q P Q
      _ = Q * (Q * P) := by rw [hPQ]
      _ = (Q * Q) * P := (Matrix.mul_assoc Q Q P).symm
  have hMq : (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) = P * (Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * P := by
    rw [← hQG]
  obtain ⟨hA0, hB0, hYle⟩ := fact_bounds G P Q d hP hQ hPG hQG hPQ hd
  have hfac1 : ((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace
      = (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace := by
    rw [hMq]
    exact tr_factor P Q ((Matrix.diagonal (fun i => (d i : ℂ)))) ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ((P * (1 - G) * P) ^ k) ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m) hDE hPQQ
  have hfac2 : ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace
      = (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace := by
    rw [hMq]
    exact tr_factor P Q ((Matrix.diagonal (fun i => (d i : ℂ)))) ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m) ((P * (1 - G) * P) ^ k) hDE hPQQ
  -- final assembly
  refine ⟨?_, ?_⟩
  · rw [hfac1]
    have hre : |((((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace).re|
        ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
            * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
                (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) :=
      hs_re_le ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
    have hmul : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
          * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
              (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
        ≤ Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re * (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
      mul_le_mul hYle hX1 (hs_nonneg _) (Real.sqrt_nonneg (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re)
    have harm : Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re * (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
      nlinarith [Real.mul_self_sqrt hA0, Real.mul_self_sqrt hB0, hA0, hB0,
        sq_nonneg (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re - Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)]
    exact le_trans hre (le_trans hmul harm)
  · rw [hfac2]
    have hre : |((((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) * (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace).re|
        ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
            * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
                (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) :=
      hs_re_le ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
    have hmul : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
          * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
              (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
        ≤ Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re * (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
      mul_le_mul hYle hX2 (hs_nonneg _) (Real.sqrt_nonneg (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re)
    have harm : Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re * (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
      nlinarith [Real.mul_self_sqrt hA0, Real.mul_self_sqrt hB0, hA0, hB0,
        sq_nonneg (Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re - Real.sqrt (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)]
    exact le_trans hre (le_trans hmul harm)


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble
