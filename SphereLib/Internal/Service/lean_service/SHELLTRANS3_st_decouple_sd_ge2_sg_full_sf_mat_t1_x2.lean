import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.MASKTN_whole
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2 of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2

-- Leaf t1_x2 of node SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat: this is `have hX2` of the
-- sm_t1 proof (prior_proof.lean lines 515-554), split into small top-level lemmas so each
-- declaration stays inside the per-declaration heartbeat budget.  Helper lemmas are taken from
-- prior_proof.lean lines 1-143 (hs_self, hs_nonneg, hs_le_sqrt, hs_neg, hs_add_le, tr_rot1) and
-- the supporting facts of `main` (adjoint identities, commutations, contractions, scalar trace
-- identities, and the four tail bounds hZGle, hZDle, hZFle, hZPle).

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
  show Real.sqrt (((X + Y) * Matrix.conjTranspose (X + Y)).trace.re) ≤ _
  exact hsq

theorem tr_rot1 {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).trace = (B * A).trace :=
  Matrix.trace_mul_comm A B

-- Adjoint identities and the diagonal square-root factorization.
theorem lem_adj {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    Matrix.conjTranspose P = P ∧
    Matrix.conjTranspose Q = Q ∧
    Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) ∧
    Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) ∧
    Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ))) = (1 - Matrix.diagonal (fun i => (d i : ℂ))) ∧
    (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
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
  have hEs : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (((Real.sqrt (d i) : ℝ) : ℂ)) = (((Real.sqrt (d i) : ℝ) : ℂ))
    exact Complex.conj_ofReal _
  have hFs : Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ))) = (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).1]
  exact ⟨hPs, hQs, hDs, hEs, hFs, hDE⟩

-- Commutation relations and the two basic factorizations.
theorem lem_comm {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P) :
    (P * (Q * Q) = (Q * Q) * P) ∧
    ((Q * Q) * P = P * (Q * Q)) ∧
    (P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P) ∧
    ((P * P) + (Q * Q) = (1 : Matrix ι ι ℂ)) ∧
    (P * (1 - G) * P = P * (Q * Q) * P) ∧
    (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P
      = P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
  have hPQQ : P * (Q * Q) = (Q * Q) * P := by
    calc P * (Q * Q) = (P * Q) * Q := (Matrix.mul_assoc P Q Q).symm
      _ = (Q * P) * Q := by rw [hPQ]
      _ = Q * (P * Q) := Matrix.mul_assoc Q P Q
      _ = Q * (Q * P) := by rw [hPQ]
      _ = (Q * Q) * P := (Matrix.mul_assoc Q Q P).symm
  have hQPQ : (Q * Q) * P = P * (Q * Q) := hPQQ.symm
  have hPQQ4 : P * ((Q * Q) * (Q * Q)) = ((Q * Q) * (Q * Q)) * P := by
    calc P * ((Q * Q) * (Q * Q)) = (P * (Q * Q)) * (Q * Q) :=
        (Matrix.mul_assoc P (Q * Q) (Q * Q)).symm
      _ = ((Q * Q) * P) * (Q * Q) := by rw [hPQQ]
      _ = (Q * Q) * (P * (Q * Q)) := Matrix.mul_assoc (Q * Q) P (Q * Q)
      _ = (Q * Q) * ((Q * Q) * P) := by rw [hPQQ]
      _ = ((Q * Q) * (Q * Q)) * P := (Matrix.mul_assoc (Q * Q) (Q * Q) P).symm
  have h1PPQQ : (P * P) + (Q * Q) = (1 : Matrix ι ι ℂ) := by
    rw [hPG, hQG]
    noncomm_ring
  have hU1 : (P * (1 - G) * P) = P * (Q * Q) * P := by
    rw [← hQG]
  have hU2 : (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) = P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P := by
    rw [← hQG]
  exact ⟨hPQQ, hQPQ, hPQQ4, h1PPQQ, hU1, hU2⟩

-- Positive-semidefiniteness and contraction facts.
theorem lem_contract {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract P ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract Q ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (1 - Matrix.diagonal (fun i => (d i : ℂ))) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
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
  have hEs : Matrix.conjTranspose (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star (((Real.sqrt (d i) : ℝ) : ℂ)) = (((Real.sqrt (d i) : ℝ) : ℂ))
    exact Complex.conj_ofReal _
  have hFs : Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ))) = (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
  have hDE : (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).1]
  have mG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd G := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [hPs, hPG] at h
    exact h
  have m1G : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - G) := by
    have h := Matrix.posSemidef_self_mul_conjTranspose Q
    rw [hQs, hQG] at h
    exact h
  have mF : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal (fun i => by
      have h2 : (0 : ℝ) ≤ 1 - d i := by linarith [hd i]
      have hk : ((1 : ℂ) - (d i : ℂ)) = (((1 - d i : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [hk]
      exact RCLike.ofReal_nonneg.mpr h2)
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
  have cE : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    refine And.intro ?_ ?_
    · rw [hEs, hDE]; exact mF
    · rw [hEs, hDE]; exact mF
  have cF : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (1 - Matrix.diagonal (fun i => (d i : ℂ))) := by
    have hF : (1 : Matrix ι ι ℂ) - Matrix.diagonal (fun i => (d i : ℂ))
        = Matrix.diagonal (fun i : ι => (1 : ℂ) - (d i : ℂ)) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    have hFF : (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
        = Matrix.diagonal (fun i : ι => ((1 : ℂ) - (d i : ℂ)) * ((1 : ℂ) - (d i : ℂ))) := by
      rw [hF, Matrix.diagonal_mul_diagonal]
    have hpsd : Matrix.PosSemidef
        (Matrix.diagonal (fun i : ι => (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * ((1 : ℂ) - (d i : ℂ)))) := by
      exact Matrix.PosSemidef.diagonal (fun i => by
        have h2 : (0 : ℝ) ≤ 1 - (1 - d i) * (1 - d i) := by nlinarith [hd i]
        have hk : ((1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * ((1 : ℂ) - (d i : ℂ)))
            = ((((1 - (1 - d i) * (1 - d i) : ℝ)) : ℂ)) := by
          push_cast
          ring
        rw [hk]
        exact RCLike.ofReal_nonneg.mpr h2)
    refine And.intro ?_ ?_
    · rw [hFs, hFF, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      exact hpsd
    · rw [hFs, hFF, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      exact hpsd
  exact ⟨cP, cQ, cF, cE⟩

-- Contracting properties of the two power bases.
theorem lem_pow {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    (∀ n : ℕ, SphereLib.Internal.Service.lean_service.MASKTN_whole.contract ((P * (1 - G) * P) ^ n)) ∧
    (∀ n : ℕ, SphereLib.Internal.Service.lean_service.MASKTN_whole.contract
      ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ n)) := by
  obtain ⟨hPs, hQs, hDs, hEs, hFs, hDE⟩ := lem_adj G P Q d hP hQ hd
  obtain ⟨hPQQ, hQPQ, hPQQ4, h1PPQQ, hU1, hU2⟩ := lem_comm G P Q d hPG hQG hPQ
  obtain ⟨cP, cQ, cF, cE⟩ := lem_contract G P Q d hP hQ hPG hQG hd
  have cPQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * Q) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cQ
  have cQP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * P) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ cP
  have cU1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - G) * P) := by
    have h1 : P * (1 - G) * P = (P * Q) * (Q * P) := by
      rw [hU1]
      noncomm_ring
    rw [h1]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cPQ cQP
  have cQFP : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
    have h1 : Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P = (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) * P := by
      noncomm_ring
    rw [h1]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ cF) cP
  have cPFQ : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * Q) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul
      (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cF) cQ
  have cU2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
    have h1 : (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) = (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * Q) * (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
      rw [hU2]
      noncomm_ring
    rw [h1]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cPFQ cQFP
  have cU1k : ∀ n : ℕ, SphereLib.Internal.Service.lean_service.MASKTN_whole.contract ((P * (1 - G) * P) ^ n) :=
    fun n => SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cU1 n
  have cU2k : ∀ n : ℕ, SphereLib.Internal.Service.lean_service.MASKTN_whole.contract ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ n) :=
    fun n => SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cU2 n
  exact ⟨cU1k, cU2k⟩

-- Split identity  A = hs(Q P P E)^2 + hs(E P Q Q)^2  (the key step behind hs(Q P P E) <= sqrt A).
theorem lem_sc2 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ((Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * Matrix.conjTranspose (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace.re
      + (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q)).trace.re = ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
  obtain ⟨hPs, hQs, hDs, hEs, hFs, hDE⟩ := lem_adj G P Q d hP hQ hd
  obtain ⟨hPQQ, hQPQ, hPQQ4, h1PPQQ, hU1, hU2⟩ := lem_comm G P Q d hPG hQG hPQ
  have hZGconj : Matrix.conjTranspose (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P * Q := by
    simp only [Matrix.conjTranspose_mul]
    rw [hQs, hPs, hEs]
    noncomm_ring
  have hZ0conj : Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) = Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    simp only [Matrix.conjTranspose_mul]
    rw [hEs, hPs, hQs]
    noncomm_ring
  have t1id : ((Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P * Q)).trace = (((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (P * P)).trace := by
    have r1 : ((Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P * Q)).trace = ((P * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * (P * P) * (Q * Q)).trace := by
      have hreg : (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P * Q) = Q * ((P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P) * Q) := by
        noncomm_ring
      rw [hreg, tr_rot1 Q ((P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P) * Q)]
      have hreg2 : ((P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * P) * Q) * Q = (P * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * (P * P) * (Q * Q) := by
        noncomm_ring
      rw [hreg2]
    rw [r1, hDE]
    have r2 : ((P * P) * (Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)).trace = (((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (P * P)).trace := by
      have hreg : (P * P) * (Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q) = (P * P) * ((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) := by
        noncomm_ring
      rw [hreg, tr_rot1 (P * P) ((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q))]
    rw [r2]
  have t2id : (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * (Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace = (((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (Q * Q)).trace := by
    have r1 : (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * (Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace = ((P * (Q * Q) * (Q * Q) * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace := by
      have hreg : ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * (Q * Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) = (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (P * (Q * Q) * (Q * Q) * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
        noncomm_ring
      rw [hreg, tr_rot1 (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) (P * (Q * Q) * (Q * Q) * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))]
      have hreg2 : (P * (Q * Q) * (Q * Q) * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (P * (Q * Q) * (Q * Q) * P) * ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
        noncomm_ring
      rw [hreg2]
    rw [r1, hDE]
    have r2 : ((P * (Q * Q) * (Q * Q) * P) * (Matrix.diagonal (fun i => (d i : ℂ)))).trace = ((Matrix.diagonal (fun i => (d i : ℂ))) * (P * (Q * Q) * (Q * Q) * P)).trace :=
      tr_rot1 (P * (Q * Q) * (Q * Q) * P) (Matrix.diagonal (fun i => (d i : ℂ)))
    rw [r2]
    have r3 : (Matrix.diagonal (fun i => (d i : ℂ))) * (P * (Q * Q) * (Q * Q) * P) = ((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (Q * Q) := by
      have hreg : (Matrix.diagonal (fun i => (d i : ℂ))) * (P * (Q * Q) * (Q * Q) * P) = (Matrix.diagonal (fun i => (d i : ℂ))) * P * (((Q * Q) * (Q * Q)) * P) := by
        noncomm_ring
      rw [hreg, ← hPQQ4]
      noncomm_ring
    rw [r3]
  have hZGid : ((Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * Matrix.conjTranspose (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))).trace.re
      + (((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q)).trace.re = ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
    rw [hZGconj, hZ0conj, t1id, t2id]
    have hcplx : ((((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (P * P)).trace)
        + ((((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * (Q * Q)).trace)
        = ((((Matrix.diagonal (fun i => (d i : ℂ))) * (P * P) * (Q * Q)) * ((P * P) + (Q * Q))).trace) := by
      rw [← Matrix.trace_add, ← Matrix.mul_add]
    rw [← Complex.add_re, hcplx, h1PPQQ, mul_one, hPG, hQG]
  exact hZGid

-- First three tail bounds:  hs(E P Q) <= sqrt A (library fact_bounds),  hs(P D Q) <= sqrt B,
-- hs(Q P P E) <= sqrt A.
theorem lem_bnd1 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
  have hYle := (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble.fact_bounds G P Q d hP hQ hPG hQG hPQ hd).2.2
  have hB1 := SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble.fact_trB G P Q d hP hQ hPG hQG hPQ hd
  have hPDQle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
    have h := hs_self (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q)
    rw [hB1] at h
    exact hs_le_sqrt (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) (le_of_eq h)
  have hZGid := lem_sc2 G P Q d hP hQ hPG hQG hPQ hd
  have hZGle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
    have h1 := hs_self (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
    have h2 := hs_self ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q)
    have h3 : (0 : ℝ) ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q * Q) :=
      mul_self_nonneg _
    have h4 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
      nlinarith
    exact hs_le_sqrt (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) h4
  exact ⟨hYle, hPDQle, hZGle⟩

-- Remaining tail bounds:  hs(Q D P P E) <= sqrt B,  hs(Q F P P E) <= sqrt A + sqrt B,
-- hs(Q P E) <= sqrt A.
theorem lem_bnd2 {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ)
    (hP : star P = P) (hQ : star Q = Q) (hPG : P * P = G) (hQG : Q * Q = 1 - G) (hPQ : P * Q = Q * P)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
  obtain ⟨hPs, hQs, hDs, hEs, hFs, hDE⟩ := lem_adj G P Q d hP hQ hd
  obtain ⟨hYle, hPDQle, hZGle⟩ := lem_bnd1 G P Q d hP hQ hPG hQG hPQ hd
  obtain ⟨cP, cQ, cF, cE⟩ := lem_contract G P Q d hP hQ hPG hQG hd
  have hYconj : Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) = Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
    simp only [Matrix.conjTranspose_mul]
    rw [hEs, hPs, hQs]
    noncomm_ring
  have hPDQconj : Matrix.conjTranspose (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) = Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P := by
    simp only [Matrix.conjTranspose_mul]
    rw [hPs, hDs, hQs]
    noncomm_ring
  have hZDle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
    have hfac : Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) * (P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
      noncomm_ring
    rw [hfac]
    have h1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) * (P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))) ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) :=
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_right (SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cP cE) (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P)
    have h2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P) = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q) := by
      rw [← hPDQconj]
      exact SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj (P * (Matrix.diagonal (fun i => (d i : ℂ))) * Q)
    exact le_trans h1 (le_trans (le_of_eq h2) hPDQle)
  have hZFle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
    have hsplit : Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
        = (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) + -(Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
      noncomm_ring
    rw [hsplit]
    have h1 := hs_add_le (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) (-(Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))))
    have h2 := hs_neg (Q * (Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
    rw [h2] at h1
    exact le_trans h1 (add_le_add hZGle hZDle)
  have hZPle : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) := by
    have h1 : Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) := hYconj.symm
    rw [h1]
    have h2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)) = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q) :=
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj ((Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) * P * Q)
    rw [h2]
    exact hYle
  exact ⟨hZDle, hZFle, hZPle⟩


-- The target: this is `have hX2` of prior_proof.lean (lines 515-554).
theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ) :
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
  intro hP hQ hPG hQG hPQ hd
  obtain ⟨hPs, hQs, hDs, hEs, hFs, hDE⟩ := lem_adj G P Q d hP hQ hd
  obtain ⟨hPQQ, hQPQ, hPQQ4, h1PPQQ, hU1, hU2⟩ := lem_comm G P Q d hPG hQG hPQ
  obtain ⟨cP, cQ, cF, cE⟩ := lem_contract G P Q d hP hQ hPG hQG hd
  obtain ⟨cU1k, cU2k⟩ := lem_pow G P Q d hP hQ hPG hQG hPQ hd
  obtain ⟨hYle, hPDQle, hZGle⟩ := lem_bnd1 G P Q d hP hQ hPG hQG hPQ hd
  obtain ⟨hZDle, hZFle, hZPle⟩ := lem_bnd2 G P Q d hP hQ hPG hQG hPQ hd
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · have hpeel : Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) = Q * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))) := by
        rw [hk, hm, pow_zero, pow_zero]
        simp only [mul_one]
      rw [hpeel]
      exact le_trans hZPle (le_add_of_nonneg_right (Real.sqrt_nonneg ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)))
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
      have hpeel : Q * (P * (1 - G) * P) ^ (k' + 1) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
          = (Q * (P * (1 - G) * P) ^ k' * P * Q) * (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
        rw [hm, pow_succ, pow_zero, mul_one, hU1]
        generalize (P * (Q * Q) * P) ^ k' = X
        noncomm_ring
      rw [hpeel]
      have hc1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k') := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ (cU1k k')
      have hc2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k' * P) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc1 cP
      have hc : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k' * P * Q) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc2 cQ
      have h1 := SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hc (Q * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
      exact le_trans h1 (le_trans hZGle (le_add_of_nonneg_right (Real.sqrt_nonneg ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re))))
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
    have hpeel : Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ (m' + 1) * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))
        = (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m' * P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * Q) * (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) := by
      rw [pow_succ, hU2]
      generalize (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (Q * Q) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m' = Y
      generalize (P * (1 - G) * P) ^ k = X
      noncomm_ring
    rw [hpeel]
    have hc1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul cQ (cU1k k)
    have hc2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m') := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc1 (cU2k m')
    have hc3 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m' * P) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc2 cP
    have hc4 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m' * P * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc3 cF
    have hc : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m' * P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * Q) := SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_mul hc4 cQ
    have h1 := SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hc (Q * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))))
    exact le_trans h1 hZFle


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2
