import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.MASKTN_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3 of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3

-- Helper: Hilbert--Schmidt Cauchy--Schwarz sandwich bound, built on the staged
-- MASKTN_whole toolkit (hs, contract, hs_cs, hs_mul_left/right, hs_conj).
theorem hs_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (U V E : Matrix ι ι ℂ)
    (hU : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract U)
    (hV : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract V) :
    ‖((U * E) * (Matrix.conjTranspose E * V)).trace‖
      ≤ ((E * Matrix.conjTranspose E).trace).re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have h1 : ‖((U * E) * (Matrix.conjTranspose E * V)).trace‖
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (U * E)
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E * V) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_cs (U * E) (Matrix.conjTranspose E * V)
  have h2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (U * E)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hU E
  have h3 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E * V)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_right hV (Matrix.conjTranspose E)
  have h4 : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E)
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_conj E
  have hnn : (0 : ℝ) ≤ ((E * Matrix.conjTranspose E).trace).re := by
    have h := SphereLib.Internal.Service.lean_service.MASKTN_whole.trace_conj_nonneg
      (A := E) (C := 1) (Matrix.PosSemidef.one)
    rw [Matrix.mul_one] at h
    exact h
  have hsq : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E
      = ((E * Matrix.conjTranspose E).trace).re := by
    change Real.sqrt _ * Real.sqrt _ = _
    rw [Real.mul_self_sqrt hnn]
  have h3' : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E * V)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E := by
    rw [h4] at h3
    exact h3
  have hmul : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (U * E)
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Matrix.conjTranspose E * V)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E
        * SphereLib.Internal.Service.lean_service.MASKTN_whole.hs E :=
    mul_le_mul h2 h3'
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact le_trans h1 (le_trans hmul (le_of_eq hsq))

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ) :
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
|((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by
  intro hP hQ hPG hQG hPQ hd
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  -- adjoint identities
  have hPs : Matrix.conjTranspose P = P :=
    (Matrix.star_eq_conjTranspose P).symm.trans hP
  have hQs : Matrix.conjTranspose Q = Q :=
    (Matrix.star_eq_conjTranspose Q).symm.trans hQ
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
  have hGs : Matrix.conjTranspose G = G := by
    rw [← hPG, Matrix.conjTranspose_mul, hPs]
  -- G and 1 - G are PSD
  have pG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd G := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rw [hPs, hPG] at h
    exact h
  have pQG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - G) := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rw [hQs, hQG] at h
    exact h
  have pGG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (G * G) := by
    have h := Matrix.posSemidef_self_mul_conjTranspose G
    rw [hGs] at h
    exact h
  -- contract (P * (1 - G) * P)
  have pH1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (P * (1 - G) * P) := by
    have h := Matrix.PosSemidef.mul_mul_conjTranspose_same (A := 1 - G) pQG (B := P)
    rw [hPs] at h
    exact h
  have h1H1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - P * (1 - G) * P) := by
    have he : 1 - P * (1 - G) * P = (1 - G) + G * G := by
      rw [← hPG]
      noncomm_ring
    rw [he]
    exact Matrix.PosSemidef.add pQG pGG
  have cH1 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract (P * (1 - G) * P) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_psd pH1 h1H1
  have cU : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract ((P * (1 - G) * P) ^ k) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cH1 k
  -- diagonal bookkeeping for D and F = 1 - D
  have hFF : 1 - (1 - Matrix.diagonal (fun i => (d i : ℂ)))
          * (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal
          (fun i => (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))) := by
    have hF : (1 : Matrix ι ι ℂ) - Matrix.diagonal (fun i => (d i : ℂ))
        = Matrix.diagonal (fun i => (1 : ℂ) - (d i : ℂ)) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [hF, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  have pent : ∀ i : ι, (0 : ℂ) ≤ (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ)) := by
    intro i
    have h2 : (0 : ℝ) ≤ 1 - (1 - d i) * (1 - d i) := by nlinarith [hd i]
    have hk : (1 : ℂ) - ((1 : ℂ) - (d i : ℂ)) * (1 - (d i : ℂ))
        = ((((1 - (1 - d i) * (1 - d i)) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hk]
    exact RCLike.ofReal_nonneg.mpr h2
  have pFF : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      (1 - (1 - Matrix.diagonal (fun i => (d i : ℂ)))
        * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) := by
    rw [hFF]
    exact Matrix.PosSemidef.diagonal pent
  have pFGF : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      ((1 - Matrix.diagonal (fun i => (d i : ℂ))) * G
        * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) := by
    have h := Matrix.PosSemidef.mul_mul_conjTranspose_same (A := G) pG
      (B := 1 - Matrix.diagonal (fun i => (d i : ℂ)))
    rw [hFs] at h
    exact h
  have pC : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      ((1 - (1 - Matrix.diagonal (fun i => (d i : ℂ)))
          * (1 - Matrix.diagonal (fun i => (d i : ℂ))))
        + (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G
          * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) :=
    Matrix.PosSemidef.add pFF pFGF
  -- contract (P * F * (1 - G) * F * P)
  have pH2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
    have h := Matrix.PosSemidef.mul_mul_conjTranspose_same (A := 1 - G) pQG
      (B := P * (1 - Matrix.diagonal (fun i => (d i : ℂ))))
    have he : (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
          * Matrix.conjTranspose (P * (1 - Matrix.diagonal (fun i => (d i : ℂ)))))
        = P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
          * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P := by
      rw [Matrix.conjTranspose_mul, hFs, hPs]
      noncomm_ring
    rw [← he]
    exact h
  have pPC : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      (P * ((1 - (1 - Matrix.diagonal (fun i => (d i : ℂ)))
              * (1 - Matrix.diagonal (fun i => (d i : ℂ))))
            + (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G
              * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) * P) := by
    have h := Matrix.PosSemidef.mul_mul_conjTranspose_same (A := (1 -
        (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - Matrix.diagonal (fun i => (d i : ℂ))))
        + (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G
          * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) pC (B := P)
    rw [hPs] at h
    exact h
  have p1H2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd
      (1 - P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) := by
    have heq2 : 1 - P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
          * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P
        = (1 - G) + P * ((1 - (1 - Matrix.diagonal (fun i => (d i : ℂ)))
              * (1 - Matrix.diagonal (fun i => (d i : ℂ))))
            + (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G
              * (1 - Matrix.diagonal (fun i => (d i : ℂ)))) * P := by
      rw [← hPG]
      noncomm_ring
    rw [heq2]
    exact Matrix.PosSemidef.add pQG pPC
  have cH2 : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract
      (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_psd pH2 p1H2
  have cV : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract
      ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m) :=
    SphereLib.Internal.Service.lean_service.MASKTN_whole.contract_pow cH2 m
  -- E = P * D * Q and E * E^H = P * D * (1 - G) * D * P
  have hEadj : Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
      = Q * Matrix.diagonal (fun i => (d i : ℂ)) * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs, hDs, hQs,
      Matrix.mul_assoc]
  have hEE : (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
        * Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
      = P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d i : ℂ)) * P := by
    rw [hEadj, ← hQG]
    noncomm_ring
  have htr : (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d i : ℂ)) * P).trace
      = (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace := by
    have hsx : P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d i : ℂ)) * P
        = P * (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
            * Matrix.diagonal (fun i => (d i : ℂ))) * P := by
      noncomm_ring
    rw [hsx, Matrix.trace_mul_cycle, hPG, Matrix.trace_mul_comm]
  -- split the product and apply the HS sandwich bound
  have hsplit : (P * (1 - G) * P) ^ k
        * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
          * Matrix.diagonal (fun i => (d i : ℂ)) * P)
        * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
          * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m
      = ((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q))
        * (Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
          * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
            * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m) := by
    rw [← hEE]
    noncomm_ring
  have hsw : ‖(((P * (1 - G) * P) ^ k
          * (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q))
        * (Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
          * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
            * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m)).trace‖
      ≤ ((P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
        * Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)).trace.re :=
    hs_sandwich ((P * (1 - G) * P) ^ k)
      ((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
        * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m)
      (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q) cU cV
  have h3 : ((P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
        * Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)).trace.re
      = (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G)
        * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by
    rw [hEE, htr]
  rw [hsplit]
  have hre : |(((P * (1 - G) * P) ^ k
          * (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q))
        * (Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
          * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
            * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m)).trace.re|
      ≤ ‖(((P * (1 - G) * P) ^ k
          * (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q))
        * (Matrix.conjTranspose (P * Matrix.diagonal (fun i => (d i : ℂ)) * Q)
          * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G)
            * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m)).trace‖ :=
    Complex.abs_re_le_norm _
  exact le_trans hre (le_trans hsw (le_of_eq h3))


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3
