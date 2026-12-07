import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.MASKTN_whole
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble

-- Helper: the real part of the trace of an adjoint equals that of the original.
theorem re_conj {ι : Type} [Fintype ι] (W : Matrix ι ι ℂ) :
    (Matrix.conjTranspose W).trace.re = W.trace.re := by
  rw [Matrix.trace_conjTranspose]
  exact RCLike.conj_re (Matrix.trace W)

-- Helper: congruence of re-trace along a matrix equality.
theorem re_trace_congr {ι : Type} [Fintype ι] {W V : Matrix ι ι ℂ} (h : W = V) :
    W.trace.re = V.trace.re :=
  congrArg (fun M : Matrix ι ι ℂ => (Matrix.trace M).re) h

-- Helper: adjoint swaps the two side factors of a product of powers.
theorem conj_prod_re {ι : Type} [Fintype ι] [DecidableEq ι] (H1 H2 Y X : Matrix ι ι ℂ)
    (j m : ℕ) (hH1 : Matrix.conjTranspose H1 = H1) (hH2 : Matrix.conjTranspose H2 = H2)
    (hY : Matrix.conjTranspose Y = X) :
    (H1 ^ j * Y * H2 ^ m).trace.re = (H2 ^ m * X * H1 ^ j).trace.re := by
  have e : Matrix.conjTranspose (H1 ^ j * Y * H2 ^ m) = H2 ^ m * X * H1 ^ j := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hH1, hH2, hY]
    noncomm_ring
  calc (H1 ^ j * Y * H2 ^ m).trace.re
      = (Matrix.conjTranspose (H1 ^ j * Y * H2 ^ m)).trace.re := (re_conj _).symm
    _ = (H2 ^ m * X * H1 ^ j).trace.re := re_trace_congr e

-- Helper: triangle inequality for a sum and a difference.
theorem abs_add_sub_le {a b c : ℝ} : |a + b - c| ≤ |a| + |b| + |c| := by
  rw [sub_eq_add_neg (a + b) c]
  have h := abs_add_le (a + b) (-c)
  rw [abs_neg] at h
  exact le_trans h (add_le_add_left (abs_add_le a b) _)

theorem main :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ), G.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      ∃ P Q : Matrix ι ι ℂ, star P = P ∧ star Q = Q ∧ P * P = G ∧ Q * Q = 1 - G ∧ P * Q = Q * P) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
        |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
(∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
|(((1 - G) * G) ^ n).trace.re -
    (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
  ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
    (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by
  intro hroots hsm3 hsm1 ι fint deq G d n hherm hgpos hgcpos hd hn1
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  obtain ⟨P, Q, hP, hQ, hPG, hQG, hPQ⟩ := hroots G hherm hgpos hgcpos
  -- adjoint identities
  have hPs : Matrix.conjTranspose P = P := (Matrix.star_eq_conjTranspose P).symm.trans hP
  have hQs : Matrix.conjTranspose Q = Q := (Matrix.star_eq_conjTranspose Q).symm.trans hQ
  have hDs : Matrix.conjTranspose (Matrix.diagonal (fun i => (d i : ℂ)))
      = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    change star ((d i : ℝ) : ℂ) = ((d i : ℝ) : ℂ)
    exact Complex.conj_ofReal (d i)
  have hFs0 : Matrix.conjTranspose (1 - Matrix.diagonal (fun i => (d i : ℂ)))
      = 1 - Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
  have hGs : Matrix.conjTranspose G = G := by
    rw [← hPG, Matrix.conjTranspose_mul, hPs]
  have h1Gs : Matrix.conjTranspose (1 - G) = 1 - G := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hGs]
  have hPQs : Matrix.conjTranspose (P * Q) = P * Q := by
    rw [Matrix.conjTranspose_mul, hQs, hPs, hPQ]
  have hPQ2 : (P * Q) * (P * Q) = G * (1 - G) := by
    have e1 : (P * Q) * (P * Q) = P * (Q * P) * Q := by noncomm_ring
    calc (P * Q) * (P * Q) = P * (Q * P) * Q := e1
      _ = P * (P * Q) * Q := by rw [hPQ]
      _ = G * (1 - G) := by rw [← hQG, ← hPG]; noncomm_ring
  -- abbreviations for the recurring goal subterms
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (d i : ℂ)) with hDdef
  set F : Matrix ι ι ℂ := 1 - D with hFdef
  -- positive semidefiniteness
  have pG : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd G := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [hPs, hPG] at h
    exact h
  have p1G : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (1 - G) := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rw [hQs, hQG] at h
    exact h
  have pD : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd D := by
    rw [hDdef]
    exact Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).2 (hd i).1)
  have pDGD : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (D * (1 - G) * D) := by
    have h := Matrix.PosSemidef.mul_mul_conjTranspose_same (A := 1 - G) p1G D
    rw [hDs] at h
    exact h
  have pGGc : SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd (G * (1 - G)) := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (P * Q)
    rw [hPQs, hPQ2] at h
    exact h
  -- nonnegativity of the two trace scalars
  have hA0 : (0 : ℝ) ≤ (D * G * (1 - G)).trace.re := by
    have h := SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble.sd_tr_mul_nonneg
      (m := ι) (A := D) (B := G * (1 - G)) pD pGGc
    rw [← mul_assoc] at h
    exact h
  have hB0 : (0 : ℝ) ≤ (D * (1 - G) * D * G).trace.re :=
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble.sd_tr_mul_nonneg
      (m := ι) (A := D * (1 - G) * D) (B := G) pDGD pG
  -- adjoints of the derived factors
  have hH1s : Matrix.conjTranspose (P * (1 - G) * P) = P * (1 - G) * P := by
    simp only [Matrix.conjTranspose_mul, hPs, h1Gs]
    noncomm_ring
  have hH2s : Matrix.conjTranspose (P * F * (1 - G) * F * P) = P * F * (1 - G) * F * P := by
    have hFs : Matrix.conjTranspose F = F := by rw [hFdef, hDdef]; exact hFs0
    simp only [Matrix.conjTranspose_mul, hPs, hFs, h1Gs]
    noncomm_ring
  have hYX : Matrix.conjTranspose (P * (1 - G) * D * P) = P * D * (1 - G) * P := by
    simp only [Matrix.conjTranspose_mul, hPs, hDs, h1Gs]
    noncomm_ring
  -- moment identities
  have hI1 : (((1 - G) * G) ^ n).trace = ((P * (1 - G) * P) ^ n).trace := by
    have e1 : (1 - G) * G = G * (1 - G) := by noncomm_ring
    have e2 : G * (1 - G) = P * (P * (1 - G)) := by rw [← hPG, mul_assoc]
    rw [e1, e2]
    exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_tr_swap P (P * (1 - G)) n
  have hI2 : ((F * (1 - G) * F * G) ^ n).trace = ((P * F * (1 - G) * F * P) ^ n).trace := by
    rw [hFdef]
    exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_stmom_gen P G (1 - G) (1 - D) n hPG
  -- telescoping in real parts
  have htelr : ((P * (1 - G) * P) ^ n).trace.re - ((P * F * (1 - G) * F * P) ^ n).trace.re
      = (∑ j ∈ Finset.range n,
          (((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace).re := by
    rw [← Complex.sub_re]
    exact congrArg (fun z : ℂ => z.re)
      (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.th_tel
        (P * (1 - G) * P) (P * F * (1 - G) * F * P) n)
  -- difference of the two sandwich factors
  have hdelta : P * (1 - G) * P - P * F * (1 - G) * F * P
      = P * D * (1 - G) * P + P * (1 - G) * D * P - P * D * (1 - G) * D * P := by
    rw [hFdef]
    noncomm_ring
  -- per-term bound
  have hterm : ∀ j ∈ Finset.range n,
      |(((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
          * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
        ≤ 5 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re) := by
    intro j hj
    have h1j := hsm1 G P Q d j (n - 1 - j) hP hQ hPG hQG hPQ hd
    rw [← hDdef, ← hFdef] at h1j
    have h3j := hsm3 G P Q d j (n - 1 - j) hP hQ hPG hQG hPQ hd
    rw [← hDdef, ← hFdef] at h3j
    rw [hdelta]
    have hsplit : ((P * (1 - G) * P) ^ j
            * (P * D * (1 - G) * P + P * (1 - G) * D * P - P * D * (1 - G) * D * P)
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re
        = ((P * (1 - G) * P) ^ j * (P * D * (1 - G) * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re
          + ((P * (1 - G) * P) ^ j * (P * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re
          - ((P * (1 - G) * P) ^ j * (P * D * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re := by
      have key : ((P * (1 - G) * P) ^ j
            * (P * D * (1 - G) * P + P * (1 - G) * D * P - P * D * (1 - G) * D * P)
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j)))
          = ((P * (1 - G) * P) ^ j * (P * D * (1 - G) * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j)))
            + ((P * (1 - G) * P) ^ j * (P * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j)))
            - ((P * (1 - G) * P) ^ j * (P * D * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))) := by
        noncomm_ring
      rw [key]
      simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    rw [hsplit]
    have b1 : |((P * (1 - G) * P) ^ j * (P * D * (1 - G) * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
        ≤ 2 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re) := h1j.1
    have b3 : |((P * (1 - G) * P) ^ j * (P * D * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
        ≤ (D * (1 - G) * D * G).trace.re := h3j
    have b2 : |((P * (1 - G) * P) ^ j * (P * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
        ≤ 2 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re) := by
      have e := conj_prod_re (P * (1 - G) * P) (P * F * (1 - G) * F * P)
        (P * (1 - G) * D * P) (P * D * (1 - G) * P) j (n - 1 - j) hH1s hH2s hYX
      rw [e]
      exact h1j.2
    have htri : |((P * (1 - G) * P) ^ j * (P * D * (1 - G) * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re
          + ((P * (1 - G) * P) ^ j * (P * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re
          - ((P * (1 - G) * P) ^ j * (P * D * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
        ≤ |((P * (1 - G) * P) ^ j * (P * D * (1 - G) * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
          + |((P * (1 - G) * P) ^ j * (P * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
          + |((P * (1 - G) * P) ^ j * (P * D * (1 - G) * D * P) * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re| :=
      abs_add_sub_le
    exact le_trans htri (by linarith [b1, b2, b3, hA0, hB0])
  -- assemble the sum
  rw [hI1, hI2, htelr]
  have hre : ((∑ j ∈ Finset.range n,
        (((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
          * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace)).re
      = ∑ j ∈ Finset.range n,
          (((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re :=
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.re_sum _ _
  rw [hre]
  have habs : |∑ j ∈ Finset.range n,
        (((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
          * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
      ≤ ∑ j ∈ Finset.range n,
          |(((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re| :=
    Finset.abs_sum_le_sum_abs _ _
  have hconst : (∑ j ∈ Finset.range n,
        (5 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re)))
      = (n : ℝ) * (5 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc |∑ j ∈ Finset.range n,
        (((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
          * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re|
      ≤ ∑ j ∈ Finset.range n,
          |(((P * (1 - G) * P) ^ j * (P * (1 - G) * P - P * F * (1 - G) * F * P))
            * ((P * F * (1 - G) * F * P) ^ (n - 1 - j))).trace.re| := habs
    _ ≤ ∑ j ∈ Finset.range n,
          (5 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re)) :=
        Finset.sum_le_sum (fun j hj => hterm j hj)
    _ = (n : ℝ) * (5 * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re)) := hconst
    _ = 5 * (n : ℝ) * ((D * G * (1 - G)).trace.re + (D * (1 - G) * D * G).trace.re) := by ring


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble
