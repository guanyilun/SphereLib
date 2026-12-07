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

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross

-- SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross: cross-block Frobenius bound.
-- Strategy (blueprint hint): Dx*Dy = 0 from x*y = 0, so Dx*(1-G)*Dy = -(Dx*G*Dy); S and S' are
-- contractions (S^2 = G, S'^2 = 1-G, both Hermitian), so sandwiching by S or S' does not increase
-- the Hilbert-Schmidt norm (MASKTN_whole.hs_mul_left); finally entrywise
-- sum_ij x_i^2 y_j^2 |G_ij|^2 <= sum_ij x_i y_j |G_ij|^2 = re tr(Dx G Dy G).

abbrev da_sdM {m : Type} [Fintype m] (A : Matrix m m ℂ) : Prop :=
  SphereLib.Internal.Service.lean_service.MASKTN_whole.mpsd A

theorem da_norm_ofReal (r : ℝ) : ‖((r : ℝ) : ℂ)‖ = |r| := RCLike.norm_ofReal (K := ℂ) r

theorem da_herm_swap {m : Type} (G : Matrix m m ℂ) (hG : G ᴴ = G) (i j : m) :
    G j i = star (G i j) := by
  have e : G i j = star (G j i) := by
    have h := congrArg (fun A : Matrix m m ℂ => A i j) hG
    simp only [Matrix.conjTranspose_apply] at h
    exact h.symm
  rw [e, star_star]

theorem da_diag_zero {m : Type} [Fintype m] [DecidableEq m] (d e : m → ℝ)
    (h : ∀ i, d i * e i = 0) :
    Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (e i : ℂ)) = 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h2 : (fun i => (d i : ℂ) * (e i : ℂ)) = (fun _ => (0 : ℂ)) := by
    funext i
    rw [← Complex.ofReal_mul, h i, Complex.ofReal_zero]
  rw [h2, Matrix.diagonal_zero]

theorem da_contract_of {m : Type} [Fintype m] [DecidableEq m] (S S' G : Matrix m m ℂ)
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
  have a1 : da_sdM (S' * S' ᴴ) := Matrix.posSemidef_self_mul_conjTranspose S'
  have a2 : da_sdM (S ᴴ * S) := Matrix.posSemidef_conjTranspose_mul_self S
  constructor
  · constructor
    · rw [h1]; exact a1
    · rw [h2]; exact a1
  · constructor
    · rw [h3]; exact a2
    · rw [h4]; exact a2

theorem da_entry {m : Type} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) (x y : m → ℝ)
    (i j : m) :
    (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j
      = (x i : ℂ) * G i j * (y j : ℂ) := by
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem da_entry_sq {m : Type} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) (x y : m → ℝ)
    (i j : m) :
    ‖(Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j‖ ^ 2
      = (x i) ^ 2 * ‖G i j‖ ^ 2 * (y j) ^ 2 := by
  rw [da_entry G x y i j]
  have n1 : ‖(x i : ℂ) * G i j * (y j : ℂ)‖ = |x i| * ‖G i j‖ * |y j| := by
    rw [Complex.norm_mul, Complex.norm_mul, da_norm_ofReal, da_norm_ofReal]
  rw [n1, mul_pow, mul_pow, sq_abs, sq_abs]

theorem da_frob_sq {m : Type} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) (x y : m → ℝ) :
    (∑ i : m, ∑ j : m,
        ‖(Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j‖ ^ 2)
      = ∑ i : m, ∑ j : m, (x i) ^ 2 * ‖G i j‖ ^ 2 * (y j) ^ 2 :=
  Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => da_entry_sq G x y i j))

theorem da_trace_key {m : Type} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) (x y : m → ℝ)
    (hG : G ᴴ = G) :
    ((Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * G).trace.re)
      = ∑ i : m, ∑ j : m, x i * y j * ‖G i j‖ ^ 2 := by
  have hterm : ∀ i j : m,
      (x i : ℂ) * G i j * (y j : ℂ) * G j i = (((x i * y j * ‖G i j‖ ^ 2 : ℝ)) : ℂ) := by
    intro i j
    rw [da_herm_swap G hG i j]
    have hz : G i j * star (G i j) = (((‖G i j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mul_comm, SphereLib.Internal.Service.lean_service.MASKTN_whole.star_mul_self]
    calc (x i : ℂ) * G i j * (y j : ℂ) * star (G i j)
        = (x i : ℂ) * (y j : ℂ) * (G i j * star (G i j)) := by ring
      _ = (x i : ℂ) * (y j : ℂ) * (((‖G i j‖ ^ 2 : ℝ)) : ℂ) := by rw [hz]
      _ = (((x i * y j * ‖G i j‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  have h1 : ∀ i : m,
      (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * G) i i
        = ∑ j : m, ((x i * y j * ‖G i j‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    calc (Matrix.diagonal (fun t => (x t : ℂ)) * G
          * Matrix.diagonal (fun t => (y t : ℂ)) * G) i i
        = ∑ j : m,
            (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j
              * G j i := by rw [Matrix.mul_apply]
      _ = ∑ j : m, ((x i : ℂ) * G i j * (y j : ℂ)) * G j i := by
          simp only [da_entry G x y]
      _ = ∑ j : m, ((x i * y j * ‖G i j‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl (fun j _ => hterm i j)
  have hexp :
      (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * G).trace
        = ∑ i : m, ∑ j : m, ((x i * y j * ‖G i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, h1]
  rw [hexp]
  simp only [Complex.re_sum, Complex.ofReal_re]

theorem da_key_bound {m : Type} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) (x y : m → ℝ)
    (hG : G ᴴ = G) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i : m, ∑ j : m,
        ‖(Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j‖ ^ 2)
      ≤ ((Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * G).trace.re) := by
  rw [da_frob_sq G x y, da_trace_key G x y hG]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h3 : x i * y j ≤ 1 := by
    simpa using mul_le_mul (hx i).2 (hy j).2 (hy j).1 (zero_le_one)
  have h2 : 0 ≤ x i * y j := mul_nonneg (hx i).1 (hy j).1
  have h4 : (x i * y j) ^ 2 ≤ x i * y j := by
    have e : (x i * y j) ^ 2 = (x i * y j) * (x i * y j) := by ring
    have mm : (x i * y j) * (x i * y j) ≤ x i * y j := mul_le_of_le_one_right h2 h3
    rw [e]
    exact mm
  have h6 : (x i * y j) ^ 2 - x i * y j ≤ 0 := by linarith
  have h7 : 0 ≤ ‖G i j‖ ^ 2 := sq_nonneg _
  have h8 : (x i * y j) ^ 2 * ‖G i j‖ ^ 2 ≤ x i * y j * ‖G i j‖ ^ 2 := by
    have e2 : (x i * y j) ^ 2 * ‖G i j‖ ^ 2 - x i * y j * ‖G i j‖ ^ 2
        = ((x i * y j) ^ 2 - x i * y j) * ‖G i j‖ ^ 2 := by ring
    nlinarith [e2, h6, h7]
  have h9 : (x i) ^ 2 * ‖G i j‖ ^ 2 * (y j) ^ 2 = (x i * y j) ^ 2 * ‖G i j‖ ^ 2 := by ring
  rw [h9]
  exact h8

theorem da_neg_id {m : Type} [Fintype m] [DecidableEq m] (S G : Matrix m m ℂ) (x y : m → ℝ)
    (hxy : ∀ i, x i * y i = 0) :
    S * Matrix.diagonal (fun t => (x t : ℂ)) * (1 - G) * Matrix.diagonal (fun t => (y t : ℂ)) * S
      = -(S * Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * S) := by
  have hd : Matrix.diagonal (fun t => (x t : ℂ)) * Matrix.diagonal (fun t => (y t : ℂ)) = 0 :=
    da_diag_zero x y hxy
  have h2 : Matrix.diagonal (fun t => (x t : ℂ)) * (1 - G) * Matrix.diagonal (fun t => (y t : ℂ))
      = -(Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hd, zero_sub]
  calc S * Matrix.diagonal (fun t => (x t : ℂ)) * (1 - G) * Matrix.diagonal (fun t => (y t : ℂ)) * S
      = S * (Matrix.diagonal (fun t => (x t : ℂ)) * (1 - G)
          * Matrix.diagonal (fun t => (y t : ℂ))) * S := by noncomm_ring
    _ = S * (-(Matrix.diagonal (fun t => (x t : ℂ)) * G
          * Matrix.diagonal (fun t => (y t : ℂ)))) * S := by rw [h2]
    _ = -(S * Matrix.diagonal (fun t => (x t : ℂ)) * G
          * Matrix.diagonal (fun t => (y t : ℂ)) * S) := by noncomm_ring

theorem da_hs_sandwich {m : Type} [Fintype m] [DecidableEq m] (U M : Matrix m m ℂ)
    (hc : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract U) :
    SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (U * M * U)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs M := by
  have hass : U * M * U = U * (M * U) := by rw [mul_assoc]
  rw [hass]
  exact le_trans (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_left hc (M * U))
    (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_mul_right hc M)

theorem da_side {m : Type} [Fintype m] [DecidableEq m] (G U : Matrix m m ℂ) (x y : m → ℝ)
    (hG : G ᴴ = G) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hUC : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract U) :
    Real.sqrt (∑ i : m, ∑ j : m,
        ‖(U * Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * U) i j‖ ^ 2)
      ≤ Real.sqrt ((Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * G).trace.re) := by
  have hass : U * Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * U
      = U * (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) * U := by
    noncomm_ring
  have hsand : SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
        (U * (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) * U)
      ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
        (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) :=
    da_hs_sandwich U
      (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) hUC
  have hkb := da_key_bound G x y hG hx hy
  calc Real.sqrt (∑ i : m, ∑ j : m,
          ‖(U * Matrix.diagonal (fun t => (x t : ℂ)) * G
              * Matrix.diagonal (fun t => (y t : ℂ)) * U) i j‖ ^ 2)
      = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
          (U * Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ)) * U) :=
        (SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_entries _).symm
    _ = SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
          (U * (Matrix.diagonal (fun t => (x t : ℂ)) * G
            * Matrix.diagonal (fun t => (y t : ℂ))) * U) :=
        congrArg (fun A : Matrix m m ℂ => SphereLib.Internal.Service.lean_service.MASKTN_whole.hs A) hass
    _ ≤ SphereLib.Internal.Service.lean_service.MASKTN_whole.hs
          (Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) := hsand
    _ = Real.sqrt (∑ i : m, ∑ j : m,
          ‖(Matrix.diagonal (fun t => (x t : ℂ)) * G * Matrix.diagonal (fun t => (y t : ℂ))) i j‖ ^ 2) :=
        SphereLib.Internal.Service.lean_service.MASKTN_whole.hs_entries _
    _ ≤ Real.sqrt ((Matrix.diagonal (fun t => (x t : ℂ)) * G
          * Matrix.diagonal (fun t => (y t : ℂ)) * G).trace.re) :=
        Real.sqrt_le_sqrt hkb

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (x y : ι → ℝ) :
star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
(∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, x i * y i = 0) →
Real.sqrt (∑ i, ∑ j, ‖(S * Matrix.diagonal (fun i => (x i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (y i : ℂ)) * S) i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re) ∧
  Real.sqrt (∑ i, ∑ j, ‖(S' * Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * S') i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re) := by
  intro hS hS' hSG hS'G hx hy hxy
  have hSe : S ᴴ = S := hS
  have hGh : G ᴴ = G := by
    rw [← hSG]
    have e : (S * S) ᴴ = S ᴴ * S ᴴ := Matrix.conjTranspose_mul S S
    rw [e, hSe]
  have hcs : SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S ∧
      SphereLib.Internal.Service.lean_service.MASKTN_whole.contract S' :=
    da_contract_of S S' G hS hSG hS' hS'G
  constructor
  · rw [da_neg_id S G x y hxy]
    have e2 : (∑ i, ∑ j, ‖(-(S * Matrix.diagonal (fun t => (x t : ℂ)) * G
        * Matrix.diagonal (fun t => (y t : ℂ)) * S)) i j‖ ^ 2)
        = (∑ i, ∑ j, ‖(S * Matrix.diagonal (fun t => (x t : ℂ)) * G
            * Matrix.diagonal (fun t => (y t : ℂ)) * S) i j‖ ^ 2) := by
      simp only [Matrix.neg_apply, norm_neg]
    rw [e2]
    exact da_side G S x y hGh hx hy hcs.1
  · exact da_side G S' x y hGh hx hy hcs.2


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross
