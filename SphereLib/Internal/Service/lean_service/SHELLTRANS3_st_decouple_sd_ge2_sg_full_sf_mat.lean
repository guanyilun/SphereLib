import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_roots
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble
import SphereLib.Internal.Service.lean_service.MASKTN_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat

theorem sm_roots :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ), G.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      ∃ P Q : Matrix ι ι ℂ, star P = P ∧ star Q = Q ∧ P * P = G ∧ Q * Q = 1 - G ∧ P * Q = Q * P := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_roots.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_roots.main <;> assumption)

theorem sm_t3 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_t3.main <;> assumption)

theorem t1_x1 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x1.main <;> assumption)

theorem t1_x2 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_x2.main <;> assumption)

theorem t1_assemble :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Service.lean_service.MASKTN_whole.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
|((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
  |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_t1_assemble.main <;> assumption)

theorem sm_t1 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
        |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
  t1_assemble t1_x1 t1_x2

theorem sm_assemble :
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
    (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_assemble.main <;> assumption)

theorem main :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
(∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
|(((1 - G) * G) ^ n).trace.re -
    (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
  ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
    (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
  sm_assemble sm_roots sm_t3 sm_t1


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat
