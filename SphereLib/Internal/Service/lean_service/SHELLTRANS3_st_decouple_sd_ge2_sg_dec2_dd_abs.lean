import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs

theorem da_cross :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (x y : ι → ℝ),
      star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, x i * y i = 0) →
      Real.sqrt (∑ i, ∑ j, ‖(S * Matrix.diagonal (fun i => (x i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (y i : ℂ)) * S) i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re) ∧
        Real.sqrt (∑ i, ∑ j, ‖(S' * Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * S') i j‖ ^ 2) ≤ Real.sqrt ((Matrix.diagonal (fun i => (x i : ℂ)) * G * Matrix.diagonal (fun i => (y i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_cross.main <;> assumption)

theorem da_assemble :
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
  ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs_da_assemble.main <;> assumption)

theorem main :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (k n : ℕ) (d : Fin k → ι → ℝ) (η Λ : ℝ),
star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
(∀ a i, 0 ≤ d a i ∧ d a i ≤ 1) → (∀ a b i, a ≠ b → d a i * d b i = 0) → 2 ≤ n → 0 ≤ η → 0 ≤ Λ →
(∀ a b, a ≠ b → (Matrix.diagonal (fun i => (d a i : ℂ)) * G * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re ≤ η ^ 2) →
(∀ a, (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re ≤ Λ ^ 2) →
|((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
    - ∑ a, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re|
  ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ :=
  da_assemble da_cross


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs
