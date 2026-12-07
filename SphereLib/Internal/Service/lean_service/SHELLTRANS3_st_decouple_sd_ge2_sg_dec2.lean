import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_lam
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_disj
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_assemble
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd
import SphereLib.Internal.Service.lean_service.RGRAM_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2

theorem dd_roots :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) → ∃ U : Matrix ι ι ℂ, star U = U ∧ U * U = A := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots.main <;> assumption)

theorem dd_abs :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (k n : ℕ) (d : Fin k → ι → ℝ) (η Λ : ℝ),
      star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
      (∀ a i, 0 ≤ d a i ∧ d a i ≤ 1) → (∀ a b i, a ≠ b → d a i * d b i = 0) → 2 ≤ n → 0 ≤ η → 0 ≤ Λ →
      (∀ a b, a ≠ b → (Matrix.diagonal (fun i => (d a i : ℂ)) * G * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re ≤ η ^ 2) →
      (∀ a, (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re ≤ Λ ^ 2) →
      |((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
          - ∑ a, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re|
        ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_abs.main <;> assumption)

theorem dd_eta :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta.main <;> assumption)

theorem dd_lam :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re ≤ C * P * ((L : ℝ) + 1) * (stM L : ℝ) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_lam.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_lam.main <;> assumption)

theorem dd_disj :
    ∀ (L a b l : ℕ), a ≠ b → stTrim L a l * stTrim L b l = 0 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_disj.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_disj.main <;> assumption)

theorem dd_unit :
    ∀ (L a l : ℕ), 0 ≤ stTrim L a l ∧ stTrim L a l ≤ 1 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_unit.main <;> assumption)

theorem dd_assemble :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) → ∃ U : Matrix ι ι ℂ, star U = U ∧ U * U = A) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (k n : ℕ) (d : Fin k → ι → ℝ) (η Λ : ℝ),
      star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
      (∀ a i, 0 ≤ d a i ∧ d a i ≤ 1) → (∀ a b i, a ≠ b → d a i * d b i = 0) → 2 ≤ n → 0 ≤ η → 0 ≤ Λ →
      (∀ a b, a ≠ b → (Matrix.diagonal (fun i => (d a i : ℂ)) * G * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re ≤ η ^ 2) →
      (∀ a, (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re ≤ Λ ^ 2) →
      |((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
          - ∑ a, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re|
        ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
      ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ, 0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re ≤ C * P * ((L : ℝ) + 1) * (stM L : ℝ)) →
    (∀ (L a b l : ℕ), a ≠ b → stTrim L a l * stTrim L b l = 0) →
    (∀ (L a l : ℕ), 0 ≤ stTrim L a l ∧ stTrim L a l ≤ 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
            - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
          ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_assemble.main <;> assumption)

theorem main :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
            - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
          ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ :=
  fun hk => dd_assemble dd_roots dd_abs SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_psd.main
    SphereLib.Internal.Service.lean_service.RGRAM_whole.gram_add_compl (dd_eta hk) dd_lam dd_disj dd_unit


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2
