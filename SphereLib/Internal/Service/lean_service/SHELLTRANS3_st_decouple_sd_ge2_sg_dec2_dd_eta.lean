import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_geom
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta

theorem de_pair :
    ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k →
      (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re = - kap Ω L j k := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair.main <;> assumption)

theorem de_expand :
    ∀ (Ω : Set (ℝ × ℝ)) (L a b : ℕ),
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re =
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) * ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
            (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand.main <;> assumption)

theorem de_gap :
    ∀ (L a b j k : ℕ), a < b → a * stM L + stB L ≤ j → j ≤ (a + 1) * stM L - stB L →
      b * stM L + stB L ≤ k → j + 2 * stB L ≤ k := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_gap.main <;> assumption)

theorem de_geom :
    ∀ (L a b : ℕ), a < b →
      ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)
        ≤ 4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_geom.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_geom.main <;> assumption)

theorem de_assemble :
    (∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k →
      (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re = - kap Ω L j k) →
    (∀ (Ω : Set (ℝ × ℝ)) (L a b : ℕ),
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re =
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) * ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
            (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re) →
    (∀ (L a b j k : ℕ), a < b → a * stM L + stB L ≤ j → j ≤ (a + 1) * stM L - stB L →
      b * stM L + stB L ≤ k → j + 2 * stB L ≤ k) →
    (∀ (L a b : ℕ), a < b →
      ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * ((2 : ℝ) ^ j / 2 ^ k)
        ≤ 4 * (((2 : ℝ) ^ stB L)⁻¹) ^ 2) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_assemble.main <;> assumption)

theorem main :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2 :=
  de_assemble de_pair de_expand de_gap de_geom


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta
