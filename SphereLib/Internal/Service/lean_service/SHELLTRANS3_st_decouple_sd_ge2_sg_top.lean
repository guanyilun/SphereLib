import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_top_two
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_assemble
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_top assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top

theorem st_top_two :
    ∀ (L k : ℕ), k < SphereLib.Slepian.shellCount L → ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k → k + 2 = SphereLib.Slepian.shellCount L ∨ k + 1 = SphereLib.Slepian.shellCount L := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_top_two.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_top_two.main <;> assumption)

theorem st_beyond :
    ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), SphereLib.Slepian.shellCount L ≤ k → kap Ω L j k = 0 := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_beyond.main <;> assumption)

theorem st_radial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial.main <;> assumption)

theorem st_assemble :
    (∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
      (2 : ℝ) ^ k ≤ ((L : ℝ) + 1) / 4 → |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    (∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k → kap Ω L j k ≤ 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1)) →
    (∀ (L k : ℕ), k < SphereLib.Slepian.shellCount L → ((L : ℝ) + 1) / 4 < (2 : ℝ) ^ k → k + 2 = SphereLib.Slepian.shellCount L ∨ k + 1 = SphereLib.Slepian.shellCount L) →
    (∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), SphereLib.Slepian.shellCount L ≤ k → kap Ω L j k = 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |kap Ω L j (SphereLib.Slepian.shellCount L - 2) + kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_assemble.main <;> assumption)

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k :=
  st_assemble SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.couple_kap SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.kap_nonpos_of_le SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.shellmass_kap_abs st_top_two st_beyond st_radial


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top
