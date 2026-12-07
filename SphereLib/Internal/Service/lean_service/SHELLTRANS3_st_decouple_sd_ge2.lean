import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget3
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_glue3
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! node SHELLTRANS3_st_decouple_sd_ge2 assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2

theorem sg_top :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_top.main <;> assumption)

theorem sg_dec2 :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
            - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
          ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2.main <;> assumption)

theorem sg_full :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
        |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_full.main <;> assumption)

theorem sg_blocks2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_blocks2.main <;> assumption)

theorem sg_budget3 :
    ∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P → 2 ≤ n →
        Filter.Tendsto (fun L : ℕ => C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
            * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
            / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget3.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget3.main <;> assumption)

theorem sg_budget2 :
    ∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P →
        Filter.Tendsto (fun L : ℕ => C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
            / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget2.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget2.main <;> assumption)

theorem sg_glue3 :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
            - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
          ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
        |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
          ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) →
    (∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P → 2 ≤ n →
        Filter.Tendsto (fun L : ℕ => C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
            * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
            / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0)) →
    (∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P →
        Filter.Tendsto (fun L : ℕ => C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
            / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0)) →
    ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_glue3.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_glue3.main <;> assumption)

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) :=
  sg_glue3 (sg_dec2 sg_top) (sg_full sg_top) sg_blocks2 sg_budget3 sg_budget2


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2
