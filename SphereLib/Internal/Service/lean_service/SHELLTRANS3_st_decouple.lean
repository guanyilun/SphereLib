import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs

/-! node SHELLTRANS3_st_decouple assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple

theorem sd1_top :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P →
        |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
          ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top.main <;> assumption)

theorem sd1_assemble :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P →
        |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
          ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) →
    ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L 1 (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.main <;> assumption)

theorem sd_one :
    ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L 1 (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) :=
  sd1_assemble sd1_top

theorem sd_ge2 : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2.main | (apply SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2.main <;> assumption)

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  intro Ω P n hΩ hP hcb hn
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact sd_one Ω P hΩ hP hcb
  · exact sd_ge2 Ω P n hΩ hP hcb h


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple
