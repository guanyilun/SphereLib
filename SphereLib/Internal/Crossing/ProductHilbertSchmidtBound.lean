import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound
open Matrix

/-! node MULTHS assembled -/

namespace SphereLib.Internal.Crossing.ProductHilbertSchmidtBound

theorem whole : ∀ (I O : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ), MeasurableSet I → MeasurableSet O →
  let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
  (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace =
    ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          K (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 * Real.sin θ * Real.sin θ' : ℝ) : ℂ) := SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound.main

theorem main : ∀ (I O : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ), MeasurableSet I → MeasurableSet O →
  let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
  (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace =
    ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          K (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 * Real.sin θ * Real.sin θ' : ℝ) : ℂ) := whole


end SphereLib.Internal.Crossing.ProductHilbertSchmidtBound
