import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-- The moment of the multiplier-weighted boundary operator: `tr((F G_{Ωᶜ} F G_Ω)^n)`, real part. -/
noncomputable def stMom (Ω : Set (ℝ × ℝ)) (L n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re

/-- Ramp half-width `b = ⌈(log₂ log L)²⌉`, at least 1. -/
noncomputable def stB (L : ℕ) : ℕ := max 1 ⌈(Real.logb 2 (Real.log L)) ^ 2⌉₊

/-- Block length `M = b²`. -/
noncomputable def stM (L : ℕ) : ℕ := stB L ^ 2

/-- Number of blocks `q = ⌈J / M⌉`. -/
noncomputable def stQ (L : ℕ) : ℕ := (SphereLib.Slepian.shellCount L + stM L - 1) / stM L

/-- The cumulative ramp `H_a(j)`: 0 for `j ≤ aM - b`, 1 for `j ≥ aM + b`, linear between; `H_0 = 1`, `H_a = 0` for
`a ≥ q`. -/
noncomputable def stH (L a j : ℕ) : ℝ :=
  if a = 0 then 1 else if stQ L ≤ a then 0 else
    max 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L)))

/-- The degree weight of block `a`: `Σ_j (H_a(j) - H_{a+1}(j)) shellWeight L j`. -/
noncomputable def stRamp (L a : ℕ) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l

/-- A retained block: it starts at shell index at least `4M` and its top shell width is at most `(L+1)/4`. -/
abbrev stRet (L a : ℕ) : Prop := 5 ≤ a ∧ (2 : ℝ) ^ ((a + 1) * stM L + stB L) ≤ ((L : ℝ) + 1) / 4


/-- The cell scale of retained block `a`: `δ = M · 2^{-(aM - b)}`. -/
noncomputable def tkDelta (L a : ℕ) : ℝ := (stM L : ℝ) / (2 : ℝ) ^ (a * stM L - stB L)

/-- The moment of the reference pair of half-cells at scale `δ` (the cell every boundary cell matches after a rotation). -/
noncomputable def tkMu (δ : ℝ) (L a n : ℕ) : ℝ :=
  ((SphereLib.Slepian.degreeMultiplier L (stRamp L a) *
      SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ (-1) (1 : Matrix (Fin 3) (Fin 3) ℝ)) L *
      SphereLib.Slepian.degreeMultiplier L (stRamp L a) *
      SphereLib.Slepian.regionGram (SphereLib.Slepian.rotCell δ 1 (1 : Matrix (Fin 3) (Fin 3) ℝ)) L) ^ n).trace.re


end SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
