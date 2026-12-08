import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs

/-- The tangential gradient length of `f` at a unit vector `x`. -/
noncomputable def prSg (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)

/-- The smoothed perimeter integral of the zero set of `f`, weighted by `χ`, at width `ε`. -/
noncomputable def prI (f χ : (Fin 3 → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
      prSg f (SphereLib.Slepian.toSphere θ φ) * χ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ

/-- The integral of `χ` along the loops `γ j`, `0 ≤ t ≤ len j`. -/
noncomputable def prL (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ) (χ : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ j, ∫ t in (0 : ℝ)..len j, χ (γ j t)


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
