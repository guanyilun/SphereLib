import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs

/-- The length of the tangential gradient of `f` at `x`. -/
noncomputable def c2Gs (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) ⬝ᵥ (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_maskDefs
