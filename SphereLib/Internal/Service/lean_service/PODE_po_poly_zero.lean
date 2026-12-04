import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.PODEDefs
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.PODEDefs

/-! leaf PODE_po_poly_zero of blueprint PODE -/

namespace SphereLib.Internal.Service.lean_service.PODE_po_poly_zero

theorem main : SphereLib.Internal.Service.lean_service.PODEDefs.poPolyZero := by
  intro p hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change Polynomial.IsRoot p x
  exact hp x hx


end SphereLib.Internal.Service.lean_service.PODE_po_poly_zero
