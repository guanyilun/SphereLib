import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Internal.Foundations.T2Defs
import SphereLib.Internal.CapLaw.PODEDefs
open SphereLib.Internal.Foundations.T2Defs
open SphereLib.Internal.CapLaw.PODEDefs

/-! leaf PODE_po_poly_zero of blueprint PODE -/

namespace SphereLib.Internal.CapLaw.PODE_po_poly_zero

theorem main : SphereLib.Internal.CapLaw.PODEDefs.poPolyZero := by
  intro p hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change Polynomial.IsRoot p x
  exact hp x hx


end SphereLib.Internal.CapLaw.PODE_po_poly_zero
