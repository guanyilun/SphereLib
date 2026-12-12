import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.SphericalLegendreODE.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.SphericalLegendreODE.Defs

/-! leaf PODE_po_poly_zero of blueprint PODE -/

namespace SphereLib.Internal.CapLaw.SphericalLegendreODE.PolynomialVanishingIdentity

theorem main : SphereLib.Internal.CapLaw.SphericalLegendreODE.Defs.poPolyZero := by
  intro p hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change Polynomial.IsRoot p x
  exact hp x hx


end SphereLib.Internal.CapLaw.SphericalLegendreODE.PolynomialVanishingIdentity
