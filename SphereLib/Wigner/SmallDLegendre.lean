import Mathlib
import SphereLib.Wigner.Internal.LegendreLink
import SphereLib.Wigner.Internal.AssocLegendreLink

/-!
# The Wigner small-d functions at `m = 0`: Legendre and associated Legendre functions

* `smallD_zero_zero`: `d^l_00(β) = P_l(cos β)`.
* `smallD_eq_assocLegendre`: for `m ≤ l` and `0 ≤ β ≤ π`, `d^l_m0(β) = (-1)^m √(2/(2l+1)) P̄_l^m(cos β)`, with `P̄` the
  normalized associated Legendre function `SphereLib.Slepian.assocLegendreN`.

The proofs were found by the riemann project's formalization service (2026-12-01) and checked by Lean; they are kept
as found in `SphereLib.Internal`.
-/

namespace SphereLib.Wigner

/-- `d^l_00(β) = P_l(cos β)`. -/
theorem smallD_zero_zero : ∀ (l : ℕ) (β : ℝ), smallD l 0 0 β = (SphereLib.Slepian.legendrePoly l).eval (Real.cos β) :=
  SphereLib.Wigner.Internal.LegendreLink.main

/-- `d^l_m0(β) = (-1)^m √(2/(2l+1)) P̄_l^m(cos β)` for `m ≤ l`, `0 ≤ β ≤ π`. -/
theorem smallD_eq_assocLegendre : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi → smallD l m 0 β = (-1 : ℝ) ^ m * Real.sqrt (2 / (2 * l + 1)) * SphereLib.Slepian.assocLegendreN l m (Real.cos β) :=
  SphereLib.Wigner.Internal.AssocLegendreLink.main

end SphereLib.Wigner
