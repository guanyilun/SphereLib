import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs
import SphereLib.Wigner.Internal.IntegralOrthogonality.Ode
import SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth
import SphereLib.Wigner.Internal.IntegralOrthogonality.Sturm
import SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm
import SphereLib.Wigner.Internal.IntegralOrthogonality.Beta
import SphereLib.Wigner.Internal.IntegralOrthogonality.Recursion
import SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep
import SphereLib.Wigner.Internal.IntegralOrthogonality.Assemble

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! `IntegralOrthogonality`: the statement, from its proof. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality

theorem wo_ode : woODE := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.main

theorem wo_smooth : woSmooth := SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth.main

theorem wo_sturm : woSturm := SphereLib.Wigner.Internal.IntegralOrthogonality.Sturm.main

theorem wo_base_form : woBaseForm := SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm.main

theorem wo_beta : woBeta := SphereLib.Wigner.Internal.IntegralOrthogonality.Beta.main

theorem wo_recursion :
    ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β := SphereLib.Wigner.Internal.IntegralOrthogonality.Recursion.main

theorem wo_norm_step : woRecursion → woOrthDiff → woNormStep := SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep.main

theorem wo_assemble : woODE → woSmooth → woSturm → woBaseForm → woBeta → (woOrthDiff → woNormStep) →
    ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
  (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) =
    if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 := SphereLib.Wigner.Internal.IntegralOrthogonality.Assemble.main

theorem main :
    ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
  (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) =
    if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 :=
  wo_assemble wo_ode wo_smooth wo_sturm wo_base_form wo_beta (wo_norm_step wo_recursion)


end SphereLib.Wigner.Internal.IntegralOrthogonality
