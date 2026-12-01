import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.WORTHDefs
import SphereLib.Wigner.Internal.WORTH_wo_ode
import SphereLib.Wigner.Internal.WORTH_wo_smooth
import SphereLib.Wigner.Internal.WORTH_wo_sturm
import SphereLib.Wigner.Internal.WORTH_wo_base_form
import SphereLib.Wigner.Internal.WORTH_wo_beta
import SphereLib.Wigner.Internal.WORTH_wo_recursion
import SphereLib.Wigner.Internal.WORTH_wo_norm_step
import SphereLib.Wigner.Internal.WORTH_wo_assemble

/-! Internal: found by the riemann project's formalization service (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.WORTHDefs

/-! node WORTH assembled -/

namespace SphereLib.Wigner.Internal.WORTH

theorem wo_ode : woODE := SphereLib.Wigner.Internal.WORTH_wo_ode.main

theorem wo_smooth : woSmooth := SphereLib.Wigner.Internal.WORTH_wo_smooth.main

theorem wo_sturm : woSturm := SphereLib.Wigner.Internal.WORTH_wo_sturm.main

theorem wo_base_form : woBaseForm := SphereLib.Wigner.Internal.WORTH_wo_base_form.main

theorem wo_beta : woBeta := SphereLib.Wigner.Internal.WORTH_wo_beta.main

theorem wo_recursion :
    ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β := SphereLib.Wigner.Internal.WORTH_wo_recursion.main

theorem wo_norm_step : woRecursion → woOrthDiff → woNormStep := SphereLib.Wigner.Internal.WORTH_wo_norm_step.main

theorem wo_assemble : woODE → woSmooth → woSturm → woBaseForm → woBeta → (woOrthDiff → woNormStep) →
    ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
  (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) =
    if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 := SphereLib.Wigner.Internal.WORTH_wo_assemble.main

theorem main :
    ∀ (l l' : ℕ) (m' m : ℤ), |m'| ≤ (l : ℤ) → |m| ≤ (l : ℤ) → |m'| ≤ (l' : ℤ) → |m| ≤ (l' : ℤ) →
  (∫ β in (0 : ℝ)..Real.pi, smallD l m' m β * smallD l' m' m β * Real.sin β) =
    if l = l' then 2 / (2 * (l : ℝ) + 1) else 0 :=
  wo_assemble wo_ode wo_smooth wo_sturm wo_base_form wo_beta (wo_norm_step wo_recursion)


end SphereLib.Wigner.Internal.WORTH
