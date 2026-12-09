import Mathlib
import SphereLib.Internal.Foundations.Base
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Internal.Spin.SPINLOWER_whole

/-! node SPINLOWER assembled -/

namespace SphereLib.Internal.Spin.SPINLOWER

theorem whole : ∀ (l : ℕ) (m n : ℤ) (β : ℝ), 0 < β → β < Real.pi →
  HasDerivAt (fun b => SphereLib.Wigner.smallD l m (n - 1) b)
    (-(Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * SphereLib.Wigner.smallD l m n β) -
      Real.cos β / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β +
      ((n : ℝ) * Real.cos β - m) / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β) β := SphereLib.Internal.Spin.SPINLOWER_whole.main

theorem main : ∀ (l : ℕ) (m n : ℤ) (β : ℝ), 0 < β → β < Real.pi →
  HasDerivAt (fun b => SphereLib.Wigner.smallD l m (n - 1) b)
    (-(Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1)) * SphereLib.Wigner.smallD l m n β) -
      Real.cos β / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β +
      ((n : ℝ) * Real.cos β - m) / Real.sin β * SphereLib.Wigner.smallD l m (n - 1) β) β := whole


end SphereLib.Internal.Spin.SPINLOWER
