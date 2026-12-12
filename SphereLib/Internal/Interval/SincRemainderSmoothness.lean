import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.SincRemainderSmoothness.CosecantRemainderSmoothness

/-! node ECGSMOOTH assembled -/

namespace SphereLib.Internal.Interval.SincRemainderSmoothness

theorem whole : ContDiffOn ℝ 2 (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t)) (Set.Ioo (-1) 1) := SphereLib.Internal.Interval.SincRemainderSmoothness.CosecantRemainderSmoothness.main

theorem main : ContDiffOn ℝ 2 (fun t : ℝ => if t = 0 then 0 else 1 / Real.sin (Real.pi * t) - 1 / (Real.pi * t)) (Set.Ioo (-1) 1) := whole


end SphereLib.Internal.Interval.SincRemainderSmoothness
