import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
open Matrix

/-! node SHELLDISJ assembled -/

namespace SphereLib.Internal.Crossing.DisjointShellWeights

theorem whole : ∀ (L j k l : ℕ), j + 2 ≤ k → SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 := SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main

theorem main : ∀ (L j k l : ℕ), j + 2 ≤ k → SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 := whole


end SphereLib.Internal.Crossing.DisjointShellWeights
