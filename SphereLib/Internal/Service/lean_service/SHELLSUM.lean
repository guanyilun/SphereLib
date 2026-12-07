import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Service.lean_service.SHELLSUM_whole
open Matrix

/-! node SHELLSUM assembled -/

namespace SphereLib.Internal.Service.lean_service.SHELLSUM

theorem whole : ∀ (L l : ℕ), l ≤ L →
  (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L j l) = 1 ∧
  ∀ j : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := SphereLib.Internal.Service.lean_service.SHELLSUM_whole.main

theorem main : ∀ (L l : ℕ), l ≤ L →
  (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L j l) = 1 ∧
  ∀ j : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := whole


end SphereLib.Internal.Service.lean_service.SHELLSUM
