import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
open Matrix

/-! node SHELLSUM assembled -/

namespace SphereLib.Internal.Crossing.ShellWeightPartition

theorem whole : ∀ (L l : ℕ), l ≤ L →
  (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L j l) = 1 ∧
  ∀ j : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main

theorem main : ∀ (L l : ℕ), l ≤ L →
  (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), SphereLib.Slepian.shellWeight L j l) = 1 ∧
  ∀ j : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l ∧ SphereLib.Slepian.shellWeight L j l ≤ 1 := whole


end SphereLib.Internal.Crossing.ShellWeightPartition
