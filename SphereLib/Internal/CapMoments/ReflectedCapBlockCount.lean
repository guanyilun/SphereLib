import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity

/-! node RBLOCK assembled -/

namespace SphereLib.Internal.CapMoments.ReflectedCapBlockCount

theorem whole : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.main

theorem main : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := whole


end SphereLib.Internal.CapMoments.ReflectedCapBlockCount
