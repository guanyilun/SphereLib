import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Internal.Spin.SpinReflectionRankBound.SpinReflectionRankEstimate

/-! node EBRANK assembled -/

namespace SphereLib.Internal.Spin.SpinReflectionRankBound

theorem whole : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ), 0 < Θ → Θ < Real.pi →
  (SphereLib.Slepian.spinBlock s Θ L m -
      Matrix.reindex
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (SphereLib.Slepian.spinBlock s Θ L (-m))).rank ≤ s := SphereLib.Internal.Spin.SpinReflectionRankBound.SpinReflectionRankEstimate.main

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ), 0 < Θ → Θ < Real.pi →
  (SphereLib.Slepian.spinBlock s Θ L m -
      Matrix.reindex
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (SphereLib.Slepian.spinBlock s Θ L (-m))).rank ≤ s := whole


end SphereLib.Internal.Spin.SpinReflectionRankBound
