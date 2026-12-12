import Mathlib
import SphereLib.Slepian.SpinBlocks
import SphereLib.Internal.Spin.SpinReflectionRankBound

/-!
# E/B leakage on a cap has bounded rank

For spin weight `s`, the spin-`s` cap blocks of orders `m` and `-m` act on the same degrees.  Their difference, which
is the part of the concentration operator mixing E and B modes, has rank at most `s` for every cap, band limit and
order.  So the ambiguous E/B modes number `O(s)` per order, about the perimeter times `L`, with no logarithm.
-/

namespace SphereLib.Slepian

/-- **E/B leakage has rank at most `s`**: the spin-`s` cap blocks of orders `m` and `-m` differ by a matrix of rank at
most `s`. -/
theorem spinBlock_EB_rank :
    ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ), 0 < Θ → Θ < Real.pi →
  (SphereLib.Slepian.spinBlock s Θ L m -
      Matrix.reindex
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (finCongr (by simp [SphereLib.Slepian.spinStart] : L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (SphereLib.Slepian.spinBlock s Θ L (-m))).rank ≤ s :=
  SphereLib.Internal.Spin.SpinReflectionRankBound.main

end SphereLib.Slepian
