import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Service.lean_service.NOCROSS_whole

/-! node NOCROSS assembled -/

namespace SphereLib.Internal.Service.lean_service.NOCROSS

theorem whole : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (μ : ℂ)
  (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
  (w : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m) → ℂ),
  1 ≤ s → 0 < Θ → Θ < Real.pi → v ≠ 0 → w ≠ 0 →
  (SphereLib.Slepian.spinBlock s Θ L m).mulVec v = μ • v →
  (SphereLib.Slepian.spinBlock (s - 1) Θ L m).mulVec w = μ • w → False := by first | exact SphereLib.Internal.Service.lean_service.NOCROSS_whole.main | (apply SphereLib.Internal.Service.lean_service.NOCROSS_whole.main <;> assumption)

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (μ : ℂ)
  (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
  (w : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m) → ℂ),
  1 ≤ s → 0 < Θ → Θ < Real.pi → v ≠ 0 → w ≠ 0 →
  (SphereLib.Slepian.spinBlock s Θ L m).mulVec v = μ • v →
  (SphereLib.Slepian.spinBlock (s - 1) Θ L m).mulVec w = μ • w → False := whole


end SphereLib.Internal.Service.lean_service.NOCROSS
