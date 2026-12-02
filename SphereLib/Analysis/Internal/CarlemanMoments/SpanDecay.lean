import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.Proof

/-! `CarlemanMoments.SpanDecay`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay

theorem whole : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (i j : Fin n),
  (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
    (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay.Proof.main

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → ℝ) (i j : Fin n),
  (∏ k : Fin n, 1 / (2 * Real.pi * Real.cosh ((x k - x (finRotate n k)) / 2))) ≤
    (1 / Real.pi) ^ n * Real.exp (-|x i - x j|) := whole


end SphereLib.Analysis.Internal.CarlemanMoments.SpanDecay
