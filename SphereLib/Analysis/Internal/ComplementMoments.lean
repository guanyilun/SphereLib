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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Analysis.Internal.ComplementMoments.Proof
open ComplexOrder

/-! Machine-found proof (Lean service goal ZMATRIX); see PROVENANCE.md. -/

namespace SphereLib.Analysis.Internal.ComplementMoments

theorem whole : ∀ (N : ℕ) (P R : Matrix (Fin N) (Fin N) ℂ),
  P.PosSemidef → R.PosSemidef → (1 - P - R).PosSemidef →
  ∀ n : ℕ, 1 ≤ n →
    |(((1 - P - R) - (1 - P - R) * (1 - P - R)) ^ n).trace.re - ((P - P * P) ^ n).trace.re -
        ((R - R * R) ^ n).trace.re| ≤
      4 ^ n * ((P * R).trace.re + Real.sqrt (P * R).trace.re *
        (Real.sqrt (P - P * P).trace.re + Real.sqrt (R - R * R).trace.re)) := SphereLib.Analysis.Internal.ComplementMoments.Proof.main

theorem main : ∀ (N : ℕ) (P R : Matrix (Fin N) (Fin N) ℂ),
  P.PosSemidef → R.PosSemidef → (1 - P - R).PosSemidef →
  ∀ n : ℕ, 1 ≤ n →
    |(((1 - P - R) - (1 - P - R) * (1 - P - R)) ^ n).trace.re - ((P - P * P) ^ n).trace.re -
        ((R - R * R) ^ n).trace.re| ≤
      4 ^ n * ((P * R).trace.re + Real.sqrt (P * R).trace.re *
        (Real.sqrt (P - P * P).trace.re + Real.sqrt (R - R * R).trace.re)) := whole


end SphereLib.Analysis.Internal.ComplementMoments
