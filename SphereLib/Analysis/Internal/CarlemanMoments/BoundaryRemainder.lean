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
import SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.Proof

/-! `CarlemanMoments.BoundaryRemainder`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder

theorem whole : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2)))| ≤ C := SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.Proof.main

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (∫ z : Fin (n - 1) → ℝ,
      ∏ i : Fin n,
        1 / (2 * Real.pi * Real.cosh
          (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0)) / 2)))| ≤ C := whole


end SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder
