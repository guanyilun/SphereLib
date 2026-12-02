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
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Analysis.Internal.CyclicTelescoping.Proof

/-! `CyclicTelescoping`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CyclicTelescoping

theorem whole : ∀ (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ), 1 ≤ n → MeasurableSet s → MeasurableSet t →
  SphereLib.Analysis.IsHS s t X → SphereLib.Analysis.IsHS s t Y →
  SphereLib.Analysis.FormBound s t X 1 → SphereLib.Analysis.FormBound s t Y 1 →
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * Real.sqrt (SphereLib.Analysis.hsNormSq s t (fun x y => X x y - Y x y)) *
        max (Real.sqrt (SphereLib.Analysis.hsNormSq s t X)) (Real.sqrt (SphereLib.Analysis.hsNormSq s t Y)) := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.main

theorem main : ∀ (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ), 1 ≤ n → MeasurableSet s → MeasurableSet t →
  SphereLib.Analysis.IsHS s t X → SphereLib.Analysis.IsHS s t Y →
  SphereLib.Analysis.FormBound s t X 1 → SphereLib.Analysis.FormBound s t Y 1 →
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * Real.sqrt (SphereLib.Analysis.hsNormSq s t (fun x y => X x y - Y x y)) *
        max (Real.sqrt (SphereLib.Analysis.hsNormSq s t X)) (Real.sqrt (SphereLib.Analysis.hsNormSq s t Y)) := whole


end SphereLib.Analysis.Internal.CyclicTelescoping
