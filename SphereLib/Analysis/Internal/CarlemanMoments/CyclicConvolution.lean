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
import SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.Proof

/-! `CarlemanMoments.CyclicConvolution`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution

theorem whole : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℝ → ℝ), Continuous k → (∃ M : ℝ, ∀ x : ℝ, |k x| ≤ M) → MeasureTheory.Integrable k MeasureTheory.volume →
  (let conv : ℕ → ℝ → ℝ :=
    Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k
      (fun _ f x => ∫ y : ℝ, f y * k (x - y))
   let vertex : (Fin (n - 1) → ℝ) → Fin n → ℝ :=
      fun z i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
   (∫ z : Fin (n - 1) → ℝ, ∏ i : Fin n, k (vertex z i - vertex z (finRotate n i))) = conv (n - 1) 0) := SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution.Proof.main

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℝ → ℝ), Continuous k → (∃ M : ℝ, ∀ x : ℝ, |k x| ≤ M) → MeasureTheory.Integrable k MeasureTheory.volume →
  (let conv : ℕ → ℝ → ℝ :=
    Nat.rec (motive := fun _ : ℕ => ℝ → ℝ) k
      (fun _ f x => ∫ y : ℝ, f y * k (x - y))
   let vertex : (Fin (n - 1) → ℝ) → Fin n → ℝ :=
      fun z i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
   (∫ z : Fin (n - 1) → ℝ, ∏ i : Fin n, k (vertex z i - vertex z (finRotate n i))) = conv (n - 1) 0) := whole


end SphereLib.Analysis.Internal.CarlemanMoments.CyclicConvolution
