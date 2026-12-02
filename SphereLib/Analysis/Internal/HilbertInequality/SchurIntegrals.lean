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
import SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.Proof

/-! `HilbertInequality.SchurIntegrals`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals

theorem whole : ∀ (R₁ R₂ u v : ℝ), 0 < R₁ → 0 < R₂ → 0 < u → 0 < v →
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₂ / u)) ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₁ / v)) ∧
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) ≤ 1 := SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals.Proof.main

theorem main : ∀ (R₁ R₂ u v : ℝ), 0 < R₁ → 0 < R₂ → 0 < u → 0 < v →
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₂ / u)) ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₁ / v)) ∧
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) ≤ 1 := whole


end SphereLib.Analysis.Internal.HilbertInequality.SchurIntegrals
