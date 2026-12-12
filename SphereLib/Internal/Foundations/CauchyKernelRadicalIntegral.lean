import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Foundations.CauchyKernelRadicalIntegral.CauchyRadicalIntegralEvaluation

/-! node P131 assembled -/

namespace SphereLib.Internal.Foundations.CauchyKernelRadicalIntegral

theorem whole : ∀ (R₁ R₂ u v : ℝ), 0 < R₁ → 0 < R₂ → 0 < u → 0 < v →
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₂ / u)) ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₁ / v)) ∧
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) ≤ 1 := SphereLib.Internal.Foundations.CauchyKernelRadicalIntegral.CauchyRadicalIntegralEvaluation.main

theorem main : ∀ (R₁ R₂ u v : ℝ), 0 < R₁ → 0 < R₂ → 0 < u → 0 < v →
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₂ / u)) ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) = (2 / Real.pi) * Real.arctan (Real.sqrt (R₁ / v)) ∧
    (∫ w in (0 : ℝ)..R₂, Real.sqrt (u / w) / (Real.pi * (u + w))) ≤ 1 ∧
    (∫ w in (0 : ℝ)..R₁, Real.sqrt (v / w) / (Real.pi * (v + w))) ≤ 1 := whole


end SphereLib.Internal.Foundations.CauchyKernelRadicalIntegral
