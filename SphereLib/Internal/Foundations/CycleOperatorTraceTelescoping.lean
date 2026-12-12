import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound

/-! node CYCTEL assembled -/

namespace SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping

theorem whole : ∀ (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ), 1 ≤ n → MeasurableSet s → MeasurableSet t →
  SphereLib.Analysis.IsHS s t X → SphereLib.Analysis.IsHS s t Y →
  SphereLib.Analysis.FormBound s t X 1 → SphereLib.Analysis.FormBound s t Y 1 →
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * Real.sqrt (SphereLib.Analysis.hsNormSq s t (fun x y => X x y - Y x y)) *
        max (Real.sqrt (SphereLib.Analysis.hsNormSq s t X)) (Real.sqrt (SphereLib.Analysis.hsNormSq s t Y)) := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.main

theorem main : ∀ (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ), 1 ≤ n → MeasurableSet s → MeasurableSet t →
  SphereLib.Analysis.IsHS s t X → SphereLib.Analysis.IsHS s t Y →
  SphereLib.Analysis.FormBound s t X 1 → SphereLib.Analysis.FormBound s t Y 1 →
    |SphereLib.Analysis.cycMoment n s t X - SphereLib.Analysis.cycMoment n s t Y| ≤
      2 * n * Real.sqrt (SphereLib.Analysis.hsNormSq s t (fun x y => X x y - Y x y)) *
        max (Real.sqrt (SphereLib.Analysis.hsNormSq s t X)) (Real.sqrt (SphereLib.Analysis.hsNormSq s t Y)) := whole


end SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping
