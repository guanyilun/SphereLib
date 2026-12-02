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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.ParamMeasurable`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable

theorem setIntegral_stronglyMeasurable {α : Type} [MeasurableSpace α] (G : α → ℝ → ℝ)
    (hG : MeasureTheory.StronglyMeasurable (Function.uncurry G)) (s : Set ℝ) :
    MeasureTheory.StronglyMeasurable (fun z => ∫ t in s, G z t) :=
  MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.Measure.restrict MeasureTheory.volume s) hG

theorem main : SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzParamMeasurable := by
  intro α _ G a b hG
  have hsm : MeasureTheory.StronglyMeasurable (Function.uncurry G) :=
    Measurable.stronglyMeasurable hG
  have hA : MeasureTheory.StronglyMeasurable (fun z => ∫ t in Set.Ioc a b, G z t) :=
    setIntegral_stronglyMeasurable G hsm (Set.Ioc a b)
  have hB : MeasureTheory.StronglyMeasurable (fun z => ∫ t in Set.Ioc b a, G z t) :=
    setIntegral_stronglyMeasurable G hsm (Set.Ioc b a)
  show Measurable (fun z => (∫ t in Set.Ioc a b, G z t) - ∫ t in Set.Ioc b a, G z t)
  exact Measurable.sub hA.measurable hB.measurable


end SphereLib.Slepian.Internal.TotalVariance.Radialize.ParamMeasurable
