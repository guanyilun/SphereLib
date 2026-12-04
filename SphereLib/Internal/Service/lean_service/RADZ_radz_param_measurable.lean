import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.RADZDefs
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.RADZDefs

/-! leaf RADZ_radz_param_measurable of blueprint RADZ -/

namespace SphereLib.Internal.Service.lean_service.RADZ_radz_param_measurable

theorem setIntegral_stronglyMeasurable {α : Type} [MeasurableSpace α] (G : α → ℝ → ℝ)
    (hG : MeasureTheory.StronglyMeasurable (Function.uncurry G)) (s : Set ℝ) :
    MeasureTheory.StronglyMeasurable (fun z => ∫ t in s, G z t) :=
  MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.Measure.restrict MeasureTheory.volume s) hG

theorem main : SphereLib.Internal.Service.lean_service.RADZDefs.radzParamMeasurable := by
  intro α _ G a b hG
  have hsm : MeasureTheory.StronglyMeasurable (Function.uncurry G) :=
    Measurable.stronglyMeasurable hG
  have hA : MeasureTheory.StronglyMeasurable (fun z => ∫ t in Set.Ioc a b, G z t) :=
    setIntegral_stronglyMeasurable G hsm (Set.Ioc a b)
  have hB : MeasureTheory.StronglyMeasurable (fun z => ∫ t in Set.Ioc b a, G z t) :=
    setIntegral_stronglyMeasurable G hsm (Set.Ioc b a)
  show Measurable (fun z => (∫ t in Set.Ioc a b, G z t) - ∫ t in Set.Ioc b a, G z t)
  exact Measurable.sub hA.measurable hB.measurable


end SphereLib.Internal.Service.lean_service.RADZ_radz_param_measurable
