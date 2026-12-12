import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound

/-! leaf P176_whole of blueprint P176 -/

namespace SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws

theorem hsNormSq_transpose (s t : Set ℝ) (X : ℝ → ℝ → ℝ) :
    SphereLib.Analysis.hsNormSq s t (fun x y => X y x) = SphereLib.Analysis.hsNormSq t s X := by
  unfold SphereLib.Analysis.hsNormSq
  have h := MeasureTheory.integral_prod_swap
    (μ := MeasureTheory.volume.restrict s) (ν := MeasureTheory.volume.restrict t)
    (fun p : ℝ × ℝ => X p.2 p.1 ^ 2)
  rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict] at h
  simpa only [MeasureTheory.Measure.volume_eq_prod, Prod.swap] using h.symm

theorem main :
    (∀ (s t : Set ℝ) (X : ℝ → ℝ → ℝ),
      SphereLib.Analysis.hsNormSq s t (fun x y => X y x) = SphereLib.Analysis.hsNormSq t s X) ∧
    (∀ (s t u : Set ℝ) (K L : ℝ → ℝ → ℝ),
      SphereLib.Analysis.IsHS s u K →
      SphereLib.Analysis.IsHS t u L →
      SphereLib.Analysis.FormBound s u K 1 →
      SphereLib.Analysis.IsHS s t (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp u K L) ∧
        SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS s t
            (SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp u K L) ≤
          SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS t u L) := by
  constructor
  · exact hsNormSq_transpose
  · intro s t u K L hK hL hb
    let A := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp u L K
    have hcontract := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp_contract
      t s u L K hL hK hb
    have htranspose := SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cy_hs_transpose
      t s A hcontract.1
    have hEq : SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp u K L =
        (fun x y => A y x) := by
      funext x y
      dsimp [A, SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyComp]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with z
      ring
    have hnorm :
        SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS s t (fun x y => A y x) =
          SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS t s A := by
      dsimp [SphereLib.Internal.Foundations.CycleOperatorTraceTelescoping.CycleTraceTelescopingBound.cyHS]
      rw [hsNormSq_transpose s t A]
    refine ⟨?_, ?_⟩
    · rw [hEq]
      exact htranspose
    · rw [hEq, hnorm]
      exact hcontract.2


end SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws
