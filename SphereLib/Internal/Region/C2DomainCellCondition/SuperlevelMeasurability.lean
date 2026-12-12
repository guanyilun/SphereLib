import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_meas2 of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.SuperlevelMeasurability

-- C2CELLS2_whole_c2_meas: MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}
-- The set is the preimage of the closed ray [0, ∞) under the continuous map
-- p ↦ f (toSphere p.1 p.2), hence closed, hence Borel measurable.

lemma comp_sphere_cont (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2)) :=
  hf.comp SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere

lemma sphere_sign_set_closed (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    IsClosed {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} :=
  isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ => (0:ℝ))
    (comp_sphere_cont f hf)

theorem main :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f →
      MeasurableSet {p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)} := by
  intro f hf
  exact (sphere_sign_set_closed f hf).measurableSet


end SphereLib.Internal.Region.C2DomainCellCondition.SuperlevelMeasurability
