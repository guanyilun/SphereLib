import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
import SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
open SphereLib.Internal.Region.C2DomainCellCondition.FootCellDataDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.CellMeasurability

lemma ct_toSphere_cont :
    Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
  SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere

lemma ct_coord_cont (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => ((U f)ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) i) := by
  have hmv : Continuous (fun x : Fin 3 → ℝ => (U f)ᵀ *ᵥ x) := by
    exact (Matrix.mulVecLin ((U f)ᵀ)).continuous_of_finiteDimensional
  exact (continuous_apply i).comp (hmv.comp ct_toSphere_cont)

lemma ct_gd_cont (y : Fin 3 → ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) y) := by
  unfold SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
  apply Real.continuous_arccos.comp
  have hdot : Continuous (fun x : Fin 3 → ℝ => x ⬝ᵥ y) := by
    fun_prop
  exact hdot.comp ct_toSphere_cont

lemma ct_between_meas
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f f' : Fin 3 → ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctBetween
        U f f' (SphereLib.Slepian.toSphere p.1 p.2)} := by
  let a : ℝ × ℝ → ℝ := fun p =>
    SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctSide
      U f (SphereLib.Slepian.toSphere p.1 p.2)
  let b : ℝ × ℝ → ℝ := fun p =>
    SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctSide
      U f' (SphereLib.Slepian.toSphere p.1 p.2)
  have ha : Measurable a := by
    dsimp [a, SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctSide]
    exact (ct_coord_cont U f 1).measurable
  have hb : Measurable b := by
    dsimp [b, SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctSide]
    exact (ct_coord_cont U f' 1).measurable
  have hzero : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) := measurable_const
  have hle : MeasurableSet {p : ℝ × ℝ | 0 ≤ a p} := by
    simpa using (measurableSet_le hzero ha)
  have hlt : MeasurableSet {p : ℝ × ℝ | b p < 0} := by
    simpa using (measurableSet_lt hb hzero)
  have hlt' : MeasurableSet {p : ℝ × ℝ | a p < 0} := by
    simpa using (measurableSet_lt ha hzero)
  have hle' : MeasurableSet {p : ℝ × ℝ | 0 ≤ b p} := by
    simpa using (measurableSet_le hzero hb)
  have hsets : MeasurableSet
      (({p : ℝ × ℝ | 0 ≤ a p} ∩ {p | b p < 0}) ∪
       ({p | a p < 0} ∩ {p | 0 ≤ b p})) :=
    (hle.inter hlt).union (hlt'.inter hle')
  have hEq :
      {p : ℝ × ℝ |
        SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctBetween
          U f f' (SphereLib.Slepian.toSphere p.1 p.2)} =
      (({p | 0 ≤ a p} ∩ {p | b p < 0}) ∪ ({p | a p < 0} ∩ {p | 0 ≤ b p})) := by
    ext p
    simp [a, b,
      SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctBetween]
  rw [hEq]
  exact hsets

lemma ct_lat_meas (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : Fin 3 → ℝ) (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      |Real.arcsin (((U f)ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ} := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      |Real.arcsin (((U f)ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)|) := by
    exact continuous_abs.comp (Real.continuous_arcsin.comp (ct_coord_cont U f 2))
  exact measurableSet_lt hcont.measurable (measurable_const : Measurable fun _ : ℝ × ℝ => δ)

lemma ct_gd_lt_meas (y : Fin 3 → ℝ) (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) y < r} := by
  exact measurableSet_lt (ct_gd_cont y).measurable
    (measurable_const : Measurable fun _ : ℝ × ℝ => r)

theorem main : ∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
    MeasurableSet (SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctCell U g δ s k) ∧
    MeasurableSet (SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctSeam U g L δ s) := by
  intro U g L δ s k
  constructor
  · change MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctBetween
        U (g (s + ↑k * δ)) (g (s + (↑k + 1) * δ)) (SphereLib.Slepian.toSphere p.1 p.2) ∧
      |Real.arcsin (((U (g (s + ↑k * δ + δ / 2)))ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ ∧
      SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) (g (s + ↑k * δ + δ / 2)) < 2 * δ}
    exact (ct_between_meas U (g (s + ↑k * δ)) (g (s + (↑k + 1) * δ))).inter
      ((ct_lat_meas U (g (s + ↑k * δ + δ / 2)) δ).inter
        (ct_gd_lt_meas (g (s + ↑k * δ + δ / 2)) (2 * δ)))
  · change MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctBetween
        U (g (s + ↑(SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctM L δ s) * δ))
        (g s) (SphereLib.Slepian.toSphere p.1 p.2) ∧
      SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) (g s) < 3 * δ}
    exact (ct_between_meas U
      (g (s + ↑(SphereLib.Internal.Region.C2DomainCellCondition.CellGeometryDefs.ctM L δ s) * δ))
      (g s)).inter (ct_gd_lt_meas (g s) (3 * δ))


end SphereLib.Internal.Region.C2DomainCellCondition.CellMeasurability
