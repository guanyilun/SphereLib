import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs
import SphereLib.Internal.Service.lean_service.SPHROT_whole
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feetDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas of blueprint C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas

lemma ct_toSphere_cont :
    Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
  SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_cont_sphere

lemma ct_coord_cont (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (f : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => ((U f)ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) i) := by
  have hmv : Continuous (fun x : Fin 3 → ℝ => (U f)ᵀ *ᵥ x) := by
    exact (Matrix.mulVecLin ((U f)ᵀ)).continuous_of_finiteDimensional
  exact (continuous_apply i).comp (hmv.comp ct_toSphere_cont)

lemma ct_gd_cont (y : Fin 3 → ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) y) := by
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd
  apply Real.continuous_arccos.comp
  have hdot : Continuous (fun x : Fin 3 → ℝ => x ⬝ᵥ y) := by
    fun_prop
  exact hdot.comp ct_toSphere_cont

lemma ct_between_meas
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (f f' : Fin 3 → ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween
        U f f' (SphereLib.Slepian.toSphere p.1 p.2)} := by
  let a : ℝ × ℝ → ℝ := fun p =>
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSide
      U f (SphereLib.Slepian.toSphere p.1 p.2)
  let b : ℝ × ℝ → ℝ := fun p =>
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSide
      U f' (SphereLib.Slepian.toSphere p.1 p.2)
  have ha : Measurable a := by
    dsimp [a, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSide]
    exact (ct_coord_cont U f 1).measurable
  have hb : Measurable b := by
    dsimp [b, SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSide]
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
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween
          U f f' (SphereLib.Slepian.toSphere p.1 p.2)} =
      (({p | 0 ≤ a p} ∩ {p | b p < 0}) ∪ ({p | a p < 0} ∩ {p | 0 ≤ b p})) := by
    ext p
    simp [a, b,
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween]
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
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) y < r} := by
  exact measurableSet_lt (ct_gd_cont y).measurable
    (measurable_const : Measurable fun _ : ℝ × ℝ => r)

theorem main : ∀ (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (g : ℝ → Fin 3 → ℝ) (L δ s : ℝ) (k : ℕ),
    MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctCell U g δ s k) ∧
    MeasurableSet (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctSeam U g L δ s) := by
  intro U g L δ s k
  constructor
  · change MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween
        U (g (s + ↑k * δ)) (g (s + (↑k + 1) * δ)) (SphereLib.Slepian.toSphere p.1 p.2) ∧
      |Real.arcsin (((U (g (s + ↑k * δ + δ / 2)))ᵀ *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2)| < δ ∧
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) (g (s + ↑k * δ + δ / 2)) < 2 * δ}
    exact (ct_between_meas U (g (s + ↑k * δ)) (g (s + (↑k + 1) * δ))).inter
      ((ct_lat_meas U (g (s + ↑k * δ + δ / 2)) δ).inter
        (ct_gd_lt_meas (g (s + ↑k * δ + δ / 2)) (2 * δ)))
  · change MeasurableSet {p : ℝ × ℝ |
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctBetween
        U (g (s + ↑(SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM L δ s) * δ))
        (g s) (SphereLib.Slepian.toSphere p.1 p.2) ∧
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd
        (SphereLib.Slepian.toSphere p.1 p.2) (g s) < 3 * δ}
    exact (ct_between_meas U
      (g (s + ↑(SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_dataDefs.ctM L δ s) * δ))
      (g s)).inter (ct_gd_lt_meas (g s) (3 * δ))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_feet_ct_data_ct_meas
