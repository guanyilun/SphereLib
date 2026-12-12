import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_frames_mono of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FrameConditionMonotonicity

theorem c2gd_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd x y :=
  Real.arccos_nonneg (x ⬝ᵥ y)

theorem c2gd_sq_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd x y) ^ 2 :=
  sq_nonneg (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd x y)

theorem main (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (κ κ' r r' : ℝ)
    (hkk : κ ≤ κ') (hrr : r' ≤ r)
    (h : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2FrameOK Z U κ r) :
    SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2FrameOK Z U κ' r' := by
  rcases h with ⟨hSO, hcol, hLip⟩
  refine ⟨hSO, hcol, ?_⟩
  intro z hz w hw hd
  have hbase : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd z w ≤ r :=
    le_trans hd hrr
  rcases hLip z hz w hw hbase with ⟨hA, hB⟩
  refine ⟨?_, ?_⟩
  · intro i k
    exact le_trans (hA i k) (mul_le_mul_of_nonneg_right hkk (c2gd_nonneg z w))
  · exact le_trans hB (mul_le_mul_of_nonneg_right hkk (c2gd_sq_nonneg z w))


end SphereLib.Internal.Region.C2DomainCellCondition.FrameConditionMonotonicity
