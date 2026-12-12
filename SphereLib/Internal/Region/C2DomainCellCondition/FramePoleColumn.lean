import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_frames_fr_col of blueprint C2CELLS2_whole_c2_layout_c2_frames -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.FramePoleColumn

theorem main (f : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Frame f z i 0 = z i := by
  simp [SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Frame]


end SphereLib.Internal.Region.C2DomainCellCondition.FramePoleColumn
