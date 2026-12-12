import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.CellLayoutDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg of blueprint C2CELLS2_whole_c2_layout_c2_cells -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeCellArea

-- C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg
-- From c2ArcSystem: each loop length is strictly positive and P is their sum,
-- so P is a sum of nonnegative reals, hence 0 <= P.

theorem len_pos
    (Z : Set (Fin 3 → ℝ)) (P κ r : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hArc : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2ArcSystem
      Z P κ r n γ len) :
    ∀ j : Fin n, (0 : ℝ) ≤ len j :=
  fun j => le_of_lt (hArc.1 j)

theorem sum_len_nonneg
    (Z : Set (Fin 3 → ℝ)) (P κ r : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hArc : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2ArcSystem
      Z P κ r n γ len) :
    (0 : ℝ) ≤ ∑ j : Fin n, len j :=
  Finset.sum_nonneg (fun j _ => len_pos Z P κ r n γ len hArc j)

theorem main
    (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (_hmeas : MeasurableSet Ω) (_hκ : 0 ≤ κ) (_hr : 0 < r) (_hρ : 0 < ρ)
    (hArc : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2ArcSystem
      Z P κ r n γ len)
    (_hFrame : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2FrameOK
      Z U κ r)
    (_hMask : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2MaskOK
      Ω Z U K ρ)
    (_hSep : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Separates
      Ω Z) :
    0 ≤ P := by
  have hsum : (0 : ℝ) ≤ ∑ j : Fin n, len j :=
    sum_len_nonneg Z P κ r n γ len hArc
  rw [hArc.2.1]
  exact hsum


end SphereLib.Internal.Region.C2DomainCellCondition.NonnegativeCellArea
