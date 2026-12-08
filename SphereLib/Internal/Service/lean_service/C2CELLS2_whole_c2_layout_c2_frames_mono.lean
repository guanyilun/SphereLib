import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_frames_mono of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_mono

theorem c2gd_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd x y :=
  Real.arccos_nonneg (x ⬝ᵥ y)

theorem c2gd_sq_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd x y) ^ 2 :=
  sq_nonneg (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd x y)

theorem main (Z : Set (Fin 3 → ℝ)) (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (κ κ' r r' : ℝ)
    (hkk : κ ≤ κ') (hrr : r' ≤ r)
    (h : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ r) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK Z U κ' r' := by
  rcases h with ⟨hSO, hcol, hLip⟩
  refine ⟨hSO, hcol, ?_⟩
  intro z hz w hw hd
  have hbase : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2gd z w ≤ r :=
    le_trans hd hrr
  rcases hLip z hz w hw hbase with ⟨hA, hB⟩
  refine ⟨?_, ?_⟩
  · intro i k
    exact le_trans (hA i k) (mul_le_mul_of_nonneg_right hkk (c2gd_nonneg z w))
  · exact le_trans hB (mul_le_mul_of_nonneg_right hkk (c2gd_sq_nonneg z w))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_frames_mono
