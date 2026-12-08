import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cellsDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg of blueprint C2CELLS2_whole_c2_layout_c2_cells -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg

-- C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg
-- From c2ArcSystem: each loop length is strictly positive and P is their sum,
-- so P is a sum of nonnegative reals, hence 0 <= P.

theorem len_pos
    (Z : Set (Fin 3 → ℝ)) (P κ r : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hArc : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem
      Z P κ r n γ len) :
    ∀ j : Fin n, (0 : ℝ) ≤ len j :=
  fun j => le_of_lt (hArc.1 j)

theorem sum_len_nonneg
    (Z : Set (Fin 3 → ℝ)) (P κ r : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hArc : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem
      Z P κ r n γ len) :
    (0 : ℝ) ≤ ∑ j : Fin n, len j :=
  Finset.sum_nonneg (fun j _ => len_pos Z P κ r n γ len hArc j)

theorem main
    (Ω : Set (ℝ × ℝ)) (Z : Set (Fin 3 → ℝ)) (P κ r K ρ : ℝ) (n : ℕ)
    (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (U : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (_hmeas : MeasurableSet Ω) (_hκ : 0 ≤ κ) (_hr : 0 < r) (_hρ : 0 < ρ)
    (hArc : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2ArcSystem
      Z P κ r n γ len)
    (_hFrame : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2FrameOK
      Z U κ r)
    (_hMask : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2MaskOK
      Ω Z U K ρ)
    (_hSep : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs.c2Separates
      Ω Z) :
    0 ≤ P := by
  have hsum : (0 : ℝ) ≤ ∑ j : Fin n, len j :=
    sum_len_nonneg Z P κ r n γ len hArc
  rw [hArc.2.1]
  exact hsum


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_cells_cc_pnonneg
