import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
import SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.PGCELLS_wholeDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layoutDefs
open SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs

/-! leaf PGCELLS_whole_pn_layout_pn_disj_pd_glue of blueprint PGCELLS_whole_pn_layout_pn_disj -/

namespace SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_glue

-- PGCELLS_whole_pn_layout_pn_disj_pd_glue : pdSame + pdCross + pdExc  =>  plDisj.
-- Bookkeeping only (leaf `pd_glue` of PGCELLS_whole_pn_layout_pn_disj, leaves.json):
--   take tau0 = min of the three witnesses; for (i,k) != (j,l) split on i = j (then k != l,
--   so pdSame applies) or i != j (pdCross applies); the exception clause is pdExc verbatim.

theorem main (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hs : SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs.pdSame n v)
    (hc : SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs.pdCross n v)
    (he : SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disjDefs.pdExc n v) :
    SphereLib.Internal.Service.lean_service.POLYCELLS2Defs.plDisj n v := by
  obtain ⟨τs, hτs, hs⟩ := hs
  obtain ⟨τc, hτc, hc⟩ := hc
  obtain ⟨τe, hτe, he⟩ := he
  refine ⟨min τs (min τc τe), ?_, ?_⟩
  · exact lt_min hτs (lt_min hτc hτe)
  · intro δ hδ hδτ σ hσ
    have hδs : δ < τs := lt_of_lt_of_le hδτ (min_le_left _ _)
    have hδc : δ < τc := lt_of_lt_of_le hδτ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδe : δ < τe := lt_of_lt_of_le hδτ (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor
    · intro i k j l hk hl hne
      by_cases hij : i = j
      · subst hij
        have hkl : k ≠ l := fun hh => hne (by rw [hh])
        exact hs δ hδ hδs σ hσ i k l hk hl hkl
      · exact hc δ hδ hδc σ hσ i k j l hk hl hij
    · intro i j hij
      exact he δ hδ hδe σ hσ i j hij


end SphereLib.Internal.Service.lean_service.PGCELLS_whole_pn_layout_pn_disj_pd_glue
