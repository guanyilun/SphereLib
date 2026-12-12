import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_mono of blueprint C2CELLS2_whole_c2_layout -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemMonotonicity

-- C2CELLS2_whole_c2_layout_c2_arcs_mono
-- Monotonicity of c2ArcSystem in its parameters: weakening k (k <= k') and shrinking
-- r (r' <= r, 0 < r') only relaxes the guarded clauses of c2ArcSystem; the other
-- clauses (loop lengths, closure, containment, covering) are parameter-free.

theorem c2_arcs_reg_mono (k k' r r' : ℝ) (g d : ℝ)
    (hk : k ≤ k') (hr : r' ≤ r)
    (h : g ≤ d ∧ (d ≤ r → d ≤ g + k * d ^ 2)) :
    g ≤ d ∧ (d ≤ r' → d ≤ g + k' * d ^ 2) := by
  refine And.intro h.1 ?_
  intro hd
  have hd2 : d ≤ r := le_trans hd hr
  have hbase : d ≤ g + k * d ^ 2 := h.2 hd2
  have hsq : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
  have hmul : k * d ^ 2 ≤ k' * d ^ 2 := mul_le_mul_of_nonneg_right hk hsq
  have hadd : g + k * d ^ 2 ≤ g + k' * d ^ 2 := add_le_add le_rfl hmul
  exact le_trans hbase hadd

theorem c2_arcs_sep_mono (r r' : ℝ) (hr : r' ≤ r) (q : ℝ) (C : Prop)
    (h : q < r → C) (hq : q < r') : C :=
  h (lt_of_lt_of_le hq hr)

theorem main (Z : Set (Fin 3 → ℝ)) (P k k' r r' : ℝ) (n : ℕ)
    (gamma : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (hk : k ≤ k') (hr : r' ≤ r) (_hpos : 0 < r')
    (h : SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2ArcSystem
      Z P k r n gamma len) :
    SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2ArcSystem
      Z P k' r' n gamma len := by
  refine And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (And.intro ?_ ?_)))))
  · intro j s t hs1 hs2 ht1 ht2
    have hreg := h.2.2.2.2.2.1 j s t hs1 hs2 ht1 ht2
    exact c2_arcs_reg_mono k k' r r'
      (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd (gamma j s)
        (gamma j t))
      (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2cd (len j) s t)
      hk hr hreg
  · intro j m s t hs1 hs2 ht1 ht2 hgd
    have hsep := h.2.2.2.2.2.2 j m s t hs1 hs2 ht1 ht2
    exact c2_arcs_sep_mono r r' hr
      (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd (gamma j s)
        (gamma m t)) (j = m ∧
        SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2cd (len j) s t ≤
          2 * SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2gd
            (gamma j s) (gamma m t)) hsep hgd


end SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemMonotonicity
