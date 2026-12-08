import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct

-- Helper: a point of the unordered interval (a,b] lies in [a,b] when a ≤ b.
theorem mem_Icc_of_uIoc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.uIoc a b) :
    x ∈ Set.Icc a b := by
  have hset : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  rw [hset] at hx
  exact Set.Ioc_subset_Icc_self hx

theorem main
    (I : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (a b K : ℝ) (hab : a ≤ b)
    (hII : ∀ ε : ℝ, 0 < ε → IntervalIntegrable (I ε) MeasureTheory.volume a b)
    (hbd : ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc a b, |I ε θ| ≤ K)
    (hlim : ∀ θ ∈ Set.Icc a b,
      Filter.Tendsto (fun ε : ℝ => I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A θ))) :
    Filter.Tendsto (fun ε : ℝ => ∫ θ in a..b, I ε θ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ θ in a..b, A θ)) := by
  -- Step 1: almost everywhere strong measurability of I ε on the unordered interval.
  have hmeas : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      MeasureTheory.AEStronglyMeasurable (I ε)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    eventually_nhdsWithin_of_forall fun ε hε =>
      IntervalIntegrable.aestronglyMeasurable_restrict_uIoc (hII ε (Set.mem_Ioi.mp hε))
  -- Step 2: the constant K dominates I ε on the unordered interval, eventually in ε.
  have hbound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → ‖I ε x‖ ≤ K :=
    eventually_nhdsWithin_of_forall fun ε hε =>
      MeasureTheory.ae_of_all MeasureTheory.volume fun x hx =>
        le_trans (le_of_eq (Real.norm_eq_abs (I ε x)))
          (hbd ε (Set.mem_Ioi.mp hε) x (mem_Icc_of_uIoc hab hx))
  -- Step 3: the dominating function is interval integrable on [a, b].
  have hboundII : IntervalIntegrable (fun _ : ℝ => K) MeasureTheory.volume a b :=
    intervalIntegrable_const
  -- Step 4: pointwise convergence of I ε to A almost everywhere on the unordered interval.
  have hlim' : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b →
      Filter.Tendsto (fun ε : ℝ => I ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x)) :=
    MeasureTheory.ae_of_all MeasureTheory.volume fun x hx =>
      hlim x (mem_Icc_of_uIoc hab hx)
  -- Step 5: dominated convergence for interval integrals.
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := a) (b := b) (μ := MeasureTheory.volume) (f := A)
    (l := nhdsWithin 0 (Set.Ioi 0)) (F := fun ε : ℝ => I ε) (fun _ : ℝ => K)
    hmeas hbound hboundII hlim'


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct
