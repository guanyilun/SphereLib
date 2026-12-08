import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zbox
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! node C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz

theorem zline :
    ∀ (F F' h : ℝ → ℝ) (a b u0 m : ℝ), a < u0 → u0 < b → 0 < m →
    (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) → (∀ u ∈ Set.Icc a b, m ≤ F' u) →
    F u0 = 0 → ContinuousOn h (Set.Icc a b) →
    Filter.Tendsto (fun ε : ℝ => ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
    ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
      |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zline.main <;> assumption)

theorem zdct :
    ∀ (I : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (a b K : ℝ), a ≤ b →
    (∀ ε : ℝ, 0 < ε → IntervalIntegrable (I ε) MeasureTheory.volume a b) →
    (∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc a b, |I ε θ| ≤ K) →
    (∀ θ ∈ Set.Icc a b, Filter.Tendsto (fun ε : ℝ => I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A θ))) →
    Filter.Tendsto (fun ε : ℝ => ∫ θ in a..b, I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in a..b, A θ)) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdct.main <;> assumption)

theorem zbox :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    f ![-1, 0, 0] = 0 → fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] = 0 → l ≤ fderiv ℝ f ![-1, 0, 0] ![0, -1, 0] →
    ∀ η₀ : ℝ, 0 < η₀ → ∃ (c η : ℝ) (g : ℝ → ℝ), lzBox f l c η g ∧ η ≤ η₀ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zbox.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zbox.main <;> assumption)

theorem zdens :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ), prHyp f A B l → lzBox f l c η g →
    ∀ θ ∈ Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c),
      prSg f (SphereLib.Slepian.toSphere θ (g θ)) * Real.sin θ / deriv (fun ψ => lzF f θ ψ) (g θ) =
        Real.sqrt (1 + Real.sin θ ^ 2 * deriv g θ ^ 2) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens.main <;> assumption)

theorem zarc :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ) (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ),
    prHyp f A B l → 0 ≤ κ → 0 < r → c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    lzBox f l c η g → η ≤ r / 8 →
    ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ → (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0) →
    ∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c), χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sqrt (1 + Real.sin θ ^ 2 * deriv g θ ^ 2) = prL n γ len χ := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.main <;> assumption)

theorem zlim :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ), prHyp f A B l → lzBox f l c η g →
    (∀ (F F' h : ℝ → ℝ) (a b u0 m : ℝ), a < u0 → u0 < b → 0 < m →
      (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) → (∀ u ∈ Set.Icc a b, m ≤ F' u) →
      F u0 = 0 → ContinuousOn h (Set.Icc a b) →
      Filter.Tendsto (fun ε : ℝ => ∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
      ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
        |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m) →
    (∀ (I : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (a b K : ℝ), a ≤ b →
      (∀ ε : ℝ, 0 < ε → IntervalIntegrable (I ε) MeasureTheory.volume a b) →
      (∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc a b, |I ε θ| ≤ K) →
      (∀ θ ∈ Set.Icc a b, Filter.Tendsto (fun ε : ℝ => I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A θ))) →
      Filter.Tendsto (fun ε : ℝ => ∫ θ in a..b, I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in a..b, A θ))) →
    ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ → (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0) →
    Filter.Tendsto (fun ε : ℝ => prI f χ ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c), prSg f (SphereLib.Slepian.toSphere θ (g θ)) * χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sin θ /
          deriv (fun ψ => lzF f θ ψ) (g θ))) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim.main <;> assumption)

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    f ![-1, 0, 0] = 0 → fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] = 0 → l ≤ fderiv ℝ f ![-1, 0, 0] ![0, -1, 0] →
    prLocalAt f n γ len ![-1, 0, 0] := by
  intro f A B l hH κ r n γ len hκ hr hA hz0 hd2 hd1
  obtain ⟨c, η, g, hbox, hη⟩ := zbox f A B l hH hz0 hd2 hd1 (r / 8) (by positivity)
  unfold prLocalAt
  refine ⟨η, hbox.2.2.1, ?_⟩
  intro χ hχ hsupp
  have hlim := zlim f A B l c η g hH hbox zline zdct χ hχ hsupp
  have harc := zarc f A B l c η g κ r n γ len hH hκ hr hA hbox hη χ hχ hsupp
  have hcongr : (∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c),
      prSg f (SphereLib.Slepian.toSphere θ (g θ)) * χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sin θ /
        deriv (fun ψ => lzF f θ ψ) (g θ)) =
      ∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c),
        χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sqrt (1 + Real.sin θ ^ 2 * deriv g θ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hle : Real.pi / 2 - c ≤ Real.pi / 2 + c := by linarith [hbox.1]
    rw [Set.uIcc_of_le hle] at hθ
    have hd := zdens f A B l c η g hH hbox θ hθ
    simp only
    rw [← hd]
    ring
  rw [hcongr, harc] at hlim
  exact hlim




end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz
