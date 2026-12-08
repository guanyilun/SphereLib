import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far

theorem comp_sq_le (x z : Fin 3 → ℝ) (i : Fin 3) : (x i - z i) ^ 2 ≤ (x - z) ⬝ᵥ (x - z) := by
  have hsum : (x - z) ⬝ᵥ (x - z) = ∑ j : Fin 3, (x j - z j) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, sq]
  rw [hsum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - z j)) (Finset.mem_univ i)

/-! Continuity of `f` at `z`, phrased with the dot-product distance. -/
theorem sep_eta (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (z : Fin 3 → ℝ) (hz : f z ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 3 → ℝ, (x - z) ⬝ᵥ (x - z) < η ^ 2 → |f z| / 2 < |f x| := by
  have hca : ContinuousAt f z := (ContDiff.continuous hf).continuousAt
  have he : (0:ℝ) < |f z| / 2 := half_pos (abs_pos.mpr hz)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hca (|f z| / 2) he
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x hx
  have hcomp : ∀ i : Fin 3, |x i - z i| < δ / 2 := by
    intro i
    have h1 : (x i - z i) ^ 2 < (δ / 2) ^ 2 := lt_of_le_of_lt (comp_sq_le x z i) hx
    have h2 : |x i - z i| < |δ / 2| := sq_lt_sq.mp h1
    rwa [abs_of_pos (div_pos hδ0 (by norm_num))] at h2
  have hd : dist x z < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ0]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (hcomp i).trans_le (half_le_self hδ0.le)
  have h2 : dist (f x) (f z) < |f z| / 2 := hδ hd
  rw [Real.dist_eq] at h2
  nlinarith [abs_sub_abs_le_abs_sub (f z) (f x), abs_sub_comm (f z) (f x)]

/-! Any point where `f` vanishes is outside the `η`-neighbourhood of `z`. -/
theorem chi_zero_at {f χ : (Fin 3 → ℝ) → ℝ} {η : ℝ} {z w : Fin 3 → ℝ}
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0)
    (hsep : ∀ x : Fin 3 → ℝ, (x - z) ⬝ᵥ (x - z) < η ^ 2 → |f z| / 2 < |f x|)
    (hw : f w = 0) (hz : 0 < |f z|) : χ w = 0 := by
  by_contra hc
  have hdot : (w - z) ⬝ᵥ (w - z) < η ^ 2 := lt_of_not_ge (fun h => hc (hχ w h))
  have hbig : |f z| / 2 < |f w| := hsep w hdot
  rw [hw, abs_zero] at hbig
  exact absurd hbig (not_lt.mpr (le_of_lt (half_pos hz)))

/-! The integrand of `prI` vanishes pointwise once `ε < |f z|`. -/
theorem point_zero (f χ : (Fin 3 → ℝ) → ℝ) (z w : Fin 3 → ℝ) (η ε θ : ℝ)
    (hε : 0 < ε) (hε' : ε < |f z|)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0)
    (hsep : ∀ x : Fin 3 → ℝ, (x - z) ⬝ᵥ (x - z) < η ^ 2 → |f z| / 2 < |f x|) :
    deriv Real.smoothTransition (f w / ε + 1 / 2) / ε * prSg f w * χ w * Real.sin θ = 0 := by
  by_cases hc : χ w = 0
  · rw [hc, mul_zero, zero_mul]
  · have hdot : (w - z) ⬝ᵥ (w - z) < η ^ 2 := lt_of_not_ge (fun h => hc (hχ w h))
    have hbig : |f z| / 2 < |f w| := hsep w hdot
    have hgt : ε / 2 < |f w| := by linarith
    have hderiv : deriv Real.smoothTransition (f w / ε + 1 / 2) = 0 := by
      rcases lt_or_ge (f w) 0 with hneg | hpos'
      · have heq : Real.smoothTransition =ᶠ[nhds (f w / ε + 1 / 2)] (fun _ => (0:ℝ)) := by
          have hkey : f w / ε + 1 / 2 < 0 := by
            have hlt : f w / ε < -1 / 2 := by
              rw [div_lt_iff₀ hε]
              nlinarith [hgt, abs_of_neg hneg]
            linarith
          filter_upwards [Iio_mem_nhds hkey] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [Filter.EventuallyEq.deriv_eq heq, deriv_const]
      · have heq : Real.smoothTransition =ᶠ[nhds (f w / ε + 1 / 2)] (fun _ => (1:ℝ)) := by
          have hkey : 1 < f w / ε + 1 / 2 := by
            have hlt : 1 / 2 < f w / ε := by
              rw [lt_div_iff₀ hε]
              nlinarith [hgt, abs_of_nonneg hpos']
            linarith
          filter_upwards [Ioi_mem_nhds hkey] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [Filter.EventuallyEq.deriv_eq heq, deriv_const]
    rw [hderiv, zero_div, zero_mul, zero_mul, zero_mul]

theorem integral2_zero (g : ℝ → ℝ → ℝ) (a b c d : ℝ) (h : ∀ θ φ : ℝ, g θ φ = 0) :
    (∫ θ in a..b, ∫ φ in c..d, g θ φ) = 0 := by
  have hi : ∀ θ : ℝ, ∫ φ in c..d, g θ φ = 0 := by
    intro θ
    calc
      _ = ∫ φ in c..d, (0:ℝ) := intervalIntegral.integral_congr (fun φ _ => h θ φ)
      _ = 0 := intervalIntegral.integral_zero
  calc
    _ = ∫ θ in a..b, (0:ℝ) := intervalIntegral.integral_congr (fun θ _ => hi θ)
    _ = 0 := intervalIntegral.integral_zero

theorem prI_zero (f χ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (η ε : ℝ)
    (hε : 0 < ε) (hε' : ε < |f z|)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0)
    (hsep : ∀ x : Fin 3 → ℝ, (x - z) ⬝ᵥ (x - z) < η ^ 2 → |f z| / 2 < |f x|) :
    prI f χ ε = 0 := by
  unfold prI
  exact integral2_zero _ _ _ _ _ (fun θ φ =>
    point_zero f χ z (SphereLib.Slepian.toSphere θ φ) η ε θ hε hε' hχ hsep)

theorem prL_zero (f : (Fin 3 → ℝ) → ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ)
    (z : Fin 3 → ℝ) (χ : (Fin 3 → ℝ) → ℝ) (η : ℝ)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - z) ⬝ᵥ (x - z) → χ x = 0)
    (hsep : ∀ x : Fin 3 → ℝ, (x - z) ⬝ᵥ (x - z) < η ^ 2 → |f z| / 2 < |f x|)
    (hlen : ∀ j : Fin n, 0 < len j)
    (harc : ∀ (j : Fin n) (t : ℝ), 0 ≤ t → t ≤ len j → f (γ j t) = 0)
    (hz : 0 < |f z|) : prL n γ len χ = 0 := by
  have hterm : ∀ j : Fin n, ∫ t in (0:ℝ)..len j, χ (γ j t) = 0 := by
    intro j
    calc
      _ = ∫ t in (0:ℝ)..len j, (0:ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (hlen j).le] at ht
    exact chi_zero_at hχ hsep (harc j t ht.1 ht.2) hz
  unfold prL
  simp [hterm]

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
    ∀ (κ r : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ → 0 < r →
      c2ArcSystem {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} (∑ j, len j) κ r n γ len →
    ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → f z ≠ 0 → prLocalAt f n γ len z := by
  intro f A B l hpr κ r n γ len hκ hr harc z hz hne
  obtain ⟨hC2, -, -, -⟩ := hpr
  obtain ⟨η, hηpos, hη⟩ := sep_eta f hC2 z hne
  refine ⟨η, hηpos, ?_⟩
  intro χ hcont hsupp
  have hL : prL n γ len χ = 0 :=
    prL_zero f n γ len z χ η hsupp hη (fun j => harc.1 j)
      (fun j t h1 h2 => (harc.2.2.2.1 j t h1 h2).2) (abs_pos.mpr hne)
  have hE : (fun _ : ℝ => prL n γ len χ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ => prI f χ ε) := by
    have hIoo : Set.Ioo 0 (|f z|) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (abs_pos.mpr hne)
    filter_upwards [hIoo] with ε hε
    exact hL.trans (prI_zero f χ z η ε hε.1 hε.2 hsupp hη).symm
  exact Filter.Tendsto.congr' hE tendsto_const_nhds


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lo_far
