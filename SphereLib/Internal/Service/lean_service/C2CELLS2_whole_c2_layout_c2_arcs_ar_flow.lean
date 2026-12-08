import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flowDefs

/-! node C2CELLS2_whole_c2_layout_c2_arcs_ar_flow assembled -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow

/-! ## Geodesic distance and chords (verified) -/

theorem dot_bounds (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    -1 ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_le_one x y hx hy

theorem gd_eq (x y : Fin 3 → ℝ) : c2gd x y = Real.arccos (x ⬝ᵥ y) := rfl

theorem gd_nonneg (x y : Fin 3 → ℝ) : 0 ≤ c2gd x y := Real.arccos_nonneg _

theorem gd_le_pi (x y : Fin 3 → ℝ) : c2gd x y ≤ Real.pi := Real.arccos_le_pi _

theorem gd_symm (x y : Fin 3 → ℝ) : c2gd x y = c2gd y x := by
  show Real.arccos (x ⬝ᵥ y) = Real.arccos (y ⬝ᵥ x)
  rw [dotProduct_comm]

theorem gd_self (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) : c2gd x x = 0 := by
  show Real.arccos (x ⬝ᵥ x) = 0
  rw [hx, Real.arccos_one]

theorem cos_gd (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    Real.cos (c2gd x y) = x ⬝ᵥ y := by
  have h := dot_bounds x y hx hy
  show Real.cos (Real.arccos (x ⬝ᵥ y)) = _
  exact Real.cos_arccos h.1 h.2

theorem sub_dot_sub (x y : Fin 3 → ℝ) :
    (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

theorem chord_sq (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (x - y) ⬝ᵥ (x - y) = 2 - 2 * (x ⬝ᵥ y) := by
  rw [sub_dot_sub, hx, hy]
  ring

theorem dot_sub_nonneg (x y : Fin 3 → ℝ) : 0 ≤ (x - y) ⬝ᵥ (x - y) :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg (x - y)

theorem sin_half_gd (x y : Fin 3 → ℝ) :
    Real.sin (c2gd x y / 2) = Real.sqrt ((1 - Real.cos (c2gd x y)) / 2) := by
  refine Real.sin_half_eq_sqrt (gd_nonneg x y) ?_
  have h1 : c2gd x y ≤ Real.pi := gd_le_pi x y
  have h2 : Real.pi ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
  linarith

theorem chord_two_sin (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    Real.sqrt ((x - y) ⬝ᵥ (x - y)) = 2 * Real.sin (c2gd x y / 2) := by
  have hnn : 0 ≤ (x - y) ⬝ᵥ (x - y) := dot_sub_nonneg x y
  have hb := dot_bounds x y hx hy
  have hcos : Real.cos (c2gd x y) = x ⬝ᵥ y := cos_gd x y hx hy
  have hsq1 : (Real.sqrt ((x - y) ⬝ᵥ (x - y))) ^ 2 = 2 - 2 * (x ⬝ᵥ y) := by
    rw [Real.sq_sqrt hnn, chord_sq x y hx hy]
  have hsq2 : (2 * Real.sin (c2gd x y / 2)) ^ 2 = 2 - 2 * (x ⬝ᵥ y) := by
    rw [sin_half_gd, mul_pow]
    have hs : (Real.sqrt ((1 - Real.cos (c2gd x y)) / 2)) ^ 2 = (1 - Real.cos (c2gd x y)) / 2 :=
      Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
    rw [hs, hcos]
    ring
  have h2nn : 0 ≤ 2 * Real.sin (c2gd x y / 2) := by
    rw [sin_half_gd]
    positivity
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) h2nn).1 (hsq1.trans hsq2.symm)

theorem chord_le_gd (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    Real.sqrt ((x - y) ⬝ᵥ (x - y)) ≤ c2gd x y := by
  have hb := dot_bounds x y hx hy
  rw [chord_two_sin x y hx hy]
  have hsn : 0 ≤ Real.sin (c2gd x y / 2) := by rw [sin_half_gd]; positivity
  have hst : Real.sin (c2gd x y / 2) ≤ c2gd x y / 2 :=
    Real.sin_le (div_nonneg (gd_nonneg x y) (by norm_num))
  linarith

theorem gd_le_pi_div_two_chord (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    c2gd x y ≤ Real.pi / 2 * Real.sqrt ((x - y) ⬝ᵥ (x - y)) := by
  have hchord : Real.sqrt ((x - y) ⬝ᵥ (x - y)) = 2 * Real.sin (c2gd x y / 2) :=
    chord_two_sin x y hx hy
  have hge0 : 0 ≤ c2gd x y := gd_nonneg x y
  have hle2 : c2gd x y / 2 ≤ Real.pi / 2 := by have h := gd_le_pi x y; linarith
  have hsin : (2 / Real.pi) * (c2gd x y / 2) ≤ Real.sin (c2gd x y / 2) :=
    Real.mul_le_sin (div_nonneg hge0 (by norm_num)) hle2
  have hstep : 2 * (c2gd x y / 2) ≤ Real.pi * Real.sin (c2gd x y / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsin (le_of_lt Real.pi_pos)
    have hcan : Real.pi * ((2 / Real.pi) * (c2gd x y / 2)) = 2 * (c2gd x y / 2) := by
      field_simp [Real.pi_ne_zero]
    rwa [hcan] at hmul
  calc c2gd x y = 2 * (c2gd x y / 2) := by ring
    _ ≤ Real.pi * Real.sin (c2gd x y / 2) := hstep
    _ = Real.pi / 2 * (2 * Real.sin (c2gd x y / 2)) := by ring
    _ = Real.pi / 2 * Real.sqrt ((x - y) ⬝ᵥ (x - y)) := by rw [← hchord]

/-! ## The gradient and the unit tangent field (verified) -/

theorem basis_expand (v : Fin 3 → ℝ) : v = ∑ i : Fin 3, v i • Pi.single i (1:ℝ) := by
  funext j
  have hsum : (∑ i : Fin 3, v i • Pi.single i (1:ℝ)) j
      = ∑ i : Fin 3, (v i • Pi.single i (1:ℝ)) j := Finset.sum_apply j Finset.univ _
  rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp

theorem fderiv_dot_grad (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) :
    fderiv ℝ f x v = c2Grad f x ⬝ᵥ v := by
  have hv := basis_expand v
  calc fderiv ℝ f x v
      = fderiv ℝ f x (∑ i : Fin 3, v i • Pi.single i (1:ℝ)) := by rw [← hv]
    _ = ∑ i : Fin 3, fderiv ℝ f x (v i • Pi.single i (1:ℝ)) :=
        map_sum (fderiv ℝ f x) (fun i => v i • Pi.single i (1:ℝ)) Finset.univ
    _ = ∑ i : Fin 3, v i * fderiv ℝ f x (Pi.single i (1:ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [map_smul, smul_eq_mul]
    _ = c2Grad f x ⬝ᵥ v := by
        simp only [c2Grad, dotProduct]
        exact Finset.sum_congr rfl (fun i _hi => by ring)

theorem c2T_dot_x (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) : c2T f x ⬝ᵥ x = 0 := by
  simp only [c2T, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (c2Grad f x) x, hx]
  ring

theorem c2Nrm_eq (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    c2Nrm f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x := by
  show (Real.sqrt ((c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) ⬝ᵥ (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x)))⁻¹ •
      (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) = _
  rfl

theorem c2Nrm_dot_x (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    c2Nrm f x ⬝ᵥ x = 0 := by
  rw [c2Nrm_eq, smul_dotProduct, smul_eq_mul, c2T_dot_x f x hx, mul_zero]

theorem c2Nrm_dot_self (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : c2Nrm f x ⬝ᵥ c2Nrm f x = 1 := by
  rw [c2Nrm_eq, smul_dotProduct, smul_eq_mul, dotProduct_smul, smul_eq_mul]
  have hsq : (Real.sqrt (c2T f x ⬝ᵥ c2T f x)) ^ 2 = c2T f x ⬝ᵥ c2T f x :=
    Real.sq_sqrt (le_of_lt ht)
  have hne : Real.sqrt (c2T f x ⬝ᵥ c2T f x) ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  calc (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ *
        ((Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ * (c2T f x ⬝ᵥ c2T f x))
      = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ *
        ((Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ * (Real.sqrt (c2T f x ⬝ᵥ c2T f x)) ^ 2) := by rw [hsq]
    _ = 1 := by field_simp [hne]

theorem cross_first (s : ℝ) (u v : Fin 3 → ℝ) : crossProduct (s • u) v = s • crossProduct u v := by
  rw [map_smul]
  rfl

theorem cross_sub (u w v : Fin 3 → ℝ) :
    crossProduct (u - w) v = crossProduct u v - crossProduct w v := by
  rw [map_sub]
  rfl

theorem c2X_eq (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    c2X f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • (c2Grad f x ⨯₃ x) := by
  have hA : c2Nrm f x = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x := c2Nrm_eq f x
  calc c2X f x = crossProduct (c2Nrm f x) x := rfl
    _ = crossProduct ((Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x) x := by rw [hA]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • crossProduct (c2T f x) x := cross_first _ _ _
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        crossProduct (c2Grad f x - (c2Grad f x ⬝ᵥ x) • x) x := rfl
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - crossProduct ((c2Grad f x ⬝ᵥ x) • x) x) := by rw [cross_sub]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - (c2Grad f x ⬝ᵥ x) • crossProduct x x) := by rw [cross_first]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ •
        (crossProduct (c2Grad f x) x - (c2Grad f x ⬝ᵥ x) • 0) := by rw [cross_self]
    _ = (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • crossProduct (c2Grad f x) x := by
        rw [smul_zero, sub_zero]

theorem X_dot_x (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : x ⬝ᵥ c2X f x = 0 := by
  show x ⬝ᵥ crossProduct (c2Nrm f x) x = 0
  exact dot_cross_self (c2Nrm f x) x

theorem grad_dot_X (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : c2Grad f x ⬝ᵥ c2X f x = 0 := by
  rw [c2X_eq, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero]

theorem X_dot_X (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : c2X f x ⬝ᵥ c2X f x = 1 := by
  show crossProduct (c2Nrm f x) x ⬝ᵥ crossProduct (c2Nrm f x) x = 1
  have hn : c2Nrm f x ⬝ᵥ c2Nrm f x = 1 := c2Nrm_dot_self f x ht
  have hn0 : c2Nrm f x ⬝ᵥ x = 0 := c2Nrm_dot_x f x hx
  have h1 := cross_dot_cross (c2Nrm f x) x (c2Nrm f x) x
  have h2 : x ⬝ᵥ c2Nrm f x = c2Nrm f x ⬝ᵥ x := dotProduct_comm x (c2Nrm f x)
  rw [hn, hx, hn0, h2, hn0] at h1
  linarith

theorem fderiv_X_zero (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    fderiv ℝ f x (c2X f x) = 0 := by
  rw [fderiv_dot_grad, grad_dot_X]

theorem dot_sq_sub (u v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    (u - (u ⬝ᵥ v) • v) ⬝ᵥ (u - (u ⬝ᵥ v) • v) = u ⬝ᵥ u - (u ⬝ᵥ v) ^ 2 := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v u, hv]
  ring

theorem cs_dot_le_sqrt (u v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) := by
  have hnn : 0 ≤ (u - (u ⬝ᵥ v) • v) ⬝ᵥ (u - (u ⬝ᵥ v) • v) :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg _
  rw [dot_sq_sub u v hv] at hnn
  have hs : 0 ≤ u ⬝ᵥ u :=
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_self_nonneg u
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (Real.sqrt (u ⬝ᵥ u)) ^ 2 := by rw [Real.sq_sqrt hs]; linarith
  exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

theorem tang_grad_bound (f : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) (l : ℝ)
    (hv : v ⬝ᵥ v = 1) (hvx : v ⬝ᵥ x = 0) (hdv : l ≤ fderiv ℝ f x v) :
    l ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := by
  have key : fderiv ℝ f x v = c2Grad f x ⬝ᵥ v := fderiv_dot_grad f x v
  have htv : c2T f x ⬝ᵥ v = c2Grad f x ⬝ᵥ v := by
    simp only [c2T, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm x v, hvx, mul_zero, sub_zero]
  have h2 : |c2T f x ⬝ᵥ v| ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := cs_dot_le_sqrt (c2T f x) v hv
  have h1 : l ≤ c2T f x ⬝ᵥ v := by rw [htv, ← key]; exact hdv
  have h3 : c2T f x ⬝ᵥ v ≤ |c2T f x ⬝ᵥ v| := le_abs_self _
  exact le_trans (le_trans h1 h3) h2

/-! ## Compactness of the zero set (from SphereLib, leaf ar_compact) -/

theorem z_compact (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    IsCompact {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_compact.main f hf

/-! ## The two analytic gaps.  GAP 1: the complete flow of the unit tangent field
`c2X f = c2Nrm f x × x` along `Z = {x | x·x = 1 ∧ f x = 0}`: existence for all times, the
group law, and invariance of `Z` (which is where Picard-Lindelöf, invariance of the sphere
and of the level set, and globalisation by compactness would go).  GAP 2: the metric content
(unit speed up to `κ s ^ 2`, and reachability of nearby points of `Z`, which is the local
graph statement: near a point of `Z`, `Z` is one graph traced at unit speed). -/

theorem flow_gen :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v),
      ∃ (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (r : ℝ), 0 < r ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ t, Φ z t ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, Φ z 0 = z) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s t, Φ (Φ z s) t = Φ z (s + t)) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s, HasDerivAt (fun t => Φ z t) (c2X f (Φ z s)) s) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_gen.main <;> assumption)

theorem flow_metrics :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (r : ℝ)
    (hinv : ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ t, Φ z t ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0})
    (hid : ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, Φ z 0 = z)
    (hgrp : ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s t, Φ (Φ z s) t = Φ z (s + t))
    (hode : ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s, HasDerivAt (fun t => Φ z t) (c2X f (Φ z s)) s),
      ∃ (κ r' : ℝ), 0 ≤ κ ∧ 0 < r' ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ s, |s| ≤ r' →
        c2gd z (Φ z s) ≤ |s| ∧ |s| ≤ c2gd z (Φ z s) + κ * s ^ 2) ∧
      (∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, ∀ w ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0},
        c2gd z w < r' → ∃ s, |s| ≤ 2 * c2gd z w ∧ Φ z s = w) := by first | exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.main | (apply SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow_flow_metrics.main <;> assumption)

/-! ## Reduction (verified): the two gaps imply `main`. -/

theorem main (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ) (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hbd : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) :
    ∃ (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ), 0 ≤ κ ∧ 0 < r ∧
      c2Flow {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0} Φ κ r := by
  obtain ⟨Φ, r, hr, hinv, hid, hgrp, hode⟩ := flow_gen f l hf hl htr
  obtain ⟨κ, r', hk, hr', hunit, hreach⟩ :=
    flow_metrics f A B l hf hl hbd htr Φ r hinv hid hgrp hode
  exact ⟨Φ, κ, r', hk, hr', hinv, hid, hgrp, hunit, hreach⟩

/-! ## C^1 regularity of the field (verified) -/

theorem c2_fderiv_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => fderiv ℝ f x) := by
  have h2 : ContDiff ℝ 2 (Function.uncurry (fun (_ y : Fin 3 → ℝ) => f y)) := by
    show ContDiff ℝ 2 (f ∘ Prod.snd)
    exact hf.comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x : Fin 3 → ℝ)) := contDiff_id
  exact ContDiff.fderiv (m := 2) (n := 1) h2 h1 (by norm_num)

theorem c2_grad_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (c2Grad f) := by
  have h1 := c2_fderiv_contDiff f hf
  rw [contDiff_pi]
  intro i
  exact ContDiff.clm_apply h1 contDiff_const

theorem c2_gradcoord_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2Grad f x i) := by
  have h1 := c2_fderiv_contDiff f hf
  exact ContDiff.clm_apply h1 contDiff_const

theorem c2_fderiv_self_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => fderiv ℝ f x x) := by
  exact ContDiff.clm_apply (c2_fderiv_contDiff f hf) contDiff_id

theorem c2T_contDiff (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x) := by
  have key : (fun x : Fin 3 → ℝ => c2T f x)
      = fun x => c2Grad f x - (fderiv ℝ f x x) • x := by
    funext x
    show c2Grad f x - (c2Grad f x ⬝ᵥ x) • x = c2Grad f x - (fderiv ℝ f x x) • x
    rw [fderiv_dot_grad f x x]
  rw [key]
  exact ContDiff.sub (c2_grad_contDiff f hf)
    (ContDiff.smul (c2_fderiv_self_contDiff f hf) contDiff_id)

theorem c2Nrm_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : ContDiffAt ℝ 1 (c2Nrm f) x := by
  have hg := c2T_contDiff f hf
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x i) :=
    fun i => contDiff_pi.mp hg i
  have hdot : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => c2T f x ⬝ᵥ c2T f x) :=
    ContDiff.sum (fun i _ => ContDiff.mul (hcoord i) (hcoord i))
  have hsq : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => Real.sqrt (c2T f y ⬝ᵥ c2T f y)) x :=
    ContDiffAt.sqrt hdot.contDiffAt (ne_of_gt ht)
  have hne : Real.sqrt (c2T f x ⬝ᵥ c2T f x) ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hinv : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => (Real.sqrt (c2T f y ⬝ᵥ c2T f y))⁻¹) x :=
    ContDiffAt.inv hsq hne
  have hsm : ContDiffAt ℝ 1
      (fun y : Fin 3 → ℝ => (Real.sqrt (c2T f y ⬝ᵥ c2T f y))⁻¹ • c2T f y) x :=
    ContDiffAt.smul hinv hg.contDiffAt
  have hcn : c2Nrm f
      = fun x => (Real.sqrt (c2T f x ⬝ᵥ c2T f x))⁻¹ • c2T f x :=
    funext (fun x => c2Nrm_eq f x)
  rw [hcn]
  exact hsm

theorem c2Nrm_coord_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y i) x :=
  contDiffAt_pi.mp (c2Nrm_contDiffAt f hf x ht) i


theorem c2X_coord_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2X f y i) x := by
  have hn : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y j) x :=
    c2Nrm_coord_contDiffAt f hf x ht
  have hid : ContDiffAt ℝ 1 (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) x := ContDiff.contDiffAt contDiff_id
  have hco : ∀ j : Fin 3, ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => y j) x :=
    fun j => contDiffAt_pi.mp hid j
  fin_cases i
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 1 * y 2 - c2Nrm f y 2 * y 1) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 1) (hco 2)) (ContDiffAt.mul (hn 2) (hco 1))
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 2 * y 0 - c2Nrm f y 0 * y 2) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 2) (hco 0)) (ContDiffAt.mul (hn 0) (hco 2))
  · show ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ => c2Nrm f y 0 * y 1 - c2Nrm f y 1 * y 0) x
    exact ContDiffAt.sub (ContDiffAt.mul (hn 0) (hco 1)) (ContDiffAt.mul (hn 1) (hco 0))

theorem c2X_contDiffAt (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ)
    (ht : 0 < c2T f x ⬝ᵥ c2T f x) : ContDiffAt ℝ 1 (c2X f) x :=
  contDiffAt_pi.mpr (c2X_coord_contDiffAt f hf x ht)

theorem c2X_contDiffAt_on_Z (f : (Fin 3 → ℝ) → ℝ) (l : ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hfx : f x = 0) : ContDiffAt ℝ 1 (c2X f) x := by
  obtain ⟨v, hv, hvx, hle⟩ := htr x hx hfx
  have hsq : l ≤ Real.sqrt (c2T f x ⬝ᵥ c2T f x) := tang_grad_bound f x v l hv hvx hle
  have hpos : 0 < Real.sqrt (c2T f x ⬝ᵥ c2T f x) := lt_of_lt_of_le hl hsq
  exact c2X_contDiffAt f hf x (Real.sqrt_pos.mp hpos)


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_flow
