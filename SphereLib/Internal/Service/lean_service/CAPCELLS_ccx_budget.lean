import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.CAPCELLSDefs
import SphereLib.Internal.Service.lean_service.HEMICELLS_whole
import SphereLib.Internal.Service.lean_service.CAPSLIVER_whole
import SphereLib.Internal.Service.lean_service.COMPCELLS_whole
open Matrix
open SphereLib.Internal.Service.lean_service.CAPCELLSDefs

/-! leaf CAPCELLS_ccx_budget of blueprint CAPCELLS -/

namespace SphereLib.Internal.Service.lean_service.CAPCELLS_ccx_budget

theorem ccx_w_pos (Θ δ : ℝ) (hδ0 : 0 < δ) (hs : 0 < Real.sin Θ) : 0 < wOf Θ δ := by
  dsimp [wOf]
  exact div_pos hδ0 (mul_pos (by norm_num : (0:ℝ) < 2) hs)

theorem ccx_w_two (Θ δ : ℝ) : 2 * wOf Θ δ = δ / Real.sin Θ := by
  dsimp [wOf]
  by_cases h : Real.sin Θ = 0
  · simp [h]
  · field_simp [h]

theorem ccx_m_bounds (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ) :
    ((mOf Θ δ : ℝ)) ≤ 2 * Real.pi * Real.sin Θ / δ ∧
      2 * Real.pi * Real.sin Θ / δ < (mOf Θ δ : ℝ) + 1 := by
  have hsnn : 0 ≤ Real.sin Θ := Real.sin_nonneg_of_mem_Icc ⟨hΘ.le, hΘπ.le⟩
  exact ⟨Nat.floor_le (div_nonneg (mul_nonneg (by positivity) hsnn) (le_of_lt hδ0)),
    Nat.lt_floor_add_one _⟩

theorem ccx_cut_le (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ) :
    cutOf Θ δ (mOf Θ δ) ≤ 2 * Real.pi ∧ 2 * Real.pi < cutOf Θ δ (mOf Θ δ + 1) := by
  have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have h := ccx_m_bounds Θ δ hΘ hΘπ hδ0
  have hw : 0 < 2 * wOf Θ δ := mul_pos (by norm_num) (ccx_w_pos Θ δ hδ0 hs)
  have hkey : 2 * wOf Θ δ * (2 * Real.pi * Real.sin Θ / δ) = 2 * Real.pi := by
    rw [ccx_w_two]
    field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs, ne_of_gt hδ0]
  constructor
  · dsimp [cutOf]
    rw [← hkey]
    exact mul_le_mul_of_nonneg_left h.1 (le_of_lt hw)
  · have h1 : 2 * Real.pi * Real.sin Θ / δ < ((mOf Θ δ : ℝ) + 1) := h.2
    have hlt := mul_lt_mul_of_pos_left h1 hw
    dsimp [cutOf]
    rw [Nat.cast_add, Nat.cast_one, ← hkey]
    exact hlt

theorem ccx_cut_mem (Θ δ : ℝ) (j : ℕ) (hj : j ≤ mOf Θ δ) :
    seamOf Θ δ j = cutOf Θ δ j := by
  dsimp [seamOf]
  simp [hj]

theorem ccx_cut_wrap (Θ δ : ℝ) : seamOf Θ δ (mOf Θ δ + 1) = 2 * Real.pi := by
  dsimp [seamOf]
  simp


theorem ccx_sin_half (Θ u θ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hu : 0 ≤ u)
    (hu' : u < Real.sin Θ / 64) (h : |θ - Θ| ≤ u) : Real.sin Θ / 2 ≤ Real.sin θ := by
  have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have hl := Real.abs_sin_sub_sin_le θ Θ
  have h2 : |Real.sin θ - Real.sin Θ| ≤ u := le_trans hl h
  have h3 : Real.sin Θ - Real.sin θ ≤ u := by
    have := (abs_le.mp h2).1
    linarith
  linarith

theorem ccx_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem ccx_circ_mem (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2 * Real.pi)
    (hy : 0 ≤ y) (hy' : y ≤ 2 * Real.pi) :
    0 ≤ circOf x y ∧ circOf x y ≤ Real.pi ∧
      |Real.sin ((x - y) / 2)| = Real.sin (circOf x y / 2) := by
  have hxy : |x - y| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin : 0 ≤ min |x - y| (2 * Real.pi - |x - y|) :=
    le_min_iff.mpr ⟨abs_nonneg _, by linarith⟩
  have hmin2 : min |x - y| (2 * Real.pi - |x - y|) ≤ Real.pi := by
    rcases le_total |x - y| Real.pi with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  refine ⟨hmin, hmin2, ?_⟩
  have habs := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.abs_sin_half (x - y) hxy
  rw [habs]
  show Real.sin (|x - y| / 2) = Real.sin (min |x - y| (2 * Real.pi - |x - y|) / 2)
  rcases le_total |x - y| Real.pi with h | h
  · have e1 : min |x - y| (2 * Real.pi - |x - y|) = |x - y| := min_eq_left (by linarith)
    rw [e1]
  · have e1 : min |x - y| (2 * Real.pi - |x - y|) = 2 * Real.pi - |x - y| :=
      min_eq_right (by linarith)
    rw [e1]
    have h3 : (2 * Real.pi - |x - y|) / 2 = Real.pi - |x - y| / 2 := by ring
    have h2 : Real.sin (|x - y| / 2) = Real.sin ((2 * Real.pi - |x - y|) / 2) := by
      rw [h3, Real.sin_pi_sub]
    rw [h2]

/-- the spherical distance of two points in the coordinate box is at most `π` -/
theorem ccx_sd_le_pi (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ Real.pi :=
  Real.arccos_le_pi (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))

theorem ccx_sin_self_le (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ Real.pi) :
    Real.sin (v / 2) ≤ v / 2 := by
  have h1 : 0 ≤ v / 2 := by positivity
  have h2 : Real.sin (v / 2) ≤ |Real.sin (v / 2)| := le_abs_self _
  have h3 : |Real.sin (v / 2)| ≤ |v / 2| :=
    SphereLib.Internal.Service.lean_service.CAPSLIVER_whole.cs_sin_abs _
  rw [abs_of_nonneg h1] at h3
  linarith

theorem ccx_sin_self_sq (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ Real.pi) :
    Real.sin (v / 2) ^ 2 ≤ (v / 2) ^ 2 := by
  have h1 : 0 ≤ v / 2 := by positivity
  have h2 : Real.sin (v / 2) ≤ v / 2 := ccx_sin_self_le v hv hv'
  have h3 : 0 ≤ Real.sin (v / 2) := by
    apply Real.sin_nonneg_of_mem_Icc
    refine ⟨h1, ?_⟩
    have : 0 < Real.pi := Real.pi_pos
    nlinarith
  have e1 : Real.sin (v / 2) ^ 2 = Real.sin (v / 2) * Real.sin (v / 2) := by ring
  have e2 : (v / 2) ^ 2 = (v / 2) * (v / 2) := by ring
  rw [e1, e2]
  exact mul_le_mul h2 h2 h3 h1

theorem ccx_half_id (φ φ' : ℝ) :
    (Real.cos φ - Real.cos φ') ^ 2 + (Real.sin φ - Real.sin φ') ^ 2
      = 4 * Real.sin ((φ - φ') / 2) ^ 2 := by
  have e1 : (Real.cos φ - Real.cos φ') ^ 2 + (Real.sin φ - Real.sin φ') ^ 2
      = 2 - 2 * Real.cos (φ - φ') := by
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq φ']
  rw [e1]
  exact SphereLib.Internal.Service.lean_service.HEMICELLS_whole.half_sin_sq _

theorem ccx_sd_eq (θ φ θ' φ' : ℝ) :
    (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      + (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2
    = 4 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) ^ 2
      - (Real.cos θ - Real.cos θ') ^ 2 := by
  have hsq := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.sq_exp θ φ θ' φ'
  have hcos : Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
    have hA2 := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.A_range θ φ θ' φ'
    unfold SphereLib.Slepian.sphereDist
    exact Real.cos_arccos hA2.1 hA2.2
  have hsd : 2 - 2 * (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))
      = 4 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) ^ 2 := by
    rw [← hcos]
    exact SphereLib.Internal.Service.lean_service.HEMICELLS_whole.half_sin_sq _
  nlinarith [hsq, hsd]

/-- squared term bound: the cross terms are small when both points are in the band -/
theorem ccx_cross2 (θ θ' φ φ' u : ℝ) (hu : 0 ≤ u)
    (hW : |Real.sin θ - Real.sin θ'| ≤ 2 * u)
    (hQ : (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      + (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2 ≤ u ^ 2) :
    (Real.sin θ) ^ 2 * ((Real.cos φ - Real.cos φ') ^ 2 + (Real.sin φ - Real.sin φ') ^ 2)
      ≤ 10 * u ^ 2 := by
  have hX : Real.sin θ * (Real.cos φ - Real.cos φ')
      = (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ')
        + (Real.sin θ' - Real.sin θ) * Real.cos φ' := by ring
  have hY : Real.sin θ * (Real.sin φ - Real.sin φ')
      = (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ')
        + (Real.sin θ' - Real.sin θ) * Real.sin φ' := by ring
  have e1 := ccx_sq_le (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ')
    ((Real.sin θ' - Real.sin θ) * Real.cos φ')
  have e2 := ccx_sq_le (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ')
    ((Real.sin θ' - Real.sin θ) * Real.sin φ')
  have e3 : ((Real.sin θ' - Real.sin θ) * Real.cos φ') ^ 2
      + ((Real.sin θ' - Real.sin θ) * Real.sin φ') ^ 2
      = (Real.sin θ' - Real.sin θ) ^ 2 := by
    have k1 : ((Real.sin θ' - Real.sin θ) * Real.cos φ') ^ 2
        = (Real.sin θ' - Real.sin θ) ^ 2 * Real.cos φ' ^ 2 := by ring
    have k2 : ((Real.sin θ' - Real.sin θ) * Real.sin φ') ^ 2
        = (Real.sin θ' - Real.sin θ) ^ 2 * Real.sin φ' ^ 2 := by ring
    rw [k1, k2, ← mul_add]
    have k3 : Real.cos φ' ^ 2 + Real.sin φ' ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq φ']
    rw [k3, mul_one]
  have hW2 : (Real.sin θ' - Real.sin θ) ^ 2 ≤ (2 * u) ^ 2 := by
    have h1 : |Real.sin θ' - Real.sin θ| ≤ |2 * u| := by
      rw [abs_sub_comm (Real.sin θ') (Real.sin θ),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * u)]
      exact hW
    have h3 := sq_le_sq.mpr h1
    exact h3
  nlinarith [hQ, hX, hY, e1, e2, e3, hW2]

theorem ccx_pi_sq : Real.pi ^ 2 ≤ 16 := by
  have h1 : (0:ℝ) ≤ 4 - Real.pi := by
    have := Real.pi_lt_four
    linarith
  have h2 : (0:ℝ) ≤ 4 + Real.pi := by
    have := Real.pi_pos
    linarith
  have := mul_nonneg h1 h2
  nlinarith

/-- the two-point cross term is at most `u ^ 2` at spherical distance `u` -/
theorem ccx_q_bound (Θ u θ φ θ' φ' : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hu : 0 ≤ u) (hu' : u < Real.sin Θ / 64)
    (hθ : |θ - Θ| ≤ u) (hθ' : |θ' - Θ| ≤ u)
    (hd : SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ u) :
    (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      + (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2 ≤ u ^ 2 := by
  have hv : 0 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := Real.arccos_nonneg _
  have hsdmax : SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ Real.pi := ccx_sd_le_pi θ φ θ' φ'
  have hz : (0:ℝ) ≤ (Real.cos θ - Real.cos θ') ^ 2 := sq_nonneg _
  have hsq2 : Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) ^ 2
      ≤ (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) ^ 2 :=
    ccx_sin_self_sq _ hv hsdmax
  have hcore := ccx_sd_eq θ φ θ' φ'
  have hv2 : SphereLib.Slepian.sphereDist θ φ θ' φ' ^ 2 ≤ u ^ 2 := by
    have h1 : (SphereLib.Slepian.sphereDist θ φ θ' φ' - u)
        * (SphereLib.Slepian.sphereDist θ φ θ' φ' + u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith [hcore, hsq2, hz, hv2]

/-- the sine of the half longitude separation is small -/
theorem ccx_sin2_bound (Θ u θ φ φ' : ℝ) (hs : 0 < Real.sin Θ) (hu : 0 ≤ u)
    (hA : Real.sin Θ / 2 ≤ Real.sin θ)
    (hcr : (Real.sin θ) ^ 2 * ((Real.cos φ - Real.cos φ') ^ 2
      + (Real.sin φ - Real.sin φ') ^ 2) ≤ 10 * u ^ 2) :
    4 * Real.sin ((φ - φ') / 2) ^ 2 ≤ 40 * u ^ 2 / Real.sin Θ ^ 2 := by
  have hhalf := ccx_half_id φ φ'
  have hsin2 : 0 < (Real.sin θ) ^ 2 := by nlinarith [hA, hs]
  have h1 : 4 * Real.sin ((φ - φ') / 2) ^ 2 * (Real.sin θ) ^ 2 ≤ 10 * u ^ 2 := by
    rw [← hhalf, mul_comm]
    exact hcr
  have h2 : 4 * Real.sin ((φ - φ') / 2) ^ 2 ≤ 10 * u ^ 2 / (Real.sin θ) ^ 2 :=
    (le_div_iff₀ hsin2).mpr h1
  have h3 : 10 * u ^ 2 / (Real.sin θ) ^ 2 ≤ 40 * u ^ 2 / Real.sin Θ ^ 2 := by
    have hb : Real.sin Θ ^ 2 / 4 ≤ (Real.sin θ) ^ 2 := by nlinarith [hA]
    have hc : 0 < Real.sin Θ ^ 2 / 4 := by nlinarith [hs]
    calc 10 * u ^ 2 / (Real.sin θ) ^ 2
        ≤ 10 * u ^ 2 / (Real.sin Θ ^ 2 / 4) := by gcongr
      _ = 40 * u ^ 2 / Real.sin Θ ^ 2 := by
        field_simp
        ring
  linarith

/-- final squaring step in terms of the circle distance `d` -/
theorem ccx_sq4_bound (Θ u d : ℝ) (hs : 0 < Real.sin Θ) (hu : 0 ≤ u)
    (hd0 : 0 ≤ d) (hsq5 : (d / Real.pi) ^ 2 ≤ 10 * u ^ 2 / Real.sin Θ ^ 2) :
    d ^ 2 * Real.sin Θ ^ 2 ≤ (16 * u) ^ 2 := by
  have hA1 : d ^ 2 * Real.sin Θ ^ 2
      = ((d / Real.pi) ^ 2) * (Real.pi ^ 2 * Real.sin Θ ^ 2) := by
    field_simp [Real.pi_pos.ne', show Real.sin Θ ≠ 0 from ne_of_gt hs]
  have hA3 : (10 * u ^ 2 / Real.sin Θ ^ 2) * (Real.pi ^ 2 * Real.sin Θ ^ 2)
      = 10 * u ^ 2 * Real.pi ^ 2 := by
    field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs]
  have hn : (0:ℝ) ≤ Real.pi ^ 2 * Real.sin Θ ^ 2 := by nlinarith [sq_nonneg (Real.sin Θ)]
  have hA2 : ((d / Real.pi) ^ 2) * (Real.pi ^ 2 * Real.sin Θ ^ 2)
      ≤ (10 * u ^ 2 / Real.sin Θ ^ 2) * (Real.pi ^ 2 * Real.sin Θ ^ 2) :=
    mul_le_mul_of_nonneg_right hsq5 hn
  have hA5 : 10 * u ^ 2 * Real.pi ^ 2 ≤ 160 * u ^ 2 := by
    nlinarith [ccx_pi_sq, sq_nonneg u]
  have hA6 : (160:ℝ) * u ^ 2 ≤ (16 * u) ^ 2 := by nlinarith [sq_nonneg u]
  rw [← hA1, hA3] at hA2
  nlinarith [hA2, hA5, hA6]

/-- wrapped longitude separation of two nearby points is at most `16 u / sin Θ` -/
theorem ccx_sepd (Θ u θ φ θ' φ' : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hu : 0 ≤ u) (hu' : u < Real.sin Θ / 64)
    (hθ : |θ - Θ| ≤ u) (hθ' : |θ' - Θ| ≤ u)
    (hθb : 0 ≤ θ) (hθb' : θ ≤ Real.pi) (hθ'b : 0 ≤ θ') (hθ'b' : θ' ≤ Real.pi)
    (hφb : 0 ≤ φ) (hφb' : φ ≤ 2 * Real.pi) (hφ'b : 0 ≤ φ') (hφ'b' : φ' ≤ 2 * Real.pi)
    (hd : SphereLib.Slepian.sphereDist θ φ θ' φ' ≤ u) :
    circOf φ φ' ≤ 16 * u / Real.sin Θ := by
  have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have hA : Real.sin Θ / 2 ≤ Real.sin θ := ccx_sin_half Θ u θ hΘ hΘπ hu hu' hθ
  have hW : |Real.sin θ - Real.sin θ'| ≤ 2 * u := by
    have h1 : |Real.sin θ - Real.sin θ'| ≤ |θ - θ'| := Real.abs_sin_sub_sin_le θ θ'
    have h2 : |θ - θ'| ≤ 2 * u := by
      have e1 : |θ - θ'| ≤ |θ - Θ| + |Θ - θ'| := abs_sub_le θ Θ θ'
      have e2 : |Θ - θ'| = |θ' - Θ| := abs_sub_comm Θ θ'
      linarith
    linarith
  have hQ := ccx_q_bound Θ u θ φ θ' φ' hΘ hΘπ hu hu' hθ hθ' hd
  have hcr := ccx_cross2 θ θ' φ φ' u hu hW hQ
  have h4 := ccx_sin2_bound Θ u θ φ φ' hs hu hA hcr
  have h4' : Real.sin ((φ - φ') / 2) ^ 2 ≤ 10 * u ^ 2 / Real.sin Θ ^ 2 := by
    have k1 : (4:ℝ) * Real.sin ((φ - φ') / 2) ^ 2 = 4 * (Real.sin ((φ - φ') / 2) ^ 2) := by ring
    have k2 : (40:ℝ) * u ^ 2 / Real.sin Θ ^ 2 = 4 * (10 * u ^ 2 / Real.sin Θ ^ 2) := by
      field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs]
      ring
    rw [k1, k2] at h4
    linarith
  have hcm := ccx_circ_mem φ φ' hφb hφb' hφ'b hφ'b'
  obtain ⟨hcm0, hcm1, hcm2⟩ := hcm
  have habs2 : Real.sin (circOf φ φ' / 2) ^ 2 = Real.sin ((φ - φ') / 2) ^ 2 := by
    rw [← hcm2, sq_abs]
  have hsin3 : (circOf φ φ') / Real.pi ≤ Real.sin (circOf φ φ' / 2) := by
    have hx0 : 0 ≤ circOf φ φ' / 2 := by positivity
    have hx1 : circOf φ φ' / 2 ≤ Real.pi / 2 := by
      have : 0 < Real.pi := Real.pi_pos
      nlinarith [hcm1]
    have h5 := Real.mul_le_sin hx0 hx1
    have : 2 / Real.pi * (circOf φ φ' / 2) = circOf φ φ' / Real.pi := by ring
    rw [this] at h5
    exact h5
  have hsq3 : (circOf φ φ' / Real.pi) ^ 2 ≤ Real.sin ((φ - φ') / 2) ^ 2 := by
    rw [← habs2]
    have h5 : 0 ≤ circOf φ φ' / Real.pi := div_nonneg hcm0 Real.pi_nonneg
    have h6 : (circOf φ φ' / Real.pi) ≤ Real.sin (circOf φ φ' / 2) := hsin3
    have h7 : 0 ≤ Real.sin (circOf φ φ' / 2) := le_trans h5 h6
    have h8 : (circOf φ φ' / Real.pi) * (circOf φ φ' / Real.pi)
        ≤ Real.sin (circOf φ φ' / 2) * Real.sin (circOf φ φ' / 2) :=
      mul_le_mul h6 h6 h5 h7
    have e1 : (circOf φ φ' / Real.pi) ^ 2
        = (circOf φ φ' / Real.pi) * (circOf φ φ' / Real.pi) := by ring
    have e2 : Real.sin (circOf φ φ' / 2) ^ 2
        = Real.sin (circOf φ φ' / 2) * Real.sin (circOf φ φ' / 2) := by ring
    rw [e1, e2]
    exact h8
  have hsq5 : (circOf φ φ' / Real.pi) ^ 2 ≤ 10 * u ^ 2 / Real.sin Θ ^ 2 :=
    le_trans hsq3 h4'
  have hsq4 := ccx_sq4_bound Θ u (circOf φ φ') hs hu hcm0 hsq5
  have h5 : 0 ≤ 16 * u / Real.sin Θ := div_nonneg (by positivity) (le_of_lt hs)
  have h7 : circOf φ φ' ^ 2 ≤ (16 * u / Real.sin Θ) ^ 2 := by
    have h8 : (16 * u / Real.sin Θ) ^ 2 = (16 * u) ^ 2 / Real.sin Θ ^ 2 := by
      field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs]
    rw [h8]
    have h9 : circOf φ φ' ^ 2 = (circOf φ φ' ^ 2 * Real.sin Θ ^ 2) / Real.sin Θ ^ 2 := by
      field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs]
    rw [h9]
    exact div_le_div_of_nonneg_right hsq4 (sq_nonneg _)
  have h8 : |circOf φ φ'| ≤ |16 * u / Real.sin Θ| := sq_le_sq.mp h7
  rw [abs_of_nonneg hcm0, abs_of_nonneg h5] at h8
  exact h8
/-! Sliver partition combinatorics: on `[0, 2π]` the sliver windows are the
intervals `(cutOf i, cutOf i + 2 w)` and the leftover is `[cutOf m, 2π]`; the
seams are the `cutOf i` (`i ≤ m`) and the wrap point `2π`. -/


theorem ccx_w_lt (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ) :
    0 < wOf Θ δ := ccx_w_pos Θ δ hδ0 (Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ)

theorem ccx_cut_zero (Θ δ : ℝ) : cutOf Θ δ 0 = 0 := by
  dsimp [cutOf]
  ring

theorem ccx_cut_nonneg (Θ δ : ℝ) (hw : 0 < wOf Θ δ) (j : ℕ) : 0 ≤ cutOf Θ δ j := by
  dsimp [cutOf]
  exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hw)) (Nat.cast_nonneg j)

theorem ccx_cut_succ (Θ δ : ℝ) (j : ℕ) : cutOf Θ δ (j + 1) = cutOf Θ δ j + 2 * wOf Θ δ := by
  dsimp [cutOf]
  push_cast
  ring

theorem ccx_cell_phi (Θ δ x : ℝ) (i : ℕ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hx : 0 ≤ x) (hx' : x ≤ 2 * Real.pi) (hi : i < mOf Θ δ) :
    ((∃ k : ℤ, |x - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ) ↔
      cutOf Θ δ i < x ∧ x < cutOf Θ δ i + 2 * wOf Θ δ) := by
  have hw : 0 < wOf Θ δ := ccx_w_lt Θ δ hΘ hΘπ hδ0
  have hcl : cutOf Θ δ (mOf Θ δ) ≤ 2 * Real.pi := (ccx_cut_le Θ δ hΘ hΘπ hδ0).1
  have hphi : phiOf Θ δ i = cutOf Θ δ i + wOf Θ δ := by
    dsimp [phiOf, cutOf]
    ring
  have htail : cutOf Θ δ i + 2 * wOf Θ δ ≤ 2 * Real.pi := by
    rw [← ccx_cut_succ]
    exact le_trans (by
      dsimp [cutOf]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
        (mul_nonneg (by norm_num) (le_of_lt hw))) hcl
  constructor
  · rintro ⟨k, hk⟩
    rw [hphi] at hk
    have hk1 : -(wOf Θ δ) < x - (cutOf Θ δ i + wOf Θ δ) - 2 * Real.pi * k := (abs_lt.mp hk).1
    have hk2 : x - (cutOf Θ δ i + wOf Θ δ) - 2 * Real.pi * k < wOf Θ δ := (abs_lt.mp hk).2
    have hkp : k = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h | h
      · have hkz : (k:ℝ) ≤ -1 := by
          have : (k:ℤ) ≤ -1 := by omega
          exact_mod_cast this
        have : x < 0 := by nlinarith [Real.pi_pos, le_of_lt hw, le_of_lt hw]
        linarith
      · have hkz : (1:ℝ) ≤ k := by
          have : (1:ℤ) ≤ k := by omega
          exact_mod_cast this
        have hkz2 : 2 * Real.pi ≤ 2 * Real.pi * k := by nlinarith [Real.pi_pos]
        have hbase : 0 ≤ cutOf Θ δ i := ccx_cut_nonneg Θ δ hw i
        have : 2 * Real.pi ≤ x := by nlinarith
        linarith
    subst hkp
    simp only [Int.cast_zero, mul_zero, sub_zero] at hk1 hk2
    rw [abs_lt] at hk
    constructor <;> nlinarith [hphi]
  · rintro ⟨hlo, hhi⟩
    refine ⟨(0:ℤ), ?_⟩
    rw [hphi, abs_lt]
    push_cast
    constructor <;> nlinarith

theorem ccx_split (Θ δ φ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi) :
    (∃ j, j ≤ mOf Θ δ ∧ φ = cutOf Θ δ j) ∨
    (∃ j, j < mOf Θ δ ∧ cutOf Θ δ j < φ ∧ φ < cutOf Θ δ (j + 1)) ∨
    (cutOf Θ δ (mOf Θ δ) ≤ φ ∧ φ ≤ 2 * Real.pi) := by
  have hw : 0 < wOf Θ δ := ccx_w_lt Θ δ hΘ hΘπ hδ0
  by_cases h3 : cutOf Θ δ (mOf Θ δ) ≤ φ
  · exact Or.inr (Or.inr ⟨h3, hφ'⟩)
  · have h4 : φ < 2 * wOf Θ δ * (mOf Θ δ : ℝ) := by
      dsimp [cutOf] at h3 ⊢
      linarith
    have h2w : 0 < 2 * wOf Θ δ := mul_pos (by norm_num) hw
    set j : ℕ := Nat.floor (φ / (2 * wOf Θ δ))
    have hj : (j:ℝ) ≤ φ / (2 * wOf Θ δ) :=
      Nat.floor_le (div_nonneg hφ (le_of_lt h2w))
    have hj2 : φ / (2 * wOf Θ δ) < (j:ℝ) + 1 := Nat.lt_floor_add_one _
    have hje : (j:ℝ) * (2 * wOf Θ δ) ≤ φ := (le_div_iff₀ h2w).mp hj
    have hj2e : φ < ((j:ℝ) + 1) * (2 * wOf Θ δ) := (div_lt_iff₀ h2w).mp hj2
    have hjm : j < mOf Θ δ := by
      by_contra hc
      push_neg at hc
      have hcast : (mOf Θ δ : ℝ) ≤ j := Nat.cast_le.mpr hc
      have hcross : (mOf Θ δ : ℝ) * (2 * wOf Θ δ) ≤ φ :=
        le_trans (mul_le_mul_of_nonneg_right hcast (le_of_lt h2w)) hje
      nlinarith
    by_cases heq : φ = cutOf Θ δ j
    · exact Or.inl ⟨j, le_of_lt hjm, heq⟩
    · right
      left
      refine ⟨j, hjm, ?_, ?_⟩
      · by_contra hc
        push_neg at hc
        have hle : φ ≤ cutOf Θ δ j := hc
        have heq2 : φ = cutOf Θ δ j := le_antisymm hle (by
          dsimp [cutOf]; nlinarith [hje])
        exact heq heq2
      · have hcutj : cutOf Θ δ j = 2 * wOf Θ δ * (j : ℝ) := rfl
        rw [ccx_cut_succ, hcutj]
        nlinarith

/-- in the near case (`|φ - ψ| ≤ π`) a discarded pair sits next to a seam -/
theorem ccx_seam_near (Θ δ φ ψ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi) (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 2 * Real.pi)
    (hnw : ∀ i < mOf Θ δ, ¬ (cutOf Θ δ i < φ ∧ φ < cutOf Θ δ i + 2 * wOf Θ δ ∧
        cutOf Θ δ i < ψ ∧ ψ < cutOf Θ δ i + 2 * wOf Θ δ))
    (hne : ¬ (cutOf Θ δ (mOf Θ δ) ≤ φ ∧ φ ≤ 2 * Real.pi ∧
        cutOf Θ δ (mOf Θ δ) ≤ ψ ∧ ψ ≤ 2 * Real.pi)) :
    ∃ j, j ≤ mOf Θ δ + 1 ∧ |φ - seamOf Θ δ j| ≤ |φ - ψ| := by
  rcases ccx_split Θ δ φ hΘ hΘπ hδ0 hφ hφ' with h | h | h
  · obtain ⟨j, hj, he⟩ := h
    refine ⟨j, by omega, ?_⟩
    rw [he, ccx_cut_mem Θ δ j (by omega)]
    simp
  · obtain ⟨j, hj, hlo, hhi⟩ := h
    have hhi' : φ < cutOf Θ δ j + 2 * wOf Θ δ := by
      rw [← ccx_cut_succ]
      exact hhi
    have hψn : ψ ≤ cutOf Θ δ j ∨ cutOf Θ δ j + 2 * wOf Θ δ ≤ ψ := by
      by_contra hc
      push_neg at hc
      exact hnw j hj ⟨hlo, hhi', hc.1, hc.2⟩
    rcases hψn with hb | hb
    · refine ⟨j, by omega, ?_⟩
      rw [ccx_cut_mem Θ δ j (by omega)]
      have e1 : |φ - cutOf Θ δ j| = φ - cutOf Θ δ j := abs_of_nonneg (by linarith)
      have e2 : |φ - ψ| = φ - ψ := abs_of_nonneg (by linarith)
      rw [e1, e2]
      linarith
    · refine ⟨j + 1, by omega, ?_⟩
      rw [ccx_cut_mem Θ δ (j + 1) (by omega)]
      have e1 : |φ - cutOf Θ δ (j + 1)| = cutOf Θ δ (j + 1) - φ := by
        rw [ccx_cut_succ]
        have : φ - (cutOf Θ δ j + 2 * wOf Θ δ) ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        ring
      have e2 : |φ - ψ| = ψ - φ := by
        have : φ - ψ ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        ring
      rw [e1, e2, ccx_cut_succ]
      linarith
  · obtain ⟨hlo, hhi⟩ := h
    have hψn : ψ < cutOf Θ δ (mOf Θ δ) := by
      by_contra hc
      push_neg at hc
      exact hne ⟨hlo, hhi, hc, hψ'⟩
    refine ⟨mOf Θ δ, by omega, ?_⟩
    rw [ccx_cut_mem Θ δ (mOf Θ δ) (by omega)]
    have e1 : |φ - cutOf Θ δ (mOf Θ δ)| = φ - cutOf Θ δ (mOf Θ δ) :=
      abs_of_nonneg (by linarith)
    have e2 : |φ - ψ| = φ - ψ := abs_of_nonneg (by linarith)
    rw [e1, e2]
    linarith

/-- in the far case (`|φ - ψ| > π`) the wrap seam catches the pair -/
theorem ccx_seam_far (φ ψ : ℝ) (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi) (hψ : 0 ≤ ψ)
    (hψ' : ψ ≤ 2 * Real.pi) (h : Real.pi < |φ - ψ|) :
    |φ - 0| ≤ 2 * Real.pi - |φ - ψ| ∨ |φ - 2 * Real.pi| ≤ 2 * Real.pi - |φ - ψ| := by
  rcases le_total φ ψ with hle | hle
  · left
    have e1 : |φ - 0| = φ := by rw [sub_zero, abs_of_nonneg hφ]
    have e2 : |φ - ψ| = ψ - φ := by
      have : φ - ψ ≤ 0 := by linarith
      rw [abs_of_nonpos this]
      ring
    rw [e1, e2]
    linarith
  · right
    have e1 : |φ - 2 * Real.pi| = 2 * Real.pi - φ := by
      have : φ - 2 * Real.pi ≤ 0 := by linarith
      rw [abs_of_nonpos this]
      ring
    have e2 : |φ - ψ| = φ - ψ := abs_of_nonneg (by linarith)
    rw [e1, e2]
    linarith

theorem ccx_min_left (a : ℝ) (ha : |a| ≤ Real.pi) (ha2 : |a| ≤ 2 * Real.pi) :
    min |a| (2 * Real.pi - |a|) = |a| := by
  apply min_eq_left
  linarith

theorem ccx_min_right (a : ℝ) (ha : Real.pi ≤ |a|) (ha2 : |a| ≤ 2 * Real.pi) :
    min |a| (2 * Real.pi - |a|) = 2 * Real.pi - |a| := by
  apply min_eq_right
  linarith

/-- discarded pairs (in the band) sit within `circOf φ ψ` of a seam -/
theorem ccx_seam_hit (Θ δ φ ψ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi) (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 2 * Real.pi)
    (hnw : ∀ i < mOf Θ δ, ¬ (cutOf Θ δ i < φ ∧ φ < cutOf Θ δ i + 2 * wOf Θ δ ∧
        cutOf Θ δ i < ψ ∧ ψ < cutOf Θ δ i + 2 * wOf Θ δ))
    (hne : ¬ (cutOf Θ δ (mOf Θ δ) ≤ φ ∧ φ ≤ 2 * Real.pi ∧
        cutOf Θ δ (mOf Θ δ) ≤ ψ ∧ ψ ≤ 2 * Real.pi)) :
    ∃ j, j ≤ mOf Θ δ + 1 ∧ |φ - seamOf Θ δ j| ≤ circOf φ ψ := by
  have hxy : |φ - ψ| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_or_ge Real.pi |φ - ψ| with hfar | hnear
  · have hmin : circOf φ ψ = 2 * Real.pi - |φ - ψ| :=
      ccx_min_right (φ - ψ) (le_of_lt hfar) hxy
    rcases ccx_seam_far φ ψ hφ hφ' hψ hψ' hfar with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [ccx_cut_mem Θ δ 0 (by omega), ccx_cut_zero, hmin]
      exact h
    · refine ⟨mOf Θ δ + 1, by omega, ?_⟩
      rw [ccx_cut_wrap Θ δ, hmin]
      exact h
  · have hmin : circOf φ ψ = |φ - ψ| := ccx_min_left (φ - ψ) hnear hxy
    obtain ⟨j, hj, hle⟩ := ccx_seam_near Θ δ φ ψ hΘ hΘπ hδ0 hφ hφ' hψ hψ' hnw hne
    exact ⟨j, hj, by rw [hmin]; exact hle⟩
/-! Membership in the cells and the exceptional cell, and the cover-hit lemma. -/

theorem ccx_cell_mem (Θ δ : ℝ) (i : ℕ) (θ φ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hδ0 : 0 < δ) (hi : i < mOf Θ δ) (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi) :
    ((θ, φ) ∈ cellOf Θ δ i ↔ |θ - Θ| < δ ∧ cutOf Θ δ i < φ ∧ φ < cutOf Θ δ i + 2 * wOf Θ δ) := by
  have h : ((θ, φ) ∈ cellOf Θ δ i ↔ |θ - Θ| < δ ∧
      ∃ k : ℤ, |φ - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ) := Iff.rfl
  rw [h, and_congr_right_iff]
  intro _
  exact ccx_cell_phi Θ δ φ i hΘ hΘπ hδ0 hφ hφ' hi

theorem ccx_exc_mem (Θ δ : ℝ) (θ φ : ℝ) :
    ((θ, φ) ∈ excOf Θ δ ↔ |θ - Θ| < δ ∧ 2 * wOf Θ δ * (mOf Θ δ : ℝ) ≤ φ ∧ φ ≤ 2 * Real.pi) :=
  Iff.rfl

/-- both points of a crossing pair at distance `u` lie in the band `|θ - Θ| ≤ u` -/
theorem ccx_band (Θ u θ θ' φ φ' : ℝ)
    (hθb : 0 ≤ θ) (hθb' : θ ≤ Real.pi) (hθ'b : 0 ≤ θ') (hθ'b' : θ' ≤ Real.pi)
    (hp : θ ≤ Θ) (hq : Θ ≤ θ')
    (hd : SphereLib.Slepian.sphereDist θ φ θ' φ' = u) :
    |θ - Θ| ≤ u ∧ |θ' - Θ| ≤ u := by
  have hA := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.key_A θ φ θ' φ'
    hθb hθb' hθ'b hθ'b'
  rw [hd] at hA
  have h2 : |θ - θ'| = θ' - θ := by
    have : θ - θ' ≤ 0 := by linarith
    rw [abs_of_nonpos this]
    ring
  have h3 : Θ - θ ≤ u := by
    have : Θ - θ ≤ |θ - θ'| := by rw [h2]; linarith
    linarith
  have h5 : θ' - Θ ≤ u := by
    have : θ' - Θ ≤ |θ - θ'| := by rw [h2]; linarith
    linarith
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- a discarded crossing pair at distance `u` has its first point in the cover -/
theorem ccx_cover_hit (Θ δ u θ φ θ' φ' : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hδ0 : 0 < δ) (hδs : δ < Real.sin Θ / 64)
    (hθb : 0 ≤ θ) (hθb' : θ ≤ Real.pi) (hφb : 0 ≤ φ) (hφb' : φ ≤ 2 * Real.pi)
    (hθ'b : 0 ≤ θ') (hθ'b' : θ' ≤ Real.pi) (hφ'b : 0 ≤ φ') (hφ'b' : φ' ≤ 2 * Real.pi)
    (hp : θ ≤ Θ) (hq : Θ ≤ θ')
    (hd : SphereLib.Slepian.sphereDist θ φ θ' φ' = u)
    (hnw : ∀ i : Fin (mOf Θ δ), ¬ ((θ, φ) ∈ cellOf Θ δ i.val ∧ (θ', φ') ∈ cellOf Θ δ i.val))
    (hne : ¬ ((θ, φ) ∈ excOf Θ δ ∧ (θ', φ') ∈ excOf Θ δ)) :
    (θ, φ) ∈ coverOf Θ δ u := by
  obtain ⟨hθd, hθ'd⟩ := ccx_band Θ u θ θ' φ φ' hθb hθb' hθ'b hθ'b' hp hq hd
  unfold coverOf
  split_ifs with hcu
  · refine Set.mem_prod.mpr ⟨?_, ⟨hφb, hφb'⟩⟩
    constructor
    · have := (abs_le.mp hθd).1
      linarith
    · exact hp
  · have hul : u < δ := lt_of_not_ge hcu
    have hbs : |θ - Θ| < δ := lt_of_le_of_lt hθd hul
    have hbs' : |θ' - Θ| < δ := lt_of_le_of_lt hθ'd hul
    have hθin : θ ∈ Set.Icc (Θ - u) Θ := ⟨by have := (abs_le.mp hθd).1; linarith, hp⟩
    have hnw' : ∀ j < mOf Θ δ, ¬ (cutOf Θ δ j < φ ∧ φ < cutOf Θ δ j + 2 * wOf Θ δ ∧
        cutOf Θ δ j < φ' ∧ φ' < cutOf Θ δ j + 2 * wOf Θ δ) := by
      intro j hj hc
      apply hnw ⟨j, hj⟩
      constructor
      · rw [ccx_cell_mem Θ δ j θ φ hΘ hΘπ hδ0 hj hφb hφb']
        exact ⟨hbs, hc.1, hc.2.1⟩
      · rw [ccx_cell_mem Θ δ j θ' φ' hΘ hΘπ hδ0 hj hφ'b hφ'b']
        exact ⟨hbs', hc.2.2.1, hc.2.2.2⟩
    have hne' : ¬ (cutOf Θ δ (mOf Θ δ) ≤ φ ∧ φ ≤ 2 * Real.pi ∧
        cutOf Θ δ (mOf Θ δ) ≤ φ' ∧ φ' ≤ 2 * Real.pi) := by
      intro hc
      apply hne
      constructor
      · rw [ccx_exc_mem]
        exact ⟨hbs, hc.1, hc.2.1⟩
      · rw [ccx_exc_mem]
        exact ⟨hbs', hc.2.2.1, hc.2.2.2⟩
    obtain ⟨j, hj, hle⟩ := ccx_seam_hit Θ δ φ φ' hΘ hΘπ hδ0 hφb hφb' hφ'b hφ'b' hnw' hne'
    have hsd0 : 0 ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := Real.arccos_nonneg _
    have hsed := ccx_sepd Θ u θ φ θ' φ' hΘ hΘπ (by rw [← hd]; exact hsd0) (by linarith)
      hθd hθ'd hθb hθb' hθ'b hθ'b' hφb hφb' hφ'b hφ'b' (le_of_eq hd)
    have hse : |φ - seamOf Θ δ j| ≤ 16 * u / Real.sin Θ := le_trans hle hsed
    refine Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, hθin, ?_⟩
    exact ⟨by have := (abs_le.mp hse).1; linarith,
      by have := (abs_le.mp hse).2; linarith⟩
/-! Measurability of the sliver cells and the exceptional cell. -/

theorem ccx_win_meas (a w : ℝ) :
    MeasurableSet {x : ℝ | ∃ k : ℤ, |x - a - 2 * Real.pi * k| < w} := by
  have h : {x : ℝ | ∃ k : ℤ, |x - a - 2 * Real.pi * k| < w}
      = ⋃ k : ℤ, Set.Ioo (a + 2 * Real.pi * (k:ℝ) - w) (a + 2 * Real.pi * (k:ℝ) + w) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [abs_lt] at hk
      push_cast at hk ⊢
      constructor <;> nlinarith
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [abs_lt]
      push_cast at hk ⊢
      constructor <;> nlinarith
  rw [h]
  exact MeasurableSet.iUnion (fun k => measurableSet_Ioo)

theorem ccx_cell_meas (Θ δ : ℝ) (i : ℕ) : MeasurableSet (cellOf Θ δ i) := by
  have h : cellOf Θ δ i
      = {p : ℝ × ℝ | |p.1 - Θ| < δ}
          ∩ {p : ℝ × ℝ | ∃ k : ℤ, |p.2 - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ} := rfl
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · have h2 : {p : ℝ × ℝ | |p.1 - Θ| < δ}
        = (fun p : ℝ × ℝ => |p.1 - Θ|) ⁻¹' Set.Iio δ := by
      ext p
      simp
    rw [h2]
    exact measurableSet_Iio.preimage (by fun_prop)
  · have h2 : {p : ℝ × ℝ | ∃ k : ℤ, |p.2 - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ}
        = (fun p : ℝ × ℝ => p.2) ⁻¹'
            {x : ℝ | ∃ k : ℤ, |x - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ} := by
      ext p
      simp
    rw [h2]
    exact (ccx_win_meas (phiOf Θ δ i) (wOf Θ δ)).preimage (by fun_prop)

theorem ccx_exc_meas (Θ δ : ℝ) : MeasurableSet (excOf Θ δ) := by
  have h : excOf Θ δ
      = {p : ℝ × ℝ | |p.1 - Θ| < δ}
          ∩ {p : ℝ × ℝ | 2 * wOf Θ δ * (mOf Θ δ : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * Real.pi} := rfl
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · have h2 : {p : ℝ × ℝ | |p.1 - Θ| < δ}
        = (fun p : ℝ × ℝ => |p.1 - Θ|) ⁻¹' Set.Iio δ := by
      ext p
      simp
    rw [h2]
    exact measurableSet_Iio.preimage (by fun_prop)
  · have h2 : {p : ℝ × ℝ | 2 * wOf Θ δ * (mOf Θ δ : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * Real.pi}
        = (fun p : ℝ × ℝ => p.2) ⁻¹'
            Set.Icc (2 * wOf Θ δ * (mOf Θ δ : ℝ)) (2 * Real.pi) := by
      ext p
      simp
    rw [h2]
    exact measurableSet_Icc.preimage (by fun_prop)
/-! Disjointness of the sliver cells. -/


theorem ccx_pointwise (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hδs : δ < Real.sin Θ / 64) (g : ℝ → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (p q : ℝ × ℝ)
    (hp : p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    (hq : q ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) :
    discOf Θ δ g p q ≤ maskOf Θ δ g p (distOf p q) * Real.sin q.1 := by
  classical
  obtain ⟨θ, φ⟩ := p
  obtain ⟨θ', φ'⟩ := q
  have hsnn : 0 ≤ Real.sin θ' :=
    Real.sin_nonneg_of_mem_Icc ⟨(Set.mem_Ioo.mp hq.1).1.le, (Set.mem_Ioo.mp hq.1).2.le⟩
  have ht : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hθb : 0 ≤ θ := (Set.mem_Ioo.mp hp.1).1.le
  have hθb' : θ ≤ Real.pi := (Set.mem_Ioo.mp hp.1).2.le
  have hθ'b : 0 ≤ θ' := (Set.mem_Ioo.mp hq.1).1.le
  have hθ'b' : θ' ≤ Real.pi := (Set.mem_Ioo.mp hq.1).2.le
  have hφb : 0 ≤ φ := (Set.mem_Ioo.mp hp.2).1.le
  have hφb' : φ ≤ 2 * Real.pi := (Set.mem_Ioo.mp hp.2).2.le
  have hφ'b : 0 ≤ φ' := (Set.mem_Ioo.mp hq.2).1.le
  have hφ'b' : φ' ≤ 2 * Real.pi := (Set.mem_Ioo.mp hq.2).2.le
  have hnon : 0 ≤ maskOf Θ δ g (θ, φ) (distOf (θ, φ) (θ', φ')) * Real.sin θ' :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => hg0 _) (θ, φ)) hsnn
  by_cases hx : (θ, φ) ∈ ({x : ℝ × ℝ | Real.cos Θ ≤ Real.cos x.1} : Set (ℝ × ℝ))
  · by_cases hy : (θ', φ') ∈ ({x : ℝ × ℝ | Real.cos Θ ≤ Real.cos x.1} : Set (ℝ × ℝ))
    · simpa [discOf, SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
        Set.indicator_of_mem hx, Set.indicator_of_mem hy] using hnon
    · by_cases hn : ((∃ i : Fin (mOf Θ δ), (θ, φ) ∈ cellOf Θ δ i.val ∧ (θ', φ') ∈ cellOf Θ δ i.val) ∨
                     (∃ i : Fin 1, (θ, φ) ∈ excOf Θ δ ∧ (θ', φ') ∈ excOf Θ δ))
      · simp only [discOf, SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
          SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal,
          Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero, one_mul]
        rw [if_pos hn]
        simp only [zero_mul]
        exact hnon
      · have hθΘ : θ ≤ Θ := by
          by_contra hc
          push_neg at hc
          have hlt : Real.cos θ < Real.cos Θ := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hΘ) hθb' hc
          have hx' : Real.cos Θ ≤ Real.cos θ := hx
          linarith
        have hΘθ' : Θ ≤ θ' := by
          by_contra hc
          push_neg at hc
          have hle : Real.cos Θ ≤ Real.cos θ' := Real.cos_le_cos_of_nonneg_of_le_pi hθ'b (le_of_lt hΘπ) (le_of_lt hc)
          exact hy hle
        have hnw : ∀ i : Fin (mOf Θ δ), ¬ ((θ, φ) ∈ cellOf Θ δ i.val ∧ (θ', φ') ∈ cellOf Θ δ i.val) := by
          intro i hi
          exact hn (Or.inl ⟨i, hi⟩)
        have hne : ¬ ((θ, φ) ∈ excOf Θ δ ∧ (θ', φ') ∈ excOf Θ δ) := fun hc => hn (Or.inr ⟨(0 : Fin 1), hc⟩)
        have hcov := ccx_cover_hit Θ δ (distOf (θ, φ) (θ', φ')) θ φ θ' φ'
          hΘ hΘπ hδ0 hδs hθb hθb' hφb hφb' hθ'b hθ'b' hφ'b hφ'b' hθΘ hΘθ' rfl hnw hne
        simp only [discOf, SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
          SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal,
          Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero, one_mul,
          mul_one, maskOf, Set.indicator_of_mem hcov]
        rw [if_neg hn]
        simp only [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hg0 _) ht) hsnn
  · simpa [discOf, SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
      Set.indicator_of_notMem hx] using hnon

/-! Measurability of the cover `coverOf` and of the mask `maskOf`. -/

theorem ccx_rect_joint (Θ : ℝ) (a b : ((ℝ × ℝ) × ℝ) → ℝ) (ha : Measurable a)
    (hb : Measurable b) :
    MeasurableSet {w : (ℝ × ℝ) × ℝ | w.1 ∈ Set.Icc (Θ - w.2) Θ ×ˢ Set.Icc (a w) (b w)} := by
  change MeasurableSet (({w : (ℝ × ℝ) × ℝ | Θ - w.2 ≤ w.1.1} ∩
    {w : (ℝ × ℝ) × ℝ | w.1.1 ≤ Θ}) ∩
    ({w : (ℝ × ℝ) × ℝ | a w ≤ w.1.2} ∩ {w : (ℝ × ℝ) × ℝ | w.1.2 ≤ b w}))
  exact ((measurableSet_le ((measurable_const (a := Θ)).sub measurable_snd) (measurable_fst.fst)).inter
    (measurableSet_le (measurable_fst.fst) measurable_const)).inter
    ((measurableSet_le ha (measurable_fst.snd)).inter (measurableSet_le (measurable_fst.snd) hb))

theorem ccx_cover_joint (Θ δ : ℝ) :
    MeasurableSet {w : (ℝ × ℝ) × ℝ | w.1 ∈ coverOf Θ δ w.2} := by
  have hm₁ : MeasurableSet {w : (ℝ × ℝ) × ℝ | δ ≤ w.2} :=
    measurableSet_le measurable_const measurable_snd
  have hM : Measurable (fun w : (ℝ × ℝ) × ℝ => 16 * w.2 / Real.sin Θ) :=
    (measurable_const.mul measurable_snd).div_const _
  have hm₂ (j : Fin (mOf Θ δ + 2)) : MeasurableSet
      {w : (ℝ × ℝ) × ℝ | w.1 ∈ Set.Icc (Θ - w.2) Θ ×ˢ
          Set.Icc (seamOf Θ δ j.val - 16 * w.2 / Real.sin Θ)
            (seamOf Θ δ j.val + 16 * w.2 / Real.sin Θ)} :=
    ccx_rect_joint Θ _ _ (measurable_const.sub hM) (measurable_const.add hM)
  have hcRect_meas : MeasurableSet
      {w : (ℝ × ℝ) × ℝ | w.1 ∈ Set.Icc (Θ - w.2) Θ ×ˢ Set.Icc 0 (2 * Real.pi)} :=
    ccx_rect_joint Θ (fun _ => 0) (fun _ => 2 * Real.pi) measurable_const measurable_const
  convert (hm₁.inter hcRect_meas).union (hm₁.compl.inter (MeasurableSet.iUnion hm₂)) using 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion]
  unfold coverOf
  by_cases h : δ ≤ w.2 <;> simp [h]

theorem ccx_cover_slice (Θ δ u : ℝ) : MeasurableSet (coverOf Θ δ u) :=
  (ccx_cover_joint Θ δ).preimage (measurable_id.prodMk measurable_const)

theorem ccx_mask_meas (Θ δ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × ℝ => maskOf Θ δ g w.1 w.2) := by
  change Measurable ({w : (ℝ × ℝ) × ℝ | w.1 ∈ coverOf Θ δ w.2}.indicator (g ∘ Prod.snd))
  exact (hg.comp measurable_snd).indicator (ccx_cover_joint Θ δ)

theorem ccx_mask_bound (Θ δ : ℝ) {g : ℝ → ℝ} {B : ℝ} (hB : ∀ u, |g u| ≤ B)
    (hB0 : 0 ≤ B) (p : ℝ × ℝ) (u : ℝ) : |maskOf Θ δ g p u| ≤ B := by
  by_cases h : p ∈ coverOf Θ δ u
  · exact (by simpa [maskOf, Set.indicator_of_mem h] using hB u)
  · simp [maskOf, Set.indicator_of_notMem h, hB0]

theorem ccx_budget (Θ δ : ℝ) (hΘ : 0 < Θ) (hΘπ : Θ < Real.pi) (hδ0 : 0 < δ)
    (hδs : δ < Real.sin Θ / 64)
    (hcov : ∀ u : ℝ, 0 ≤ u → MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (coverOf Θ δ u) ≤ 1000000 / δ * u ^ 2)
    (g : ℝ → ℝ) (hgM : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (B : ℝ) (hB : ∀ u, |g u| ≤ B) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        discOf Θ δ g (θ, φ) (θ', φ')) ≤
    (1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ
      * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  have B0 : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => discOf Θ δ g w.1 w.2
  have Fm : Measurable F :=
    SphereLib.Internal.Service.lean_service.COMPCELLS_whole.cc_int_meas
      ({p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} : Set (ℝ × ℝ))
      (fun i : Fin (mOf Θ δ) => cellOf Θ δ i.val) (fun _ : Fin 1 => excOf Θ δ) g hgM
      (measurableSet_le measurable_const (Real.measurable_cos.comp measurable_fst))
      (fun i => ccx_cell_meas Θ δ i.val)
      (fun i => ccx_exc_meas Θ δ)
  have Fb : ∀ w, |F w| ≤ B := by
    intro ⟨⟨θ, φ⟩, ⟨θ', φ'⟩⟩
    apply SphereLib.Internal.Service.lean_service.COMPCELLS_whole.cc_abs6
      _ _ (SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal_bound _ _ _ _ _ _) (hB _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) B0
    · by_cases h : (θ, φ) ∈ ({x : ℝ × ℝ | Real.cos Θ ≤ Real.cos x.1} : Set (ℝ × ℝ)) <;>
        simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
    · by_cases h : (θ', φ') ∈ ({x : ℝ × ℝ | Real.cos Θ ≤ Real.cos x.1} : Set (ℝ × ℝ)) <;>
        simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  have Fint : MeasureTheory.Integrable F
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.prod
        SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) :=
    SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hc_bdd _ Fm B Fb
  let f : ℝ × ℝ → ℝ := fun p => ∫ q, F (p, q)
      ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox
  have fm : Measurable f := Fm.stronglyMeasurable.integral_prod_right'.measurable
  have fb : ∀ p, |f p| ≤ B *
      SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.real Set.univ := by
    intro p
    rw [← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using Fb (p, q)
  have hFChart : (∫ p, f p ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        discOf Θ δ g (θ, φ) (θ', φ') := by
    rw [SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcChart _ fm _ fb]
    congr 1
    funext θ
    congr 1
    funext φ
    exact SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcChart _
      (Fm.comp (measurable_const.prodMk measurable_id)) B (fun q => Fb ((θ, φ), q))
  let H : (ℝ × ℝ) × ℝ → ℝ := fun w => maskOf Θ δ g w.1 w.2 * Real.sin w.2
  have Hm : Measurable H :=
    (ccx_mask_meas Θ δ hgM).mul (Real.continuous_sin.measurable.comp measurable_snd)
  have Hb : ∀ w, |H w| ≤ B :=
    fun w => SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcMulSin_bound
      (ccx_mask_bound Θ δ hB B0 w.1 w.2) w.2
  have Hint : MeasureTheory.Integrable H
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.prod
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcI Real.pi)) :=
    SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hc_bdd _ Hm B Hb
  have row : ∀ᵐ p ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox,
      f p ≤ 2 * Real.pi * ∫ u, H (p, u)
        ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcI Real.pi := by
    filter_upwards [SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox_ae] with p hp
    have km : Measurable (maskOf Θ δ g p) :=
      (ccx_mask_meas Θ δ hgM).comp (measurable_const.prodMk measurable_id)
    rw [← SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcRadial p hp _ km B
      (ccx_mask_bound Θ δ hB B0 p)]
    apply MeasureTheory.integral_mono_ae
    · exact SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hc_bdd _
        (Fm.comp (measurable_const.prodMk measurable_id)) B (fun q => Fb (p, q))
    · exact SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hc_bdd _
        ((km.comp (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcDist_row_meas p)).mul
          (Real.continuous_sin.measurable.comp measurable_fst)) B
        (fun q => SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcMulSin_bound
          (ccx_mask_bound Θ δ hB B0 p _) q.1)
    · filter_upwards [SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox_ae] with q hq
      exact ccx_pointwise Θ δ hΘ hΘπ hδ0 hδs g hg0 p q hp hq
  have hrow : (∫ p, f p ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) ≤
      2 * Real.pi * ∫ u, ∫ p, H (p, u)
        ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox
        ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcI Real.pi := by
    calc
      _ ≤ ∫ p, 2 * Real.pi * (∫ u, H (p, u)
          ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcI Real.pi)
          ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox :=
        MeasureTheory.integral_mono_ae Fint.integral_prod_left
          (Hint.integral_prod_left.const_mul _) row
      _ = _ := by
        rw [MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_prod H Hint,
          MeasureTheory.integral_prod_symm H Hint]
  have hSlice (u : ℝ) : (∫ p, H (p, u)
      ∂SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) =
      SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.real (coverOf Θ δ u)
        * (g u * Real.sin u) := by
    have hp : (fun p => H (p, u)) = (coverOf Θ δ u).indicator (fun _ => g u * Real.sin u) := by
      funext p
      by_cases h : p ∈ coverOf Θ δ u <;>
        simp [H, maskOf, h, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hp, MeasureTheory.integral_indicator_const _
      (ccx_cover_slice Θ δ u), smul_eq_mul]
  rw [← hFChart]
  apply hrow.trans
  rw [← MeasureTheory.integral_const_mul]
  rw [← SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.setIoo_integral_eq_interval
    _ _ _ Real.pi_nonneg, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae
  · exact Hint.integral_prod_right.const_mul _
  · have hint : MeasureTheory.Integrable
        (fun u : ℝ => g u * u ^ 2 * Real.sin u)
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcI Real.pi) := by
      apply (MeasureTheory.integrable_const (B * Real.pi ^ 2)).mono'
        ((hgM.mul (continuous_id.pow 2).measurable).mul Real.continuous_sin.measurable).aestronglyMeasurable
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))] with u hu
      rw [Real.norm_eq_abs]
      apply SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcMulSin_bound
      change |g u * u ^ 2| ≤ B * Real.pi ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      gcongr
      · exact hB u
      · exact hu.1.le
      · exact hu.2.le
    exact hint.const_mul _
  · have hs : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))] with u hu
    simp only [hSlice]
    have key : 2 * Real.pi *
        SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.real (coverOf Θ δ u)
        ≤ (1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ * u ^ 2 := by
      have h1 : 2 * Real.pi *
          MeasureTheory.Measure.real
            (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (coverOf Θ δ u)
          ≤ 2 * Real.pi * (1000000 / δ * u ^ 2) :=
        mul_le_mul_of_nonneg_left (hcov u hu.1.le) (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      have e : 2 * Real.pi * (1000000 / δ * u ^ 2)
          = (1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ * u ^ 2 := by
        field_simp [show Real.sin Θ ≠ 0 from ne_of_gt hs, show δ ≠ 0 from ne_of_gt hδ0]
      rw [e] at h1
      exact h1
    have hc : 0 ≤ g u * Real.sin u :=
      mul_nonneg (hg0 u) (Real.sin_nonneg_of_mem_Icc ⟨hu.1.le, hu.2.le⟩)
    have h2 : 2 * Real.pi *
        (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.real (coverOf Θ δ u)
          * (g u * Real.sin u))
        = (2 * Real.pi *
          SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox.real (coverOf Θ δ u))
          * (g u * Real.sin u) := by ring
    rw [h2]
    have h3 : ((1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ)
        * (g u * u ^ 2 * Real.sin u)
        = ((1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ * u ^ 2)
          * (g u * Real.sin u) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right key hc

theorem main : ∀ (Θ δ : ℝ), 0 < Θ → Θ < Real.pi → 0 < δ → δ < Real.sin Θ / 64 →
    (∀ u : ℝ, 0 ≤ u → MeasureTheory.Measure.real
      (SphereLib.Internal.Service.lean_service.HEMICELLS_whole.hcBox) (coverOf Θ δ u) ≤ 1000000 / δ * u ^ 2) →
    ∀ (g : ℝ → ℝ), Measurable g → (∀ u, 0 ≤ g u) →
    ∀ (B : ℝ), (∀ u, |g u| ≤ B) →
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        discOf Θ δ g (θ, φ) (θ', φ')) ≤
    (1000000 / Real.sin Θ) * (2 * Real.pi * Real.sin Θ) / δ
      * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u :=
  fun Θ δ hΘ hΘπ hδ0 hδs hcov g hgM hg0 B hB =>
    ccx_budget Θ δ hΘ hΘπ hδ0 hδs hcov g hgM hg0 B hB


end SphereLib.Internal.Service.lean_service.CAPCELLS_ccx_budget
