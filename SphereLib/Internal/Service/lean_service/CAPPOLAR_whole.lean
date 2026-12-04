import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.CAPFBOUND_whole
import SphereLib.Internal.Service.lean_service.HEMICELLS_whole
import SphereLib.Internal.Service.lean_service.ROTCROSS_whole
import SphereLib.Internal.Service.lean_service.POLARANY
import SphereLib.Internal.Service.lean_service.ECTRACE2_whole
open Matrix

/-! leaf CAPPOLAR_whole of blueprint CAPPOLAR -/

namespace SphereLib.Internal.Service.lean_service.CAPPOLAR_whole

-- dev6: full assembly (all fixes)

-- ===================== micro lemmas =====================

theorem my_chi {Θ : ℝ} (θ φ : ℝ) :
    ({p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1}).indicator (fun _ => (1:ℝ)) (θ, φ)
      = if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0 := by
  by_cases h : Real.cos Θ ≤ Real.cos θ
  · have hm : (θ, φ) ∈ {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} := by simpa using h
    rw [Set.indicator_of_mem hm]
    simp [h]
  · have hm : (θ, φ) ∉ {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1} := by
      intro hh
      exact h (by simpa using hh)
    rw [Set.indicator_of_notMem hm]
    simp [h]

theorem my_cos_le_iff {Θ θ : ℝ} (hΘ : 0 ≤ Θ) (hΘ' : Θ ≤ Real.pi)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    (Real.cos Θ ≤ Real.cos θ ↔ θ ≤ Θ) ∧ (Real.cos θ < Real.cos Θ ↔ Θ < θ) := by
  have h1 : Real.cos Θ ≤ Real.cos θ ↔ θ ≤ Θ := by
    constructor
    · intro h
      by_contra hc
      exact absurd h (by
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hΘ hθ' (by linarith : Θ < θ)
        linarith)
    · intro h
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ hΘ' h
  have h2 : Real.cos θ < Real.cos Θ ↔ Θ < θ := by
    constructor
    · intro h
      by_contra hc
      exact absurd h (by
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ hΘ' (by linarith : θ ≤ Θ)
        linarith)
    · intro h
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hΘ hθ' h
  exact ⟨h1, h2⟩

theorem my_chi_eq_cfAbove {Θ θ : ℝ} (hΘ : 0 ≤ Θ) (hΘ' : Θ ≤ Real.pi)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    (if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0)
      = 1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ := by
  have h := my_cos_le_iff hΘ hΘ' hθ hθ'
  by_cases hh : Real.cos Θ ≤ Real.cos θ
  · have hle : θ ≤ Θ := h.1.mp hh
    have hnt : ¬ (Θ < θ) := by linarith
    simp [hh, SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove, hnt]
  · have hlt : Θ < θ := h.2.mp (by linarith)
    simp [hh, SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove, hlt]

theorem my_aint (Θ : ℝ) (θ d : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi) (hd : 0 < d) (hd' : d < Real.pi) :
    (∫ a in (0:ℝ)..(2 * Real.pi),
        (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0))
      = 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d)) := by
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have hsd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd hd'
  have hb : 0 < Real.sin θ * Real.sin d := mul_pos hsθ hsd
  have hconv : ∀ a : ℝ,
      (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0)
        = SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ)
            (Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a) := by
    intro a
    unfold SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow
    by_cases h : Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ
    · simp [h]
    · simp [h]
  conv_lhs => simp only [hconv]
  have hneg : (∫ a in (0:ℝ)..(2 * Real.pi),
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ)
        (Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a))
      = (∫ a in (0:ℝ)..(2 * Real.pi),
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ)
        (Real.cos θ * Real.cos d + Real.sin θ * Real.sin d * Real.cos (Real.pi - a))) := by
    refine intervalIntegral.integral_congr ?_
    intro a _
    show SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ)
        (Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a)
      = SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ)
        (Real.cos θ * Real.cos d + Real.sin θ * Real.sin d * Real.cos (Real.pi - a))
    congr 1
    rw [Real.cos_pi_sub]
    ring
  rw [hneg]
  have haz := SphereLib.Internal.Service.lean_service.HEMICELLS_whole.azimuth
    (SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfBelow (Real.cos Θ))
    (Real.cos θ * Real.cos d) (Real.sin θ * Real.sin d) Real.pi
  rw [haz]
  have hfin := SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_affine_angular
    (Real.cos Θ) (Real.cos θ * Real.cos d) (Real.sin θ * Real.sin d) hb
  exact hfin.1

theorem my_dot_meas (x : Fin 3 → ℝ) : Measurable (fun y : Fin 3 → ℝ => x ⬝ᵥ y) := by
  have he : (fun y : Fin 3 → ℝ => x ⬝ᵥ y) = fun y : Fin 3 → ℝ => x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    funext y
    simp [dotProduct, Fin.sum_univ_three]
  rw [he]
  fun_prop

theorem my_slice (Θ : ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgB : ∃ B, ∀ u, g u ≤ B) (θ φ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
      = ∫ d in (0:ℝ)..Real.pi,
          g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d := by
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  let hx : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ φ
  let he1 : Fin 3 → ℝ := ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
  let he2 : Fin 3 → ℝ := ![-Real.sin φ, Real.cos φ, 0]
  let hG : (Fin 3 → ℝ) → ℝ :=
    fun y => (if y 2 < Real.cos Θ then (1:ℝ) else 0) * g (Real.arccos (hx ⬝ᵥ y))
  have hGval : ∀ y : Fin 3 → ℝ, hG y = (if y 2 < Real.cos Θ then (1:ℝ) else 0) * g (Real.arccos (hx ⬝ᵥ y)) :=
    fun y => rfl
  have hGm : Measurable hG := by
    have hite : Measurable (fun y : Fin 3 → ℝ => if y 2 < Real.cos Θ then (1:ℝ) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt (continuous_apply 2).measurable measurable_const
    have hgm : Measurable (fun y : Fin 3 → ℝ => g (Real.arccos (hx ⬝ᵥ y))) :=
      hg.comp (Real.continuous_arccos.measurable.comp (my_dot_meas hx))
    exact hite.mul hgm
  have hGB : ∀ y : Fin 3 → ℝ, |hG y| ≤ B := by
    intro y
    rw [hGval, abs_mul]
    have hi : |(if y 2 < Real.cos Θ then (1:ℝ) else 0)| ≤ 1 := by
      by_cases h : y 2 < Real.cos Θ <;> simp [h]
    have hgg : |g (Real.arccos (hx ⬝ᵥ y))| = g (Real.arccos (hx ⬝ᵥ y)) :=
      abs_of_nonneg (hg0 _)
    rw [hgg]
    have h2 : |(if y 2 < Real.cos Θ then (1:ℝ) else 0)| * g (Real.arccos (hx ⬝ᵥ y)) ≤ 1 * B := by
      have h3 : g (Real.arccos (hx ⬝ᵥ y)) ≤ B := hBg _
      have h4 : 0 ≤ g (Real.arccos (hx ⬝ᵥ y)) := hg0 _
      exact mul_le_mul hi h3 h4 (by norm_num : (0:ℝ) ≤ 1)
    have h5 : (1:ℝ) * B = B := one_mul B
    rw [h5] at h2
    exact h2
  have hG_sphere : ∀ θ' φ' : ℝ,
      hG (SphereLib.Slepian.toSphere θ' φ') =
        (1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') := by
    intro θ' φ'
    rw [hGval]
    have h2 : (SphereLib.Slepian.toSphere θ' φ') 2 = Real.cos θ' := rfl
    rw [h2]
    have hsd := SphereLib.Internal.Service.lean_service.ROTCROSS_whole.sd_dot θ φ θ' φ'
    have hdot : hx ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
        = SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' := rfl
    rw [hdot, ← hsd]
    have hc : 1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)
        = if Real.cos θ' < Real.cos Θ then (1:ℝ) else 0 := by
      by_cases h : Real.cos Θ ≤ Real.cos θ' <;> simp [h]
    rw [hc]
  have hy2 : ∀ d a : ℝ,
      (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)) 2
        = Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a := by
    intro d a
    simp [hx, he1, he2, SphereLib.Slepian.toSphere, smul_eq_mul, Pi.add_apply]
    ring
  have hxy : ∀ d a : ℝ,
      hx ⬝ᵥ (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2))
        = Real.cos d := by
    intro d a
    have h1 : hx ⬝ᵥ hx = 1 := by
      have := SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_dot θ φ θ φ
      simp only [sub_self, Real.cos_zero] at this
      rw [this]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h2 : hx ⬝ᵥ he1 = 0 := by
      simp only [dotProduct, hx, he1, SphereLib.Slepian.toSphere]
      rw [Fin.sum_univ_three]
      simp
      linear_combination (Real.cos_sq_add_sin_sq φ) * (Real.sin θ * Real.cos θ)
    have h3 : hx ⬝ᵥ he2 = 0 := by
      simp only [dotProduct, hx, he2, SphereLib.Slepian.toSphere]
      rw [Fin.sum_univ_three]
      simp
      ring
    simp only [dotProduct_add, dotProduct_smul]
    rw [h1, h2, h3]
    ring
  have hL : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
      = (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          hG (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ') := by
    refine intervalIntegral.integral_congr ?_
    intro θ' _
    refine intervalIntegral.integral_congr ?_
    intro φ' _
    show (1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ'
      = hG (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ'
    rw [hG_sphere]
  have hpol := SphereLib.Internal.Service.lean_service.POLARANY.whole θ φ hG hGm ⟨B, hGB⟩
  have hpol' : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        hG (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ')
      = (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)) * Real.sin d) :=
    hpol
  have hper : ∀ d ∈ Set.Icc (0:ℝ) Real.pi,
      (∫ a in (0:ℝ)..(2 * Real.pi),
          hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)) * Real.sin d)
        = g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d := by
    intro d hd
    have hdm : 0 ≤ d ∧ d ≤ Real.pi := hd
    have harg : ∀ a : ℝ,
        hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2))
          = (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0)
              * g (Real.arccos (Real.cos d)) := by
      intro a
      show hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2))
        = (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0)
            * g (Real.arccos (Real.cos d))
      rw [hGval, hy2, hxy]
    by_cases hsd : Real.sin d = 0
    · have hz : (∫ a in (0:ℝ)..(2 * Real.pi),
          hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)) * Real.sin d)
          = (∫ a in (0:ℝ)..(2 * Real.pi),
              hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)) * 0) := by
        refine intervalIntegral.integral_congr ?_
        intro a _
        rw [hsd]
      rw [hz, intervalIntegral.integral_mul_const, mul_zero, hsd, mul_zero]
    · have hsdpos : 0 < Real.sin d := by
        have hnn : 0 ≤ Real.sin d := Real.sin_nonneg_of_mem_Icc hdm
        exact lt_of_le_of_ne hnn (fun he => hsd he.symm)
      have hd0 : 0 < d := by
        by_contra hc
        have hle : d ≤ 0 := le_of_not_gt hc
        exact hsd (by rw [le_antisymm hle hdm.1]; simp)
      have hdpi : d < Real.pi := by
        by_contra hc
        have hge : Real.pi ≤ d := le_of_not_gt hc
        exact hsd (by rw [le_antisymm hdm.2 hge]; simp)
      have harc : Real.arccos (Real.cos d) = d := Real.arccos_cos hdm.1 hdm.2
      rw [intervalIntegral.integral_mul_const]
      have hinner : (∫ a in (0:ℝ)..(2 * Real.pi),
          hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2)))
          = (∫ a in (0:ℝ)..(2 * Real.pi),
              (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0)
                * g d) := by
        refine intervalIntegral.integral_congr ?_
        intro a _
        show hG (Real.cos d • hx + Real.sin d • (Real.cos a • he1 + Real.sin a • he2))
          = (if Real.cos θ * Real.cos d - Real.sin θ * Real.sin d * Real.cos a < Real.cos Θ then (1:ℝ) else 0) * g d
        rw [harg, harc]
      rw [hinner, intervalIntegral.integral_mul_const]
      have ha := my_aint Θ θ d hθ0 hθπ hd0 hdpi
      rw [ha]
      ring
  rw [hL, hpol']
  refine intervalIntegral.integral_congr ?_
  intro d hd
  have hd' : d ∈ Set.Icc (0:ℝ) Real.pi := by
    have he : Set.uIcc (0:ℝ) Real.pi = Set.Icc (0:ℝ) Real.pi :=
      Set.uIcc_of_le (Real.pi_pos.le : (0:ℝ) ≤ Real.pi)
    rw [he] at hd
    exact hd
  exact hper d hd'

-- ===================== measurability / bounds of the slice function =====================

theorem my_sliceFun_meas (Θ : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun θ => ∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d) := by
  let H : ℝ → ℝ → ℝ := fun θ d =>
    g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d
  have hHm : Measurable (Function.uncurry H) := by
    show Measurable (fun p : ℝ × ℝ =>
      g p.2 * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2)
    fun_prop
  have h1 : (fun θ => ∫ d in (0:ℝ)..Real.pi, H θ d)
      = (fun θ => ∫ d, H θ d ∂(MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))) := by
    funext θ
    exact intervalIntegral.integral_of_le (Real.pi_pos.le : (0:ℝ) ≤ Real.pi)
  have h2 : (fun θ => ∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d)
      = (fun θ => ∫ d in (0:ℝ)..Real.pi, H θ d) := by
    funext θ
    rfl
  rw [h2, h1]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right hHm.stronglyMeasurable).measurable

theorem my_sliceFun_bound (Θ : ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u)
    {B : ℝ} (hBg : ∀ u, g u ≤ B) :
    ∀ θ, |∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d|
      ≤ 2 * Real.pi ^ 2 * B := by
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  have hA : ∀ θ d, 0 ≤ 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))
      ∧ 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d)) ≤ 2 * Real.pi := by
    intro θ d
    have h0 := Real.arccos_nonneg ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))
    have h1 := Real.arccos_le_pi ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))
    constructor <;> linarith
  have hpt : ∀ (θ d : ℝ),
      |g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d|
        ≤ 2 * Real.pi * B := by
    intro θ d
    have hgB : |g d| = g d := abs_of_nonneg (hg0 d)
    have hs : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
    have hAB : |2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))|
        = 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d)) :=
      abs_of_nonneg (hA θ d).1
    rw [abs_mul, abs_mul, hgB, hAB]
    have h1 : g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) ≤ B * (2 * Real.pi) :=
      mul_le_mul (hBg d) (hA θ d).2 (hA θ d).1 hBpos
    have h2 : g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * |Real.sin d|
        ≤ B * (2 * Real.pi) * 1 :=
      mul_le_mul h1 hs (by positivity) (by positivity)
    have h3 : B * (2 * Real.pi) * 1 = 2 * Real.pi * B := by ring
    rw [h3] at h2
    exact h2
  intro θ
  have him : IntervalIntegrable (fun d =>
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d)
      MeasureTheory.volume 0 Real.pi := by
    refine SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_bdd (M := 2 * Real.pi * B) ?_ ?_ 0 Real.pi
    · fun_prop
    · intro d
      rw [Real.norm_eq_abs]
      exact hpt θ d
  have habs : |∫ d in (0:ℝ)..Real.pi,
        g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d|
      ≤ ∫ d in (0:ℝ)..Real.pi,
        |g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d| :=
    intervalIntegral.abs_integral_le_integral_abs (Real.pi_pos.le)
  have hmono : (∫ d in (0:ℝ)..Real.pi,
      |g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d|)
      ≤ ∫ d in (0:ℝ)..Real.pi, 2 * Real.pi * B :=
    intervalIntegral.integral_mono_on (Real.pi_pos.le) him.abs intervalIntegrable_const
      (fun d _ => hpt θ d)
  have hconst : (∫ d in (0:ℝ)..Real.pi, 2 * Real.pi * B) = Real.pi * (2 * Real.pi * B) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have h := habs.trans (hmono.trans (le_of_eq hconst))
  have hcalc : Real.pi * (2 * Real.pi * B) = 2 * Real.pi ^ 2 * B := by ring
  rw [hcalc] at h
  exact h

-- ===================== main =====================

theorem main : ∀ (Θ : ℝ) (g : ℝ → ℝ), 0 < Θ → Θ < Real.pi → Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
  let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ ≤ Real.cos p.1}
  let A : ℝ → ℝ → ℝ := fun t d =>
    2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
  (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
    ∫ d in (0 : ℝ)..Real.pi, g d * (2 * Real.pi * ∫ t in (0 : ℝ)..Θ, Real.sin t * A t d) * Real.sin d := by
  intro Θ g hΘ hΘ' hg hg0 hgB Ω A
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  have hA : ∀ t d, A t d = 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) :=
    fun t d => rfl
  simp only [hA]
  have hchi : ∀ θ φ, Ω.indicator (fun _ => (1:ℝ)) (θ, φ) = if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0 :=
    fun θ φ => my_chi θ φ
  let J : ℝ → ℝ := fun θ => ∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d
  -- canonical doubly-integrated integrand
  set W : ℝ → ℝ → ℝ := fun θ d => Real.sin θ *
      (g d * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d))
  have hJform : ∀ θ, Real.sin θ * J θ = ∫ d in (0:ℝ)..Real.pi, W θ d := by
    intro θ
    have h1 : J θ = ∫ d in (0:ℝ)..Real.pi,
        g d * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d) := by
      refine intervalIntegral.integral_congr ?_
      intro d _
      ring
    rw [h1]
    show Real.sin θ * (∫ d in (0:ℝ)..Real.pi,
        g d * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d))
      = ∫ d in (0:ℝ)..Real.pi,
          Real.sin θ * (g d * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d))
    exact (intervalIntegral.integral_const_mul _ _).symm
  -- pointwise reduction of the 4-fold integral
  have hpt : ∀ (θ φ : ℝ), θ ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ := by
    intro θ φ hθ
    have hfact : ∀ θ' φ' : ℝ,
        (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
          ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ') := by
      intro θ' φ'
      show (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
          ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
      rw [hchi θ' φ']
      ring
    have h1 : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
              ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')) := by
      apply intervalIntegral.integral_congr
      intro θ' _
      apply intervalIntegral.integral_congr
      intro φ' _
      exact hfact θ' φ'
    rw [h1]
    have h2 : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
          ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ'))
        = (∫ θ' in (0:ℝ)..Real.pi, (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
            (∫ φ' in (0:ℝ)..(2 * Real.pi),
              ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ'))) := by
      apply intervalIntegral.integral_congr
      intro θ' _
      exact intervalIntegral.integral_const_mul _ _
    rw [h2]
    have h3 : (∫ θ' in (0:ℝ)..Real.pi, (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
        (∫ φ' in (0:ℝ)..(2 * Real.pi),
          ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')))
        = (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) *
          (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')) :=
      intervalIntegral.integral_const_mul _ _
    rw [h3]
    by_cases hs : Real.sin θ = 0
    · have hz : (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) = 0 := by rw [hs, mul_zero]
      rw [hz, zero_mul, zero_mul]
    · have hθ0 : 0 < θ := by
        by_contra hc
        have hle : θ ≤ 0 := le_of_not_gt hc
        exact hs (by rw [le_antisymm hle hθ.1]; simp)
      have hθπ : θ < Real.pi := by
        by_contra hc
        have hge : Real.pi ≤ θ := le_of_not_gt hc
        exact hs (by rw [le_antisymm hθ.2 hge]; simp)
      have hsl := my_slice Θ g hg hg0 ⟨B, hBg⟩ θ φ hθ0 hθπ
      have key : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          ((1 - (if Real.cos Θ ≤ Real.cos θ' then (1:ℝ) else 0)) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')) = J θ := hsl
      rw [key]
  -- reduce the φ-integral
  have hconv2 : ∀ (θ : ℝ), θ ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ φ in (0:ℝ)..(2 * Real.pi), (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ)
        = 2 * Real.pi * (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ) := by
    intro θ hθ
    have h1 : (∫ φ in (0:ℝ)..(2 * Real.pi), (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ)
        = (∫ φ in (0:ℝ)..(2 * Real.pi), (if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0) * (Real.sin θ * J θ)) := by
      apply intervalIntegral.integral_congr
      intro φ _
      show (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ
        = (if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0) * (Real.sin θ * J θ)
      rw [hchi θ φ]
      ring
    rw [h1]
    have hconst : (∫ φ in (0:ℝ)..(2 * Real.pi), (if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0) * (Real.sin θ * J θ))
        = 2 * Real.pi * ((if Real.cos Θ ≤ Real.cos θ then (1:ℝ) else 0) * (Real.sin θ * J θ)) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hconst]
    have hc := my_chi_eq_cfAbove hΘ.le hΘ'.le hθ.1 hθ.2
    rw [hc]
    ring
  -- measurability and bounds for the cut
  have hJm : Measurable J := by
    show Measurable (fun θ => ∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d)
    exact my_sliceFun_meas Θ g hg
  have hJb : ∀ θ, |J θ| ≤ 2 * Real.pi ^ 2 * B := by
    intro θ
    show |∫ d in (0:ℝ)..Real.pi,
      g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos θ * Real.cos d) / (Real.sin θ * Real.sin d))) * Real.sin d| ≤ _
    exact my_sliceFun_bound Θ g hg hg0 hBg θ
  have hfM : Measurable (fun θ => Real.sin θ * J θ) :=
    Real.continuous_sin.measurable.mul hJm
  have hfb : ∀ θ, ‖Real.sin θ * J θ‖ ≤ 2 * Real.pi ^ 2 * B := by
    intro θ
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h2 : |J θ| ≤ 2 * Real.pi ^ 2 * B := hJb θ
    have h3 : |Real.sin θ| * |J θ| ≤ 1 * (2 * Real.pi ^ 2 * B) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [one_mul] at h3
    exact h3
  -- pointwise bound on the A-integrand
  have hA0 : ∀ (t d : ℝ), 0 ≤ 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) ∧
      2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) ≤ 2 * Real.pi := by
    intro t d
    have h0 := Real.arccos_nonneg ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
    have h1 := Real.arccos_le_pi ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))
    constructor <;> linarith
  have hptb : ∀ (t d : ℝ),
      |g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))) * Real.sin d|
        ≤ 2 * Real.pi * B := by
    intro t d
    have hgB : |g d| = g d := abs_of_nonneg (hg0 d)
    have hs : |Real.sin d| ≤ 1 := Real.abs_sin_le_one d
    have hAB : |2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))|
        = 2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)) :=
      abs_of_nonneg (hA0 t d).1
    rw [abs_mul, abs_mul, hgB, hAB]
    have h1 : g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))) ≤ B * (2 * Real.pi) :=
      mul_le_mul (hBg d) (hA0 t d).2 (hA0 t d).1 hBpos
    have h2 : g d * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))) * |Real.sin d|
        ≤ B * (2 * Real.pi) * 1 :=
      mul_le_mul h1 hs (by positivity) (by positivity)
    have h3 : B * (2 * Real.pi) * 1 = 2 * Real.pi * B := by ring
    rw [h3] at h2
    exact h2
  -- cut at Θ
  have hcut : (∫ θ in (0:ℝ)..Real.pi,
      (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ))
      = ∫ θ in (0:ℝ)..Θ, Real.sin θ * J θ := by
    have hK : IntervalIntegrable (fun θ => Real.sin θ * J θ) MeasureTheory.volume 0 Real.pi :=
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_bdd hfM hfb 0 Real.pi
    have hK1 : IntervalIntegrable (fun θ => Real.sin θ * J θ) MeasureTheory.volume 0 Θ :=
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_bdd hfM hfb 0 Θ
    have hK2 : IntervalIntegrable (fun θ => Real.sin θ * J θ) MeasureTheory.volume Θ Real.pi :=
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_bdd hfM hfb Θ Real.pi
    have hcf : IntervalIntegrable (fun θ => SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ))
        MeasureTheory.volume 0 Real.pi := by
      refine SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_bdd (M := 2 * Real.pi ^ 2 * B) ?_ ?_ 0 Real.pi
      · exact (SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_above_meas Θ).mul hfM
      · intro θ
        have h1 : ‖SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ‖ ≤ 1 :=
          SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_above_norm Θ θ
        have h2 : ‖Real.sin θ * J θ‖ ≤ 2 * Real.pi ^ 2 * B := hfb θ
        rw [norm_mul]
        have h3 : ‖SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ‖ * ‖Real.sin θ * J θ‖ ≤ 1 * (2 * Real.pi ^ 2 * B) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        rw [one_mul] at h3
        exact h3
    have hpoint : ∀ θ : ℝ,
        (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ)
          = (Real.sin θ * J θ) - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ) := by
      intro θ
      ring
    have hcongr : (∫ θ in (0:ℝ)..Real.pi,
        (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ))
        = (∫ θ in (0:ℝ)..Real.pi,
            (Real.sin θ * J θ) - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ)) :=
      intervalIntegral.integral_congr (fun θ _ => hpoint θ)
    have hsub : (∫ θ in (0:ℝ)..Real.pi,
        (Real.sin θ * J θ) - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ))
        = (∫ θ in (0:ℝ)..Real.pi, Real.sin θ * J θ) -
          (∫ θ in (0:ℝ)..Real.pi, SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ)) :=
      intervalIntegral.integral_sub hK hcf
    have hcf2 : (∫ θ in (0:ℝ)..Real.pi,
        SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ * (Real.sin θ * J θ))
        = ∫ θ in (Θ:ℝ)..Real.pi, Real.sin θ * J θ :=
      SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cf_cut_right hΘ.le hΘ'.le hfM hfb
    have hadd : (∫ θ in (0:ℝ)..Θ, Real.sin θ * J θ) + (∫ θ in (Θ:ℝ)..Real.pi, Real.sin θ * J θ)
        = ∫ θ in (0:ℝ)..Real.pi, Real.sin θ * J θ :=
      intervalIntegral.integral_add_adjacent_intervals hK1 hK2
    rw [hcongr, hsub, hcf2]
    linarith [hadd]
  -- assemble the left side
  have hL : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = 2 * Real.pi * ∫ θ in (0:ℝ)..Θ, Real.sin θ * J θ := by
    have h1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
            (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ) := by
      refine intervalIntegral.integral_congr ?_
      intro θ hθ
      refine intervalIntegral.integral_congr ?_
      intro φ _
      have hθ' : θ ∈ Set.Icc (0:ℝ) Real.pi := by
        have he : Set.uIcc (0:ℝ) Real.pi = Set.Icc (0:ℝ) Real.pi :=
          Set.uIcc_of_le (Real.pi_pos.le : (0:ℝ) ≤ Real.pi)
        rw [← he]
        exact hθ
      exact hpt θ φ hθ'
    rw [h1]
    have h2 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        (Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) * J θ)
        = (∫ θ in (0:ℝ)..Real.pi, 2 * Real.pi *
            (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ)) := by
      refine intervalIntegral.integral_congr ?_
      intro θ hθ
      have hθ' : θ ∈ Set.Icc (0:ℝ) Real.pi := by
        have he : Set.uIcc (0:ℝ) Real.pi = Set.Icc (0:ℝ) Real.pi :=
          Set.uIcc_of_le (Real.pi_pos.le : (0:ℝ) ≤ Real.pi)
        rw [← he]
        exact hθ
      exact hconv2 θ hθ'
    rw [h2]
    have h3a : (fun θ : ℝ => 2 * Real.pi *
        (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ))
        = (fun θ : ℝ => 2 * Real.pi *
            ((1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ))) := by
      funext θ
      ring
    rw [h3a]
    have h3 : (∫ θ in (0:ℝ)..Real.pi, 2 * Real.pi *
        ((1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ)))
        = 2 * Real.pi * (∫ θ in (0:ℝ)..Real.pi,
            (1 - SphereLib.Internal.Service.lean_service.CAPFBOUND_whole.cfAbove Θ θ) * (Real.sin θ * J θ)) :=
      intervalIntegral.integral_const_mul _ _
    rw [h3, hcut]
  -- left side in canonical doubly-integrated form
  have hL2 : (2:ℝ) * Real.pi * ∫ θ in (0:ℝ)..Θ, Real.sin θ * J θ
      = 2 * Real.pi * ∫ θ in (0:ℝ)..Θ, ∫ d in (0:ℝ)..Real.pi, W θ d := by
    refine congrArg (fun x => 2 * Real.pi * x) ?_
    refine intervalIntegral.integral_congr ?_
    intro θ _
    exact hJform θ
  -- right side in canonical doubly-integrated form
  have hR : (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * ∫ t in (0:ℝ)..Θ, Real.sin t *
        (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) * Real.sin d)
      = 2 * Real.pi * ∫ d in (0:ℝ)..Real.pi, ∫ t in (0:ℝ)..Θ, W t d := by
    have hdform : ∀ d : ℝ,
        g d * (2 * Real.pi * (∫ t in (0:ℝ)..Θ, Real.sin t *
          (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))))) * Real.sin d
          = 2 * Real.pi * (∫ t in (0:ℝ)..Θ, W t d) := by
      intro d
      have hWr : ∀ t : ℝ, W t d =
          (Real.sin t * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) *
            (g d * Real.sin d) := by
        intro t
        show Real.sin t * (g d * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d))) * Real.sin d))
          = (Real.sin t * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) * (g d * Real.sin d)
        ring
      have hWi : (∫ t in (0:ℝ)..Θ, W t d)
          = ∫ t in (0:ℝ)..Θ,
              (Real.sin t * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) *
                (g d * Real.sin d) :=
        intervalIntegral.integral_congr (fun t _ => hWr t)
      have hW2 : (∫ t in (0:ℝ)..Θ,
          (Real.sin t * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) *
            (g d * Real.sin d))
          = (∫ t in (0:ℝ)..Θ, Real.sin t * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) * (g d * Real.sin d) :=
        intervalIntegral.integral_mul_const _ _
      rw [hWi, hW2]
      ring
    have h1 : (∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * ∫ t in (0:ℝ)..Θ, Real.sin t *
          (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) * Real.sin d)
        = (∫ d in (0:ℝ)..Real.pi, 2 * Real.pi * (∫ t in (0:ℝ)..Θ, W t d)) := by
      refine intervalIntegral.integral_congr ?_
      intro d _
      exact hdform d
    rw [h1]
    exact intervalIntegral.integral_const_mul _ _
  -- Fubini swap
  have hswap : (∫ θ in (0:ℝ)..Θ, ∫ d in (0:ℝ)..Real.pi, W θ d)
      = (∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Θ, W θ d) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hm : Measurable (Function.uncurry W) := by
      show Measurable (fun p : ℝ × ℝ =>
        Real.sin p.1 * (g p.2 * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2)))
      fun_prop
    have hbdd : ∀ p : ℝ × ℝ, p ∈ Set.uIoc (0:ℝ) Θ ×ˢ Set.uIoc (0:ℝ) Real.pi →
        ‖(Function.uncurry W) p‖ ≤ 2 * Real.pi * B := by
      intro p hp
      show ‖Real.sin p.1 * (g p.2 * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2))‖ ≤ 2 * Real.pi * B
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |g p.2 * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2)|
          ≤ 2 * Real.pi * B := by
        have hr : g p.2 * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2)
            = g p.2 * (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2 := by
          ring
        rw [hr]
        exact hptb p.1 p.2
      have hs : |Real.sin p.1| ≤ 1 := Real.abs_sin_le_one p.1
      have h2 : |Real.sin p.1| * |g p.2 * ((2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos p.1 * Real.cos p.2) / (Real.sin p.1 * Real.sin p.2))) * Real.sin p.2)| ≤ 1 * (2 * Real.pi * B) :=
        mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
      rw [one_mul] at h2
      exact h2
    refine SphereLib.Internal.Service.lean_service.ECTRACE2_whole.integrableOn_bdd ?_ ?_ ?_ hbdd
    · exact MeasurableSet.prod measurableSet_uIoc measurableSet_uIoc
    · exact hm.aestronglyMeasurable
    · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_uIoc,
        Real.volume_uIoc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = 2 * Real.pi * ∫ θ in (0:ℝ)..Θ, Real.sin θ * J θ := hL
    _ = 2 * Real.pi * ∫ θ in (0:ℝ)..Θ, ∫ d in (0:ℝ)..Real.pi, W θ d := hL2
    _ = 2 * Real.pi * ∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Θ, W θ d :=
      congrArg (fun x => 2 * Real.pi * x) hswap
    _ = ∫ d in (0:ℝ)..Real.pi, g d * (2 * Real.pi * ∫ t in (0:ℝ)..Θ, Real.sin t *
          (2 * Real.pi - 2 * Real.arccos ((Real.cos Θ - Real.cos t * Real.cos d) / (Real.sin t * Real.sin d)))) * Real.sin d := hR.symm


end SphereLib.Internal.Service.lean_service.CAPPOLAR_whole
