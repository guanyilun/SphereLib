import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.ROTCROSS_whole
import SphereLib.Internal.Service.lean_service.COMPCELLS_whole
open Matrix

/-! leaf HEMICELLS_whole of blueprint HEMICELLS -/

namespace SphereLib.Internal.Service.lean_service.HEMICELLS_whole

theorem cos_mem (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ) (y := Real.pi) hθ.le (le_refl _) hθ'
    rw [Real.cos_pi] at h
    linarith
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ) (le_refl _) hθ'.le hθ
    rw [Real.cos_zero] at h
    linarith

theorem key_A (θ φ θ' φ' : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) (h2 : 0 ≤ θ') (h2' : θ' ≤ Real.pi) :
    |θ - θ'| ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  set A := Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')
  have hAB : A ≤ Real.cos (θ - θ') := by
    have h1 : Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' = Real.cos (θ - θ') := by
      rw [Real.cos_sub]
    have h2s : Real.cos (φ - φ') ≤ 1 := Real.cos_le_one _
    have hs : 0 ≤ Real.sin θ * Real.sin θ' :=
      mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ, hθ'⟩) (Real.sin_nonneg_of_mem_Icc ⟨h2, h2'⟩)
    nlinarith
  have hrangeA : -1 ≤ A ∧ A ≤ 1 := by
    have e1 : |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
        ≤ |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| :=
      abs_add_le _ _
    have e2 : |Real.cos θ * Real.cos θ'| = |Real.cos θ| * |Real.cos θ'| := abs_mul _ _
    have e3 : |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
        = |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| := by
      rw [abs_mul, abs_mul, mul_assoc]
    have e4 : |Real.cos (φ - φ')| ≤ 1 := Real.abs_cos_le_one _
    have e5 : |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| ≤ 1 := by
      nlinarith [sq_nonneg (|Real.cos θ| - |Real.cos θ'|), sq_nonneg (|Real.sin θ| - |Real.sin θ'|)
        , sq_abs (Real.cos θ), sq_abs (Real.sin θ), sq_abs (Real.cos θ'), sq_abs (Real.sin θ')
        , Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq θ']
    have e6 : |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| ≤ |Real.sin θ| * |Real.sin θ'| := by
      have : 0 ≤ |Real.sin θ| * |Real.sin θ'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have habs : |A| ≤ 1 := by
      calc |A| = |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| := rfl
        _ ≤ |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| := e1
        _ = |Real.cos θ| * |Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| := by
            rw [e2]
        _ = |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| := by
            rw [e3]
        _ ≤ |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| := by linarith
        _ ≤ 1 := e5
    exact abs_le.mp habs
  have harc : Real.arccos (Real.cos (θ - θ')) = |θ - θ'| := by
    rcases le_total 0 (θ - θ') with h | h
    · rw [abs_of_nonneg h, Real.arccos_cos h (by nlinarith)]
    · rw [abs_of_nonpos h]
      have hc : Real.cos (θ - θ') = Real.cos (-(θ - θ')) := by rw [Real.cos_neg]
      rw [hc, Real.arccos_cos (by nlinarith) (by nlinarith)]
  have hmono : Real.arccos (Real.cos (θ - θ')) ≤ Real.arccos A := Real.arccos_le_arccos hAB
  unfold SphereLib.Slepian.sphereDist
  rw [← harc]
  exact hmono



theorem rho_cos (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho (Real.cos θ) = Real.sin θ := by
  have h1 : (1 - Real.cos θ ^ 2) = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho (Real.cos θ)
      = Real.sqrt (1 - Real.cos θ ^ 2) := rfl
  rw [h2, h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ, hθ'⟩)]

theorem sdist_eq (θ φ θ' φ' : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) (h2 : 0 ≤ θ') (h2' : θ' ≤ Real.pi) :
    SphereLib.Slepian.sphereDist θ φ θ' φ'
      = Real.arccos (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
          (Real.cos θ) (Real.cos θ') (φ - φ')) := by
  have e1 := rho_cos θ hθ hθ'
  have e2 := rho_cos θ' h2 h2'
  unfold SphereLib.Slepian.sphereDist SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
  rw [e1, e2]

theorem azimuth (g : ℝ → ℝ) (a b φ : ℝ) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), g (a + b * Real.cos (φ - ψ))) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), g (a + b * Real.cos ψ) := by
  let f : ℝ → ℝ := fun ψ => g (a + b * Real.cos ψ)
  have hf : Function.Periodic f (2 * Real.pi) := fun t => by
    dsimp [f]
    rw [Real.cos_add_two_pi]
  change (∫ ψ in (0 : ℝ)..(2 * Real.pi), f (φ - ψ)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using hf.intervalIntegral_add_eq (φ - 2 * Real.pi) 0


theorem azimuth2 (G : ℝ → ℝ) (X y ψ0 : ℝ) :
    (∫ ψ in (0:ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X y (ψ0 - ψ)))
      = ∫ ψ in (0:ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X y ψ) := by
  let f : ℝ → ℝ := fun ψ => G (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X y ψ)
  have hf : Function.Periodic f (2 * Real.pi) := fun t => by
    dsimp [f]
    congr 1
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot
    rw [Real.cos_add_two_pi]
  change (∫ ψ in (0:ℝ)..(2 * Real.pi), f (ψ0 - ψ)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using hf.intervalIntegral_add_eq (ψ0 - 2 * Real.pi) 0

theorem master (θ φ : ℝ) (hθ : 0 < θ) (hθ' : θ < Real.pi) (h : ℝ → ℝ)
    (hM : Measurable h) (hB : ∃ B, ∀ u, |h u| ≤ B) :
    (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        h (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
      = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, h w * Real.sin w := by
  classical
  have Xmem : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := cos_mem θ hθ hθ'
  set X : ℝ := Real.cos θ
  set G : ℝ → ℝ := fun u => h (Real.arccos u)
  have hGM : Measurable G := hM.comp Real.continuous_arccos.measurable
  have hGB : ∃ M, ∀ u, |G u| ≤ M := by
    obtain ⟨B, hB⟩ := hB
    refine ⟨max |B| 1, fun u => ?_⟩
    exact (hB (Real.arccos u)).trans ((le_abs_self B).trans (le_max_left _ _))
  set Φ : ℝ → ℝ := fun y => ∫ ψ in (0:ℝ)..(2 * Real.pi), G (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X y ψ)
  have sub : ∀ x ∈ Set.uIcc (0:ℝ) Real.pi, ∀ ψ : ℝ,
      SphereLib.Slepian.sphereDist θ φ x ψ
        = Real.arccos (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X (Real.cos x) (φ - ψ)) := by
    intro x hx ψ
    rw [Set.uIcc_of_le Real.pi_nonneg] at hx
    exact sdist_eq θ φ x ψ hθ.le hθ'.le hx.1 hx.2
  -- step 1+2
  have step12 : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        h (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
      = ∫ θ' in (0:ℝ)..Real.pi, Φ (Real.cos θ') * Real.sin θ' := by
    have hinner : ∀ θ' ∈ Set.uIcc (0:ℝ) Real.pi,
        (∫ φ' in (0:ℝ)..(2 * Real.pi), h (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
          = Φ (Real.cos θ') * Real.sin θ' := by
      intro θ' hθ'2
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hconv : (fun φ' : ℝ => h (SphereLib.Slepian.sphereDist θ φ θ' φ'))
          = (fun φ' : ℝ => G (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot X (Real.cos θ') (φ - φ'))) := by
        funext φ'
        rw [sub θ' hθ'2 φ']
      rw [hconv, azimuth2 G X (Real.cos θ') φ]
    exact intervalIntegral.integral_congr hinner
  -- step 3: substitute y = cos θ'
  have hsub1 : (∫ x in (0:ℝ)..Real.pi, Φ (Real.cos x) * (-Real.sin x))
      = ∫ y in (Real.cos 0)..(Real.cos Real.pi), Φ y :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := Real.pi)
      (f := Real.cos) (f' := fun x => -Real.sin x) (g := Φ)
      (hf := Real.continuous_cos.continuousOn)
      (hff' := fun x hx => by simpa using Real.hasDerivAt_cos x)
      (hf' := fun x hx => by
        have hx' : x ∈ Set.Ioo 0 Real.pi := by
          simpa only [min_eq_left Real.pi_nonneg, max_eq_right Real.pi_nonneg] using hx
        simp [Real.sin_nonneg_of_mem_Icc ⟨hx'.1.le, hx'.2.le⟩])
  have hconv3 : (fun x : ℝ => Φ (Real.cos x) * Real.sin x)
      = (fun x : ℝ => -(Φ (Real.cos x) * (-Real.sin x))) := by
    funext x
    ring
  have step3 : (∫ θ' in (0:ℝ)..Real.pi, Φ (Real.cos θ') * Real.sin θ')
      = ∫ y in (-1:ℝ)..1, Φ y := by
    have h2 := hsub1
    rw [show (Real.cos 0) = 1 by simp, show (Real.cos Real.pi) = -1 by simp] at h2
    rw [hconv3, intervalIntegral.integral_neg, h2, intervalIntegral.integral_symm, neg_neg]
  -- step 4: slice swap
  have hslice := SphereLib.Slepian.Internal.TotalVariance.t2_slice_swap
    SphereLib.Slepian.Internal.TotalVariance.t2_arcsine X (fun _ => (1:ℝ)) G Xmem
    measurable_const hGM ⟨max 1 (Classical.choose hGB), fun u =>
      ⟨by simp, (Classical.choose_spec hGB u).trans (le_max_right _ _)⟩⟩
  simp only [one_mul] at hslice
  have step4 : (∫ y in (-1:ℝ)..1, Φ y) = ∫ u in (-1:ℝ)..1, 2 * Real.pi * G u := by
    have h1 : (∫ y in (-1:ℝ)..1, Φ y)
        = ∫ u in (-1:ℝ)..1, ∫ φ'' in (0:ℝ)..(2 * Real.pi), G u := hslice
    rw [h1]
    have hconv4 : (fun u : ℝ => ∫ φ'' in (0:ℝ)..(2 * Real.pi), G u)
        = (fun u : ℝ => 2 * Real.pi * G u) := by
      funext u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hconv4]
  -- step 5: substitute u = cos w
  have hsub2 : (∫ x in (0:ℝ)..Real.pi, h (Real.arccos (Real.cos x)) * (-Real.sin x))
      = ∫ y in (Real.cos 0)..(Real.cos Real.pi), h (Real.arccos y) :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := Real.pi)
      (f := Real.cos) (f' := fun x => -Real.sin x) (g := fun u => h (Real.arccos u))
      (hf := Real.continuous_cos.continuousOn)
      (hff' := fun x hx => by simpa using Real.hasDerivAt_cos x)
      (hf' := fun x hx => by
        have hx' : x ∈ Set.Ioo 0 Real.pi := by
          simpa only [min_eq_left Real.pi_nonneg, max_eq_right Real.pi_nonneg] using hx
        simp [Real.sin_nonneg_of_mem_Icc ⟨hx'.1.le, hx'.2.le⟩])
  have hconv5 : (fun x : ℝ => h (Real.arccos (Real.cos x)) * (-Real.sin x))
      = (fun x : ℝ => -(h (Real.arccos (Real.cos x)) * Real.sin x)) := by
    funext x
    ring
  have step5 : (∫ u in (-1:ℝ)..1, G u) = ∫ w in (0:ℝ)..Real.pi, h w * Real.sin w := by
    have h2 := hsub2
    rw [show (Real.cos 0) = 1 by simp, show (Real.cos Real.pi) = -1 by simp] at h2
    have hs : (∫ y in (1:ℝ)..(-1), h (Real.arccos y)) = -(∫ u in (-1:ℝ)..1, h (Real.arccos u)) :=
      intervalIntegral.integral_symm (-1) 1
    rw [hs] at h2
    have hconvG : (fun u : ℝ => h (Real.arccos u)) = G := rfl
    rw [hconvG] at h2
    rw [hconv5, intervalIntegral.integral_neg, neg_inj] at h2
    rw [← h2]
    have hinner6 : ∀ w ∈ Set.uIcc (0:ℝ) Real.pi,
        h (Real.arccos (Real.cos w)) * Real.sin w = h w * Real.sin w := by
      intro w hw
      rw [Set.uIcc_of_le Real.pi_nonneg] at hw
      rw [Real.arccos_cos hw.1 hw.2]
    exact intervalIntegral.integral_congr hinner6
  calc
    (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        h (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ')
        = ∫ y in (-1:ℝ)..1, Φ y := by rw [step12, step3]
    _ = ∫ u in (-1:ℝ)..1, 2 * Real.pi * G u := step4
    _ = 2 * Real.pi * ∫ w in (0:ℝ)..Real.pi, h w * Real.sin w := by
        rw [intervalIntegral.integral_const_mul, step5]


theorem A_range (θ φ θ' φ' : ℝ) :
    -1 ≤ Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')
      ∧ Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') ≤ 1 := by
  have c1 : |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
      ≤ |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| :=
    abs_add_le _ _
  have c1a : |Real.cos θ * Real.cos θ'| = |Real.cos θ| * |Real.cos θ'| := abs_mul _ _
  have c1b : |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
      = |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| := by
    rw [abs_mul, abs_mul, mul_assoc]
  have e4 : |Real.cos (φ - φ')| ≤ 1 := Real.abs_cos_le_one _
  have e5 : |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| ≤ 1 := by
    nlinarith [sq_nonneg (|Real.cos θ| - |Real.cos θ'|), sq_nonneg (|Real.sin θ| - |Real.sin θ'|)
      , sq_abs (Real.cos θ), sq_abs (Real.sin θ), sq_abs (Real.cos θ'), sq_abs (Real.sin θ')
      , Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq θ']
  have e6 : |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| ≤ |Real.sin θ| * |Real.sin θ'| := by
    have : 0 ≤ |Real.sin θ| * |Real.sin θ'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have habs : |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| ≤ 1 := by
    calc |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
        ≤ |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| := c1
      _ = |Real.cos θ| * |Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| := by rw [c1a]
      _ = |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| := by rw [c1b]
      _ ≤ |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| := by linarith
      _ ≤ 1 := e5
  exact abs_le.mp habs

theorem sq_exp (θ φ θ' φ' : ℝ) :
    (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      + (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2
      + (Real.cos θ - Real.cos θ') ^ 2
    = 2 - 2 * (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) := by
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hφ' : Real.cos φ' ^ 2 + Real.sin φ' ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ'
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hθ' : Real.sin θ' ^ 2 + Real.cos θ' ^ 2 = 1 := Real.sin_sq_add_cos_sq θ'
  have e1 : (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      + (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2
      + (Real.cos θ - Real.cos θ') ^ 2
      = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2)
          + Real.sin θ' ^ 2 * (Real.cos φ' ^ 2 + Real.sin φ' ^ 2)
          - 2 * (Real.sin θ * Real.sin θ' * (Real.cos φ * Real.cos φ' + Real.sin φ * Real.sin φ'))
          + (Real.cos θ ^ 2 + Real.cos θ' ^ 2 - 2 * Real.cos θ * Real.cos θ') := by ring
  rw [e1]
  have e2 : Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = Real.sin θ ^ 2 := by rw [hφ]; ring
  have e2' : Real.sin θ' ^ 2 * (Real.cos φ' ^ 2 + Real.sin φ' ^ 2) = Real.sin θ' ^ 2 := by rw [hφ']; ring
  rw [e2, e2', Real.cos_sub φ φ']
  nlinarith [hθ, hθ']

theorem half_sin_sq (u : ℝ) :
    2 - 2 * Real.cos u = 4 * Real.sin (u / 2) ^ 2 := by
  have hcm := Real.cos_two_mul (u / 2)
  rw [show (2:ℝ) * (u / 2) = u by ring] at hcm
  rw [Real.sin_sq]
  nlinarith

theorem chord_coord1 (θ φ θ' φ' : ℝ) :
    |Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ'|
      ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  have hA : Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
    unfold SphereLib.Slepian.sphereDist
    rw [Real.cos_arccos (A_range θ φ θ' φ').1 (A_range θ φ θ' φ').2]
  have hsq := sq_exp θ φ θ' φ'
  have h22 := half_sin_sq (SphereLib.Slepian.sphereDist θ φ θ' φ')
  have hle : (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') ^ 2
      ≤ (2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)) ^ 2 := by
    nlinarith [hsq, hA, h22,
      sq_nonneg (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ'),
      sq_nonneg (Real.cos θ - Real.cos θ'),
      sq_abs (2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2))]
  have hsinpos : 0 ≤ Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) := by
    show 0 ≤ Real.sin (Real.arccos (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) / 2)
    exact Real.sin_nonneg_of_mem_Icc ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),
      le_trans (div_le_self (Real.arccos_nonneg _) (by norm_num)) (Real.arccos_le_pi _)⟩
  have habs : |Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ'|
      ≤ 2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) := by
    have h := sq_le_sq.mp hle
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hsinpos] at h
  have hfinal : 2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)
      ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
    have := Real.sin_le (x := SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)
      (div_nonneg (Real.arccos_nonneg (Real.cos θ * Real.cos θ'
        + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) (by norm_num))
    nlinarith
  linarith

theorem chord_coord2 (θ φ θ' φ' : ℝ) :
    |Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ'|
      ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  have hA : Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
    unfold SphereLib.Slepian.sphereDist
    rw [Real.cos_arccos (A_range θ φ θ' φ').1 (A_range θ φ θ' φ').2]
  have hsq := sq_exp θ φ θ' φ'
  have h22 := half_sin_sq (SphereLib.Slepian.sphereDist θ φ θ' φ')
  have hle : (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') ^ 2
      ≤ (2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)) ^ 2 := by
    nlinarith [hsq, hA, h22,
      sq_nonneg (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ'),
      sq_nonneg (Real.cos θ - Real.cos θ'),
      sq_abs (2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2))]
  have hsinpos : 0 ≤ Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) := by
    show 0 ≤ Real.sin (Real.arccos (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) / 2)
    exact Real.sin_nonneg_of_mem_Icc ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),
      le_trans (div_le_self (Real.arccos_nonneg _) (by norm_num)) (Real.arccos_le_pi _)⟩
  have habs : |Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ'|
      ≤ 2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2) := by
    have h := sq_le_sq.mp hle
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hsinpos] at h
  have hfinal : 2 * Real.sin (SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)
      ≤ SphereLib.Slepian.sphereDist θ φ θ' φ' := by
    have := Real.sin_le (x := SphereLib.Slepian.sphereDist θ φ θ' φ' / 2)
      (div_nonneg (Real.arccos_nonneg (Real.cos θ * Real.cos θ'
        + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) (by norm_num))
    nlinarith
  linarith




theorem sub_sq_id (φ φ' : ℝ) :
    (Real.cos φ - Real.cos φ') ^ 2 + (Real.sin φ - Real.sin φ') ^ 2
      = 2 - 2 * Real.cos (φ - φ') := by
  have h := sq_exp (Real.pi / 2) φ (Real.pi / 2) φ'
  simp at h
  nlinarith

theorem sin_theta'_ge_half (θ' : ℝ) (h2 : Real.pi / 2 < θ') (h2' : θ' < Real.pi / 2 + 1) :
    1 / 2 ≤ Real.sin θ' := by
  have hcos : Real.sin θ' = Real.cos (θ' - Real.pi / 2) := by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hle : Real.cos 1 ≤ Real.cos (θ' - Real.pi / 2) := by
    have h1 : 0 ≤ θ' - Real.pi / 2 := by linarith
    have h2e : θ' - Real.pi / 2 < 1 := by linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ' - Real.pi / 2) (y := 1) h1
      (by linarith [Real.pi_gt_three]) h2e
    linarith
  have hcos1 : (1:ℝ) / 2 ≤ Real.cos 1 := by
    have hlt : Real.cos (Real.pi / 3) < Real.cos 1 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (x := 1) (y := Real.pi / 3) (by norm_num)
        (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
    rw [Real.cos_pi_div_three] at hlt
    linarith
  linarith

theorem abs_sin_half (a : ℝ) (ha : |a| ≤ 2 * Real.pi) :
    |Real.sin (a / 2)| = Real.sin (|a| / 2) := by
  have h1 : (Real.sin (a / 2)) ^ 2 = (Real.sin (|a| / 2)) ^ 2 := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show (-a : ℝ) / 2 = -(a / 2) by ring, Real.sin_neg]
      ring
  have h2 : 0 ≤ Real.sin (|a| / 2) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor
    · exact div_nonneg (abs_nonneg _) (by norm_num)
    · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  have h4 : |Real.sin (a / 2)| = |Real.sin (|a| / 2)| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, h1]
  rw [h4, abs_of_nonneg h2]

theorem key_B (θ φ θ' φ' : ℝ)
    (hθ : Real.pi / 2 - 1 < θ) (hθ' : θ ≤ Real.pi / 2) (h2 : Real.pi / 2 < θ') (h2' : θ' < Real.pi / 2 + 1)
    (hd : |φ - φ'| ≤ 2 * Real.pi) :
    min |φ - φ'| (2 * Real.pi - |φ - φ'|) ≤ 3 * Real.pi * SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  set u := SphereLib.Slepian.sphereDist θ φ θ' φ'
  have hA : |θ - θ'| ≤ u := key_A θ φ θ' φ' (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hsinle : |Real.sin θ - Real.sin θ'| ≤ u :=
    le_trans (Real.abs_sin_sub_sin_le θ θ') hA
  have hc1 := chord_coord1 θ φ θ' φ'
  have hc2 := chord_coord2 θ φ θ' φ'
  have hsc : Real.sin θ' * (Real.cos φ - Real.cos φ')
      = (Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') - (Real.sin θ - Real.sin θ') * Real.cos φ := by ring
  have hsd : Real.sin θ' * (Real.sin φ - Real.sin φ')
      = (Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') - (Real.sin θ - Real.sin θ') * Real.sin φ := by ring
  have hcb1 : |Real.sin θ' * (Real.cos φ - Real.cos φ')| ≤ 2 * u := by
    rw [hsc]
    have a1 : |(Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ') - (Real.sin θ - Real.sin θ') * Real.cos φ|
        ≤ |Real.sin θ * Real.cos φ - Real.sin θ' * Real.cos φ'| + |(Real.sin θ - Real.sin θ') * Real.cos φ| :=
      abs_sub _ _
    have a2 : |(Real.sin θ - Real.sin θ') * Real.cos φ| = |Real.sin θ - Real.sin θ'| * |Real.cos φ| := abs_mul _ _
    have a3 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
    nlinarith [abs_nonneg (Real.sin θ - Real.sin θ')]
  have hcb2 : |Real.sin θ' * (Real.sin φ - Real.sin φ')| ≤ 2 * u := by
    rw [hsd]
    have a1 : |(Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ') - (Real.sin θ - Real.sin θ') * Real.sin φ|
        ≤ |Real.sin θ * Real.sin φ - Real.sin θ' * Real.sin φ'| + |(Real.sin θ - Real.sin θ') * Real.sin φ| :=
      abs_sub _ _
    have a2 : |(Real.sin θ - Real.sin θ') * Real.sin φ| = |Real.sin θ - Real.sin θ'| * |Real.sin φ| := abs_mul _ _
    have a3 : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
    nlinarith [abs_nonneg (Real.sin θ - Real.sin θ')]
  have hsum : 4 * (Real.sin ((φ - φ') / 2)) ^ 2 = 2 - 2 * Real.cos (φ - φ') :=
    (half_sin_sq (φ - φ')).symm
  have unonneg : 0 ≤ u := Real.arccos_nonneg _
  have hbig : (Real.sin θ') ^ 2 * (2 - 2 * Real.cos (φ - φ')) ≤ 8 * u ^ 2 := by
    have e1 : (2 - 2 * Real.cos (φ - φ')) = (Real.cos φ - Real.cos φ') ^ 2 + (Real.sin φ - Real.sin φ') ^ 2 :=
      (sub_sq_id φ φ').symm
    have p1 : (Real.sin θ') ^ 2 * (Real.cos φ - Real.cos φ') ^ 2 = (Real.sin θ' * (Real.cos φ - Real.cos φ')) ^ 2 := by ring
    have p2 : (Real.sin θ') ^ 2 * (Real.sin φ - Real.sin φ') ^ 2 = (Real.sin θ' * (Real.sin φ - Real.sin φ')) ^ 2 := by ring
    have s1 : (Real.sin θ' * (Real.cos φ - Real.cos φ')) ^ 2 ≤ (2 * u) ^ 2 := by
      have : |Real.sin θ' * (Real.cos φ - Real.cos φ')| ≤ |2 * u| := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) unonneg)]
        exact hcb1
      exact sq_le_sq.mpr this
    have s2 : (Real.sin θ' * (Real.sin φ - Real.sin φ')) ^ 2 ≤ (2 * u) ^ 2 := by
      have : |Real.sin θ' * (Real.sin φ - Real.sin φ')| ≤ |2 * u| := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) unonneg)]
        exact hcb2
      exact sq_le_sq.mpr this
    nlinarith
  have hhalf : 1 / 4 ≤ (Real.sin θ') ^ 2 := by
    have := sin_theta'_ge_half θ' h2 h2'
    nlinarith
  have hcore : (Real.sin ((φ - φ') / 2)) ^ 2 ≤ 8 * u ^ 2 := by
    have hbig' : (Real.sin θ') ^ 2 * (4 * (Real.sin ((φ - φ') / 2)) ^ 2) ≤ 8 * u ^ 2 := by
      rw [hsum]
      exact hbig
    nlinarith [hhalf, sq_nonneg (Real.sin ((φ - φ') / 2)), sq_nonneg u]
  have hsinD : |Real.sin ((φ - φ') / 2)| ≤ 3 * u := by
    have h1 : (Real.sin ((φ - φ') / 2)) ^ 2 ≤ 8 * u ^ 2 := hcore
    have h2 : (8:ℝ) * u ^ 2 ≤ (3 * u) ^ 2 := by nlinarith [sq_nonneg (u : ℝ)]
    have h3 : (Real.sin ((φ - φ') / 2)) ^ 2 ≤ (3 * u) ^ 2 := le_trans h1 h2
    have h := sq_le_sq.mp h3
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_of_nonneg unonneg] at h
  have habsSin : |Real.sin ((φ - φ') / 2)| = Real.sin (|φ - φ'| / 2) := abs_sin_half (φ - φ') hd
  have hmid : min |φ - φ'| (2 * Real.pi - |φ - φ'|) ≤ Real.pi * |Real.sin ((φ - φ') / 2)| := by
    rcases le_total |φ - φ'| Real.pi with h | h
    · rw [min_eq_left (by linarith), habsSin]
      have h3 := Real.mul_le_sin (x := |φ - φ'| / 2)
        (div_nonneg (abs_nonneg _) (by norm_num)) (by linarith)
      have h3' : |φ - φ'| ≤ Real.pi * Real.sin (|φ - φ'| / 2) := by
        have hm := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
        have heq : Real.pi * (2 / Real.pi * (|φ - φ'| / 2)) = |φ - φ'| := by field_simp
        rw [heq] at hm
        exact hm
      exact h3'
    · have hle2 : 2 * Real.pi - |φ - φ'| ≤ Real.pi := by linarith
      rw [min_eq_right (by linarith)]
      have ht : 0 ≤ 2 * Real.pi - |φ - φ'| := by linarith
      have h3 := Real.mul_le_sin (x := (2 * Real.pi - |φ - φ'|) / 2)
        (div_nonneg ht (by norm_num)) (by linarith)
      have h3' : 2 * Real.pi - |φ - φ'| ≤ Real.pi * Real.sin ((2 * Real.pi - |φ - φ'|) / 2) := by
        have hm := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
        have heq : Real.pi * (2 / Real.pi * ((2 * Real.pi - |φ - φ'|) / 2)) = 2 * Real.pi - |φ - φ'| := by
          field_simp
        rw [heq] at hm
        exact hm
      have h4 : Real.sin ((2 * Real.pi - |φ - φ'|) / 2) = Real.sin (|φ - φ'| / 2) := by
        have e : Real.pi - |φ - φ'| / 2 = (2 * Real.pi - |φ - φ'|) / 2 := by ring
        rw [← e]
        exact Real.sin_pi_sub _
      rw [habsSin, ← h4]
      exact h3'
  have hfinal : Real.pi * |Real.sin ((φ - φ') / 2)| ≤ 3 * Real.pi * u := by
    nlinarith [hsinD, Real.pi_pos]
  linarith



theorem bdd_intervalIntegrable (f : ℝ → ℝ) (hM : Measurable f) (M : ℝ) (hM' : ∀ u, |f u| ≤ M)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  apply MeasureTheory.IntegrableOn.intervalIntegrable
  refine MeasureTheory.Measure.integrableOn_of_bounded ?_ hM.aestronglyMeasurable (M := M)
    (Filter.Eventually.of_forall (fun x => by simpa using hM' x))
  show MeasureTheory.volume (Set.Icc (min a b) (max a b)) ≠ ⊤
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top.ne

theorem intervalIntegral_zero_of_fin {f : ℝ → ℝ} {a b : ℝ} {S : Finset ℝ}
    (h : ∀ x, f x ≠ 0 → x ∈ S) : (∫ x in a..b, f x) = 0 := by
  have key : (∫ x in a..b, f x) = ∫ x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hsub : {x | f x ≠ 0} ⊆ (↑S : Set ℝ) := fun x hx => h x hx
    have hz : MeasureTheory.volume {x | f x ≠ 0} = 0 := by
      have h2 : MeasureTheory.volume (↑S : Set ℝ) = 0 := Set.Finite.measure_zero S.finite_toSet _
      have h1 : MeasureTheory.volume {x | f x ≠ 0} ≤ MeasureTheory.volume (↑S : Set ℝ) :=
        MeasureTheory.measure_mono hsub
      exact nonpos_iff_eq_zero.mp (h1.trans (le_of_eq h2))
    filter_upwards [MeasureTheory.ae_iff.mpr hz] with x hx hmem
    exact hx
  rw [key, intervalIntegral.integral_zero]

theorem regionArea_zero_of_lines (A : Set (ℝ × ℝ)) (a b : ℝ)
    (h : ∀ θ φ, (θ, φ) ∈ A → θ = Real.pi / 2 ∨ φ = a ∨ φ = b) :
    SphereLib.Slepian.regionArea A = 0 := by
  unfold SphereLib.Slepian.regionArea
  have inner_zero : ∀ θ : ℝ, θ ≠ Real.pi / 2 →
      (∫ φ in (0:ℝ)..(2 * Real.pi), A.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ) = 0 := by
    intro θ hθ
    apply intervalIntegral_zero_of_fin (S := {a, b})
    intro φ hf
    have hf2 : A.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ ≠ 0 := hf
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hmem : (θ, φ) ∈ A := by
      by_contra hA
      rw [Set.indicator_of_notMem hA] at hf2
      exact hf2 (by norm_num)
    rcases h θ φ hmem with h1 | h1 | h1
    · exact hθ h1
    · exact hc.1 h1
    · exact hc.2 h1
  apply intervalIntegral_zero_of_fin (S := {Real.pi / 2})
  intro θ hf
  by_contra hc
  simp only [Finset.mem_singleton] at hc
  exact hf (inner_zero θ hc)

theorem regionArea_congr_box (A : Set (ℝ × ℝ)) :
    SphereLib.Slepian.regionArea A
      = SphereLib.Slepian.regionArea (A ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)))) := by
  unfold SphereLib.Slepian.regionArea
  apply intervalIntegral.integral_congr
  intro θ hθ
  apply intervalIntegral.integral_congr
  intro φ hφ
  show A.indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
      = (A ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)))).indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
  have hmem : (θ, φ) ∈ (Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi)) := ⟨hθ, hφ⟩
  by_cases hA : (θ, φ) ∈ A
  · have hA2 : (θ, φ) ∈ A ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi))) := ⟨hA, hmem⟩
    rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA2]
  · have hA2 : (θ, φ) ∉ A ∩ ((Set.uIcc (0:ℝ) Real.pi) ×ˢ (Set.uIcc 0 (2 * Real.pi))) := fun hc => hA hc.1
    rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA2]

theorem exc_area_bound (δ : ℝ) (m : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : (m : ℝ) ≤ 2 * Real.pi / δ) (hmlt : 2 * Real.pi / δ < (m : ℝ) + 1) :
    SphereLib.Slepian.regionArea
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico ((m:ℝ) * δ) (2 * Real.pi))) ≤
      (2:ℝ) * δ ^ 2 := by
  classical
  have hm2 : (m:ℝ) * δ ≤ 2 * Real.pi := (le_div_iff₀ hδ0).mp hm
  have hm2' : (0:ℝ) ≤ (m:ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hδ0)
  set W : ℝ → ℝ := fun φ => (Set.Ico ((m:ℝ) * δ) (2 * Real.pi)).indicator (fun _ => (1:ℝ)) φ
  set B : ℝ → ℝ := fun θ => (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)).indicator (fun _ => (1:ℝ)) θ
  have hWm : Measurable W := measurable_const.indicator measurableSet_Ico
  have hBm : Measurable B := measurable_const.indicator measurableSet_Ioo
  have hWb : ∀ u, |W u| ≤ 1 := by
    intro u; simp only [W]
    by_cases hu : u ∈ Set.Ico ((m:ℝ) * δ) (2 * Real.pi)
    · rw [Set.indicator_of_mem hu]; norm_num
    · rw [Set.indicator_of_notMem hu]; norm_num
  have hBb : ∀ u, |B u| ≤ 1 := by
    intro u; simp only [B]
    by_cases hu : u ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)
    · rw [Set.indicator_of_mem hu]; norm_num
    · rw [Set.indicator_of_notMem hu]; norm_num
  have hfac : ∀ θ φ, ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
      (Set.Ico ((m:ℝ) * δ) (2 * Real.pi))).indicator (fun _ => (1:ℝ)) (θ, φ) = B θ * W φ := by
    intro θ φ
    by_cases h1 : θ ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)
    · by_cases h2 : φ ∈ Set.Ico ((m:ℝ) * δ) (2 * Real.pi)
      · have hmem : (θ, φ) ∈ (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico ((m:ℝ) * δ) (2 * Real.pi)) :=
          Set.mem_prod.mpr ⟨h1, h2⟩
        rw [Set.indicator_of_mem hmem]
        simp [B, W, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have hmem : (θ, φ) ∉ (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico ((m:ℝ) * δ) (2 * Real.pi)) :=
          fun hc => h2 (Set.mem_prod.mp hc).2
        rw [Set.indicator_of_notMem hmem]
        simp [B, W, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · have hmem : (θ, φ) ∉ (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico ((m:ℝ) * δ) (2 * Real.pi)) :=
        fun hc => h1 (Set.mem_prod.mp hc).1
      rw [Set.indicator_of_notMem hmem]
      simp [B, W, Set.indicator_of_notMem h1]
  have hW : (∫ φ in (0:ℝ)..(2 * Real.pi), W φ) = 2 * Real.pi - (m:ℝ) * δ := by
    have hsp : (∫ φ in (0:ℝ)..(2 * Real.pi), W φ)
        = (∫ φ in (0:ℝ)..((m:ℝ) * δ), W φ) + (∫ φ in ((m:ℝ) * δ)..(2 * Real.pi), W φ) := by
      exact (intervalIntegral.integral_add_adjacent_intervals
        (bdd_intervalIntegrable W hWm 1 hWb _ _) (bdd_intervalIntegrable W hWm 1 hWb _ _)).symm
    have hz : (∫ φ in (0:ℝ)..((m:ℝ) * δ), W φ) = 0 := by
      have heq : (∫ φ in (0:ℝ)..((m:ℝ) * δ), W φ) = ∫ φ in (0:ℝ)..((m:ℝ) * δ), (0:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume ((m:ℝ) * δ)] with φ hφ hmem
        have hlt : φ < (m:ℝ) * δ := by
          rcases Set.mem_uIoc.mp hmem with hh | hh
          · exact lt_of_le_of_ne hh.2 hφ
          · linarith [hm2']
        show W φ = 0
        exact Set.indicator_of_notMem (fun hc => lt_irrefl ((m:ℝ) * δ)
          (lt_of_le_of_lt (Set.mem_Ico.mp hc).1 hlt)) _
      rw [heq, intervalIntegral.integral_zero]
    have h1 : (∫ φ in ((m:ℝ) * δ)..(2 * Real.pi), W φ) = ∫ φ in ((m:ℝ) * δ)..(2 * Real.pi), (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (2 * Real.pi)] with φ hφ hmem
      have hmem2 : (m:ℝ) * δ ≤ φ ∧ φ < 2 * Real.pi := by
        rcases Set.mem_uIoc.mp hmem with hh | hh
        · exact ⟨le_of_lt hh.1, lt_of_le_of_ne hh.2 hφ⟩
        · linarith [hm2]
      show W φ = 1
      exact Set.indicator_of_mem (Set.mem_Ico.mpr hmem2) _
    rw [hsp, hz, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_add]
  have hBint : IntervalIntegrable (fun θ => B θ * Real.sin θ) MeasureTheory.volume 0 Real.pi := by
    apply bdd_intervalIntegrable (fun θ => B θ * Real.sin θ) (hBm.mul Real.continuous_sin.measurable) 1
    intro u
    have h1 := hBb u
    have h2 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    rw [abs_mul]
    nlinarith [abs_nonneg (B u), abs_nonneg (Real.sin u)]
  have hBintab : ∀ a b : ℝ, IntervalIntegrable (fun θ => B θ * Real.sin θ) MeasureTheory.volume a b := by
    intro a b
    apply bdd_intervalIntegrable _ (hBm.mul Real.continuous_sin.measurable) 1
    intro u
    show |B u * Real.sin u| ≤ 1
    have h1 := hBb u
    have h2 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    rw [abs_mul]
    nlinarith [abs_nonneg (B u), abs_nonneg (Real.sin u)]
  have hB : (∫ θ in (0:ℝ)..Real.pi, B θ * Real.sin θ) ≤ (2:ℝ) * δ := by
    have h1 : (∫ θ in (0:ℝ)..Real.pi, B θ * Real.sin θ)
        = (∫ θ in (0:ℝ)..(Real.pi / 2 - δ), B θ * Real.sin θ)
          + (∫ θ in (Real.pi / 2 - δ)..Real.pi, B θ * Real.sin θ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hBintab _ _) (hBintab _ _)).symm
    have h2 : (∫ θ in (Real.pi / 2 - δ)..Real.pi, B θ * Real.sin θ)
        = (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), B θ * Real.sin θ)
          + (∫ θ in (Real.pi / 2 + δ)..Real.pi, B θ * Real.sin θ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hBintab _ _) (hBintab _ _)).symm
    rw [h1, h2]
    have hz1 : (∫ θ in (0:ℝ)..(Real.pi / 2 - δ), B θ * Real.sin θ) = 0 := by
      have heq : (∫ θ in (0:ℝ)..(Real.pi / 2 - δ), B θ * Real.sin θ)
          = ∫ θ in (0:ℝ)..(Real.pi / 2 - δ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        have hm0 : (0:ℝ) ≤ Real.pi / 2 - δ := by linarith [Real.pi_gt_three]
        have h1 : θ ≤ Real.pi / 2 - δ := by
          rcases Set.mem_uIcc.mp hθ with hh | hh
          · exact hh.2
          · linarith
        show B θ * Real.sin θ = 0
        have hnm : θ ∉ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) :=
          fun hc => lt_irrefl _ (lt_of_le_of_lt h1 hc.1)
        have hB0 : B θ = 0 := Set.indicator_of_notMem hnm _
        rw [hB0]
        ring
      rw [heq, intervalIntegral.integral_zero]
    have hz2 : (∫ θ in (Real.pi / 2 + δ)..Real.pi, B θ * Real.sin θ) = 0 := by
      have heq : (∫ θ in (Real.pi / 2 + δ)..Real.pi, B θ * Real.sin θ)
          = ∫ θ in (Real.pi / 2 + δ)..Real.pi, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        have hm0 : Real.pi / 2 + δ ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h1 : Real.pi / 2 + δ ≤ θ := by
          rcases Set.mem_uIcc.mp hθ with hh | hh
          · exact hh.1
          · linarith
        show B θ * Real.sin θ = 0
        have hnm : θ ∉ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) :=
          fun hc => lt_irrefl _ (lt_of_le_of_lt h1 hc.2)
        have hB0 : B θ = 0 := Set.indicator_of_notMem hnm _
        rw [hB0]
        ring
      rw [heq, intervalIntegral.integral_zero]
    have hmid : (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), B θ * Real.sin θ) ≤ (2:ℝ) * δ := by
      have heq : (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), B θ * Real.sin θ)
          = ∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), Real.sin θ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (Real.pi / 2 + δ),
          MeasureTheory.Measure.ae_ne MeasureTheory.volume (Real.pi / 2 - δ)] with θ hθ1 hθ2 hmem
        have hmem' : θ ∈ Set.uIoc (Real.pi / 2 - δ) (Real.pi / 2 + δ) := hmem
        have hθin : θ ∈ Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) := by
          rcases Set.mem_uIoc.mp hmem with hh | hh
          · exact ⟨hh.1, lt_of_le_of_ne hh.2 hθ1⟩
          · linarith [Real.pi_gt_three]
        show B θ * Real.sin θ = Real.sin θ
        have hB1 : B θ = 1 := Set.indicator_of_mem hθin _
        rw [hB1]
        ring
      rw [heq]
      have hmono : (∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), Real.sin θ)
          ≤ ∫ θ in (Real.pi / 2 - δ)..(Real.pi / 2 + δ), (1:ℝ) := by
        apply intervalIntegral.integral_mono_on
        · exact le_of_lt (by linarith [Real.pi_gt_three])
        · exact bdd_intervalIntegrable (fun x => Real.sin x) Real.continuous_sin.measurable 1
            (fun u => by simpa using Real.abs_sin_le_one u) _ _
        · exact bdd_intervalIntegrable (fun _ => (1:ℝ)) measurable_const 1 (fun _ => by norm_num) _ _
        · intro x hx
          exact Real.sin_le_one x
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : (Real.pi / 2 + δ - (Real.pi / 2 - δ)) * (1:ℝ) = 2 * δ := by ring
      rw [hlen] at hmono
      have := Real.sin_le (x := δ) (le_of_lt hδ0)
      linarith
    rw [hz1, hz2]
    linarith
  have hfac' : SphereLib.Slepian.regionArea
      ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico ((m:ℝ) * δ) (2 * Real.pi)))
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), B θ * W φ * Real.sin θ) := by
    unfold SphereLib.Slepian.regionArea
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply intervalIntegral.integral_congr
    intro φ hφ
    show ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
      (Set.Ico ((m:ℝ) * δ) (2 * Real.pi))).indicator (fun _ => (1:ℝ)) (θ, φ) * Real.sin θ
      = B θ * W φ * Real.sin θ
    rw [hfac θ φ]
  rw [hfac']
  have hinner : ∀ θ : ℝ, (∫ φ in (0:ℝ)..(2 * Real.pi), B θ * W φ * Real.sin θ)
      = (2 * Real.pi - (m:ℝ) * δ) * (B θ * Real.sin θ) := by
    intro θ
    have hconv : (fun φ => B θ * W φ * Real.sin θ) = (fun φ => W φ * (B θ * Real.sin θ)) := by
      funext φ; ring
    rw [hconv, intervalIntegral.integral_mul_const, hW]
  have hfin : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), B θ * W φ * Real.sin θ)
      = (∫ θ in (0:ℝ)..Real.pi, (2 * Real.pi - (m:ℝ) * δ) * (B θ * Real.sin θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hinner θ
  rw [hfin, intervalIntegral.integral_const_mul]
  have hnn : (0:ℝ) ≤ 2 * Real.pi - (m:ℝ) * δ := by linarith
  have hstep1 : (2 * Real.pi - (m:ℝ) * δ) * (∫ θ in (0:ℝ)..Real.pi, B θ * Real.sin θ)
      ≤ (2 * Real.pi - (m:ℝ) * δ) * ((2:ℝ) * δ) := mul_le_mul_of_nonneg_left hB hnn
  have hlt' : (2:ℝ) * Real.pi < ((m:ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp hmlt
  have hstep2 : (2 * Real.pi - (m:ℝ) * δ) * ((2:ℝ) * δ) ≤ (2:ℝ) * δ ^ 2 := by
    nlinarith [le_of_lt hδ0]
  have hfinal' : (2 * Real.pi - (m:ℝ) * δ) * (∫ θ in (0:ℝ)..Real.pi, B θ * Real.sin θ)
      ≤ (2:ℝ) * δ ^ 2 := le_trans hstep1 hstep2
  linarith

noncomputable def rot (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos α, -Real.sin α, 0], ![Real.sin α, Real.cos α, 0], ![0, 0, 1]]

theorem rot_action (α θ φ : ℝ) :
    (rot α).transpose.mulVec (SphereLib.Slepian.toSphere θ φ)
      = SphereLib.Slepian.toSphere θ (φ - α) := by
  have hrow : ∀ k : Fin 3, ((rot α).transpose.mulVec (SphereLib.Slepian.toSphere θ φ)) k
      = SphereLib.Slepian.toSphere θ (φ - α) k := by
    intro k
    rcases k with ⟨k, hk⟩
    interval_cases k
    · simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three,
        rot, Matrix.transpose, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SphereLib.Slepian.toSphere]
      have hc : Real.cos (φ - α) = Real.cos φ * Real.cos α + Real.sin φ * Real.sin α :=
        Real.cos_sub φ α
      rw [hc]
      ring
    · simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three,
        rot, Matrix.transpose, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SphereLib.Slepian.toSphere]
      have hs : Real.sin (φ - α) = Real.sin φ * Real.cos α - Real.cos φ * Real.sin α :=
        Real.sin_sub φ α
      rw [hs]
      ring
    · simp [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three,
        rot, Matrix.transpose, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SphereLib.Slepian.toSphere]
  funext k
  exact hrow k

theorem cos_pos_of_mem (x : ℝ) (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < Real.cos x := by
  rw [← Real.sin_pi_div_two_sub]
  apply Real.sin_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three, hx.1, hx.2]

theorem atan_tan_near (δ ψ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hψl : -2 * Real.pi + δ / 2 ≤ ψ) (hψr : ψ ≤ 2 * Real.pi - δ / 2)
    (hc : 0 < Real.cos ψ) (hb : |Real.arctan (Real.tan ψ)| < δ / 2) : |ψ| < δ / 2 := by
  set β := Real.arctan (Real.tan ψ)
  have hβ : -(Real.pi / 2) < β ∧ β < Real.pi / 2 :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htb : Real.tan β = Real.tan ψ := Real.tan_arctan _
  have hcb : 0 < Real.cos β := cos_pos_of_mem β ⟨hβ.1, hβ.2⟩
  have hsin : Real.sin (ψ - β) = 0 := by
    rw [Real.sin_sub]
    have t1 : Real.sin β * Real.cos ψ = Real.cos β * Real.sin ψ := by
      have h1 := htb
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at h1
      have h2 : Real.cos ψ ≠ 0 := ne_of_gt hc
      have h3 : Real.cos β ≠ 0 := ne_of_gt hcb
      field_simp at h1
      nlinarith
    nlinarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have key : ψ = β + (n:ℝ) * Real.pi := by linarith
  have habs1 : |ψ - β| ≤ |ψ| + |β| := abs_sub ψ β
  have hψb : |ψ| ≤ 2 * Real.pi - δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbb : |β| < δ / 2 := hb
  have hdiff : |(n:ℝ) * Real.pi| < 2 * Real.pi := by
    have e : |(n:ℝ) * Real.pi| = |ψ - β| := by rw [← hn]
    rw [e]
    nlinarith [abs_nonneg ψ, abs_nonneg β]
  have hnn : |(n:ℝ)| < 2 := by
    have := abs_mul (n:ℝ) Real.pi
    rw [abs_of_nonneg (le_of_lt Real.pi_pos)] at this
    nlinarith [Real.pi_gt_three]
  have hnn2 : |n| < 2 := by exact_mod_cast hnn
  have hlo : -2 < n := (abs_lt.mp hnn2).1
  have hhi : n < 2 := (abs_lt.mp hnn2).2
  interval_cases n
  · rw [key] at hc
    push_cast at hc
    rw [show β + (-1 : ℝ) * Real.pi = β - Real.pi by ring] at hc
    rw [show Real.cos (β - Real.pi) = Real.cos (β + Real.pi) by
      rw [← Real.cos_add_two_pi (β - Real.pi)]
      congr 1
      ring] at hc
    rw [Real.cos_add_pi] at hc
    linarith
  · rw [Int.cast_zero, zero_mul, add_zero] at key
    rw [key]
    exact hb
  · rw [key] at hc
    push_cast at hc
    rw [one_mul, Real.cos_add_pi] at hc
    linarith

theorem refCell1_iff (δ θ ψ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hψ : ψ ∈ Set.Icc (-2 * Real.pi + δ / 2) (2 * Real.pi - δ / 2)) :
    (SphereLib.Slepian.toSphere θ ψ ∈ SphereLib.Slepian.refCell δ 1) ↔
      (Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 ∧ |ψ| < δ / 2) := by
  have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
    rw [Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos hθ.1 hθ.2]
  have hcos : Real.cos θ > 0 → θ < Real.pi / 2 := by
    intro hc
    by_contra hge
    have hge' : Real.pi / 2 ≤ θ := le_of_not_gt hge
    have hmem1 : Real.pi / 2 ∈ Set.Icc (0:ℝ) Real.pi :=
      ⟨le_of_lt Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
    have h2c : Real.cos θ ≤ Real.cos (Real.pi / 2) :=
      Real.antitoneOn_cos hmem1 hθ hge'
    rw [Real.cos_pi_div_two] at h2c
    exact lt_irrefl _ (lt_of_lt_of_le hc h2c)
  have hts0 : SphereLib.Slepian.toSphere θ ψ 0 = Real.sin θ * Real.cos ψ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_zero θ ψ
  have hts1 : SphereLib.Slepian.toSphere θ ψ 1 = Real.sin θ * Real.sin ψ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_one θ ψ
  have hts2 : SphereLib.Slepian.toSphere θ ψ 2 = Real.cos θ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_two θ ψ
  constructor
  · intro h
    simp only [SphereLib.Slepian.refCell, Set.mem_setOf_eq] at h
    rw [hts0, hts1, hts2] at h
    rcases h with ⟨h1, h2, h3, h4⟩
    rw [one_mul] at h3 h4
    rw [harc] at h3 h4
    have hθr : Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 := ⟨by linarith, hcos (by
      have : 0 < Real.arcsin (Real.cos θ) := by rw [harc]; linarith
      exact Real.arcsin_pos.mp this)⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcosψ : 0 < Real.cos ψ := by
      by_contra hc
      have hz : Real.cos ψ ≤ 0 := le_of_not_gt hc
      have hzz : Real.sin θ * Real.cos ψ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) hz
      nlinarith
    have htan : Real.tan ψ = (Real.sin θ * Real.sin ψ) / (Real.sin θ * Real.cos ψ) := by
      rw [Real.tan_eq_sin_div_cos]
      have : Real.sin θ ≠ 0 := ne_of_gt hs
      field_simp
    have hb : |Real.arctan (Real.tan ψ)| < δ / 2 := by
      rw [htan]
      exact h1
    exact ⟨hθr.1, hθr.2, atan_tan_near δ ψ hδ0 hδ1 hψ.1 hψ.2 hcosψ hb⟩
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    have h3' : -(δ / 2) < ψ ∧ ψ < δ / 2 := abs_lt.mp h3
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcosψ : 0 < Real.cos ψ := cos_pos_of_mem ψ ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    simp only [SphereLib.Slepian.refCell, Set.mem_setOf_eq]
    rw [hts0, hts1, hts2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h3' : -(δ / 2) < ψ ∧ ψ < δ / 2 := abs_lt.mp h3
      have htb : Real.arctan (Real.tan ψ) = ψ := Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
      have htn : (Real.sin θ * Real.sin ψ) / (Real.sin θ * Real.cos ψ) = Real.tan ψ := by
        rw [Real.tan_eq_sin_div_cos]
        have : Real.sin θ ≠ 0 := ne_of_gt hs
        field_simp
      rw [htn, htb]
      exact h3
    · exact mul_pos hs hcosψ
    · rw [one_mul, harc]; linarith
    · rw [one_mul, harc]; linarith

theorem refCellm_iff (δ θ ψ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hψ : ψ ∈ Set.Icc (-2 * Real.pi + δ / 2) (2 * Real.pi - δ / 2)) :
    (SphereLib.Slepian.toSphere θ ψ ∈ SphereLib.Slepian.refCell δ (-1)) ↔
      (Real.pi / 2 < θ ∧ θ < Real.pi / 2 + δ ∧ |ψ| < δ / 2) := by
  have harc : Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
    rw [Real.arcsin_eq_pi_div_two_sub_arccos, Real.arccos_cos hθ.1 hθ.2]
  have hts0 : SphereLib.Slepian.toSphere θ ψ 0 = Real.sin θ * Real.cos ψ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_zero θ ψ
  have hts1 : SphereLib.Slepian.toSphere θ ψ 1 = Real.sin θ * Real.sin ψ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_one θ ψ
  have hts2 : SphereLib.Slepian.toSphere θ ψ 2 = Real.cos θ :=
    SphereLib.Internal.Service.lean_service.ROTCROSS_whole.ts_val_two θ ψ
  constructor
  · intro h
    simp only [SphereLib.Slepian.refCell, Set.mem_setOf_eq] at h
    rw [hts0, hts1, hts2] at h
    rcases h with ⟨h1, h2, h3, h4⟩
    have h3' : Real.arcsin (Real.cos θ) < 0 := by linarith
    have h4' : -Real.arcsin (Real.cos θ) < δ := by linarith
    rw [harc] at h3' h4'
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcosψ : 0 < Real.cos ψ := by
      by_contra hc
      have hz : Real.cos ψ ≤ 0 := le_of_not_gt hc
      have hzz : Real.sin θ * Real.cos ψ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) hz
      nlinarith
    have htan : Real.tan ψ = (Real.sin θ * Real.sin ψ) / (Real.sin θ * Real.cos ψ) := by
      rw [Real.tan_eq_sin_div_cos]
      have : Real.sin θ ≠ 0 := ne_of_gt hs
      field_simp
    have hb : |Real.arctan (Real.tan ψ)| < δ / 2 := by
      rw [htan]
      exact h1
    refine ⟨?_, ?_, atan_tan_near δ ψ hδ0 hδ1 hψ.1 hψ.2 hcosψ hb⟩
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_gt_three]
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    have h3' : -(δ / 2) < ψ ∧ ψ < δ / 2 := abs_lt.mp h3
    have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcosψ : 0 < Real.cos ψ := cos_pos_of_mem ψ ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    simp only [SphereLib.Slepian.refCell, Set.mem_setOf_eq]
    rw [hts0, hts1, hts2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htb : Real.arctan (Real.tan ψ) = ψ := Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
      have htn : (Real.sin θ * Real.sin ψ) / (Real.sin θ * Real.cos ψ) = Real.tan ψ := by
        rw [Real.tan_eq_sin_div_cos]
        have : Real.sin θ ≠ 0 := ne_of_gt hs
        field_simp
      rw [htn, htb]
      exact h3
    · exact mul_pos hs hcosψ
    · rw [neg_mul, one_mul, harc]; linarith
    · rw [neg_mul, one_mul, harc]; linarith

theorem rot_SO (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]]) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hmul : (Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]]) *
      (Matrix.of ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]])ᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.sum_univ_three] <;>
      nlinarith [h]
  constructor
  · exact hmul
  · rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    nlinarith [h]

theorem hcSliver (δ a : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (ha : 0 ≤ a)
    (hb : a + δ ≤ 2 * Real.pi) :
    let S := Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) ×ˢ Set.Ico a (a + δ)
    let U := rot (a + δ / 2)
    let Ω := {p : ℝ × ℝ | p.1 ≤ Real.pi / 2}
    SphereLib.Slepian.regionArea (symmDiff (Ω ∩ S) (SphereLib.Slepian.rotCell δ 1 U)) +
      SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ S) (SphereLib.Slepian.rotCell δ (-1) U)) = 0 := by
  dsimp only
  have H (θ φ : ℝ) (ht : θ ∈ Set.Icc 0 Real.pi) (hp : φ ∈ Set.Icc 0 (2 * Real.pi)) :
      φ - (a + δ / 2) ∈ Set.Icc (-2 * Real.pi + δ / 2) (2 * Real.pi - δ / 2) :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have key (θ φ : ℝ) (ht : θ ∈ Set.Icc 0 Real.pi) (hp : φ ∈ Set.Icc 0 (2 * Real.pi)) :
      ((θ, φ) ∈ SphereLib.Slepian.rotCell δ 1 (rot (a + δ / 2)) ↔
        Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 ∧ a < φ ∧ φ < a + δ) ∧
      ((θ, φ) ∈ SphereLib.Slepian.rotCell δ (-1) (rot (a + δ / 2)) ↔
        Real.pi / 2 < θ ∧ θ < Real.pi / 2 + δ ∧ a < φ ∧ φ < a + δ) := by
    simp only [SphereLib.Slepian.rotCell, Set.mem_setOf_eq, rot_action,
      refCell1_iff δ θ _ hd hd1 ht (H θ φ ht hp),
      refCellm_iff δ θ _ hd hd1 ht (H θ φ ht hp), abs_lt]
    constructor <;> (constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨h1, h2, by linarith, by linarith⟩)
  have side (b : Bool) : SphereLib.Slepian.regionArea
      (symmDiff
        ((if b then {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} else {p : ℝ × ℝ | p.1 ≤ Real.pi / 2}ᶜ) ∩
          (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ) ×ˢ Set.Ico a (a + δ)))
        (SphereLib.Slepian.rotCell δ (if b then 1 else -1) (rot (a + δ / 2)))) = 0 := by
    rw [regionArea_congr_box]
    apply regionArea_zero_of_lines _ a (a + δ)
    intro θ φ h
    have ht := h.2.1
    have hp := h.2.2
    rw [Set.uIcc_of_le Real.pi_nonneg] at ht
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)] at hp
    by_contra! hn
    have hnθ : θ ≤ Real.pi / 2 ↔ θ < Real.pi / 2 := ⟨fun hh => lt_of_le_of_ne hh hn.1, le_of_lt⟩
    have hnφ : a ≤ φ ↔ a < φ := ⟨fun hh => lt_of_le_of_ne hh (Ne.symm hn.2.1), le_of_lt⟩
    have hk := key θ φ ht hp
    have h' := h.1
    cases b <;>
      simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, Set.mem_symmDiff,
        Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo,
        Set.mem_Ico, hk.1, hk.2, hnφ, hnθ] at h'
    · have E : (¬ θ < Real.pi / 2 ∧ (Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 + δ) ∧
          a < φ ∧ φ < a + δ) ↔ (Real.pi / 2 < θ ∧ θ < Real.pi / 2 + δ ∧ a < φ ∧ φ < a + δ) := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hn.1), h2.2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨not_lt_of_ge h1.le, ⟨by linarith, h2⟩, h3⟩
      simp only [E, and_not_self, or_self] at h'
    · have E : (θ < Real.pi / 2 ∧ (Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 + δ) ∧
          a < φ ∧ φ < a + δ) ↔ (Real.pi / 2 - δ < θ ∧ θ < Real.pi / 2 ∧ a < φ ∧ φ < a + δ) := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2.1, h1, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, ⟨h1, by linarith⟩, h3⟩
      simp only [E, and_not_self, or_self] at h'
  have h1 := side true
  have h2 := side false
  simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false] at h1 h2
  rw [h1, h2, add_zero]
noncomputable def hcSeam (δ : ℝ) (m : ℕ) (i : Fin (m+1) ⊕ Unit) : ℝ :=
  i.elim (fun j => (j.val : ℝ) * δ) (fun _ => 2 * Real.pi)

noncomputable def hcΩ : Set (ℝ × ℝ) := {p | p.1 ≤ Real.pi / 2}

noncomputable def hcBand (δ : ℝ) : Set ℝ := Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)

noncomputable def hcCell (δ : ℝ) {m : ℕ} (i : Fin m) : Set (ℝ × ℝ) :=
  hcBand δ ×ˢ Set.Ico ((i.val : ℝ) * δ) (((i.val + 1 : ℕ) : ℝ) * δ)

noncomputable def hcExc (δ : ℝ) (m : ℕ) (_ : Fin 1) : Set (ℝ × ℝ) :=
  hcBand δ ×ˢ Set.Ico ((m : ℝ) * δ) (2 * Real.pi)

noncomputable def hcRect (u a b : ℝ) : Set (ℝ × ℝ) := Set.Icc (Real.pi / 2 - u) (Real.pi / 2) ×ˢ Set.Icc a b

noncomputable def hcCover (δ : ℝ) (m : ℕ) (u : ℝ) : Set (ℝ × ℝ) :=
  if δ ≤ u then hcRect u 0 (2 * Real.pi) else
    ⋃ i : Fin (m+1) ⊕ Unit,
      hcRect u (hcSeam δ m i - 3 * Real.pi * u) (hcSeam δ m i + 3 * Real.pi * u)

theorem hcSeam_hit {δ φ ψ r : ℝ} (hd : 0 < δ) {m : ℕ}
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) (hψ : ψ ∈ Set.Ioo 0 (2 * Real.pi))
    (hn : ¬ ((∃ i : Fin m, φ ∈ Set.Ico ((i.val : ℝ) * δ) (((i.val + 1 : ℕ) : ℝ) * δ) ∧
                         ψ ∈ Set.Ico ((i.val : ℝ) * δ) (((i.val + 1 : ℕ) : ℝ) * δ)) ∨
             (φ ∈ Set.Ico ((m : ℝ) * δ) (2 * Real.pi) ∧ ψ ∈ Set.Ico ((m : ℝ) * δ) (2 * Real.pi))))
    (h : min |φ - ψ| (2 * Real.pi - |φ - ψ|) ≤ r) :
    ∃ i : Fin (m+1) ⊕ Unit, |φ - hcSeam δ m i| ≤ r := by
  rcases min_le_iff.mp h with h | h
  · let j := Nat.floor (φ / δ)
    have hl : (j : ℝ) * δ ≤ φ := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hφ.1.le hd.le))
    have hr : φ < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hc (j : ℕ) (hj : j ≤ m) : hcSeam δ m (Sum.inl ⟨j, by omega⟩) = (j : ℝ) * δ := rfl
    by_cases hj : j < m
    · have hφj : φ ∈ Set.Ico ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ) :=
        ⟨hl, by simpa only [Nat.cast_add, Nat.cast_one] using hr⟩
      have hψj : ψ ∉ Set.Ico ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ) :=
        fun hψj => hn (Or.inl ⟨⟨j, hj⟩, hφj, hψj⟩)
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt, Nat.cast_add, Nat.cast_one] at hψj
      rcases hψj with hlow | hhigh
      · refine ⟨Sum.inl ⟨j, by omega⟩, ?_⟩
        rw [hc j hj.le, abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith [(abs_le.mp h).2]
      · refine ⟨Sum.inl ⟨j+1, by omega⟩, ?_⟩
        rw [hc (j+1) (by omega), Nat.cast_add, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr hr.le)]
        linarith [(abs_le.mp h).1]
    · have hmj : (m : ℝ) ≤ j := Nat.cast_le.mpr (by omega)
      have hmφ : (m : ℝ) * δ ≤ φ := (mul_le_mul_of_nonneg_right hmj hd.le).trans hl
      have hψm : ψ < (m : ℝ) * δ := by
        apply lt_of_not_ge
        intro hh
        exact hn (Or.inr ⟨⟨hmφ, hφ.2⟩, ⟨hh, hψ.2⟩⟩)
      refine ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
      rw [hc m le_rfl, abs_of_nonneg (sub_nonneg.mpr hmφ)]
      linarith [(abs_le.mp h).2]
  · have ha := hφ.1
    have hb := hφ.2
    have hc := hψ.1
    have he := hψ.2
    rcases le_total φ ψ with hp | hp
    · refine ⟨Sum.inl ⟨0, by omega⟩, ?_⟩
      simp only [hcSeam, Sum.elim_inl, Fin.val_mk, Nat.cast_zero]
      rw [zero_mul, sub_zero, abs_of_nonneg ha.le]
      rw [abs_of_nonpos (sub_nonpos.mpr hp)] at h
      linarith
    · refine ⟨Sum.inr (), ?_⟩
      change |φ - 2 * Real.pi| ≤ r
      rw [abs_of_nonpos (sub_nonpos.mpr hb.le)]
      rw [abs_of_nonneg (sub_nonneg.mpr hp)] at h
      linarith

theorem hcCover_hit (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (m : ℕ)
    (p q : ℝ × ℝ) (hp : p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    (hq : q ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    (hx : p.1 ≤ Real.pi / 2) (hy : Real.pi / 2 < q.1)
    (hn : ¬ ((∃ i : Fin m, p ∈ hcCell δ i ∧ q ∈ hcCell δ i) ∨
              (∃ i, p ∈ hcExc δ m i ∧ q ∈ hcExc δ m i))) :
    p ∈ hcCover δ m (SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2) := by
  let u := SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2
  have A := key_A p.1 p.2 q.1 q.2 hp.1.1.le hp.1.2.le hq.1.1.le hq.1.2.le
  rw [abs_of_nonpos (by linarith : p.1 - q.1 ≤ 0)] at A
  change -(p.1 - q.1) ≤ u at A
  have ht : p.1 ∈ Set.Icc (Real.pi / 2 - u) (Real.pi / 2) := ⟨by linarith, hx⟩
  change p ∈ hcCover δ m u
  unfold hcCover
  split_ifs with h
  · exact ⟨ht, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  · have hu : u < δ := lt_of_not_ge h
    have hpb : p.1 ∈ hcBand δ := ⟨by linarith, by linarith⟩
    have hqb : q.1 ∈ hcBand δ := ⟨by linarith, by linarith⟩
    have hb := key_B p.1 p.2 q.1 q.2 (by linarith) hx hy (by linarith)
      (abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩)
    obtain ⟨i, hi⟩ := hcSeam_hit (m := m) hd hp.2 hq.2 (by
      intro hall
      apply hn
      rcases hall with ⟨i, hi, hi'⟩ | ⟨hi, hi'⟩
      · exact Or.inl ⟨i, ⟨hpb, hi⟩, ⟨hqb, hi'⟩⟩
      · exact Or.inr ⟨0, ⟨hpb, hi⟩, ⟨hqb, hi'⟩⟩) hb
    apply Set.mem_iUnion.mpr
    refine ⟨i, ht, ?_, ?_⟩ <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
noncomputable abbrev hcI (b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo 0 b)

noncomputable abbrev hcBox : MeasureTheory.Measure (ℝ × ℝ) :=
  (hcI Real.pi).prod (hcI (2 * Real.pi))

theorem hc_bdd {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) : MeasureTheory.Integrable f μ := by
  exact (MeasureTheory.integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

theorem hcChart (F : ℝ × ℝ → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂hcBox) = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (θ, φ) := by
  rw [MeasureTheory.integral_prod F (hc_bdd hcBox hF B hB)]
  change (∫ θ in Set.Ioo (0:ℝ) Real.pi, ∫ φ in Set.Ioo (0:ℝ) (2 * Real.pi), F (θ, φ)) = _
  simp only [SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.setIoo_integral_eq_interval
    _ _ _ Real.pi_nonneg,
    SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.setIoo_integral_eq_interval
      _ _ _ (by positivity : (0:ℝ) ≤ 2 * Real.pi)]

theorem hcBox_ae : ∀ᵐ p ∂hcBox, p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) := by
  rw [MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))] with θ hθ
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) (2 * Real.pi)))] with φ hφ
  exact ⟨hθ, hφ⟩

theorem hcRect_joint (a b : ((ℝ × ℝ) × ℝ) → ℝ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {w : (ℝ × ℝ) × ℝ | w.1 ∈ hcRect w.2 (a w) (b w)} := by
  change MeasurableSet (({w : (ℝ × ℝ) × ℝ | Real.pi / 2 - w.2 ≤ w.1.1} ∩
    {w : (ℝ × ℝ) × ℝ | w.1.1 ≤ Real.pi / 2}) ∩
    ({w : (ℝ × ℝ) × ℝ | a w ≤ w.1.2} ∩ {w : (ℝ × ℝ) × ℝ | w.1.2 ≤ b w}))
  exact ((measurableSet_le ((measurable_const (a := Real.pi / 2)).sub measurable_snd)
    (measurable_fst.fst)).inter
    (measurableSet_le (measurable_fst.fst) measurable_const)).inter
    ((measurableSet_le ha (measurable_fst.snd)).inter (measurableSet_le (measurable_fst.snd) hb))

theorem hcCover_meas (δ : ℝ) (m : ℕ) :
    MeasurableSet {w : (ℝ × ℝ) × ℝ | w.1 ∈ hcCover δ m w.2} := by
  have hm₁ : MeasurableSet {w : (ℝ × ℝ) × ℝ | δ ≤ w.2} :=
    measurableSet_le measurable_const measurable_snd
  have hm₂ (i : Fin (m+1) ⊕ Unit) : MeasurableSet
      {w : (ℝ × ℝ) × ℝ | w.1 ∈ hcRect w.2 (hcSeam δ m i - 3 * Real.pi * w.2)
        (hcSeam δ m i + 3 * Real.pi * w.2)} := by
    have A : Measurable (fun w : (ℝ × ℝ) × ℝ => 3 * Real.pi * w.2) :=
      measurable_const.mul measurable_snd
    exact hcRect_joint _ _ (measurable_const.sub A) (measurable_const.add A)
  have hcRect_meas := hcRect_joint (fun _ => 0) (fun _ => 2 * Real.pi)
    measurable_const measurable_const
  convert (hm₁.inter hcRect_meas).union (hm₁.compl.inter (MeasurableSet.iUnion hm₂)) using 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion]
  unfold hcCover
  by_cases h : δ ≤ w.2 <;> simp [h]

theorem hcCover_slice (δ : ℝ) (m : ℕ) (u : ℝ) : MeasurableSet (hcCover δ m u) :=
  (hcCover_meas δ m).preimage (measurable_id.prodMk measurable_const)

theorem hcBox_le_volume : hcBox ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
  MeasureTheory.Measure.prod_mono MeasureTheory.Measure.restrict_le_self
    MeasureTheory.Measure.restrict_le_self

theorem hcRect_volume (u a b : ℝ) (hu : 0 ≤ u) (hab : a ≤ b) :
    MeasureTheory.volume (hcRect u a b) = ENNReal.ofReal (u * (b - a)) := by
  change ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume)
    (Set.Icc (Real.pi / 2 - u) (Real.pi / 2) ×ˢ Set.Icc a b) = _
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    show Real.pi / 2 - (Real.pi / 2 - u) = u by ring, ENNReal.ofReal_mul hu]

theorem hcCover_budget (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (m : ℕ)
    (hm : (m : ℝ) * δ ≤ 2 * Real.pi) (u : ℝ) (hu : 0 ≤ u) :
    2 * Real.pi * hcBox.real (hcCover δ m u) ≤ 1000 * (2 * Real.pi) / δ * u ^ 2 := by
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_lt_four
  unfold hcCover
  split_ifs with h
  · have hv := hcRect_volume u 0 (2 * Real.pi) hu (by positivity)
    simp only [sub_zero] at hv
    have hle : hcBox.real (hcRect u 0 (2 * Real.pi)) ≤ u * (2 * Real.pi) := by
      unfold MeasureTheory.Measure.real
      exact (ENNReal.toReal_le_toReal (by finiteness) (hv ▸ ENNReal.ofReal_ne_top)).mpr
        (hcBox_le_volume _) |>.trans_eq (by rw [hv, ENNReal.toReal_ofReal (by positivity)])
    have hu' : u ≤ u ^ 2 / δ := (le_div_iff₀ hd).2 (by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)])
    calc
      _ ≤ 2 * Real.pi * (u * (2 * Real.pi)) := by gcongr
      _ ≤ 1000 * (2 * Real.pi) / δ * u ^ 2 := by
        calc
          _ = (2 * Real.pi) * (2 * Real.pi) * u := by ring
          _ ≤ (2 * Real.pi) * (2 * Real.pi) * (u ^ 2 / δ) := by gcongr
          _ ≤ (2 * Real.pi) * 1000 * (u ^ 2 / δ) := by gcongr; linarith
          _ = _ := by ring
  · let A : Fin (m+1) ⊕ Unit → Set (ℝ × ℝ) := fun i =>
      hcRect u (hcSeam δ m i - 3 * Real.pi * u) (hcSeam δ m i + 3 * Real.pi * u)
    have hA (i : Fin (m+1) ⊕ Unit) : MeasureTheory.volume (A i) =
        ENNReal.ofReal (6 * Real.pi * u ^ 2) := by
      dsimp only [A]
      rw [hcRect_volume _ _ _ hu (by nlinarith [mul_nonneg pi0.le hu])]
      congr 1
      ring
    have hvol : hcBox (⋃ i, A i) ≤ ENNReal.ofReal (((m:ℝ)+2) * (6 * Real.pi * u ^ 2)) := by
      calc
        _ ≤ MeasureTheory.volume (⋃ i, A i) := hcBox_le_volume _
        _ ≤ ∑' i, MeasureTheory.volume (A i) := MeasureTheory.measure_iUnion_le A
        _ = _ := by
          rw [tsum_fintype]
          simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            Fintype.card_unit, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (((m + 1 + 1 : ℕ) : ℝ)))]
          push_cast
          ring_nf
    have hle : hcBox.real (⋃ i, A i) ≤ ((m:ℝ)+2) * (6 * Real.pi * u ^ 2) := by
      unfold MeasureTheory.Measure.real
      exact ((ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).2 hvol).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hm' : (m : ℝ) + 2 ≤ 10 / δ := (le_div_iff₀ hd).2 (by nlinarith)
    calc
      _ ≤ 2 * Real.pi * (((m:ℝ)+2) * (6 * Real.pi * u ^ 2)) := by gcongr
      _ ≤ 2 * Real.pi * ((10 / δ) * (6 * Real.pi * u ^ 2)) := by gcongr
      _ = (2 * Real.pi * (1 / δ) * u ^ 2) * (60 * Real.pi) := by ring
      _ ≤ (2 * Real.pi * (1 / δ) * u ^ 2) * 1000 := by gcongr; linarith
      _ = _ := by ring
noncomputable abbrev hcDist (p q : ℝ × ℝ) : ℝ :=
  SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2

noncomputable abbrev hcDiscard (δ : ℝ) (m : ℕ) (g : ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt hcΩ
    (hcCell δ : Fin m → Set (ℝ × ℝ)) (hcExc δ m) g p.1 p.2 q.1 q.2

noncomputable def hcMask (δ : ℝ) (m : ℕ) (g : ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  (hcCover δ m u).indicator (fun _ => g u) p

theorem hcMask_meas (δ : ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × ℝ => hcMask δ m g w.1 w.2) := by
  change Measurable ({w : (ℝ × ℝ) × ℝ | w.1 ∈ hcCover δ m w.2}.indicator (g ∘ Prod.snd))
  exact (hg.comp measurable_snd).indicator (hcCover_meas δ m)

theorem hcMask_bound (δ : ℝ) (m : ℕ) {g : ℝ → ℝ} {B : ℝ} (hB : ∀ u, |g u| ≤ B)
    (hB0 : 0 ≤ B) (p : ℝ × ℝ) (u : ℝ) : |hcMask δ m g p u| ≤ B := by
  by_cases h : p ∈ hcCover δ m u
  · exact (by simpa [hcMask, Set.indicator_of_mem h] using hB u)
  · simp [hcMask, Set.indicator_of_notMem h, hB0]

theorem hcMulSin_bound {v B : ℝ} (h : |v| ≤ B) (θ : ℝ) : |v * Real.sin θ| ≤ B := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg v)).trans
    (by simpa only [mul_one] using h)

theorem hcPointwise (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (m : ℕ) (g : ℝ → ℝ)
    (hg0 : ∀ u, 0 ≤ g u) (p q : ℝ × ℝ)
    (hp : p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    (hq : q ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) :
    hcDiscard δ m g p q ≤ hcMask δ m g p (hcDist p q) * Real.sin q.1 := by
  classical
  obtain ⟨θ, φ⟩ := p
  obtain ⟨ψ, χ⟩ := q
  have hs := Real.sin_nonneg_of_mem_Icc ⟨hq.1.1.le, hq.1.2.le⟩
  have ht := Real.sin_le_one θ
  have hnon : 0 ≤ hcMask δ m g (θ, φ) (hcDist (θ, φ) (ψ, χ)) * Real.sin ψ :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => hg0 _) (θ, φ)) hs
  by_cases hx : (θ, φ) ∈ hcΩ
  · by_cases hy : (ψ, χ) ∈ hcΩ
    · simpa [SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
        Set.indicator_of_mem hx, Set.indicator_of_mem hy] using hnon
    · by_cases hn : ((∃ i : Fin m, (θ, φ) ∈ hcCell δ i ∧ (ψ, χ) ∈ hcCell δ i) ∨
                     (∃ i, (θ, φ) ∈ hcExc δ m i ∧ (ψ, χ) ∈ hcExc δ m i))
      · simpa only [SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
          SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal, if_pos hn, mul_zero, zero_mul] using hnon
      · have hc := hcCover_hit δ hd hd1 m (θ, φ) (ψ, χ) hp hq hx
          (lt_of_not_ge (show ¬ ψ ≤ Real.pi / 2 from hy)) hn
        simp only [SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
          SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal, if_neg hn,
          Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero, one_mul,
          mul_one, hcMask, Set.indicator_of_mem hc, Prod.fst, Prod.snd]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hg0 _) ht) hs
  · simpa [SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccInt,
      Set.indicator_of_notMem hx] using hnon

theorem hcDist_row_meas (p : ℝ × ℝ) : Measurable (fun q : ℝ × ℝ => hcDist p q) := by
  unfold hcDist SphereLib.Slepian.sphereDist
  fun_prop

theorem hcRadial (p : ℝ × ℝ) (hp : p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ u, |g u| ≤ B) :
    (∫ q, g (hcDist p q) * Real.sin q.1 ∂hcBox) =
      2 * Real.pi * ∫ u, g u * Real.sin u ∂hcI Real.pi := by
  have hm : Measurable (fun q : ℝ × ℝ => g (hcDist p q)) := hg.comp (hcDist_row_meas p)
  rw [hcChart (fun q => g (hcDist p q) * Real.sin q.1) (hm.mul (Real.continuous_sin.measurable.comp measurable_fst)) B
    (fun q => hcMulSin_bound (hB _) q.1)]
  rw [master p.1 p.2 hp.1.1 hp.1.2 g hg ⟨B, hB⟩]
  rw [SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.setIoo_integral_eq_interval
    _ _ _ Real.pi_nonneg]

theorem hcBudget (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (m : ℕ)
    (hm : (m : ℝ) * δ ≤ 2 * Real.pi) (g : ℝ → ℝ) (hg : Measurable g)
    (hg0 : ∀ u, 0 ≤ g u) (B : ℝ) (hB : ∀ u, |g u| ≤ B) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        hcDiscard δ m g (θ, φ) (ψ, χ)) ≤
      1000 * (2 * Real.pi) / δ * ∫ u in (0 : ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
  have B0 : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w => hcDiscard δ m g w.1 w.2
  have Fm : Measurable F := SphereLib.Internal.Service.lean_service.COMPCELLS_whole.cc_int_meas _ _ _ g hg
    (measurableSet_le measurable_fst measurable_const)
    (fun _ => measurableSet_Ioo.prod measurableSet_Ico)
    (fun _ => measurableSet_Ioo.prod measurableSet_Ico)
  have Fb : ∀ w, |F w| ≤ B := by
    intro ⟨⟨θ, φ⟩, ⟨ψ, χ⟩⟩
    apply SphereLib.Internal.Service.lean_service.COMPCELLS_whole.cc_abs6
      _ _ (SphereLib.Internal.Service.lean_service.COMPCELLS_whole.ccMaskVal_bound _ _ _ _ _ _) (hB _)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) B0
    · by_cases h : (θ, φ) ∈ hcΩ <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
    · by_cases h : (ψ, χ) ∈ hcΩ <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  have Fint : MeasureTheory.Integrable F (hcBox.prod hcBox) := hc_bdd _ Fm B Fb
  let f : ℝ × ℝ → ℝ := fun p => ∫ q, F (p,q) ∂hcBox
  have fm : Measurable f := Fm.stronglyMeasurable.integral_prod_right'.measurable
  have fb : ∀ p, |f p| ≤ B * hcBox.real Set.univ := by
    intro p
    rw [← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using Fb (p,q)
  have hFChart : (∫ p, f p ∂hcBox) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        hcDiscard δ m g (θ, φ) (ψ, χ) := by
    rw [hcChart _ fm _ fb]
    congr 1
    funext θ
    congr 1
    funext φ
    exact hcChart _ (Fm.comp (measurable_const.prodMk measurable_id)) B (fun q => Fb ((θ,φ),q))
  let H : (ℝ × ℝ) × ℝ → ℝ := fun w => hcMask δ m g w.1 w.2 * Real.sin w.2
  have Hm : Measurable H := (hcMask_meas δ m hg).mul (Real.continuous_sin.measurable.comp measurable_snd)
  have Hb : ∀ w, |H w| ≤ B := fun w => hcMulSin_bound (hcMask_bound δ m hB B0 w.1 w.2) w.2
  have Hint : MeasureTheory.Integrable H (hcBox.prod (hcI Real.pi)) := hc_bdd _ Hm B Hb
  have row : ∀ᵐ p ∂hcBox, f p ≤ 2 * Real.pi * ∫ u, H (p,u) ∂hcI Real.pi := by
    filter_upwards [hcBox_ae] with p hp
    have km : Measurable (hcMask δ m g p) := (hcMask_meas δ m hg).comp
      (measurable_const.prodMk measurable_id)
    rw [← hcRadial p hp _ km B (hcMask_bound δ m hB B0 p)]
    apply MeasureTheory.integral_mono_ae
    · exact hc_bdd _ (Fm.comp (measurable_const.prodMk measurable_id)) B (fun q => Fb (p,q))
    · exact hc_bdd _ ((km.comp (hcDist_row_meas p)).mul (Real.continuous_sin.measurable.comp measurable_fst))
        B (fun q => hcMulSin_bound (hcMask_bound δ m hB B0 p _) q.1)
    · filter_upwards [hcBox_ae] with q hq
      exact hcPointwise δ hd hd1 m g hg0 p q hp hq
  have hrow : (∫ p, f p ∂hcBox) ≤ 2 * Real.pi * ∫ u, ∫ p, H (p,u) ∂hcBox ∂hcI Real.pi := by
    calc
      _ ≤ ∫ p, 2 * Real.pi * (∫ u, H (p,u) ∂hcI Real.pi) ∂hcBox :=
        MeasureTheory.integral_mono_ae Fint.integral_prod_left
          (Hint.integral_prod_left.const_mul _) row
      _ = _ := by
        rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_prod H Hint,
          MeasureTheory.integral_prod_symm H Hint]
  have hSlice (u : ℝ) : (∫ p, H (p,u) ∂hcBox) = hcBox.real (hcCover δ m u) * (g u * Real.sin u) := by
    have hp : (fun p => H (p,u)) = (hcCover δ m u).indicator (fun _ => g u * Real.sin u) := by
      funext p
      by_cases h : p ∈ hcCover δ m u <;> simp [H, hcMask, h, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hp, MeasureTheory.integral_indicator_const _ (hcCover_slice δ m u), smul_eq_mul]
  rw [← hFChart]
  apply hrow.trans
  rw [← MeasureTheory.integral_const_mul]
  rw [← SphereLib.Slepian.Internal.SincModelMoments.Trim.Proof.setIoo_integral_eq_interval
    _ _ _ Real.pi_nonneg, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae
  · exact Hint.integral_prod_right.const_mul _
  · have hint : MeasureTheory.Integrable (fun u : ℝ => g u * u ^ 2 * Real.sin u) (hcI Real.pi) := by
      apply (MeasureTheory.integrable_const (B * Real.pi ^ 2)).mono'
        ((hg.mul (continuous_id.pow 2).measurable).mul Real.continuous_sin.measurable).aestronglyMeasurable
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))] with u hu
      rw [Real.norm_eq_abs]
      apply hcMulSin_bound
      change |g u * u ^ 2| ≤ B * Real.pi ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      gcongr
      · exact hB u
      · exact hu.1.le
      · exact hu.2.le
    exact hint.const_mul _
  · filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0:ℝ) Real.pi))] with u hu
    simp only [hSlice]
    have hh := mul_le_mul_of_nonneg_right (hcCover_budget δ hd hd1 m hm u hu.1.le)
      (mul_nonneg (hg0 u) (Real.sin_nonneg_of_mem_Icc ⟨hu.1.le, hu.2.le⟩))
    convert hh using 1 <;> ring
theorem main : ∃ τ C : ℝ, 0 < τ ∧
    SphereLib.Slepian.cellCondition {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} (2 * Real.pi) 0 τ C := by
  refine ⟨1, 1000, by norm_num, ?_⟩
  intro δ hδ0 hδ1 g hgM hg0 hgB
  classical
  set m : ℕ := Nat.floor (2 * Real.pi / δ)
  set ph : ℕ → ℝ := fun k => ((k : ℕ) : ℝ) * δ
  set cell : Fin m → Set (ℝ × ℝ) := fun i =>
    (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico (ph i.val) (ph (i.val + 1)))
  set U : Fin m → Matrix (Fin 3) (Fin 3) ℝ := fun i => rot (ph i.val + δ / 2)
  set exc : Fin 1 → Set (ℝ × ℝ) := fun _ =>
    (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico (ph m) (2 * Real.pi))
  have hle : ∀ k l : ℕ, k ≤ l → ph k ≤ ph l := by
    intro k l hkl
    unfold ph
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) (le_of_lt hδ0)
  have hdiv : (0:ℝ) ≤ 2 * Real.pi / δ := div_nonneg (by positivity) (le_of_lt hδ0)
  have hmle : (m : ℝ) ≤ 2 * Real.pi / δ := Nat.floor_le hdiv
  have hmlt : 2 * Real.pi / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm2 : ph m ≤ 2 * Real.pi := by
    have h1 : (m:ℝ) * δ ≤ 2 * Real.pi := (le_div_iff₀ hδ0).mp hmle
    unfold ph
    exact h1
  refine ⟨m, 1, cell, U, exc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- measurability of cells
    intro i
    show MeasurableSet ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico (ph i.val) (ph (i.val + 1)))
      : Set (ℝ × ℝ))
    exact MeasurableSet.prod measurableSet_Ioo measurableSet_Ico
  · -- measurability of exc
    intro i
    show MeasurableSet ((Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ (Set.Ico (ph m) (2 * Real.pi))
      : Set (ℝ × ℝ))
    exact MeasurableSet.prod measurableSet_Ioo measurableSet_Ico
  · -- pairwise disjoint cells
    intro i j hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hcell : ∀ k : Fin m, cell k = (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (Set.Ico (ph k.val) (ph (k.val + 1))) := fun k => rfl
    rw [hcell i, hcell j]
    apply Set.disjoint_prod.mpr
    exact Or.inr (Set.Ico_disjoint_Ico.mpr (by
      rcases lt_or_gt_of_ne hv with h | h
      · have e1 : min (ph (i.val + 1)) (ph (j.val + 1)) = ph (i.val + 1) :=
          min_eq_left (hle (i.val + 1) (j.val + 1) (Nat.add_le_add_right (le_of_lt h) 1))
        have e2 : max (ph i.val) (ph j.val) = ph j.val := max_eq_right (hle i.val j.val (le_of_lt h))
        rw [e1, e2]
        exact hle (i.val + 1) j.val (Nat.succ_le_of_lt h)
      · have e1 : min (ph (i.val + 1)) (ph (j.val + 1)) = ph (j.val + 1) :=
          min_eq_right (hle (j.val + 1) (i.val + 1) (Nat.add_le_add_right (le_of_lt h) 1))
        have e2 : max (ph i.val) (ph j.val) = ph i.val := max_eq_left (hle j.val i.val (le_of_lt h))
        rw [e1, e2]
        exact hle (j.val + 1) i.val (Nat.succ_le_of_lt h)))
  · -- pairwise disjoint excs
    intro i j hij
    have : i = j := Subsingleton.elim i j
    exact absurd this hij
  · -- cells disjoint from excs
    intro i j
    have hcell : cell i = (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (Set.Ico (ph i.val) (ph (i.val + 1))) := rfl
    have hexc : exc j = (Set.Ioo (Real.pi / 2 - δ) (Real.pi / 2 + δ)) ×ˢ
        (Set.Ico (ph m) (2 * Real.pi)) := rfl
    rw [hcell, hexc]
    apply Set.disjoint_prod.mpr
    exact Or.inr (Set.Ico_disjoint_Ico.mpr (by
      have e1 : min (ph (i.val + 1)) (2 * Real.pi) = ph (i.val + 1) :=
        min_eq_left (le_trans (hle (i.val + 1) m (Nat.succ_le_of_lt i.isLt)) hm2)
      have e2 : max (ph i.val) (ph m) = ph m := max_eq_right (hle i.val m (le_of_lt i.isLt))
      rw [e1, e2]
      exact hle (i.val + 1) m (Nat.succ_le_of_lt i.isLt)))
  · -- SO(3)
    intro i
    exact rot_SO _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (ph i.val + δ / 2))
  · -- |m - 2π/δ| ≤ 1000
    have hnn : (0:ℝ) ≤ 2 * Real.pi / δ - (m:ℝ) := by linarith
    have : |(m:ℝ) - 2 * Real.pi / δ| = 2 * Real.pi / δ - (m:ℝ) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hnn
    rw [this]
    linarith
  · -- e = 1 ≤ C
    norm_num
  · -- exc area
    intro i
    have h := exc_area_bound δ m hδ0 hδ1 hmle hmlt
    have h2 : (2:ℝ) * δ ^ 2 ≤ 1000 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    exact le_trans h h2
  · intro i
    have ha : 0 ≤ ph i.val := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have he : ph (i.val + 1) = ph i.val + δ := by
      simp only [ph, Nat.cast_add, Nat.cast_one]
      ring
    have hb : ph i.val + δ ≤ 2 * Real.pi := by
      rw [← he]
      exact (hle _ _ (Nat.succ_le_of_lt i.isLt)).trans hm2
    have h := hcSliver δ (ph i.val) hδ0 hδ1 ha hb
    dsimp only at h
    change SphereLib.Slepian.regionArea (symmDiff (_ ∩ cell i) _) + _ ≤ _
    simp only [cell, U, he]
    rw [h]
    simp
  · obtain ⟨B, hB⟩ := hgB
    exact hcBudget δ hδ0 hδ1 m hm2 g hgM hg0 B (fun u => by simpa [abs_of_nonneg (hg0 u)] using hB u)


end SphereLib.Internal.Service.lean_service.HEMICELLS_whole
