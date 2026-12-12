import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound
import SphereLib.Internal.Crossing.RowIntegralBound
import SphereLib.Internal.Crossing.RowTailBound
import SphereLib.Internal.Foundations.HilbertSchmidtKernelBound
open Matrix

/-! leaf CROSSMASS_whole of blueprint CROSSMASS -/

namespace SphereLib.Internal.Crossing.CrossingWeightedMassBound

-- CROSSMASS_whole: development file (stage 2). Final: proof.lean with theorem main.

noncomputable def cmK (L : ℕ) (f : ℕ → ℝ) : ℝ → ℝ :=
  fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t

noncomputable def cmg (L : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun l => if l ≤ L then f l else 0

noncomputable def cmE0 (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l ^ 2) / (4 * Real.pi)

noncomputable def cmE1 (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) * (cmg L f (l + 1) - cmg L f l) ^ 2) / (4 * Real.pi)

theorem cmK_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (cmK L f) := by
  unfold cmK
  fun_prop

theorem cm_dot_mem (θ φ θ' φ' : ℝ) :
    |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| ≤ 1 := by
  have h1 : |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
      ≤ |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| :=
    abs_add_le _ _
  have h2 : |Real.cos θ * Real.cos θ'| + |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
      ≤ |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| := by
    have e1 : |Real.cos θ * Real.cos θ'| = |Real.cos θ| * |Real.cos θ'| := abs_mul _ _
    have e2 : |Real.sin θ * Real.sin θ' * Real.cos (φ - φ')|
        = |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')| := by
      rw [abs_mul, abs_mul]
    rw [e1, e2]
    have c1 : |Real.cos (φ - φ')| ≤ 1 := Real.abs_cos_le_one _
    have nn : 0 ≤ |Real.sin θ| * |Real.sin θ'| := by positivity
    have h3 : |Real.sin θ| * |Real.sin θ'| * |Real.cos (φ - φ')|
        ≤ |Real.sin θ| * |Real.sin θ'| := by
      have := mul_le_mul_of_nonneg_left c1 nn
      simpa using this
    linarith
  have e1 : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have e2 : |Real.cos θ'| ^ 2 + |Real.sin θ'| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ']
  have cs : (|Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'|) ^ 2
      ≤ (|Real.cos θ| ^ 2 + |Real.sin θ| ^ 2) * (|Real.cos θ'| ^ 2 + |Real.sin θ'| ^ 2) := by
    nlinarith [sq_nonneg (|Real.cos θ| * |Real.sin θ'| - |Real.sin θ| * |Real.cos θ'|)]
  rw [e1, e2] at cs
  have h3 : (|Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'|) ^ 2 ≤ 1 := by
    linarith
  have h4 : |Real.cos θ| * |Real.cos θ'| + |Real.sin θ| * |Real.sin θ'| ≤ 1 :=
    (sq_le_one_iff₀ (by positivity)).mp h3
  linarith

theorem cm_cos_sphereDist (θ φ θ' φ' : ℝ) :
    Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ')
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  have hm := cm_dot_mem θ φ θ' φ'
  have hlo : -1 ≤ Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') :=
    (abs_le.mp hm).1
  have hhi : Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') ≤ 1 :=
    (abs_le.mp hm).2
  unfold SphereLib.Slepian.sphereDist
  exact Real.cos_arccos hlo hhi

theorem cm_u_le (u : ℝ) (hu : 0 ≤ u) (huπ : u ≤ Real.pi) :
    u ≤ (Real.pi / Real.sqrt 2) * Real.sqrt (1 - Real.cos u) := by
  have harg : 2 * (u / 2) = u := by ring
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, harg]
    ring
  have hsin : 0 ≤ Real.sin (u / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith⟩
  have hsq : Real.sqrt (1 - Real.cos u) = Real.sqrt 2 * Real.sin (u / 2) := by
    rw [hcos, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : Real.sqrt (Real.sin (u / 2) ^ 2) = Real.sin (u / 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hsin]
    rw [h2]
  have hconst : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hj : 2 / Real.pi * (u / 2) ≤ Real.sin (u / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hj' : u / Real.pi ≤ Real.sin (u / 2) := by
    have : 2 / Real.pi * (u / 2) = u / Real.pi := by ring
    rw [← this]
    exact hj
  have hj'' : u ≤ Real.pi * Real.sin (u / 2) := by
    have h := (div_le_iff₀ Real.pi_pos).mp hj'
    linarith
  rw [hsq, ← mul_assoc, div_mul_cancel₀ _ hconst]
  exact hj''

theorem cm_chi_compl (Ω : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    (Ωᶜ).indicator (fun _ => (1 : ℝ)) x = 1 - Ω.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Ω
  · have h1 : Ω.indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hx _
    have h2 : (Ωᶜ).indicator (fun _ => (1 : ℝ)) x = 0 := by
      have : x ∉ Ωᶜ := by simpa using hx
      exact Set.indicator_of_notMem this _
    rw [h1, h2]
    ring
  · have h1 : Ω.indicator (fun _ => (1 : ℝ)) x = 0 := Set.indicator_of_notMem hx _
    have h2 : (Ωᶜ).indicator (fun _ => (1 : ℝ)) x = 1 := by
      have : x ∈ Ωᶜ := by simpa using hx
      exact Set.indicator_of_mem this _
    rw [h1, h2]
    ring

theorem cm_int4_congr {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ θ φ θ' φ', F θ φ θ' φ' = G θ φ θ' φ') :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ' _
  apply intervalIntegral.integral_congr
  intro φ' _
  exact h θ φ θ' φ'

theorem cm_trace_re (Ω : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          (cmK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) ^ 2 *
          Real.sin θ * Real.sin θ') := by
  have htr := SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound.main Ω Ωᶜ L f hΩ hΩ.compl
  simp only [] at htr
  have hre := congrArg Complex.re htr
  rw [hre, Complex.ofReal_re]
  apply cm_int4_congr
  intro θ φ θ' φ'
  rw [cm_chi_compl Ω (θ', φ')]
  rfl

theorem cm_rowe0 (L : ℕ) (f : ℕ → ℝ) :
    2 * Real.pi * ∫ t in (-1 : ℝ)..1, cmK L f t ^ 2 = cmE0 L f := by
  have h := SphereLib.Internal.Crossing.RowIntegralBound.main L f
  simp only [] at h
  exact h

theorem cm_rowe1 (L : ℕ) (f : ℕ → ℝ) :
    2 * Real.pi * ∫ t in (-1 : ℝ)..1, cmK L f t ^ 2 * (1 - t) = cmE1 L f := by
  have h := SphereLib.Internal.Crossing.RowTailBound.main L f
  simp only [] at h
  exact h

theorem cmE0_nonneg (L : ℕ) (f : ℕ → ℝ) : 0 ≤ cmE0 L f := by
  unfold cmE0
  apply div_nonneg
  · exact Finset.sum_nonneg fun l _ => by positivity
  · positivity

theorem cmE1_nonneg (L : ℕ) (f : ℕ → ℝ) : 0 ≤ cmE1 L f := by
  unfold cmE1
  apply div_nonneg
  · exact Finset.sum_nonneg fun l _ => by positivity
  · positivity

theorem cm_K_bounded (L : ℕ) (f : ℕ → ℝ) :
    ∃ B, ∀ u : ℝ, (cmK L f (Real.cos u)) ^ 2 ≤ B := by
  have hc : ContinuousOn (cmK L f) (Set.Icc (-1 : ℝ) 1) := (cmK_cont L f).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC1 : |cmK L f (-1)| ≤ C := hC _ (Set.mem_Icc.mpr ⟨le_refl _, by norm_num⟩)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hC1
  refine ⟨C ^ 2, fun u => ?_⟩
  have hmem : Real.cos u ∈ Set.Icc (-1 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩
  have hK : |cmK L f (Real.cos u)| ≤ C := hC _ hmem
  have h2 : |cmK L f (Real.cos u)| ^ 2 ≤ C ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (add_nonneg hC0 (abs_nonneg (cmK L f (Real.cos u))))]
  rw [sq_abs] at h2
  exact h2

theorem cm_cross (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (f : ℕ → ℝ)
    (hcb : SphereLib.Slepian.crossingBound Ω P) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          (cmK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) ^ 2 *
          Real.sin θ * Real.sin θ') ≤
    4 * P * ∫ u in (0 : ℝ)..Real.pi, (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u := by
  have h1c : Continuous (fun u : ℝ => cmK L f (Real.cos u)) :=
    (cmK_cont L f).comp Real.continuous_cos
  have heqsq : (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2)
      = (fun u : ℝ => cmK L f (Real.cos u) * cmK L f (Real.cos u)) := funext fun u => sq _
  have hcont : Continuous (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2) := by
    rw [heqsq]
    exact h1c.mul h1c
  have hmeas : Measurable (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2) := hcont.measurable
  have hnn : ∀ u : ℝ, 0 ≤ (cmK L f (Real.cos u)) ^ 2 := fun u => sq_nonneg _
  have hbd : ∃ B, ∀ u : ℝ, (cmK L f (Real.cos u)) ^ 2 ≤ B := cm_K_bounded L f
  have h := hcb (fun u => (cmK L f (Real.cos u)) ^ 2) hmeas hnn hbd
  simp only [] at h
  have heq : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          (cmK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) ^ 2 *
          Real.sin θ * Real.sin θ') =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
            (cmK L f (Real.cos (SphereLib.Slepian.sphereDist θ φ θ' φ'))) ^ 2 * Real.sin θ * Real.sin θ') := by
    apply cm_int4_congr
    intro θ φ θ' φ'
    rw [cm_cos_sphereDist]
  rw [heq]
  exact h

theorem cmK_sq_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (fun t : ℝ => (cmK L f t) ^ 2) := by
  have h := cmK_cont L f
  have heq : (fun t : ℝ => (cmK L f t) ^ 2) = (fun t : ℝ => cmK L f t * cmK L f t) :=
    funext fun t => sq _
  rw [heq]
  exact h.mul h

theorem cmK_sq_sqrt_cont (L : ℕ) (f : ℕ → ℝ) :
    Continuous (fun t : ℝ => (cmK L f t) ^ 2 * Real.sqrt (1 - t)) := by
  have h1 := cmK_sq_cont L f
  have h2 : Continuous (fun t : ℝ => Real.sqrt (1 - t)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  exact h1.mul h2

theorem cmK_sq_lin_cont (L : ℕ) (f : ℕ → ℝ) :
    Continuous (fun t : ℝ => (cmK L f t) ^ 2 * (1 - t)) := by
  have h1 := cmK_sq_cont L f
  exact h1.mul (continuous_const.sub continuous_id)


theorem cmK_cos_sq_cont (L : ℕ) (f : ℕ → ℝ) :
    Continuous (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2) := by
  have h1 : Continuous (fun u : ℝ => cmK L f (Real.cos u)) := (cmK_cont L f).comp Real.continuous_cos
  have heq : (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2)
      = (fun u : ℝ => cmK L f (Real.cos u) * cmK L f (Real.cos u)) := funext fun u => sq _
  rw [heq]
  exact h1.mul h1

theorem cm_mono (L : ℕ) (f : ℕ → ℝ) :
    (∫ u in (0 : ℝ)..Real.pi, (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u) ≤
      (Real.pi / Real.sqrt 2) * (∫ u in (0 : ℝ)..Real.pi,
        (cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u) := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
      (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u ≤
        (Real.pi / Real.sqrt 2) * ((cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u) := by
    intro u hu
    have h0 : 0 ≤ u := hu.1
    have hπ : u ≤ Real.pi := hu.2
    have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc hu
    have h1 : 0 ≤ (cmK L f (Real.cos u)) ^ 2 * Real.sin u := mul_nonneg (sq_nonneg _) hsin
    have h2 := mul_le_mul_of_nonneg_left (cm_u_le u h0 hπ) h1
    have e1 : (cmK L f (Real.cos u)) ^ 2 * Real.sin u * u
        = (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u := by ring
    have e2 : (cmK L f (Real.cos u)) ^ 2 * Real.sin u * ((Real.pi / Real.sqrt 2) * Real.sqrt (1 - Real.cos u))
        = (Real.pi / Real.sqrt 2) * ((cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u) := by
      ring
    rw [← e1, ← e2]
    exact h2
  have hcos : Continuous (fun u : ℝ => Real.cos u) := Real.continuous_cos
  have hK2 : Continuous (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2) := cmK_cos_sq_cont L f
  have hsq : Continuous (fun u : ℝ => Real.sqrt (1 - Real.cos u)) :=
    Real.continuous_sqrt.comp (continuous_const.sub hcos)
  have hfi : IntervalIntegrable (fun u : ℝ => (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u)
      MeasureTheory.volume 0 Real.pi :=
    Continuous.intervalIntegrable ((hK2.mul continuous_id).mul Real.continuous_sin) 0 Real.pi
  have hgi : IntervalIntegrable
      (fun u : ℝ => (Real.pi / Real.sqrt 2) *
        ((cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u))
      MeasureTheory.volume 0 Real.pi :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((hK2.mul hsq).mul Real.continuous_sin)) 0 Real.pi
  have hmono : (∫ u in (0 : ℝ)..Real.pi, (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u) ≤
      (∫ u in (0 : ℝ)..Real.pi,
        (Real.pi / Real.sqrt 2) * ((cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u)) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le hfi hgi hpt
  have hconst : (∫ u in (0 : ℝ)..Real.pi,
      (Real.pi / Real.sqrt 2) * ((cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u)) =
      (Real.pi / Real.sqrt 2) * (∫ u in (0 : ℝ)..Real.pi,
        (cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u) :=
    intervalIntegral.integral_const_mul _ _
  linarith

theorem cm_subst (L : ℕ) (f : ℕ → ℝ) :
    (∫ u in (0 : ℝ)..Real.pi,
      (cmK L f (Real.cos u)) ^ 2 * Real.sqrt (1 - Real.cos u) * Real.sin u) =
      ∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t) := by
  have h1 : Continuous (fun t : ℝ => (cmK L f t) ^ 2 * Real.sqrt (1 - t)) := cmK_sq_sqrt_cont L f
  have h := SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst
    (fun t : ℝ => (cmK L f t) ^ 2 * Real.sqrt (1 - t)) Real.pi h1
  rw [Real.cos_pi] at h
  exact h

theorem cm_cs (L : ℕ) (f : ℕ → ℝ) :
    (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t)) ≤
      Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) *
        Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t)) := by
  have hA : 0 ≤ ∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => sq_nonneg _)
  have hB : 0 ≤ ∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    have hmem := Set.mem_Icc.mp ht
    exact mul_nonneg (sq_nonneg _) (by linarith)
  refine SphereLib.Internal.Foundations.HilbertSchmidtKernelBound.sqrt_le_of_forall _ _ _ hA hB ?_
  intro τ hτ
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      2 * τ * ((cmK L f t) ^ 2 * Real.sqrt (1 - t)) ≤
        τ ^ 2 * (cmK L f t) ^ 2 + (cmK L f t) ^ 2 * (1 - t) := by
    intro t ht
    have hmem := Set.mem_Icc.mp ht
    have hle : 0 ≤ (1 : ℝ) - t := by linarith
    have hsq : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt hle
    have key : (cmK L f t) ^ 2 * (τ - Real.sqrt (1 - t)) ^ 2
        = τ ^ 2 * (cmK L f t) ^ 2 + (cmK L f t) ^ 2 * (1 - t)
          - 2 * τ * (cmK L f t) ^ 2 * Real.sqrt (1 - t) := by
      rw [sub_sq, hsq]
      ring
    have hnn : 0 ≤ (cmK L f t) ^ 2 * (τ - Real.sqrt (1 - t)) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hf1 : IntervalIntegrable (fun t : ℝ => 2 * τ * ((cmK L f t) ^ 2 * Real.sqrt (1 - t)))
      MeasureTheory.volume (-1) 1 :=
    Continuous.intervalIntegrable (continuous_const.mul (cmK_sq_sqrt_cont L f)) (-1) 1
  have hf2 : IntervalIntegrable
      (fun t : ℝ => τ ^ 2 * (cmK L f t) ^ 2 + (cmK L f t) ^ 2 * (1 - t))
      MeasureTheory.volume (-1) 1 :=
    Continuous.intervalIntegrable
      ((continuous_const.mul (cmK_sq_cont L f)).add (cmK_sq_lin_cont L f)) (-1) 1
  have hmono : (∫ t in (-1 : ℝ)..1, 2 * τ * ((cmK L f t) ^ 2 * Real.sqrt (1 - t))) ≤
      (∫ t in (-1 : ℝ)..1, τ ^ 2 * (cmK L f t) ^ 2 + (cmK L f t) ^ 2 * (1 - t)) :=
    intervalIntegral.integral_mono_on (by norm_num) hf1 hf2 hpt
  have e1 : (∫ t in (-1 : ℝ)..1, 2 * τ * ((cmK L f t) ^ 2 * Real.sqrt (1 - t)))
      = 2 * τ * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t)) :=
    intervalIntegral.integral_const_mul _ _
  have e2 : (∫ t in (-1 : ℝ)..1, τ ^ 2 * (cmK L f t) ^ 2 + (cmK L f t) ^ 2 * (1 - t))
      = (∫ t in (-1 : ℝ)..1, τ ^ 2 * (cmK L f t) ^ 2) + ∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t) :=
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (continuous_const.mul (cmK_sq_cont L f)) (-1) 1)
      (Continuous.intervalIntegrable (cmK_sq_lin_cont L f) (-1) 1)
  have e3 : (∫ t in (-1 : ℝ)..1, τ ^ 2 * (cmK L f t) ^ 2)
      = τ ^ 2 * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) :=
    intervalIntegral.integral_const_mul _ _
  linarith

theorem cm_const_id (P s q x y : ℝ) (hs : s * s = 2) (hq : q * q = 2 * Real.pi)
    (hs0 : 0 < s) (hq0 : 0 < q) :
    4 * P * ((Real.pi / s) * ((x / q) * (y / q))) = s * P * (x * y) := by
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hstep1 : 4 * P * ((Real.pi / s) * ((x / q) * (y / q)))
      = 4 * P * Real.pi * x * y / (s * (q * q)) := by
    field_simp [hsne, hqne]
  have hstep2 : 4 * P * Real.pi * x * y / (s * (q * q)) = 2 * P * x * y / s := by
    rw [hq]
    field_simp [hsne, Real.pi_ne_zero]
    try ring
  have hstep3 : 2 * P * x * y / s = s * P * (x * y) := by
    have h2s : (2 : ℝ) / s = s := by
      field_simp [hsne]
      nlinarith [hs]
    have hthis : 2 * P * x * y / s = (2 / s) * (P * x * y) := by
      field_simp [hsne]
    rw [hthis, h2s]
    ring
  rw [hstep1, hstep2]
  exact hstep3

theorem cm_core (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (f : ℕ → ℝ)
    (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hcb : SphereLib.Slepian.crossingBound Ω P) :
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re ≤
    Real.sqrt 2 * P * Real.sqrt (cmE0 L f * cmE1 L f) := by
  have hE0 : 0 ≤ cmE0 L f := cmE0_nonneg L f
  have hE1 : 0 ≤ cmE1 L f := cmE1_nonneg L f
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hS : (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) = cmE0 L f / (2 * Real.pi) := by
    have h := cm_rowe0 L f
    field_simp [hne]
    linarith
  have hT : (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t)) = cmE1 L f / (2 * Real.pi) := by
    have h := cm_rowe1 L f
    field_simp [hne]
    linarith
  have hA' : (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
            (cmK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))) ^ 2 *
            Real.sin θ * Real.sin θ') := cm_trace_re Ω L f hΩ
  have hcross := cm_cross Ω P L f hcb
  have hmono := cm_mono L f
  have hsub := cm_subst L f
  have hcs := cm_cs L f
  rw [hA']
  have step2 : (4:ℝ) * P * (∫ u in (0 : ℝ)..Real.pi, (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u) ≤
      4 * P * ((Real.pi / Real.sqrt 2) * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t))) := by
    have h1 : (∫ u in (0 : ℝ)..Real.pi, (cmK L f (Real.cos u)) ^ 2 * u * Real.sin u) ≤
        (Real.pi / Real.sqrt 2) * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t)) := by
      rw [← hsub]
      exact hmono
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hP)
  have step3 : (4:ℝ) * P * ((Real.pi / Real.sqrt 2) * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t))) ≤
      4 * P * ((Real.pi / Real.sqrt 2) * (Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) *
        Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t)))) := by
    have h1 : (Real.pi / Real.sqrt 2) * (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * Real.sqrt (1 - t)) ≤
        (Real.pi / Real.sqrt 2) * (Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) *
          Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t))) :=
      mul_le_mul_of_nonneg_left hcs (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hP)
  have step4 : (4:ℝ) * P * ((Real.pi / Real.sqrt 2) * (Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2) *
        Real.sqrt (∫ t in (-1 : ℝ)..1, (cmK L f t) ^ 2 * (1 - t)))) =
      4 * P * ((Real.pi / Real.sqrt 2) * (Real.sqrt (cmE0 L f / (2 * Real.pi)) *
        Real.sqrt (cmE1 L f / (2 * Real.pi)))) := by
    rw [hS, hT]
  have step5 : (4:ℝ) * P * ((Real.pi / Real.sqrt 2) * (Real.sqrt (cmE0 L f / (2 * Real.pi)) *
        Real.sqrt (cmE1 L f / (2 * Real.pi)))) =
      Real.sqrt 2 * P * Real.sqrt (cmE0 L f * cmE1 L f) := by
    rw [Real.sqrt_div hE0, Real.sqrt_div hE1]
    have hxy : Real.sqrt (cmE0 L f) * Real.sqrt (cmE1 L f) = Real.sqrt (cmE0 L f * cmE1 L f) :=
      (Real.sqrt_mul hE0 (cmE1 L f)).symm
    rw [← hxy]
    exact cm_const_id P (Real.sqrt 2) (Real.sqrt (2 * Real.pi)) (Real.sqrt (cmE0 L f))
      (Real.sqrt (cmE1 L f)) (Real.mul_self_sqrt (by norm_num)) (Real.mul_self_sqrt (by positivity))
      (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by positivity))
  linarith [hcross, step2, step3, step4, step5]

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (f : ℕ → ℝ), MeasurableSet Ω → 0 ≤ P →
  SphereLib.Slepian.crossingBound Ω P →
  let g : ℕ → ℝ := fun l => if l ≤ L then f l else 0
  let E₀ : ℝ := (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * f l ^ 2) / (4 * Real.pi)
  let E₁ : ℝ := (∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) * (g (l + 1) - g l) ^ 2) / (4 * Real.pi)
  (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re ≤
    Real.sqrt 2 * P * Real.sqrt (E₀ * E₁) := by
  intro Ω P L f hΩ hP hcb
  show (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
      SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re ≤
    Real.sqrt 2 * P * Real.sqrt (cmE0 L f * cmE1 L f)
  exact cm_core Ω P L f hΩ hP hcb


end SphereLib.Internal.Crossing.CrossingWeightedMassBound
