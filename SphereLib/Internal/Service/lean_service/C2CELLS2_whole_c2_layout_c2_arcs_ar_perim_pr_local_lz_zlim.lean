import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim

theorem c2z_prSg_cont (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f) := by
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
  have hfd : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => fderiv ℝ f p.1 p.2) :=
    hf.continuous_fderiv_apply (by norm_num)
  have hc : ∀ v : Fin 3 → ℝ, Continuous (fun x : Fin 3 → ℝ => fderiv ℝ f x v) := by
    intro v
    exact hfd.comp (continuous_id.prodMk continuous_const)
  have hxx : Continuous (fun x : Fin 3 → ℝ => fderiv ℝ f x x) :=
    hfd.comp (continuous_id.prodMk continuous_id)
  have hsq : Continuous (fun x : Fin 3 → ℝ =>
      ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
    simp only [Fin.sum_univ_three]
    exact ((hc (Pi.single 0 1)).pow 2).add ((hc (Pi.single 1 1)).pow 2) |>.add
      ((hc (Pi.single 2 1)).pow 2)
  have hs : Continuous (fun x : Fin 3 → ℝ =>
      (∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) - (fderiv ℝ f x x) ^ 2) := by
    exact hsq.sub (hxx.pow 2)
  exact hs.sqrt

theorem c2z_toSphere_cont :
    Continuous (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [SphereLib.Slepian.toSphere] <;> fun_prop

noncomputable def c2z_weight (f χ : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) : ℝ :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
    (SphereLib.Slepian.toSphere θ φ) * χ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ

noncomputable def c2z_kernel (f χ : (Fin 3 → ℝ) → ℝ) (ε θ φ : ℝ) : ℝ :=
  deriv Real.smoothTransition (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ φ / ε + 1 / 2) / ε *
    c2z_weight f χ θ φ

noncomputable def c2z_lzDeriv (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) : ℝ :=
  deriv (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ) φ

theorem c2z_weight_cont (f χ : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hχ : Continuous χ) :
    Continuous (Function.uncurry (c2z_weight f χ)) := by
  have hs := c2z_prSg_cont f hf
  have hS := c2z_toSphere_cont
  have hP : Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere p.1 p.2)) := hs.comp hS
  have hC : Continuous (fun p : ℝ × ℝ => χ (SphereLib.Slepian.toSphere p.1 p.2)) := hχ.comp hS
  have hT : Continuous (fun p : ℝ × ℝ => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  exact hP.mul hC |>.mul hT

theorem c2z_kernel_cont (f χ : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hχ : Continuous χ)
    (ε : ℝ) : Continuous (Function.uncurry (c2z_kernel f χ ε)) := by
  have hF : Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2))
    exact hf.continuous.comp c2z_toSphere_cont
  have harg : Continuous (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f p.1 p.2 / ε + 1 / 2) := by
    exact (hF.div_const ε).add continuous_const
  have hsm : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hder : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by norm_num)
  have hD : Continuous (fun p : ℝ × ℝ => deriv Real.smoothTransition
      (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f p.1 p.2 / ε + 1 / 2) / ε) :=
    (hder.comp harg).div_const ε
  exact hD.mul (c2z_weight_cont f χ hf hχ)

theorem c2z_intervalParamCont {G : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun x : ℝ => ∫ t in a..b, G x t) := by
  have hc : Continuous (fun x : ℝ => ∫ t in Set.Icc a b, G x t ∂MeasureTheory.volume) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (x : ℝ) : (∫ t in a..b, G x t) = ∫ t in Set.Icc a b, G x t ∂MeasureTheory.volume := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hfun : (fun x : ℝ => ∫ t in a..b, G x t) =
      (fun x : ℝ => ∫ t in Set.Icc a b, G x t ∂MeasureTheory.volume) := funext heq
  rw [hfun]
  exact hc

theorem c2z_kernel_zero_outside (f χ : (Fin 3 → ℝ) → ℝ) (ε η a b p q : ℝ)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0)
    (hchart : ∀ θ φ : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) < η ^ 2 →
        θ ∈ Set.Ioo a b ∧ φ ∈ Set.Ioo p q)
    {θ φ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hφ : φ ∈ Set.Icc (0:ℝ) (2 * Real.pi))
    (hout : θ ∉ Set.Ioo a b ∨ φ ∉ Set.Ioo p q) : c2z_kernel f χ ε θ φ = 0 := by
  have hd : η ^ 2 ≤ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) := by
    by_contra hn
    obtain ⟨ht, hp⟩ := hchart θ φ hθ hφ (lt_of_not_ge hn)
    rcases hout with hh | hh
    · exact hh ht
    · exact hh hp
  have hzero := hχ (SphereLib.Slepian.toSphere θ φ) hd
  simp [c2z_kernel, c2z_weight, hzero]

theorem c2z_inner_box_eq (f χ : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hχc : Continuous χ)
    (ε η a b p q : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2 * Real.pi)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0)
    (hchart : ∀ θ φ : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) < η ^ 2 →
        θ ∈ Set.Ioo a b ∧ φ ∈ Set.Ioo p q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    (∫ φ in (0:ℝ)..(2 * Real.pi), c2z_kernel f χ ε θ φ) =
      ∫ φ in p..q, c2z_kernel f χ ε θ φ := by
  have h0L : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hW : ContinuousOn (fun φ : ℝ => c2z_kernel f χ ε θ φ) (Set.Icc (0:ℝ) (2 * Real.pi)) := by
    have h := c2z_kernel_cont f χ hf hχc ε
    exact (h.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsup : ∀ φ ∈ Set.Icc (0:ℝ) (2 * Real.pi),
      c2z_kernel f χ ε θ φ ≠ 0 → φ ∈ Set.Ioo p q := by
    intro φ hφ hne
    by_contra hout
    have hθ' : θ ∈ Set.Icc (0:ℝ) Real.pi := ⟨ha.trans hθ.1, hθ.2.trans hb⟩
    have hz := c2z_kernel_zero_outside f χ ε η a b p q hχ hchart hθ' hφ (Or.inr hout)
    exact hne hz
  have hz := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_supported_interval
    hp hpq hq hW hsup
  exact hz.symm

theorem c2z_outer_zero (f χ : (Fin 3 → ℝ) → ℝ) (ε η a b p q : ℝ)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0)
    (hchart : ∀ θ φ : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) < η ^ 2 →
        θ ∈ Set.Ioo a b ∧ φ ∈ Set.Ioo p q)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) Real.pi) (hout : θ ∉ Set.Ioo a b) :
    (∫ φ in (0:ℝ)..(2 * Real.pi), c2z_kernel f χ ε θ φ) = 0 := by
  have h0L : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hpoint : ∀ φ ∈ Set.uIcc (0:ℝ) (2 * Real.pi), c2z_kernel f χ ε θ φ = 0 := by
    intro φ hφ
    have hφ' : φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) := by
      simpa [Set.uIcc_of_le h0L] using hφ
    exact c2z_kernel_zero_outside f χ ε η a b p q hχ hchart hθ hφ' (Or.inl hout)
  calc
    (∫ φ in (0:ℝ)..(2 * Real.pi), c2z_kernel f χ ε θ φ) =
        ∫ φ in (0:ℝ)..(2 * Real.pi), (0:ℝ) := intervalIntegral.integral_congr hpoint
    _ = 0 := intervalIntegral.integral_zero

theorem c2z_prI_box_eq (f χ : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hχc : Continuous χ)
    (ε η a b p q : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2 * Real.pi)
    (hχ : ∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0)
    (hchart : ∀ θ φ : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) < η ^ 2 →
        θ ∈ Set.Ioo a b ∧ φ ∈ Set.Ioo p q) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε =
      ∫ θ in a..b, ∫ φ in p..q, c2z_kernel f χ ε θ φ := by
  let J : ℝ → ℝ := fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi), c2z_kernel f χ ε θ φ
  have h0L : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have hJcont : ContinuousOn J (Set.Icc (0:ℝ) Real.pi) := by
    have h := c2z_intervalParamCont h0L (c2z_kernel_cont f χ hf hχc ε)
    exact h.continuousOn
  have hJsupp : ∀ θ ∈ Set.Icc (0:ℝ) Real.pi, J θ ≠ 0 → θ ∈ Set.Ioo a b := by
    intro θ hθ hn
    by_contra hout
    have hz := c2z_outer_zero f χ ε η a b p q hχ hchart hθ hout
    exact hn (by simpa [J] using hz)
  have houter := SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_supported_interval
    ha hab hb hJcont hJsupp
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI
  calc
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
          (SphereLib.Slepian.toSphere θ φ) * χ (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
      = ∫ θ in (0:ℝ)..Real.pi, J θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        apply intervalIntegral.integral_congr
        intro φ hφ
        simp only [J, c2z_kernel, c2z_weight,
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF]
        ring
    _ = ∫ θ in a..b, J θ := houter.symm
    _ = ∫ θ in a..b, ∫ φ in p..q, c2z_kernel f χ ε θ φ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        have hθ' : θ ∈ Set.Icc a b := by
          simpa [Set.uIcc_of_le hab] using hθ
        exact c2z_inner_box_eq f χ hf hχc ε η a b p q ha hab hb hp hpq hq hχ hchart hθ'


theorem c2z_outerI_integrable (f χ : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hχ : Continuous χ) (ε a b p q : ℝ) (hab : a ≤ b) (hpq : p ≤ q) :
    IntervalIntegrable (fun θ : ℝ => ∫ φ in p..q, c2z_kernel f χ ε θ φ)
      MeasureTheory.volume a b := by
  exact (c2z_intervalParamCont hpq (c2z_kernel_cont f χ hf hχ ε)).intervalIntegrable a b

theorem c2z_line_apply
    (hline : ∀ (F F' h : ℝ → ℝ) (a b u0 m : ℝ), a < u0 → u0 < b → 0 < m →
      (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) →
      (∀ u ∈ Set.Icc a b, m ≤ F' u) → F u0 = 0 → ContinuousOn h (Set.Icc a b) →
      Filter.Tendsto (fun ε : ℝ => ∫ u in a..b,
        deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
      ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
        |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m)
    (F F' h : ℝ → ℝ) (a b u0 m : ℝ) (ha : a < u0) (hb : u0 < b) (hm : 0 < m)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hF' : ContinuousOn F' (Set.Icc a b))
    (hbound : ∀ u ∈ Set.Icc a b, m ≤ F' u) (hz : F u0 = 0)
    (hh : ContinuousOn h (Set.Icc a b)) :
    Filter.Tendsto (fun ε : ℝ => ∫ u in a..b,
      deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
    ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
      |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m := by
  exact hline F F' h a b u0 m ha hb hm hF hF' hbound hz hh

theorem c2z_zF_smooth (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (θ : ℝ) :
    ContDiff ℝ 2 (fun ψ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ) := by
  simpa only [Function.comp_def, id] using
    (SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zarc.z_Fsmooth hf).comp
      (contDiff_const.prodMk contDiff_id)

theorem c2z_zF_deriv_has (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (c θ : ℝ) :
    ∀ u ∈ Set.Icc (Real.pi - c) (Real.pi + c),
      HasDerivAt (fun ψ =>
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ)
        (deriv (fun ψ =>
          SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ) u) u := by
  intro u hu
  have hdiff : DifferentiableAt ℝ (fun ψ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ) u :=
    (c2z_zF_smooth f hf θ).contDiffAt.differentiableAt (by norm_num)
  exact hdiff.hasDerivAt

theorem c2z_zF_deriv_cont (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (c θ : ℝ) :
    ContinuousOn (fun ψ =>
      deriv (fun z =>
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ z) ψ)
      (Set.Icc (Real.pi - c) (Real.pi + c)) := by
  exact ((c2z_zF_smooth f hf θ).continuous_deriv (by norm_num)).continuousOn

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ),
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs.prHyp f A B l →
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzBox f l c η g →
      (∀ (F F' h : ℝ → ℝ) (a b u0 m : ℝ), a < u0 → u0 < b → 0 < m →
        (∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u) → ContinuousOn F' (Set.Icc a b) →
        (∀ u ∈ Set.Icc a b, m ≤ F' u) → F u0 = 0 → ContinuousOn h (Set.Icc a b) →
        Filter.Tendsto (fun ε : ℝ => ∫ u in a..b,
          deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (h u0 / F' u0)) ∧
        ∀ M : ℝ, (∀ u ∈ Set.Icc a b, |h u| ≤ M) → ∀ ε : ℝ, 0 < ε →
          |∫ u in a..b, deriv Real.smoothTransition (F u / ε + 1 / 2) / ε * h u| ≤ M / m) →
      (∀ (I : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (a b K : ℝ), a ≤ b →
        (∀ ε : ℝ, 0 < ε → IntervalIntegrable (I ε) MeasureTheory.volume a b) →
        (∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc a b, |I ε θ| ≤ K) →
        (∀ θ ∈ Set.Icc a b, Filter.Tendsto (fun ε : ℝ => I ε θ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A θ))) →
        Filter.Tendsto (fun ε : ℝ => ∫ θ in a..b, I ε θ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in a..b, A θ))) →
      ∀ χ : (Fin 3 → ℝ) → ℝ, Continuous χ →
        (∀ x : Fin 3 → ℝ, η ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) → χ x = 0) →
        Filter.Tendsto (fun ε : ℝ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ θ in (Real.pi / 2 - c)..(Real.pi / 2 + c),
            SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
              (SphereLib.Slepian.toSphere θ (g θ)) * χ (SphereLib.Slepian.toSphere θ (g θ)) * Real.sin θ /
              c2z_lzDeriv f θ (g θ))) := by
  intro f A B l c η g hpr hbox hline hzdct χ hχ hsupp
  rcases hpr with ⟨hf, hl, -, -⟩
  rcases hbox with ⟨hc, hcsmall, hη, hderiv, hgraph, hball, hchart⟩
  let a : ℝ := Real.pi / 2 - c
  let b : ℝ := Real.pi / 2 + c
  let p : ℝ := Real.pi - c
  let q : ℝ := Real.pi + c
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three, hcsmall]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hc]
  have hbπ : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_gt_three, hcsmall]
  have hp0 : 0 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three, hcsmall]
  have hpq : p ≤ q := by dsimp [p, q]; linarith [hc]
  have hqL : q ≤ 2 * Real.pi := by dsimp [q]; linarith [Real.pi_gt_three, hcsmall]
  have hmpos : 0 < l / 2 := by linarith
  have hweight : Continuous (Function.uncurry (c2z_weight f χ)) :=
    c2z_weight_cont f χ hf hχ
  have habs : Continuous (fun z : ℝ × ℝ => |c2z_weight f χ z.1 z.2|) :=
    continuous_abs.comp hweight
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image habs.continuousOn
  have hMbox : ∀ θ ∈ Set.Icc a b, ∀ φ ∈ Set.Icc p q,
      |c2z_weight f χ θ φ| ≤ M := by
    intro θ hθ φ hφ
    apply hM
    exact ⟨(θ, φ), ⟨hθ, hφ⟩, rfl⟩
  let I : ℝ → ℝ → ℝ := fun ε θ => ∫ φ in p..q, c2z_kernel f χ ε θ φ
  let Q : ℝ → ℝ := fun θ => c2z_weight f χ θ (g θ) / c2z_lzDeriv f θ (g θ)
  have hinner : ∀ θ ∈ Set.Icc a b,
      Filter.Tendsto (fun ε : ℝ => I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q θ)) ∧
      ∀ M' : ℝ, (∀ u ∈ Set.Icc p q, |c2z_weight f χ θ u| ≤ M') →
        ∀ ε : ℝ, 0 < ε → |I ε θ| ≤ M' / (l / 2) := by
    intro θ hθ
    rcases hgraph θ hθ with ⟨hg, hzero, _⟩
    have hg' : g θ ∈ Set.Ioo p q := by simpa [p, q] using hg
    let F : ℝ → ℝ := fun ψ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ
    let F' : ℝ → ℝ := fun ψ => deriv F ψ
    let H : ℝ → ℝ := fun ψ => c2z_weight f χ θ ψ
    have hFhas : ∀ u ∈ Set.Icc p q, HasDerivAt F (F' u) u := by
      intro u hu
      exact c2z_zF_deriv_has f hf c θ u (by simpa [p, q] using hu)
    have hF'cont : ContinuousOn F' (Set.Icc p q) := by
      simpa [F', F, p, q] using c2z_zF_deriv_cont f hf c θ
    have hF'lower : ∀ u ∈ Set.Icc p q, l / 2 ≤ F' u := by
      intro u hu
      exact hderiv θ u (by simpa [a, b] using hθ) hu
    have hHcont : ContinuousOn H (Set.Icc p q) := by
      dsimp [H]
      exact (c2z_weight_cont f χ hf hχ).comp (continuous_const.prodMk continuous_id) |>.continuousOn
    have hzero' : F (g θ) = 0 := by simpa [F] using hzero
    have hlineθ := c2z_line_apply hline F F' H p q (g θ) (l / 2)
      hg'.1 hg'.2 hmpos hFhas hF'cont hF'lower hzero' hHcont
    refine ⟨?_, ?_⟩
    · simpa [I, Q, p, q, F, F', H, c2z_kernel, c2z_lzDeriv] using hlineθ.1
    · intro M' hM' ε hε
      simpa [I, p, q, F, H, c2z_kernel] using hlineθ.2 M' hM' ε hε
  have hII : ∀ ε : ℝ, 0 < ε → IntervalIntegrable (I ε) MeasureTheory.volume a b := by
    intro ε hε
    exact c2z_outerI_integrable f χ hf hχ ε a b p q hab hpq
  have hbd : ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc a b, |I ε θ| ≤ M / (l / 2) := by
    intro ε hε θ hθ
    exact (hinner θ hθ).2 M (fun u hu => hMbox θ hθ u hu) ε hε
  have hlim : ∀ θ ∈ Set.Icc a b,
      Filter.Tendsto (fun ε : ℝ => I ε θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q θ)) :=
    fun θ hθ => (hinner θ hθ).1
  have hconv := hzdct I Q a b (M / (l / 2)) hab hII hbd hlim
  have heq : (fun ε : ℝ =>
      SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prI f χ ε) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ => ∫ θ in a..b, I ε θ) := by
    apply eventually_nhdsWithin_of_forall
    intro ε hε
    simpa [I] using c2z_prI_box_eq f χ hf hχ ε η a b p q ha0 hab hbπ hp0 hpq hqL hsupp hchart
  have hfinal := Filter.Tendsto.congr' heq.symm hconv
  simpa [Q, c2z_weight, c2z_lzDeriv] using hfinal


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zlim
