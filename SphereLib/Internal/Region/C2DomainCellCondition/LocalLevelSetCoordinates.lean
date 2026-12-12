import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs
import SphereLib.Internal.Region.C2DomainCellCondition.PerimeterDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LocalPerimeterDefs
import SphereLib.Internal.Region.C2DomainCellCondition.ZeroSetPerimeterDefs
import SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.ArcSystemDefs
open SphereLib.Internal.Region.C2DomainCellCondition.PerimeterDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LocalPerimeterDefs
open SphereLib.Internal.Region.C2DomainCellCondition.ZeroSetPerimeterDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zbox of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.LocalLevelSetCoordinates

noncomputable def z0 : Fin 3 → ℝ := ![-1, 0, 0]

theorem tsphere_base : SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi = ![-1, 0, 0] := by
  funext i
  fin_cases i <;> simp [SphereLib.Slepian.toSphere]

theorem tsθv_base : SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsθv (Real.pi / 2) Real.pi = ![0, 0, -1] := by
  funext i
  fin_cases i <;> simp [SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsθv]

theorem tsφv_base : SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsφv (Real.pi / 2) Real.pi = ![0, -1, 0] := by
  funext i
  fin_cases i <;> simp [SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsφv]

theorem neg_base_eq : (![0, 0, -1] : Fin 3 → ℝ) = -(![0, 0, 1] : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> simp

theorem tsθv_base_eq : (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsθv (Real.pi / 2) Real.pi : Fin 3 → ℝ)
    = -(![0, 0, 1] : Fin 3 → ℝ) := by
  rw [tsθv_base]
  funext i
  fin_cases i <;> simp

theorem deriv2_base {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    deriv (fun s => f (SphereLib.Slepian.toSphere (Real.pi / 2) s)) Real.pi
      = fderiv ℝ f ![-1, 0, 0] ![0, -1, 0] := by
  have h := SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_phi_eq
    hf (Real.pi / 2) Real.pi
  rw [h, tsphere_base, tsφv_base]

theorem deriv1_base {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hd0 : fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] = 0) :
    deriv (fun t => f (SphereLib.Slepian.toSphere t Real.pi)) (Real.pi / 2) = 0 := by
  have h := SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_theta_eq
    hf (Real.pi / 2) Real.pi
  rw [h, tsphere_base, tsθv_base_eq]
  rw [show (fderiv ℝ f ![-1, 0, 0]) (-(![0, 0, 1] : Fin 3 → ℝ))
        = - fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] from
      (fderiv ℝ f ![-1, 0, 0]).map_neg ![0, 0, 1], hd0, neg_zero]

theorem cont_deriv1 {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => f (SphereLib.Slepian.toSphere t p.2)) p.1) :=
  SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.cont_sec1
    (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.F_smooth f hf)

theorem cont_deriv2 {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ => deriv (fun s => f (SphereLib.Slepian.toSphere p.1 s)) p.2) :=
  SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.cont_sec2
    (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.F_smooth f hf)

theorem der2_near {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ φ : ℝ, |θ - Real.pi / 2| < δ → |φ - Real.pi| < δ →
      |deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) φ
        - deriv (fun s => f (SphereLib.Slepian.toSphere (Real.pi / 2) s)) Real.pi| < ε := by
  have hc : ContinuousAt
      (fun p : ℝ × ℝ => deriv (fun s => f (SphereLib.Slepian.toSphere p.1 s)) p.2)
      (Real.pi / 2, Real.pi) := (cont_deriv2 hf).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun θ φ hθ hφ => ?_⟩
  have hd : dist (θ, φ) (Real.pi / 2, Real.pi) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hθ hφ
  specialize h hd
  rwa [Real.dist_eq] at h

theorem der1_near {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ φ : ℝ, |θ - Real.pi / 2| < δ → |φ - Real.pi| < δ →
      |deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) θ
        - deriv (fun t => f (SphereLib.Slepian.toSphere t Real.pi)) (Real.pi / 2)| < ε := by
  have hc : ContinuousAt
      (fun p : ℝ × ℝ => deriv (fun t => f (SphereLib.Slepian.toSphere t p.2)) p.1)
      (Real.pi / 2, Real.pi) := (cont_deriv1 hf).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun θ φ hθ hφ => ?_⟩
  have hd : dist (θ, φ) (Real.pi / 2, Real.pi) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hθ hφ
  specialize h hd
  rwa [Real.dist_eq] at h

noncomputable def boxHyp (f : (Fin 3 → ℝ) → ℝ) (l c : ℝ) : Prop :=
  (∀ θ φ : ℝ, |θ - Real.pi / 2| ≤ 2 * c → |φ - Real.pi| ≤ 2 * c →
    l / 2 ≤ deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) φ) ∧
  (∀ θ φ : ℝ, |θ - Real.pi / 2| ≤ 2 * c → |φ - Real.pi| ≤ 2 * c →
    |deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) θ| ≤ l / 8)

theorem mono_le {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : boxHyp f l c)
    (θ φ1 φ2 : ℝ) (hθ : |θ - Real.pi / 2| ≤ 2 * c)
    (hφ1 : |φ1 - Real.pi| ≤ 2 * c) (hφ2 : |φ2 - Real.pi| ≤ 2 * c) (h : φ1 ≤ φ2) :
    l / 2 * (φ2 - φ1) ≤
      f (SphereLib.Slepian.toSphere θ φ2) - f (SphereLib.Slepian.toSphere θ φ1) := by
  have hsec : Differentiable ℝ (fun s => f (SphereLib.Slepian.toSphere θ s)) := by
    intro x
    exact (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_phi hf θ x).differentiableAt
  have hconv : Convex ℝ (Set.Icc φ1 φ2) := convex_Icc φ1 φ2
  have hcont : ContinuousOn (fun s => f (SphereLib.Slepian.toSphere θ s)) (Set.Icc φ1 φ2) :=
    hsec.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ (fun s => f (SphereLib.Slepian.toSphere θ s))
      (interior (Set.Icc φ1 φ2)) := hsec.differentiableOn
  have hge : ∀ x ∈ interior (Set.Icc φ1 φ2), l / 2 ≤
      deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) x := by
    intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hxb : |x - Real.pi| ≤ 2 * c := by
      have a1 := abs_le.1 hφ1
      have a2 := abs_le.1 hφ2
      rw [abs_le]
      constructor <;> linarith
    exact hb.1 θ x hθ hxb
  exact Convex.mul_sub_le_image_sub_of_le_deriv hconv hcont hdiff hge
    φ1 (Set.mem_Icc.2 ⟨le_refl _, h⟩) φ2 (Set.mem_Icc.2 ⟨h, le_refl _⟩) h

theorem mono_lt {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : boxHyp f l c)
    (θ φ1 φ2 : ℝ) (hθ : |θ - Real.pi / 2| ≤ 2 * c)
    (hφ1 : |φ1 - Real.pi| ≤ 2 * c) (hφ2 : |φ2 - Real.pi| ≤ 2 * c) (h : φ1 < φ2) :
    f (SphereLib.Slepian.toSphere θ φ1) < f (SphereLib.Slepian.toSphere θ φ2) := by
  have key := mono_le hf hl hb θ φ1 φ2 hθ hφ1 hφ2 (le_of_lt h)
  nlinarith [mul_pos (by linarith : (0:ℝ) < l / 2) (sub_pos.mpr h)]

theorem theta_dev_le {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : boxHyp f l c)
    (θ1 θ2 φ : ℝ) (hθ1 : |θ1 - Real.pi / 2| ≤ 2 * c) (hθ2 : |θ2 - Real.pi / 2| ≤ 2 * c)
    (hφ : |φ - Real.pi| ≤ 2 * c) (hle : θ1 ≤ θ2) :
    |f (SphereLib.Slepian.toSphere θ2 φ) - f (SphereLib.Slepian.toSphere θ1 φ)|
      ≤ l / 8 * (θ2 - θ1) := by
  have hsec : Differentiable ℝ (fun t => f (SphereLib.Slepian.toSphere t φ)) := by
    intro x
    exact (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_theta hf x φ).differentiableAt
  have hconv : Convex ℝ (Set.Icc θ1 θ2) := convex_Icc θ1 θ2
  have hcont : ContinuousOn (fun t => f (SphereLib.Slepian.toSphere t φ)) (Set.Icc θ1 θ2) :=
    hsec.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ (fun t => f (SphereLib.Slepian.toSphere t φ))
      (interior (Set.Icc θ1 θ2)) := hsec.differentiableOn
  have hbd : ∀ x ∈ interior (Set.Icc θ1 θ2),
      |deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) x| ≤ l / 8 := by
    intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hxb : |x - Real.pi / 2| ≤ 2 * c := by
      have a1 := abs_le.1 hθ1
      have a2 := abs_le.1 hθ2
      rw [abs_le]
      constructor <;> linarith
    exact hb.2 x φ hxb hφ
  have hle2 : ∀ x ∈ interior (Set.Icc θ1 θ2),
      deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) x ≤ l / 8 := fun x hx =>
    le_of_abs_le (hbd x hx)
  have hge2 : ∀ x ∈ interior (Set.Icc θ1 θ2),
      - (l / 8) ≤ deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) x := by
    intro x hx
    have := hbd x hx
    rw [abs_le] at this
    linarith
  have key1 := Convex.image_sub_le_mul_sub_of_deriv_le hconv hcont hdiff hle2
    θ1 (Set.mem_Icc.2 ⟨le_refl _, hle⟩) θ2 (Set.mem_Icc.2 ⟨hle, le_refl _⟩) hle
  have key2 := Convex.mul_sub_le_image_sub_of_le_deriv hconv hcont hdiff hge2
    θ1 (Set.mem_Icc.2 ⟨le_refl _, hle⟩) θ2 (Set.mem_Icc.2 ⟨hle, le_refl _⟩) hle
  rw [abs_le]
  constructor <;> linarith

theorem theta_dev {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : boxHyp f l c)
    (θ1 θ2 φ : ℝ) (hθ1 : |θ1 - Real.pi / 2| ≤ 2 * c) (hθ2 : |θ2 - Real.pi / 2| ≤ 2 * c)
    (hφ : |φ - Real.pi| ≤ 2 * c) :
    |f (SphereLib.Slepian.toSphere θ1 φ) - f (SphereLib.Slepian.toSphere θ2 φ)|
      ≤ l / 8 * |θ1 - θ2| := by
  rcases le_total θ1 θ2 with h | h
  · have key := theta_dev_le hf hl hb θ1 θ2 φ hθ1 hθ2 hφ h
    have e1 : |f (SphereLib.Slepian.toSphere θ1 φ) - f (SphereLib.Slepian.toSphere θ2 φ)|
        = |f (SphereLib.Slepian.toSphere θ2 φ) - f (SphereLib.Slepian.toSphere θ1 φ)| :=
      abs_sub_comm _ _
    have e2 : |θ1 - θ2| = θ2 - θ1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [e1, e2]
    exact key
  · have key := theta_dev_le hf hl hb θ2 θ1 φ hθ2 hθ1 hφ h
    have e2 : |θ1 - θ2| = θ1 - θ2 := abs_of_nonneg (sub_nonneg.mpr h)
    rw [e2]
    exact key

theorem at_pi {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hc : 0 ≤ c) (hb : boxHyp f l c)
    (hF0 : f (SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi) = 0)
    (θ : ℝ) (hθ : |θ - Real.pi / 2| ≤ 2 * c) :
    |f (SphereLib.Slepian.toSphere θ Real.pi)| ≤ l / 8 * |θ - Real.pi / 2| := by
  have h : |Real.pi / 2 - Real.pi / 2| ≤ 2 * c := by simp [hc]
  have h' : |Real.pi - Real.pi| ≤ 2 * c := by simp [hc]
  have := theta_dev hf hl hb θ (Real.pi / 2) Real.pi hθ h h'
  rw [hF0, sub_zero] at this
  exact this

theorem ends_sign {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hc : 0 < c)
    (hb : boxHyp f l c)
    (hF0 : f (SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi) = 0)
    (θ : ℝ) (hθ : |θ - Real.pi / 2| ≤ 2 * c) :
    f (SphereLib.Slepian.toSphere θ (Real.pi - 2 * c)) < 0 ∧
      0 < f (SphereLib.Slepian.toSphere θ (Real.pi + 2 * c)) := by
  have hpi := at_pi hf hl (le_of_lt hc) hb hF0 θ hθ
  have hpi' : |f (SphereLib.Slepian.toSphere θ Real.pi)| ≤ l * c / 4 := by
    calc |f (SphereLib.Slepian.toSphere θ Real.pi)| ≤ l / 8 * |θ - Real.pi / 2| := hpi
      _ ≤ l / 8 * (2 * c) := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = l * c / 4 := by ring
  have h2c : 0 < 2 * c := mul_pos (by norm_num : (0:ℝ) < 2) hc
  have h0 : |Real.pi - Real.pi| ≤ 2 * c := by simp [le_of_lt hc]
  have hA := mono_le hf hl hb θ (Real.pi - 2 * c) Real.pi hθ
    (by have h1 : Real.pi - 2 * c - Real.pi = -(2 * c) := by ring
        rw [h1, abs_neg, abs_of_pos h2c])
    h0 (by linarith)
  have hB := mono_le hf hl hb θ Real.pi (Real.pi + 2 * c) hθ h0
    (by have h1 : Real.pi + 2 * c - Real.pi = 2 * c := by ring
        rw [h1, abs_of_pos h2c]) (by linarith)
  have hA' : l * c ≤ f (SphereLib.Slepian.toSphere θ Real.pi)
      - f (SphereLib.Slepian.toSphere θ (Real.pi - 2 * c)) := by
    have h1 : l / 2 * (Real.pi - (Real.pi - 2 * c)) = l * c := by ring
    linarith
  have hB' : l * c ≤ f (SphereLib.Slepian.toSphere θ (Real.pi + 2 * c))
      - f (SphereLib.Slepian.toSphere θ Real.pi) := by
    have h1 : l / 2 * (Real.pi + 2 * c - Real.pi) = l * c := by ring
    linarith
  have hpi'' := abs_le.1 hpi'
  constructor
  · have h1 : f (SphereLib.Slepian.toSphere θ (Real.pi - 2 * c))
        ≤ f (SphereLib.Slepian.toSphere θ Real.pi) - l * c := by linarith
    nlinarith [hpi''.1, hpi''.2]
  · have h1 : f (SphereLib.Slepian.toSphere θ Real.pi) + l * c
        ≤ f (SphereLib.Slepian.toSphere θ (Real.pi + 2 * c)) := by linarith
    nlinarith [hpi''.1, hpi''.2]
theorem root_exists_unique {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f)
    (hl : 0 < l) (hc : 0 < c) (hb : boxHyp f l c)
    (hF0 : f (SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi) = 0)
    (θ : ℝ) (hθ : |θ - Real.pi / 2| < 2 * c) :
    ∃! φ : ℝ, φ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c)
      ∧ f (SphereLib.Slepian.toSphere θ φ) = 0 := by
  have hθ' : |θ - Real.pi / 2| ≤ 2 * c := le_of_lt hθ
  have hends := ends_sign hf hl hc hb hF0 θ hθ'
  have hab : Real.pi - 2 * c ≤ Real.pi + 2 * c := by linarith
  have hd : Differentiable ℝ (fun s => f (SphereLib.Slepian.toSphere θ s)) := by
    intro x
    exact (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_phi hf θ x).differentiableAt
  have hcont : ContinuousOn (fun s => f (SphereLib.Slepian.toSphere θ s))
      (Set.Icc (Real.pi - 2 * c) (Real.pi + 2 * c)) := hd.continuous.continuousOn
  have hsub := intermediate_value_Ioo hab hcont
  have hmem : (0 : ℝ) ∈ Set.Ioo (f (SphereLib.Slepian.toSphere θ (Real.pi - 2 * c)))
      (f (SphereLib.Slepian.toSphere θ (Real.pi + 2 * c))) := ⟨hends.1, hends.2⟩
  have himg := hsub hmem
  obtain ⟨φ, hφ, hFφ⟩ := (Set.mem_image _ _ _).1 himg
  refine ExistsUnique.intro φ ⟨hφ, hFφ⟩ ?_
  intro φ' hφ'
  by_contra hne
  have hp : |φ - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hφ
    exact le_of_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hp' : |φ' - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hφ'.1
    exact le_of_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := mono_lt hf hl hb θ φ' φ hθ' hp' hp hlt
    rw [hφ'.2, hFφ] at h1
    exact lt_irrefl 0 h1
  · have h1 := mono_lt hf hl hb θ φ φ' hθ' hp hp' hgt
    rw [hFφ, hφ'.2] at h1
    exact lt_irrefl 0 h1

noncomputable def mkG (f : (Fin 3 → ℝ) → ℝ) (l c : ℝ)
    (hu : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * c →
      ∃! φ : ℝ, φ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c)
        ∧ f (SphereLib.Slepian.toSphere θ φ) = 0) : ℝ → ℝ :=
  fun θ => if h : |θ - Real.pi / 2| < 2 * c then Classical.choose (hu θ h) else 0

theorem mkG_spec {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ}
    (hu : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * c →
      ∃! φ : ℝ, φ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c)
        ∧ f (SphereLib.Slepian.toSphere θ φ) = 0)
    (θ : ℝ) (hθ : |θ - Real.pi / 2| < 2 * c) :
    (mkG f l c hu) θ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c) ∧
      f (SphereLib.Slepian.toSphere θ ((mkG f l c hu) θ)) = 0 := by
  have hg : (mkG f l c hu) θ = Classical.choose (hu θ hθ) := dif_pos hθ
  rw [hg]
  exact (Classical.choose_spec (hu θ hθ)).1

theorem phi_gap {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hb : boxHyp f l c)
    (θ φ1 φ2 : ℝ) (hθ : |θ - Real.pi / 2| ≤ 2 * c)
    (hφ1 : |φ1 - Real.pi| ≤ 2 * c) (hφ2 : |φ2 - Real.pi| ≤ 2 * c) :
    l / 2 * |φ1 - φ2| ≤
      |f (SphereLib.Slepian.toSphere θ φ1) - f (SphereLib.Slepian.toSphere θ φ2)| := by
  rcases le_total φ1 φ2 with h | h
  · have key := mono_le hf hl hb θ φ1 φ2 hθ hφ1 hφ2 h
    have e1 : |φ1 - φ2| = φ2 - φ1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have e2 : |f (SphereLib.Slepian.toSphere θ φ1) - f (SphereLib.Slepian.toSphere θ φ2)|
        = f (SphereLib.Slepian.toSphere θ φ2) - f (SphereLib.Slepian.toSphere θ φ1) := by
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    rw [e1, e2]
    linarith
  · have key := mono_le hf hl hb θ φ2 φ1 hθ hφ2 hφ1 h
    have e1 : |φ1 - φ2| = φ1 - φ2 := abs_of_nonneg (sub_nonneg.mpr h)
    have e2 : |f (SphereLib.Slepian.toSphere θ φ1) - f (SphereLib.Slepian.toSphere θ φ2)|
        = f (SphereLib.Slepian.toSphere θ φ1) - f (SphereLib.Slepian.toSphere θ φ2) := by
      rw [abs_of_nonneg (by nlinarith)]
    rw [e1, e2]
    linarith

theorem root_bound {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hc : 0 < c)
    (hb : boxHyp f l c)
    (hF0 : f (SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi) = 0)
    (g : ℝ → ℝ)
    (hgz : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * c →
      f (SphereLib.Slepian.toSphere θ (g θ)) = 0 ∧
        g θ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c))
    (θ : ℝ) (hθ : |θ - Real.pi / 2| ≤ c) :
    g θ ∈ Set.Ioo (Real.pi - c) (Real.pi + c) := by
  have hθ' : |θ - Real.pi / 2| < 2 * c := by
    rcases abs_le.1 hθ with ⟨hθa, hθb⟩
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨hroot, hgin⟩ := hgz θ hθ'
  have hpi := at_pi hf hl (le_of_lt hc) hb hF0 θ (le_trans hθ (by linarith))
  have hpib : |f (SphereLib.Slepian.toSphere θ Real.pi)| ≤ l * c / 8 := by
    calc |f (SphereLib.Slepian.toSphere θ Real.pi)| ≤ l / 8 * |θ - Real.pi / 2| := hpi
      _ ≤ l / 8 * c := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = l * c / 8 := by ring
  have hgπ : |g θ - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hgin
    rw [abs_le]
    constructor <;> linarith
  have hgap := phi_gap hf hl hb θ (g θ) Real.pi (le_trans hθ (by linarith)) hgπ (by simp [le_of_lt hc])
  rw [hroot] at hgap
  rw [zero_sub] at hgap
  rw [abs_neg] at hgap
  have habs := abs_le.1 hpib
  have h5 : l / 2 * (|g θ - Real.pi| - c / 4) ≤ 0 := by linarith
  have h6 : |g θ - Real.pi| - c / 4 ≤ 0 := by nlinarith
  have h7 : |g θ - Real.pi| < c := by linarith
  have h7' := abs_lt.1 h7
  exact Set.mem_Ioo.2 ⟨by linarith, by linarith⟩

theorem g_lip {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hc : 0 < c)
    (hb : boxHyp f l c)
    (g : ℝ → ℝ)
    (hgz : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * c →
      f (SphereLib.Slepian.toSphere θ (g θ)) = 0 ∧
        g θ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c))
    (θ1 θ2 : ℝ) (hθ1 : |θ1 - Real.pi / 2| < 2 * c) (hθ2 : |θ2 - Real.pi / 2| < 2 * c) :
    |g θ1 - g θ2| ≤ 1 / 4 * |θ1 - θ2| := by
  obtain ⟨hroot1, hgin1⟩ := hgz θ1 hθ1
  obtain ⟨hroot2, hgin2⟩ := hgz θ2 hθ2
  have hθ1' : |θ1 - Real.pi / 2| ≤ 2 * c := le_of_lt hθ1
  have hθ2' : |θ2 - Real.pi / 2| ≤ 2 * c := le_of_lt hθ2
  have hg1 : |g θ1 - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hgin1
    rw [abs_le]
    constructor <;> linarith
  have hg2 : |g θ2 - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hgin2
    rw [abs_le]
    constructor <;> linarith
  have hgap := phi_gap hf hl hb θ1 (g θ1) (g θ2) hθ1' hg1 hg2
  rw [hroot1] at hgap
  rw [zero_sub] at hgap
  rw [abs_neg] at hgap
  have hdev := theta_dev hf hl hb θ1 θ2 (g θ2) hθ1' hθ2' hg2
  rw [hroot2] at hdev
  rw [sub_zero] at hdev
  have h3 : l / 2 * |g θ1 - g θ2| ≤ l / 8 * |θ1 - θ2| := le_trans hgap hdev
  have h4 : l / 2 * (|g θ1 - g θ2| - 1 / 4 * |θ1 - θ2|) ≤ 0 := by linarith
  nlinarith
noncomputable def fcurry (f : (Fin 3 → ℝ) → ℝ) : ℝ → ℝ → ℝ :=
  fun θ φ => f (SphereLib.Slepian.toSphere θ φ)

noncomputable def dfun1 (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) θ)

noncomputable def dfun2 (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) φ)

theorem df1_has {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    HasFDerivAt (fun x => f (SphereLib.Slepian.toSphere x φ)) (dfun1 f θ φ) θ := by
  show HasFDerivAt (fun x => f (SphereLib.Slepian.toSphere x φ))
    (ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) θ)) θ
  rw [show deriv (fun t => f (SphereLib.Slepian.toSphere t φ)) θ
      = fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
          (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsθv θ φ) from
    (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_theta hf θ φ).deriv]
  exact (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_theta hf θ φ).hasFDerivAt

theorem df2_has {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    HasFDerivAt (fun y => f (SphereLib.Slepian.toSphere θ y)) (dfun2 f θ φ) φ := by
  show HasFDerivAt (fun y => f (SphereLib.Slepian.toSphere θ y))
    (ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) φ)) φ
  rw [show deriv (fun s => f (SphereLib.Slepian.toSphere θ s)) φ
      = fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
          (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.tsφv θ φ) from
    (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_phi hf θ φ).deriv]
  exact (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.sec_deriv_phi hf θ φ).hasFDerivAt

theorem cont_toSpan : Continuous (fun r : ℝ => ContinuousLinearMap.toSpanSingleton ℝ r) :=
  (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.congr
    (fun r => ContinuousLinearMap.toSpanSingletonLIE_apply ℝ ℝ r)

theorem cf1_cont {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ => dfun1 f p.1 p.2) :=
  cont_toSpan.comp (cont_deriv1 hf)

theorem cf2_cont {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ => dfun2 f p.1 p.2) :=
  cont_toSpan.comp (cont_deriv2 hf)

theorem span_comp_id (a : ℝ) (ha : a ≠ 0) :
    ((ContinuousLinearMap.toSpanSingleton ℝ a) ∘L
        (ContinuousLinearMap.toSpanSingleton ℝ a⁻¹) = ContinuousLinearMap.id ℝ ℝ) ∧
    ((ContinuousLinearMap.toSpanSingleton ℝ a⁻¹) ∘L
        (ContinuousLinearMap.toSpanSingleton ℝ a) = ContinuousLinearMap.id ℝ ℝ) := by
  constructor
  · ext r
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ ha]
  · ext r
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ ha]

theorem span_invertible (a : ℝ) (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ a).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.toSpanSingleton ℝ a⁻¹)
    (span_comp_id a ha).1 (span_comp_id a ha).2

theorem span_inv (a : ℝ) (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ a).inverse
      = ContinuousLinearMap.toSpanSingleton ℝ a⁻¹ :=
  ContinuousLinearMap.inverse_eq (span_comp_id a ha).1 (span_comp_id a ha).2

theorem g_hasderiv {f : (Fin 3 → ℝ) → ℝ} {l c : ℝ} (hf : ContDiff ℝ 2 f) (hl : 0 < l) (hc : 0 < c)
    (hb : boxHyp f l c) (g : ℝ → ℝ)
    (hgz : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * c →
      f (SphereLib.Slepian.toSphere θ (g θ)) = 0 ∧
        g θ ∈ Set.Ioo (Real.pi - 2 * c) (Real.pi + 2 * c))
    (θ₀ : ℝ) (hθ₀ : |θ₀ - Real.pi / 2| ≤ c) :
    HasDerivAt g (-(deriv (fun t => f (SphereLib.Slepian.toSphere t (g θ₀))) θ₀)
      / deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀)) θ₀ := by
  have hθ₀' : |θ₀ - Real.pi / 2| < 2 * c := by
    rcases abs_le.1 hθ₀ with ⟨hθa, hθb⟩
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨hroot0, hgin0⟩ := hgz θ₀ hθ₀'
  have hgin0' : |g θ₀ - Real.pi| ≤ 2 * c := by
    have h := Set.mem_Ioo.1 hgin0
    rw [abs_le]
    constructor <;> linarith
  have ha : l / 2 ≤ deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀) :=
    hb.1 θ₀ (g θ₀) (le_of_lt hθ₀') hgin0'
  have ha0 : deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀) ≠ 0 := by linarith
  have df1E : ∀ᶠ v in nhds (θ₀, g θ₀),
      HasFDerivAt (fcurry f · v.2) (dfun1 f v.1 v.2) v.1 :=
    Filter.Eventually.of_forall (fun v => df1_has hf v.1 v.2)
  have df2E : ∀ᶠ v in nhds (θ₀, g θ₀),
      HasFDerivAt (fcurry f v.1 ·) (dfun2 f v.1 v.2) v.2 :=
    Filter.Eventually.of_forall (fun v => df2_has hf v.1 v.2)
  have cf1 : ContinuousAt ↿(dfun1 f) (θ₀, g θ₀) := (cf1_cont hf).continuousAt
  have cf2 : ContinuousAt ↿(dfun2 f) (θ₀, g θ₀) := (cf2_cont hf).continuousAt
  have hfeq : dfun2 f (θ₀, g θ₀).1 (θ₀, g θ₀).2 = ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀)) := rfl
  have hinv : (dfun2 f (θ₀, g θ₀).1 (θ₀, g θ₀).2).IsInvertible := by
    rw [hfeq]
    exact span_invertible _ ha0
  set ψ : ℝ → ℝ := implicitFunctionOfBivariate df1E df2E cf1 cf2 hinv with hψdef
  have dψ0 := hasStrictFDerivAt_implicitFunctionOfBivariate df1E df2E cf1 cf2 hinv
  rw [← hψdef] at dψ0
  have dψd : HasDerivAt ψ
      ((-(dfun2 f (θ₀, g θ₀).1 (θ₀, g θ₀).2).inverse
        ∘L dfun1 f (θ₀, g θ₀).1 (θ₀, g θ₀).2) (1 : ℝ)) θ₀ :=
    dψ0.hasFDerivAt.hasDerivAt
  have hfeq1 : dfun1 f (θ₀, g θ₀).1 (θ₀, g θ₀).2 = ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (fun t => f (SphereLib.Slepian.toSphere t (g θ₀))) θ₀) := rfl
  have hsub : (dfun2 f (θ₀, g θ₀).1 (θ₀, g θ₀).2).inverse
      ((dfun1 f (θ₀, g θ₀).1 (θ₀, g θ₀).2) (1 : ℝ))
      = deriv (fun t => f (SphereLib.Slepian.toSphere t (g θ₀))) θ₀
          * (deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀))⁻¹ := by
    rw [hfeq, hfeq1, span_inv _ ha0]
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hval : (-(dfun2 f (θ₀, g θ₀).1 (θ₀, g θ₀).2).inverse
      ∘L dfun1 f (θ₀, g θ₀).1 (θ₀, g θ₀).2) (1 : ℝ)
      = (-(deriv (fun t => f (SphereLib.Slepian.toSphere t (g θ₀))) θ₀))
          / deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply]
    rw [hsub, div_eq_mul_inv, neg_mul]
  have dψf : HasDerivAt ψ
      ((-(deriv (fun t => f (SphereLib.Slepian.toSphere t (g θ₀))) θ₀))
          / deriv (fun s => f (SphereLib.Slepian.toSphere θ₀ s)) (g θ₀)) θ₀ :=
    dψd.congr_deriv hval
  have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate df1E df2E cf1 cf2 hinv
  rw [← hψdef] at hiff
  have hball : ∃ ε > 0, ∀ v : ℝ × ℝ, dist v (θ₀, g θ₀) < ε →
      (f (SphereLib.Slepian.toSphere v.1 v.2)
          = f (SphereLib.Slepian.toSphere θ₀ (g θ₀)) ↔ ψ v.1 = v.2) := by
    obtain ⟨ε, hε, hε'⟩ := (Metric.eventually_nhds_iff).1 hiff
    exact ⟨ε, hε, fun v hv => hε' hv⟩
  obtain ⟨ε, hε, hball⟩ := hball
  have heq : Filter.EventuallyEq (nhds θ₀) g ψ := by
    refine (Metric.eventually_nhds_iff).2 ⟨min ε c, by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx
    have hmin1 : min ε c ≤ ε := min_le_left ε c
    have hmin2 : min ε c ≤ c := min_le_right ε c
    have hxθ : |x - θ₀| < c := by linarith
    have hx2 : |x - Real.pi / 2| < 2 * c := by
      rcases abs_le.1 hθ₀ with ⟨ha, hb⟩
      rcases abs_lt.1 hxθ with ⟨ha2, hb2⟩
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hrootx := (hgz x hx2).1
    have hdist : dist (x, g x) (θ₀, g θ₀) < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hlip := g_lip hf hl hc hb g hgz x θ₀ hx2 hθ₀'
      have hmine : min ε c ≤ ε := min_le_left ε c
      refine max_lt ?_ ?_
      · linarith
      · linarith
    have hIff := hball (x, g x) hdist
    have htriv : f (SphereLib.Slepian.toSphere x (g x))
        = f (SphereLib.Slepian.toSphere θ₀ (g θ₀)) := by rw [hrootx, hroot0]
    exact (hIff.1 htriv).symm
  exact HasDerivAt.congr_of_eventuallyEq dψf heq

theorem chord_id {x : Fin 3 → ℝ} (h : x ⬝ᵥ x = 1) :
    (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) = 2 + 2 * x 0 := by
  rw [Matrix.vec3_dotProduct]
  have h2 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    rwa [Matrix.vec3_dotProduct] at h
  have e0 : (x - (![-1, 0, 0] : Fin 3 → ℝ)) 0 = x 0 + 1 := by
    rw [Pi.sub_apply]; simp
  have e1 : (x - (![-1, 0, 0] : Fin 3 → ℝ)) 1 = x 1 := by
    rw [Pi.sub_apply]; simp
  have e2 : (x - (![-1, 0, 0] : Fin 3 → ℝ)) 2 = x 2 := by
    rw [Pi.sub_apply]; simp
  rw [e0, e1, e2]
  nlinarith

theorem unit_three {x : Fin 3 → ℝ} (h : x ⬝ᵥ x = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have h2 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    rwa [Matrix.vec3_dotProduct] at h
  nlinarith

theorem sub_comp (x : Fin 3 → ℝ) :
    (x - (![-1, 0, 0] : Fin 3 → ℝ)) 0 = x 0 + 1 ∧ (x - (![-1, 0, 0] : Fin 3 → ℝ)) 1 = x 1 ∧
    (x - (![-1, 0, 0] : Fin 3 → ℝ)) 2 = x 2 := by
  constructor
  · rw [Pi.sub_apply]; simp
  constructor
  · rw [Pi.sub_apply]; simp
  · rw [Pi.sub_apply]; simp

theorem chord_comp (θ φ : ℝ) :
    (SphereLib.Slepian.toSphere θ φ - (![-1, 0, 0] : Fin 3 → ℝ)) 0 = Real.sin θ * Real.cos φ + 1 ∧
    (SphereLib.Slepian.toSphere θ φ - (![-1, 0, 0] : Fin 3 → ℝ)) 1 = Real.sin θ * Real.sin φ ∧
    (SphereLib.Slepian.toSphere θ φ - (![-1, 0, 0] : Fin 3 → ℝ)) 2 = Real.cos θ := by
  constructor
  · rw [Pi.sub_apply]; simp [SphereLib.Slepian.toSphere]
  constructor
  · rw [Pi.sub_apply]; simp [SphereLib.Slepian.toSphere]
  · rw [Pi.sub_apply]; simp [SphereLib.Slepian.toSphere]

theorem chord_nonneg {θ φ : ℝ} :
    0 ≤ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) := by
  obtain ⟨e0, e1, e2⟩ := chord_comp θ φ
  rw [Matrix.vec3_dotProduct, e0, e1, e2]
  nlinarith [sq_nonneg (Real.sin θ * Real.cos φ + 1),
    sq_nonneg (Real.sin θ * Real.sin φ), sq_nonneg (Real.cos θ)]

theorem chord_zero {θ φ : ℝ}
    (h : (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) = 0) :
    Real.cos θ = 0 ∧ Real.sin θ * Real.sin φ = 0 ∧ Real.sin θ * Real.cos φ = -1 := by
  obtain ⟨e0, e1, e2⟩ := chord_comp θ φ
  rw [Matrix.vec3_dotProduct, e0, e1, e2] at h
  have n1 : 0 ≤ (Real.sin θ * Real.cos φ + 1) ^ 2 := sq_nonneg _
  have n2 : 0 ≤ (Real.sin θ * Real.sin φ) ^ 2 := sq_nonneg _
  have n3 : 0 ≤ (Real.cos θ) ^ 2 := sq_nonneg _
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem theta_phi_unique {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) (hcos : Real.cos θ = 0)
    (hsin : Real.sin θ * Real.sin φ = 0) (hcosφ : Real.sin θ * Real.cos φ = -1) :
    θ = Real.pi / 2 ∧ φ = Real.pi := by
  have hθb := Set.mem_Icc.1 hθ
  have hφb := Set.mem_Icc.1 hφ
  have hθeq : θ = Real.pi / 2 := by
    have h1 := Real.arccos_cos hθb.1 hθb.2
    rw [hcos, Real.arccos_zero] at h1
    exact h1.symm
  subst hθeq
  rw [Real.sin_pi_div_two] at hsin
  rw [Real.sin_pi_div_two] at hcosφ
  have hcf : Real.cos φ = -1 := by nlinarith
  have h1 : Real.cos (φ + Real.pi) = 1 := by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
    nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (φ + Real.pi)).1 h1
  have hle1 : (2 * n - 1 : ℤ) ≤ 2 := by
    have : (2:ℝ) * (n : ℝ) - 1 ≤ 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hge1 : (0:ℤ) ≤ 2 * n - 1 := by
    have : (0:ℝ) ≤ (2:ℝ) * (n : ℝ) - 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hn0 : n = 1 := by omega
  rw [hn0] at hn
  push_cast at hn
  rw [one_mul] at hn
  constructor
  · rfl
  · nlinarith [Real.pi_pos]

theorem chart_inv {x : Fin 3 → ℝ} (h : x ⬝ᵥ x = 1) (hx0 : x 0 < 0) :
    SphereLib.Slepian.toSphere (Real.arccos (x 2))
      (Real.pi - Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2))) = x := by
  have h3 := unit_three h
  have h2lt : x 2 ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero (ne_of_lt hx0)]
  have hx2a : -1 ≤ x 2 := by nlinarith
  have hx2b : x 2 ≤ 1 := by nlinarith
  have hsqt : (0:ℝ) ≤ 1 - x 2 ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - x 2 ^ 2) ^ 2 = 1 - x 2 ^ 2 := Real.sq_sqrt hsqt
  have hr : 0 < Real.sqrt (1 - x 2 ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hle : |x 1| ≤ Real.sqrt (1 - x 2 ^ 2) := by
    have : x 1 ^ 2 ≤ Real.sqrt (1 - x 2 ^ 2) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq this (Real.sqrt_nonneg _)
  have hru : |x 1 / Real.sqrt (1 - x 2 ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_le_one hr).mpr hle
  have hule : -1 ≤ x 1 / Real.sqrt (1 - x 2 ^ 2) ∧ x 1 / Real.sqrt (1 - x 2 ^ 2) ≤ 1 := by
    rw [abs_le] at hru
    exact hru
  have hst : Real.sin (Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2)))
      = x 1 / Real.sqrt (1 - x 2 ^ 2) :=
    Real.sin_arcsin hule.1 hule.2
  have hct : Real.cos (Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2)))
      = Real.sqrt (1 - (x 1 / Real.sqrt (1 - x 2 ^ 2)) ^ 2) :=
    Real.cos_arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2))
  have hkey : Real.sqrt (1 - (x 1 / Real.sqrt (1 - x 2 ^ 2)) ^ 2) = - x 0 / Real.sqrt (1 - x 2 ^ 2) := by
    have hs : 1 - (x 1 / Real.sqrt (1 - x 2 ^ 2)) ^ 2
        = (-x 0 / Real.sqrt (1 - x 2 ^ 2)) ^ 2 := by
      field_simp
      nlinarith
    rw [hs]
    exact Real.sqrt_sq (div_nonneg (by nlinarith) (le_of_lt hr))
  funext i
  fin_cases i
  · show Real.sin (Real.arccos (x 2)) *
      Real.cos (Real.pi - Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2))) = x 0
    rw [Real.sin_arccos, Real.cos_pi_sub, hct, hkey]
    field_simp
  · show Real.sin (Real.arccos (x 2)) *
      Real.sin (Real.pi - Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2))) = x 1
    rw [Real.sin_arccos, Real.sin_pi_sub, hst]
    field_simp
  · show Real.cos (Real.arccos (x 2)) = x 2
    exact Real.cos_arccos hx2a hx2b

theorem chart_near {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ η > 0, ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 →
      (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) < η ^ 2 →
      ∃ θ φ : ℝ, θ ∈ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ∧
        φ ∈ Set.Ioo (Real.pi - c) (Real.pi + c) ∧ x = SphereLib.Slepian.toSphere θ φ := by
  have hsinc : 0 < Real.sin c :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by have := Real.pi_gt_three; linarith⟩
  refine ⟨Real.sin c / 2, by positivity, ?_⟩
  intro x hx hchord
  have hch2 := chord_id hx
  have h3 := unit_three hx
  have hsle : Real.sin c ≤ 1 := Real.sin_le_one c
  have hx0 : x 0 < 0 := by nlinarith
  have hs2 : 0 < Real.sin c / 2 := by positivity
  have hx1 : |x 1| < Real.sin c / 2 := by
    obtain ⟨e0, e1, e2⟩ := sub_comp x
    have h4 : x 1 ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) := by
      rw [Matrix.vec3_dotProduct, e0, e1, e2]
      nlinarith
    have h5 : x 1 ^ 2 < (Real.sin c / 2) ^ 2 := by nlinarith
    have h6 : |x 1| < |Real.sin c / 2| := sq_lt_sq.1 h5
    rwa [abs_of_pos hs2] at h6
  have hx2 : |x 2| < Real.sin c / 2 := by
    obtain ⟨e0, e1, e2⟩ := sub_comp x
    have h4 : x 2 ^ 2 ≤ (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) := by
      rw [Matrix.vec3_dotProduct, e0, e1, e2]
      nlinarith
    have h5 : x 2 ^ 2 < (Real.sin c / 2) ^ 2 := by nlinarith
    have h6 : |x 2| < |Real.sin c / 2| := sq_lt_sq.1 h5
    rwa [abs_of_pos hs2] at h6
  have hθ : Real.arccos (x 2) ∈ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) := by
    have ha := Real.arccos_eq_pi_div_two_sub_arcsin (x 2)
    have hIoc : c ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
      refine Set.mem_Ioc.2 ⟨?_, ?_⟩
      · have : (3:ℝ) < Real.pi := Real.pi_gt_three
        linarith
      · have : (3:ℝ) < Real.pi := Real.pi_gt_three
        linarith
    have hlt1 : Real.arcsin (x 2) < c :=
      (Real.arcsin_lt_iff_lt_sin' hIoc).2 (by have := abs_lt.1 hx2; linarith)
    have hlt2 : -c < Real.arcsin (x 2) := by
      have : Real.arcsin (-(x 2)) < c :=
        (Real.arcsin_lt_iff_lt_sin' hIoc).2 (by have := abs_lt.1 hx2; linarith)
      rw [Real.arcsin_neg] at this
      linarith
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hinv := chart_inv hx hx0
  refine ⟨Real.arccos (x 2), Real.pi - Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2)),
    hθ, ?_, hinv.symm⟩
  rw [Set.mem_Ioo]
  have hIoc : c ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine Set.mem_Ioc.2 ⟨?_, ?_⟩
    · have : (3:ℝ) < Real.pi := Real.pi_gt_three
      linarith
    · have : (3:ℝ) < Real.pi := Real.pi_gt_three
      linarith
  have hq : (1:ℝ) / 2 < Real.sqrt (1 - x 2 ^ 2) := by
    have h4 : x 2 ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero (ne_of_lt hx0)]
    have h7 : -x 0 ≤ Real.sqrt (1 - x 2 ^ 2) := by
      have h8 : (x 0) ^ 2 ≤ Real.sqrt (1 - x 2 ^ 2) ^ 2 := by
        nlinarith [Real.sq_sqrt (by nlinarith : (0:ℝ) ≤ 1 - x 2 ^ 2)]
      have h9 : |x 0| ≤ Real.sqrt (1 - x 2 ^ 2) :=
        abs_le_of_sq_le_sq h8 (Real.sqrt_nonneg _)
      rw [abs_of_neg hx0] at h9
      exact h9
    nlinarith
  have h8 : |x 1| < Real.sin c * Real.sqrt (1 - x 2 ^ 2) := by
    have h10 : Real.sin c * (1 / 2) < Real.sin c * Real.sqrt (1 - x 2 ^ 2) :=
      mul_lt_mul_of_pos_left hq hsinc
    linarith
  have h9 : |x 1| / Real.sqrt (1 - x 2 ^ 2) < Real.sin c := by
    have h10 : Real.sqrt (1 - x 2 ^ 2) > 0 := by
      have h4 : x 2 ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero (ne_of_lt hx0)]
      exact Real.sqrt_pos.2 (by nlinarith)
    exact (div_lt_iff₀ h10).2 h8
  have habs : |x 1 / Real.sqrt (1 - x 2 ^ 2)| < Real.sin c := by
    rw [abs_div]
    have h10 : Real.sqrt (1 - x 2 ^ 2) > 0 := by
      have h4 : x 2 ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero (ne_of_lt hx0)]
      exact Real.sqrt_pos.2 (by nlinarith)
    rwa [abs_of_pos h10]
  have hlt1 : Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2)) < c :=
    (Real.arcsin_lt_iff_lt_sin' hIoc).2 (by have := abs_lt.1 habs; linarith)
  have hlt2 : -c < Real.arcsin (x 1 / Real.sqrt (1 - x 2 ^ 2)) := by
    have : Real.arcsin (-(x 1 / Real.sqrt (1 - x 2 ^ 2))) < c :=
      (Real.arcsin_lt_iff_lt_sin' hIoc).2 (by have := abs_lt.1 habs; linarith)
    rw [Real.arcsin_neg] at this
    linarith
  constructor <;> linarith

theorem chart_far {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∃ m > 0, ∀ θ φ : ℝ, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) →
      (θ ∉ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ∨
        φ ∉ Set.Ioo (Real.pi - c) (Real.pi + c)) →
      m ≤ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
        (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) := by
  set K : Set (ℝ × ℝ) := (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi)) \
    (Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ×ˢ Set.Ioo (Real.pi - c) (Real.pi + c)) with hK
  have hKc : IsClosed K :=
    (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
  have hKsub : K ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi) := by
    rw [hK]
    exact Set.sdiff_subset
  have hKco : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKc hKsub
  have hKne : Set.Nonempty K := by
    refine ⟨(0, 0), Set.mem_sdiff_of_mem ?_ ?_⟩
    · refine Set.mem_prod.2 ⟨?_, ?_⟩
      · exact Set.mem_Icc.2 ⟨by linarith, Real.pi_nonneg⟩
      · exact Set.mem_Icc.2 ⟨by linarith, by have := Real.pi_nonneg; linarith⟩
    · intro hmem
      have h1 := (Set.mem_prod.1 hmem).1
      rw [Set.mem_Ioo] at h1
      have : (3:ℝ) < Real.pi := Real.pi_gt_three
      linarith
  have hFc : Continuous (fun p : ℝ × ℝ =>
      (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ⬝ᵥ
        (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0])) := by
    have h1 : Continuous (fun p : ℝ × ℝ => 2 + 2 * (Real.sin p.1 * Real.cos p.2)) :=
      continuous_const.add (continuous_const.mul
        ((Real.continuous_sin.comp continuous_fst).mul
          (Real.continuous_cos.comp continuous_snd)))
    refine h1.congr (fun p => ?_)
    rw [chord_id (SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit.ts_dot_ts p.1 p.2)]
    simp [SphereLib.Slepian.toSphere]
  have hFpos : ∀ p : ℝ × ℝ, p ∈ K → 0 <
      (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ⬝ᵥ
        (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) := by
    intro p hp
    by_contra hnn
    push_neg at hnn
    have hz : (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ⬝ᵥ
        (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) = 0 :=
      le_antisymm hnn chord_nonneg
    have hcz := chord_zero hz
    have hmem : p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 (2 * Real.pi) := hKsub hp
    have hθ := Set.mem_Icc.1 (Set.mem_prod.1 hmem).1
    have hφ := Set.mem_Icc.1 (Set.mem_prod.1 hmem).2
    have htp := theta_phi_unique (Set.mem_Icc.2 hθ) (Set.mem_Icc.2 hφ)
      hcz.1 hcz.2.1 hcz.2.2
    have hbox : p ∈ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ×ˢ
        Set.Ioo (Real.pi - c) (Real.pi + c) := by
      refine Set.mem_prod.2 ⟨?_, ?_⟩
      · rw [Set.mem_Ioo]; rw [htp.1]; constructor <;> linarith
      · rw [Set.mem_Ioo]; rw [htp.2]; constructor <;> linarith
    exact ((Set.mem_sdiff p).1 hp).2 hbox
  obtain ⟨p, hpK, hmin⟩ := hKco.exists_isMinOn hKne hFc.continuousOn
  refine ⟨(SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ⬝ᵥ
      (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]), hFpos p hpK, ?_⟩
  intro θ φ hθ hφ hout
  have hpq : (θ, φ) ∈ K := by
    refine Set.mem_sdiff_of_mem (Set.mem_prod.2 ⟨hθ, hφ⟩) ?_
    intro hmem
    rcases hout with h | h
    · exact h (Set.mem_prod.1 hmem).1
    · exact h (Set.mem_prod.1 hmem).2
  have h1 : (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ⬝ᵥ
      (SphereLib.Slepian.toSphere p.1 p.2 - ![-1, 0, 0]) ≤
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
        (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) :=
    (isMinOn_iff.1 hmin) (θ, φ) hpq
  exact h1

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l : ℝ), prHyp f A B l →
f ![-1, 0, 0] = 0 → fderiv ℝ f ![-1, 0, 0] ![0, 0, 1] = 0 → l ≤ fderiv ℝ f ![-1, 0, 0] ![0, -1, 0] →
∀ η₀ : ℝ, 0 < η₀ → ∃ (c η : ℝ) (g : ℝ → ℝ), lzBox f l c η g ∧ η ≤ η₀ := by
  intro f A B l h hf0 hd0 hdl eta0 heta
  have hC2 : ContDiff ℝ 2 f := h.1
  have hl : 0 < l := h.2.1
  have hF0 : f (SphereLib.Slepian.toSphere (Real.pi / 2) Real.pi) = 0 := by
    rw [tsphere_base]
    exact hf0
  have hd2 : l ≤ deriv (fun s => f (SphereLib.Slepian.toSphere (Real.pi / 2) s)) Real.pi := by
    rw [deriv2_base hC2]
    exact hdl
  have hd1 : deriv (fun t => f (SphereLib.Slepian.toSphere t Real.pi)) (Real.pi / 2) = 0 :=
    deriv1_base hC2 hd0
  obtain ⟨δφ, hδφ, hφ⟩ := der2_near hC2 (by linarith : (0:ℝ) < l / 2)
  obtain ⟨δθ, hδθ, hθ⟩ := der1_near hC2 (by positivity : (0:ℝ) < l / 8)
  set cc : ℝ := min (min δφ δθ) 1 / 4 with hcc
  have hc : 0 < cc := by
    rw [hcc]
    positivity
  have hc2 : cc < 1 / 2 := by
    rw [hcc]
    have h1 : min (min δφ δθ) 1 ≤ 1 := min_le_right _ 1
    have h2 : (min (min δφ δθ) 1 : ℝ) / 4 ≤ 1 / 4 :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    linarith
  have h2c : 2 * cc < δφ ∧ 2 * cc < δθ := by
    rw [hcc]
    have h1 : min (min δφ δθ) 1 ≤ δφ :=
      (min_le_left (min δφ δθ) 1).trans (min_le_left δφ δθ)
    have h2 : min (min δφ δθ) 1 ≤ δθ :=
      (min_le_left (min δφ δθ) 1).trans (min_le_right δφ δθ)
    constructor <;> linarith
  have hb : boxHyp f l cc := by
    constructor
    · intro θ φ hθ' hφ'
      have hθ2 : |θ - Real.pi / 2| < δφ := by linarith
      have hφ2 : |φ - Real.pi| < δφ := by linarith
      have hdv := hφ θ φ hθ2 hφ2
      have h1 := (abs_lt.1 hdv).1
      linarith
    · intro θ φ hθ' hφ'
      have hθ2 : |θ - Real.pi / 2| < δθ := by linarith
      have hφ2 : |φ - Real.pi| < δθ := by linarith
      have hdv := hθ θ φ hθ2 hφ2
      rw [hd1, sub_zero] at hdv
      exact le_of_lt hdv
  have hroot : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * cc →
      ∃! φ : ℝ, φ ∈ Set.Ioo (Real.pi - 2 * cc) (Real.pi + 2 * cc)
        ∧ f (SphereLib.Slepian.toSphere θ φ) = 0 := by
    intro θ h
    exact root_exists_unique hC2 hl hc hb hF0 θ h
  have hgz : ∀ θ : ℝ, |θ - Real.pi / 2| < 2 * cc →
      f (SphereLib.Slepian.toSphere θ ((mkG f l cc hroot) θ)) = 0 ∧
        (mkG f l cc hroot) θ ∈ Set.Ioo (Real.pi - 2 * cc) (Real.pi + 2 * cc) := by
    intro θ h
    have := mkG_spec (l := l) hroot θ h
    exact ⟨this.2, this.1⟩
  have hθc : ∀ θ : ℝ, θ ∈ Set.Icc (Real.pi / 2 - cc) (Real.pi / 2 + cc) →
      |θ - Real.pi / 2| ≤ cc := by
    intro θ hθ'
    have h1 := Set.mem_Icc.1 hθ'
    rw [abs_le]
    constructor <;> linarith
  have M1 : ∀ θ φ : ℝ, θ ∈ Set.Icc (Real.pi / 2 - cc) (Real.pi / 2 + cc) →
      φ ∈ Set.Icc (Real.pi - cc) (Real.pi + cc) →
      l / 2 ≤ deriv (fun ψ => lzF f θ ψ) φ := by
    intro θ φ hθ' hφ'
    have hθ2 : |θ - Real.pi / 2| ≤ 2 * cc := by linarith [hθc θ hθ']
    have hφ2 : |φ - Real.pi| ≤ 2 * cc := by
      have h1 := Set.mem_Icc.1 hφ'
      rw [abs_le]
      constructor <;> linarith
    exact hb.1 θ φ hθ2 hφ2
  have M2 : ∀ θ : ℝ, θ ∈ Set.Icc (Real.pi / 2 - cc) (Real.pi / 2 + cc) →
      (mkG f l cc hroot) θ ∈ Set.Ioo (Real.pi - cc) (Real.pi + cc) ∧
        lzF f θ ((mkG f l cc hroot) θ) = 0 ∧
        HasDerivAt (mkG f l cc hroot)
          (-(deriv (fun t => lzF f t ((mkG f l cc hroot) θ)) θ) /
            deriv (fun ψ => lzF f θ ψ) ((mkG f l cc hroot) θ)) θ := by
    intro θ hθ'
    have hθ2 : |θ - Real.pi / 2| ≤ cc := hθc θ hθ'
    refine ⟨root_bound hC2 hl hc hb hF0 _ hgz θ hθ2, ?_, ?_⟩
    · exact (mkG_spec (l := l) hroot θ (by linarith)).2
    · exact g_hasderiv hC2 hl hc hb _ hgz θ hθ2
  obtain ⟨η1, hη1, hnear⟩ := chart_near hc hc2
  obtain ⟨m, hm, hfar⟩ := chart_far hc hc2
  have hη : 0 < min (min eta0 η1) (Real.sqrt m / 2) := by positivity
  have hηa : min (min eta0 η1) (Real.sqrt m / 2) ≤ η1 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hηb : min (min eta0 η1) (Real.sqrt m / 2) ≤ Real.sqrt m / 2 := min_le_right _ _
  have hηe : min (min eta0 η1) (Real.sqrt m / 2) ≤ eta0 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hηsq : min (min eta0 η1) (Real.sqrt m / 2) ^ 2 ≤ η1 ^ 2 := by
    have h4 : 0 ≤ η1 := le_of_lt hη1
    have h5 : 0 ≤ min (min eta0 η1) (Real.sqrt m / 2) := le_of_lt hη
    have h6 : min (min eta0 η1) (Real.sqrt m / 2) * min (min eta0 η1) (Real.sqrt m / 2)
        ≤ η1 * η1 := mul_le_mul hηa hηa h5 h4
    rw [pow_two, pow_two]
    exact h6
  have hηsq2 : min (min eta0 η1) (Real.sqrt m / 2) ^ 2 ≤ m / 4 := by
    have h4 : 0 ≤ Real.sqrt m / 2 := by positivity
    have h5 : (Real.sqrt m / 2) * (Real.sqrt m / 2) = m / 4 := by
      field_simp
      nlinarith [Real.sq_sqrt (le_of_lt hm)]
    have h7 : 0 ≤ min (min eta0 η1) (Real.sqrt m / 2) := le_of_lt hη
    have h6 : min (min eta0 η1) (Real.sqrt m / 2) * min (min eta0 η1) (Real.sqrt m / 2)
        ≤ (Real.sqrt m / 2) * (Real.sqrt m / 2) := mul_le_mul hηb hηb h7 h4
    have h8 : min (min eta0 η1) (Real.sqrt m / 2) ^ 2
        = min (min eta0 η1) (Real.sqrt m / 2) * min (min eta0 η1) (Real.sqrt m / 2) := pow_two _
    rw [h8]
    nlinarith
  have M3 : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 →
      (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) <
        (min (min eta0 η1) (Real.sqrt m / 2)) ^ 2 →
      ∃ θ φ : ℝ, θ ∈ Set.Ioo (Real.pi / 2 - cc) (Real.pi / 2 + cc) ∧
        φ ∈ Set.Ioo (Real.pi - cc) (Real.pi + cc) ∧ x = SphereLib.Slepian.toSphere θ φ := by
    intro x hx hch
    refine hnear x hx ?_
    nlinarith
  have M4 : ∀ θ φ : ℝ, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) →
      (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ
          (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) <
        (min (min eta0 η1) (Real.sqrt m / 2)) ^ 2 →
      θ ∈ Set.Ioo (Real.pi / 2 - cc) (Real.pi / 2 + cc) ∧
        φ ∈ Set.Ioo (Real.pi - cc) (Real.pi + cc) := by
    intro θ φ hθ' hφ' hch
    by_contra hnn
    have h3 := hfar θ φ hθ' hφ' (not_and_or.1 hnn)
    nlinarith [hm]
  refine ⟨cc, min (min eta0 η1) (Real.sqrt m / 2), mkG f l cc hroot, ?_, hηe⟩
  exact ⟨hc, hc2, hη, M1, M2, M3, M4⟩


end SphereLib.Internal.Region.C2DomainCellCondition.LocalLevelSetCoordinates
