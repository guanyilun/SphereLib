import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
import SphereLib.Internal.Service.lean_service.C2CROSS2
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens

-- C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens
-- prSg f (toSphere θ (g θ)) * sin θ / deriv (fun ψ => lzF f θ ψ) (g θ)
--     = sqrt (1 + sin θ ^ 2 * deriv g θ ^ 2)
-- Strategy: c2p_parseval expresses prSg^2 in the tangent frame; chain rule identifies the two
-- frame components with the partial derivatives of ψ ↦ lzF f θ ψ and t ↦ lzF f t (g θ);
-- lzBox gives g' = -F_θ/F_φ and F_φ > 0; the rest is algebra.

/-- Parseval for the tangential gradient: `prSg` at `toSphere θ φ` is the sqrt of the sum of
squares of the frame components. -/
theorem zd_sg (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) :
    SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere θ φ)
      = Real.sqrt ((fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
          ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) ^ 2
        + (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0]) ^ 2) := by
  unfold SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg
  exact congrArg Real.sqrt
    (SphereLib.Internal.Service.lean_service.C2CROSS2.c2p_parseval
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)) θ φ)

/-- Chain rule in `φ`: `∂_φ lzF` is the gradient against `∂_φ toSphere`. -/
theorem zd_phi (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    deriv (fun ψ =>
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
          f θ ψ) φ
      = fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
          ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0] := by
  have hd : DifferentiableAt ℝ f (SphereLib.Slepian.toSphere θ φ) :=
    (hf.differentiable (by norm_num)).differentiableAt
  have hcurve : HasDerivAt (fun ψ => SphereLib.Slepian.toSphere θ ψ)
      ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0] φ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    · exact (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
    · exact hasDerivAt_const φ (Real.cos θ)
  have h : HasDerivAt
      (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
        f θ ψ)
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
        ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0]) φ := by
    change HasDerivAt (fun ψ => f (SphereLib.Slepian.toSphere θ ψ)) _ φ
    exact hd.hasFDerivAt.comp_hasDerivAt φ hcurve
  exact h.deriv

/-- Chain rule in `θ`: `∂_θ lzF` is the gradient against `∂_θ toSphere`. -/
theorem zd_th (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    deriv (fun t =>
        SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
          f t φ) θ
      = fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
          ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := by
  have hd : DifferentiableAt ℝ f (SphereLib.Slepian.toSphere θ φ) :=
    (hf.differentiable (by norm_num)).differentiableAt
  have hcurve : HasDerivAt (fun t => SphereLib.Slepian.toSphere t φ)
      ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
    · exact Real.hasDerivAt_cos θ
  have h : HasDerivAt
      (fun t => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
        f t φ)
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
        ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]) θ := by
    change HasDerivAt (fun t => f (SphereLib.Slepian.toSphere t φ)) _ θ
    exact hd.hasFDerivAt.comp_hasDerivAt θ hcurve
  exact h.deriv

/-- The `∂_φ toSphere` direction is `sin θ` times the second frame vector. -/
theorem zd_phi_frame (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) :
    fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)
        ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0]
      = Real.sin θ * fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) ![-Real.sin φ, Real.cos φ, 0] := by
  rw [SphereLib.Internal.Service.lean_service.C2CROSS2.lin_apply3
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ))
      ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0],
    SphereLib.Internal.Service.lean_service.C2CROSS2.lin_apply3
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)) ![-Real.sin φ, Real.cos φ, 0]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Pointwise algebra: `√(q² + r²) s / (s r) = √(1 + s² (−q/(s r))²)` for `s, r > 0`. -/
theorem zd_alg (q r s : ℝ) (hs : 0 < s) (hr : 0 < r) :
    Real.sqrt (q ^ 2 + r ^ 2) * s / (s * r) =
      Real.sqrt (1 + s ^ 2 * (-q / (s * r)) ^ 2) := by
  have hsn : s ≠ 0 := ne_of_gt hs
  have hrn : r ≠ 0 := ne_of_gt hr
  have hL : Real.sqrt (q ^ 2 + r ^ 2) * s / (s * r) = Real.sqrt (q ^ 2 + r ^ 2) / r := by
    field_simp [hsn, hrn] <;> ring
  have hR : 1 + s ^ 2 * (-q / (s * r)) ^ 2 = (q ^ 2 + r ^ 2) / r ^ 2 := by
    field_simp [hsn, hrn] <;> ring
  rw [hL, hR, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]

theorem main : ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l c η : ℝ) (g : ℝ → ℝ), SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs.prHyp f A B l → SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzBox f l c η g →
∀ θ ∈ Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c),
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f (SphereLib.Slepian.toSphere θ (g θ)) * Real.sin θ / deriv (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF f θ ψ) (g θ) =
    Real.sqrt (1 + Real.sin θ ^ 2 * deriv g θ ^ 2) := by
  intro f A B l c η g hpr hbox θ hθ
  have h2 : ContDiff ℝ 2 f := hpr.1
  have hl : 0 < l := hpr.2.1
  have hmono := hbox.2.2.2.1
  have hgraph := hbox.2.2.2.2.1 θ hθ
  have hgI : g θ ∈ Set.Ioo (Real.pi - c) (Real.pi + c) := hgraph.1
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_gt_three, hbox.2.1, hθ.1])
      (by linarith [Real.pi_gt_three, hbox.2.1, hθ.2])
  have hFpos : 0 < deriv
      (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
        f θ ψ) (g θ) := by
    have h := hmono θ (g θ) hθ (Set.Ioo_subset_Icc_self hgI)
    linarith [hl]
  have hphi : deriv
        (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
          f θ ψ) (g θ)
      = Real.sin θ * fderiv ℝ f (SphereLib.Slepian.toSphere θ (g θ))
          ![-Real.sin (g θ), Real.cos (g θ), 0] := by
    rw [zd_phi f h2 θ (g θ), zd_phi_frame f θ (g θ)]
  have hth : deriv
        (fun t => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
          f t (g θ)) θ
      = fderiv ℝ f (SphereLib.Slepian.toSphere θ (g θ))
          ![Real.cos θ * Real.cos (g θ), Real.cos θ * Real.sin (g θ), -Real.sin θ] :=
    zd_th f h2 θ (g θ)
  have hgderiv : deriv g θ
      = -(deriv (fun t => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
            f t (g θ)) θ)
          / deriv (fun ψ => SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs.lzF
            f θ ψ) (g θ) :=
    hgraph.2.2.deriv
  have hsg : SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs.prSg f
        (SphereLib.Slepian.toSphere θ (g θ))
      = Real.sqrt ((fderiv ℝ f (SphereLib.Slepian.toSphere θ (g θ))
          ![Real.cos θ * Real.cos (g θ), Real.cos θ * Real.sin (g θ), -Real.sin θ]) ^ 2
        + (fderiv ℝ f (SphereLib.Slepian.toSphere θ (g θ)) ![-Real.sin (g θ), Real.cos (g θ), 0]) ^ 2) :=
    zd_sg f θ (g θ)
  have hrpos : 0 < fderiv ℝ f (SphereLib.Slepian.toSphere θ (g θ))
      ![-Real.sin (g θ), Real.cos (g θ), 0] :=
    pos_of_mul_pos_right (hFpos.trans_le (le_of_eq hphi)) (le_of_lt hsin)
  rw [hgderiv, hth, hphi, hsg]
  exact zd_alg _ _ _ hsin hrpos


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz_zdens
