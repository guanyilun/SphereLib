import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral
open Matrix

/-! leaf POLARANY_whole of blueprint POLARANY -/

namespace SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula

-- POLARANY_whole: polar coordinates about an arbitrary point x = toSphere θ₀ φ₀.
-- Route: the frame (e₁, e₂, x) with e₁ × e₂ = x is a rotation matrix V; then
-- V *ᵥ toSphere d a = cos d • x + sin d • (cos a • e₁ + sin a • e₂), and the
-- rotation invariance of the chart integral (SphereLib SPHROT) finishes.

noncomputable def polarCols (θ₀ φ₀ : ℝ) : Fin 3 → (Fin 3 → ℝ) :=
  ![![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀],
    ![-Real.sin φ₀, Real.cos φ₀, 0],
    SphereLib.Slepian.toSphere θ₀ φ₀]

noncomputable def polarMat (θ₀ φ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => polarCols θ₀ φ₀ j i

lemma polar_trig (θ₀ φ₀ : ℝ) :
    Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 ∧ Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 :=
  ⟨Real.cos_sq_add_sin_sq θ₀, Real.cos_sq_add_sin_sq φ₀⟩

lemma polarMat_mulVec (θ₀ φ₀ d a : ℝ) :
    polarMat θ₀ φ₀ *ᵥ SphereLib.Slepian.toSphere d a =
      Real.cos d • SphereLib.Slepian.toSphere θ₀ φ₀
        + Real.sin d • (Real.cos a • ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀]
            + Real.sin a • ![-Real.sin φ₀, Real.cos φ₀, 0]) := by
  apply funext
  intro i
  fin_cases i <;>
    simp [Matrix.mulVec_apply, polarMat, polarCols, SphereLib.Slepian.toSphere,
      Pi.add_apply, smul_eq_mul] <;> ring

lemma polarMat_orth (θ₀ φ₀ : ℝ) : (polarMat θ₀ φ₀) ᵀ * polarMat θ₀ φ₀ = 1 := by
  obtain ⟨hθ, hφ⟩ := polar_trig θ₀ φ₀
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, polarMat,
    polarCols, SphereLib.Slepian.toSphere, Matrix.of_apply]
  all_goals simp [Fin.sum_univ_succ]
  · linear_combination (Real.cos θ₀) ^ 2 * hφ + hθ
  · ring
  · linear_combination (Real.sin θ₀ * Real.cos θ₀) * hφ
  · ring
  · linear_combination hφ
  · ring
  · linear_combination (Real.sin θ₀ * Real.cos θ₀) * hφ
  · ring
  · linear_combination (Real.sin θ₀) ^ 2 * hφ + hθ

lemma polarMat_det (θ₀ φ₀ : ℝ) : (polarMat θ₀ φ₀).det = 1 := by
  obtain ⟨hθ, hφ⟩ := polar_trig θ₀ φ₀
  simp only [Matrix.det_fin_three, polarMat, polarCols, SphereLib.Slepian.toSphere]
  simp only [Matrix.of_apply]
  simp
  linear_combination (Real.cos θ₀ ^ 2) * hφ + (Real.sin θ₀ ^ 2) * hφ + hθ

lemma polarMat_SO (θ₀ φ₀ : ℝ) : polarMat θ₀ φ₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact polarMat_orth θ₀ φ₀
  · exact polarMat_det θ₀ φ₀

theorem main : ∀ (θ₀ φ₀ : ℝ) (G : (Fin 3 → ℝ) → ℝ), Measurable G → (∃ B, ∀ x, |G x| ≤ B) →
  let x : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ₀ φ₀
  let e₁ : Fin 3 → ℝ := ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀]
  let e₂ : Fin 3 → ℝ := ![-Real.sin φ₀, Real.cos φ₀, 0]
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (SphereLib.Slepian.toSphere θ φ) * Real.sin θ =
    ∫ d in (0 : ℝ)..Real.pi, ∫ a in (0 : ℝ)..(2 * Real.pi),
      G (Real.cos d • x + Real.sin d • (Real.cos a • e₁ + Real.sin a • e₂)) * Real.sin d := by
  intro θ₀ φ₀ G hGm hGb x e₁ e₂
  have hvec : ∀ d a : ℝ,
      polarMat θ₀ φ₀ *ᵥ SphereLib.Slepian.toSphere d a
        = Real.cos d • x + Real.sin d • (Real.cos a • e₁ + Real.sin a • e₂) := by
    intro d a
    exact polarMat_mulVec θ₀ φ₀ d a
  have hkey := SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.whole (polarMat θ₀ φ₀) G
    (polarMat_SO θ₀ φ₀) hGm hGb
  have hR : (∫ d in (0 : ℝ)..Real.pi, ∫ a in (0 : ℝ)..(2 * Real.pi),
        G (Real.cos d • x + Real.sin d • (Real.cos a • e₁ + Real.sin a • e₂)) * Real.sin d) =
      (∫ d in (0 : ℝ)..Real.pi, ∫ a in (0 : ℝ)..(2 * Real.pi),
        G (polarMat θ₀ φ₀ *ᵥ SphereLib.Slepian.toSphere d a) * Real.sin d) := by
    refine intervalIntegral.integral_congr (fun d _ => ?_)
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    exact congrArg (fun z => G z * Real.sin d) (hvec d a).symm
  exact hkey.symm.trans hR.symm


end SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula
