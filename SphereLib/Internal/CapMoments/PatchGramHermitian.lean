import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks

/-! leaf PATCHHERM_whole of blueprint PATCHHERM -/

namespace SphereLib.Internal.CapMoments.PatchGramHermitian

theorem patchherm_star_integrand (c s : ℝ) (u v : ℂ) :
    star (((c : ℝ) : ℂ) * u * star v * (s : ℝ)) = ((c : ℝ) : ℂ) * v * star u * (s : ℝ) := by
  simp only [star_mul, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem patchherm_interval_star (f : ℝ → ℂ) (a b : ℝ) :
    star (∫ x in a..b, f x) = ∫ x in a..b, star (f x) :=
  (intervalIntegral.intervalIntegral_conj).symm

theorem patchherm_gram_isHermitian {ι : Type} (Y : ι → ℝ → ℝ → ℂ) (χ : ℝ → ℝ → ℝ) :
    Matrix.IsHermitian (fun a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((χ θ φ : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)) := by
  refine Matrix.IsHermitian.ext ?_
  intro a b
  calc star (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((χ θ φ : ℝ) : ℂ) * Y b θ φ * star (Y a θ φ) * (Real.sin θ : ℂ))
      = ∫ θ in (0 : ℝ)..Real.pi, star (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((χ θ φ : ℝ) : ℂ) * Y b θ φ * star (Y a θ φ) * (Real.sin θ : ℂ)) :=
        patchherm_interval_star _ _ _
    _ = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          star (((χ θ φ : ℝ) : ℂ) * Y b θ φ * star (Y a θ φ) * (Real.sin θ : ℂ)) :=
        intervalIntegral.integral_congr (fun θ _ => patchherm_interval_star _ _ _)
    _ = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((χ θ φ : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ) :=
        intervalIntegral.integral_congr (fun θ _ =>
          intervalIntegral.integral_congr (fun φ _ => patchherm_star_integrand _ _ _ _))

theorem main : ∀ (L : ℕ) (Ω : Set (ℝ × ℝ)),
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let G : Matrix ι ι ℂ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) *
        (Real.sin θ : ℂ)
  G.IsHermitian := by
  intro L Ω
  exact patchherm_gram_isHermitian _ _


end SphereLib.Internal.CapMoments.PatchGramHermitian
