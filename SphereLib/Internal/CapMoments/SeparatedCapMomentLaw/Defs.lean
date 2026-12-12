import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
open Matrix

/-! definitions of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

noncomputable def csCd (p q : ℝ × ℝ) : ℝ :=
  Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1

noncomputable def csT (L n : ℕ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let G : Matrix ι ι ℂ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
  ((G - G * G) ^ n).trace.re

def csCap (c : ℝ × ℝ) (Θ : ℝ) : Set (ℝ × ℝ) := {p | Real.cos Θ ≤ csCd p c}


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
