import Mathlib
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw

/-!
# Separated caps add

For finitely many spherical caps at pairwise angular distance at least `δ` (`0 < δ < π`), every boundary moment
`tr((G - G²)ⁿ)` of the union's concentration operator `G` is the sum of the caps' own moments up to `o(L log L)`.  Each cap
is compared with the polar cap of the same radius.  So the plunge count of the union is the sum of the caps' counts at
the `L log L` scale.  The proof bounds the cross terms between separated caps by `O(L log L)`-small first moments and
inducts on the number of caps.
-/

namespace SphereLib.Slepian

/-- **Moments of separated caps add**: for caps with centres `c i` and radii `Θ i` at pairwise distance at least
`δ < π`, the `n`-th boundary moment of their union minus the sum of the polar caps' moments is `o(L log L)`. -/
theorem separatedCaps_moment_add :
  ∀ (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ) (n : ℕ), 0 < δ → δ < Real.pi → 1 ≤ n →
    (∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
    let cd : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q =>
      Real.sin p.1 * Real.sin q.1 * Real.cos (p.2 - q.2) + Real.cos p.1 * Real.cos q.1
    let cap : Fin m → Set (ℝ × ℝ) := fun i => {p | Real.cos (Θ i) ≤ cd p (c i)}
    (∀ i j, i ≠ j → ∀ p ∈ cap i, ∀ q ∈ cap j, cd p q ≤ Real.cos δ) →
    let T : ℕ → ℕ → Set (ℝ × ℝ) → ℝ := fun L n Ω =>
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
    Filter.Tendsto
      (fun L : ℕ => (T L n (⋃ i, cap i) - ∑ i, T L n {p | p.1 ≤ Θ i}) / (L * Real.log L))
      Filter.atTop (nhds 0) :=
  SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.main

end SphereLib.Slepian
