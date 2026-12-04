import Mathlib
import SphereLib.Slepian.SphereOperator

/-!
# Regions, degree multipliers and dyadic shells

Definitions for the plunge law on a general region of the sphere.  A region is a set `Ω` of coordinates `(θ, φ)`.  Its
concentration operator on the harmonics of degree at most `L` is the Gram matrix `regionGram Ω L`, and its spectral
moments are `regionMoment Ω L n = tr((G - G²)^n)`.  A degree multiplier is diagonal in the harmonic basis with entry
`f l` at degree `l`.  The dyadic shells split the degrees `0..L` by their depth `v = L + 1 - l` below the band edge:
shell `j` lives where `v` is between `2^(j-1)` and `2^(j+1)`, with a smooth step between neighbours, and the shells sum
to one.  `crossingBound Ω P` is the geometric hypothesis that pairs of points on opposite sides of the boundary at
distance `d` have measure at most `4 P d` per unit `d`, tested against radial functions.
-/

namespace SphereLib.Slepian

/-- The Gram matrix of the harmonics of degree at most `L` over the region `Ω` (coordinates `(θ, φ)`, area element
`sin θ dθ dφ`). -/
noncomputable def regionGram (Ω : Set (ℝ × ℝ)) (L : ℕ) : Matrix (HarmonicIndex L) (HarmonicIndex L) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) * sphericalHarmonic a θ φ * star (sphericalHarmonic b θ φ) *
      (Real.sin θ : ℂ)

/-- The `n`-th symmetric spectral moment `tr((G - G²)^n)` of the region's concentration operator. -/
noncomputable def regionMoment (Ω : Set (ℝ × ℝ)) (L n : ℕ) : ℝ :=
  ((regionGram Ω L - regionGram Ω L * regionGram Ω L) ^ n).trace.re

/-- The multiplier with value `f l` on the harmonics of degree `l`. -/
noncomputable def degreeMultiplier (L : ℕ) (f : ℕ → ℝ) : Matrix (HarmonicIndex L) (HarmonicIndex L) ℂ :=
  Matrix.diagonal fun a => ((f (a.1 : ℕ) : ℝ) : ℂ)

/-- The number of dyadic shells for band limit `L`: `J = 1 + ⌊log₂ (L + 1)⌋`. -/
noncomputable def shellCount (L : ℕ) : ℕ := 1 + Nat.log 2 (L + 1)

/-- The weight of degree `l` in shell `j` (`0 ≤ j < J`).  With `v = L + 1 - l` and `W = 2^j`, an interior shell is
`h(1 + log₂(v/W)) - h(log₂(v/W))` for the smooth step `h = Real.smoothTransition`; the last shell keeps everything
deeper, `h(1 + log₂(v/W))`.  Degrees above `L` get weight zero. -/
noncomputable def shellWeight (L j l : ℕ) : ℝ :=
  if L < l then 0 else
    let v : ℝ := (L : ℝ) + 1 - l
    let x : ℝ := Real.logb 2 (v / 2 ^ j)
    if j + 1 = shellCount L then Real.smoothTransition (1 + x)
    else if shellCount L ≤ j then 0
    else Real.smoothTransition (1 + x) - Real.smoothTransition x

/-- The geodesic distance between the points with coordinates `(θ, φ)` and `(θ', φ')`. -/
noncomputable def sphereDist (θ φ θ' φ' : ℝ) : ℝ :=
  Real.arccos (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))

/-- The crossing hypothesis G1 with perimeter constant `P`: for every bounded measurable `g ≥ 0` on `[0, π]`, the
ordered pairs `(x, y) ∈ Ω × Ωᶜ` weighted by `g(d(x, y))` have total measure at most `4 P ∫₀^π g(u) u sin u du`. -/
def crossingBound (Ω : Set (ℝ × ℝ)) (P : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          g (sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      4 * P * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u

end SphereLib.Slepian
