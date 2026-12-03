import Mathlib
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.AdditionTheorem.Proof
import SphereLib.Slepian.Internal.KernelMoment.Proof
import SphereLib.Slepian.Internal.VarianceAsCrossing.Proof
import SphereLib.Slepian.Internal.CapVariance.Proof
import SphereLib.Slepian.Internal.GeneralVariance.Proof

/-!
# The variance of the concentration operator on a general region

The plunge law of `SphereLib.Slepian.PlungeLaw` counts eigenvalues for a polar cap.  This file takes the first step
towards other regions: the variance `tr(G - G²)`, which bounds the plunge count (`VarianceCount`), written as a
crossing integral of the squared projection kernel, its law for caps over the full harmonic basis, and its law for any
region whose crossing functional is comparable with a cap's.  The harmonics `Y_{lm}` and the Gram matrix `G` over a
region are written out in each statement, in the conventions of `SphereOperator`.
-/

namespace SphereLib.Slepian

/-- The addition theorem for the harmonics `Y_{lm}` of `SphereOperator`: the band-limited projection kernel `Σ_{l ≤ L, m} Y_{lm}(x) conj Y_{lm}(y)` is the zonal sum `Σ_l (2l+1)/(4π) P_l(x·y)`. -/
theorem addition_theorem : ∀ (L : ℕ) (θ φ θ' φ' : ℝ), 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  (∑ a, Y a θ φ * star (Y a θ' φ')) =
    ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (SphereLib.Slepian.legendrePoly l).eval
          (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) :=
  SphereLib.Slepian.Internal.AdditionTheorem.Proof.main

/-- The first moment of the squared zonal kernel: `∫_{-1}^{1} K_L(t)² (1 - t) dt = (L+1)/(8π²)`, where `K_L(t) = Σ_{l ≤ L} (2l+1)/(4π) P_l(t)`. -/
theorem kernel_moment : ∀ L : ℕ,
  ∫ t in (-1 : ℝ)..1,
      (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval t) ^ 2
        * (1 - t) =
    ((L : ℝ) + 1) / (8 * Real.pi ^ 2) :=
  SphereLib.Slepian.Internal.KernelMoment.Proof.main

/-- For a measurable set `Ω` of the sphere (in coordinates `(θ, φ)`), the variance `tr(G - G²)` of its band-limited concentration operator is the crossing integral `∫_Ω ∫_{Ωᶜ} |K(x, y)|² dx dy`. -/
theorem variance_eq_crossing : ∀ (L : ℕ) (Ω : Set (ℝ × ℝ)), MeasurableSet Ω →
  let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
  let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let χ : ℝ → ℝ → ℝ := fun θ φ => Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)
  let G : Matrix ι ι ℂ := fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (χ θ φ : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
  (G - G * G).trace =
    ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          χ θ φ * (1 - χ θ' φ') * ‖∑ a, Y a θ φ * star (Y a θ' φ')‖ ^ 2 * Real.sin θ * Real.sin θ' : ℝ) : ℂ) :=
  SphereLib.Slepian.Internal.VarianceAsCrossing.Proof.main

/-- The variance of the concentration operator of a polar cap of radius `0 < Θ ≤ π/2` over the full harmonic basis: `tr(G - G²) / (L log L) → sin Θ / π²`. -/
theorem cap_variance_law : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  let V : ℕ → ℝ := fun L =>
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Matrix ι ι ℂ := fun a b =>
      ∫ θ in (0 : ℝ)..Θ, ∫ φ in (0 : ℝ)..(2 * Real.pi), Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    (G - G * G).trace.re
  Filter.Tendsto (fun L : ℕ => V L / (L * Real.log L)) Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2)) :=
  SphereLib.Slepian.Internal.CapVariance.Proof.main

/-- The variance law for a general region `Ω`, from a comparison of crossing functionals with a cap: if for every continuous `g ≥ 0` the crossing functional `∫_Ω ∫_{Ωᶜ} g(x·y)` differs from `c` times the cap's by at most `M ∫ g(t)(1 - t) dt`, then `tr(G - G²) / (L log L) → c sin Θ / π²`.  For a smooth region one expects `c` to be the ratio of boundary lengths, `|∂Ω| / (2π sin Θ)`; that comparison is not proved here. -/
theorem general_variance_law : ∀ (Ω : Set (ℝ × ℝ)), MeasurableSet Ω → ∀ (Θ c M : ℝ), 0 < Θ → Θ ≤ Real.pi / 2 →
  let χ : Set (ℝ × ℝ) → ℝ → ℝ → ℝ := fun S θ φ => S.indicator (fun _ => (1 : ℝ)) (θ, φ)
  let cosDist : ℝ → ℝ → ℝ → ℝ → ℝ := fun θ φ θ' φ' =>
    Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')
  let crossing : Set (ℝ × ℝ) → (ℝ → ℝ) → ℝ := fun S g =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        χ S θ φ * (1 - χ S θ' φ') * g (cosDist θ φ θ' φ') * Real.sin θ * Real.sin θ'
  let cap : Set (ℝ × ℝ) := {p | p.1 ≤ Θ}
  (∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      |crossing Ω g - c * crossing cap g| ≤ M * ∫ t in (-1 : ℝ)..1, g t * (1 - t)) →
  let V : ℕ → ℝ := fun L =>
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Matrix ι ι ℂ := fun a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (χ Ω θ φ : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    (G - G * G).trace.re
  Filter.Tendsto (fun L : ℕ => V L / (L * Real.log L)) Filter.atTop (nhds (c * Real.sin Θ / Real.pi ^ 2)) :=
  SphereLib.Slepian.Internal.GeneralVariance.Proof.main

end SphereLib.Slepian
