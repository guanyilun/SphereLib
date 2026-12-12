import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SouthernCapReflectionIdentity
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SmallPolarCapMomentBound
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.PolarCapFirstMomentBound
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.CapFirstMomentBound
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! node CAPSLAW3 assembled -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw

theorem cs_compl : ∀ (L n : ℕ) (Ω : Set (ℝ × ℝ)), MeasurableSet Ω → csT L n Ωᶜ = csT L n Ω := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.ComplementMomentIdentity.main

theorem cs_south : ∀ (L n : ℕ) (Θ : ℝ), 0 < Θ → Θ < Real.pi → 1 ≤ n →
    csT L n {p | Θ < p.1} = csT L n {p | p.1 ≤ Real.pi - Θ} := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SouthernCapReflectionIdentity.main

theorem cs_polar_small : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SmallPolarCapMomentBound.main

theorem cs_polar_T1 : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.PolarCapFirstMomentBound.main

theorem cs_cap_T1 : ∀ (c : ℝ × ℝ) (Θ : ℝ), 0 < Θ → Θ < Real.pi →
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → csT L 1 (csCap c Θ) ≤ C * (L * Real.log L) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.CapFirstMomentBound.main

theorem cs_union_T1 : ∀ (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ), 0 < δ → δ < Real.pi →
    (∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
    (∀ i j, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ) →
    ∀ S : Finset (Fin m), ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i)) ≤ C * (L * Real.log L) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.main

theorem cs_step : ∀ (n : ℕ) (X Y Z a b t : ℕ → ℝ) (c C : ℝ),
    (∀ L : ℕ, 2 ≤ L → |X L - Y L - Z L| ≤ 4 ^ n * (t L + Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)))) →
    (∀ L : ℕ, 2 ≤ L → 0 ≤ t L ∧ t L ≤ c * L) →
    (∀ L : ℕ, 2 ≤ L → a L ≤ C * (L * Real.log L) ∧ b L ≤ C * (L * Real.log L)) →
    Filter.Tendsto (fun L : ℕ => (X L - Y L - Z L) / (L * Real.log L)) Filter.atTop (nhds 0) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.UnionMomentErrorEstimate.main

theorem cs_finset_law : ∀ (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ) (n : ℕ), 0 < δ → δ < Real.pi →
    1 ≤ n → (∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
    (∀ i j, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ) →
    ∀ S : Finset (Fin m),
      Filter.Tendsto (fun L : ℕ => (csT L n (⋃ i ∈ S, csCap (c i) (Θ i)) -
          ∑ i ∈ S, csT L n {p | p.1 ≤ Θ i}) / (L * Real.log L)) Filter.atTop (nhds 0) := SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw.main

theorem main :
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
        Filter.atTop (nhds 0) := by
  intro m c Θ δ n hδ hδπ hn hΘ cd cap hsep T
  have h := cs_finset_law m c Θ δ n hδ hδπ hn hΘ hsep Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true] at h
  exact h


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw
