import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof

/-! `CarlemanMoments.AffineSlices`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices

theorem whole : ∀ (n : ℕ) (hn : 2 ≤ n) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
  (F : (Fin (n - 1) → ℝ) → ℝ), Continuous F →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      F (fun i : Fin (n - 1) =>
        x ⟨i.val, by omega⟩ - x ⟨n - 1, by omega⟩)) =
    ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof.main

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
  (F : (Fin (n - 1) → ℝ) → ℝ), Continuous F →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      F (fun i : Fin (n - 1) =>
        x ⟨i.val, by omega⟩ - x ⟨n - 1, by omega⟩)) =
    ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := whole


end SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices
