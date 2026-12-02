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
import SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula.Proof

/-! `CarlemanMoments.SliceFormula`: the statement, from its proof. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula

theorem whole : ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (K : ℝ → ℝ), Continuous K →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, K (x i - x (finRotate n i))) =
    ∫ z : Fin (n - 1) → ℝ,
      max 0 (ℓ - span z) *
        ∏ i : Fin n,
          K (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0))) := SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula.Proof.main

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (K : ℝ → ℝ), Continuous K →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, K (x i - x (finRotate n i))) =
    ∫ z : Fin (n - 1) → ℝ,
      max 0 (ℓ - span z) *
        ∏ i : Fin n,
          K (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0))) := whole


end SphereLib.Analysis.Internal.CarlemanMoments.SliceFormula
