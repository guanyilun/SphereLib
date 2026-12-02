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
import SphereLib.Slepian.Internal.Reflection.Spectrum.Proof

/-! `Reflection.Spectrum`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.Reflection.Spectrum

theorem whole : ∀ (n : Type) [Fintype n] [DecidableEq n] (A B U : Matrix n n ℂ) (hA : Matrix.IsHermitian A)
  (hB : Matrix.IsHermitian B), B = U * (1 - A) * star U → U * star U = 1 → star U * U = 1 →
  ∀ ε : ℝ,
    Multiset.map (Matrix.IsHermitian.eigenvalues hB) Finset.univ.val =
      Multiset.map (fun i : n => 1 - Matrix.IsHermitian.eigenvalues hA i) Finset.univ.val ∧
    (Finset.univ.filter
        (fun i : n =>
          ε < Matrix.IsHermitian.eigenvalues hA i ∧ Matrix.IsHermitian.eigenvalues hA i < 1 - ε)).card =
      (Finset.univ.filter
          (fun i : n =>
            ε < Matrix.IsHermitian.eigenvalues hB i ∧
              Matrix.IsHermitian.eigenvalues hB i < 1 - ε)).card := SphereLib.Slepian.Internal.Reflection.Spectrum.Proof.main

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (A B U : Matrix n n ℂ) (hA : Matrix.IsHermitian A)
  (hB : Matrix.IsHermitian B), B = U * (1 - A) * star U → U * star U = 1 → star U * U = 1 →
  ∀ ε : ℝ,
    Multiset.map (Matrix.IsHermitian.eigenvalues hB) Finset.univ.val =
      Multiset.map (fun i : n => 1 - Matrix.IsHermitian.eigenvalues hA i) Finset.univ.val ∧
    (Finset.univ.filter
        (fun i : n =>
          ε < Matrix.IsHermitian.eigenvalues hA i ∧ Matrix.IsHermitian.eigenvalues hA i < 1 - ε)).card =
      (Finset.univ.filter
          (fun i : n =>
            ε < Matrix.IsHermitian.eigenvalues hB i ∧
              Matrix.IsHermitian.eigenvalues hB i < 1 - ε)).card := whole


end SphereLib.Slepian.Internal.Reflection.Spectrum
