import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity.ComplementaryEigenvalueReflection

/-! node P184 assembled -/

namespace SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity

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
              Matrix.IsHermitian.eigenvalues hB i < 1 - ε)).card := SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity.ComplementaryEigenvalueReflection.main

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


end SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity
