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

/-! The proof of `Reflection.Spectrum`. -/

namespace SphereLib.Slepian.Internal.Reflection.Spectrum.Proof

theorem p184_charpoly_conj {n : Type} [Fintype n] [DecidableEq n]
    (U M : Matrix n n ℂ) (hU : U * star U = 1) (hU' : star U * U = 1) :
    (U * M * star U).charpoly = M.charpoly := by
  have hdet : U.det * (star U).det = 1 := by
    simpa using congrArg Matrix.det hU
  have hdetU : U.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hdet
    norm_num at hdet
  have hcomm : (U * M * star U) * U = U * M := by
    calc
      (U * M * star U) * U = U * M * (star U * U) := by simp only [mul_assoc]
      _ = U * M := by rw [hU']; simp
  exact Matrix.charpoly_eq_of_mul_eq_mul hdetU hcomm

theorem p184_charpoly_one_sub {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (1 - A).charpoly = ∏ i : n,
      (Polynomial.X - Polynomial.C (RCLike.ofReal (1 - hA.eigenvalues i))) := by
  let V := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => RCLike.ofReal (1 - hA.eigenvalues i))
  have hspec : A = (V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, V, D] using hA.spectral_theorem
  have hVU : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self V
  have hUV : star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  have hDE : (1 : Matrix n n ℂ) - D = E := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, E]
    · simp [D, E, hij]
  have hsim : (1 : Matrix n n ℂ) - A =
      (V : Matrix n n ℂ) * E * star (V : Matrix n n ℂ) := by
    rw [hspec]
    calc
      (1 : Matrix n n ℂ) - (V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) =
          ((V : Matrix n n ℂ) * 1 * star (V : Matrix n n ℂ)) -
            ((V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ)) := by
              simp [hVU]
      _ = ((V : Matrix n n ℂ) * 1 - (V : Matrix n n ℂ) * D) *
            star (V : Matrix n n ℂ) := by
              rw [← Matrix.sub_mul]
      _ = (V : Matrix n n ℂ) * (1 - D) * star (V : Matrix n n ℂ) := by
              rw [← Matrix.mul_sub]
      _ = (V : Matrix n n ℂ) * E * star (V : Matrix n n ℂ) := by rw [hDE]
  rw [hsim]
  calc
    ((V : Matrix n n ℂ) * E * star (V : Matrix n n ℂ)).charpoly = E.charpoly :=
      p184_charpoly_conj (V : Matrix n n ℂ) E hVU hUV
    _ = ∏ i : n, (Polynomial.X - Polynomial.C (RCLike.ofReal (1 - hA.eigenvalues i))) := by
      simp [E, Matrix.charpoly_diagonal]

theorem main (n : Type) [Fintype n] [DecidableEq n]
    (A B U : Matrix n n ℂ) (hA : Matrix.IsHermitian A)
    (hB : Matrix.IsHermitian B) (hBU : B = U * (1 - A) * star U)
    (hUU : U * star U = 1) (hU'U : star U * U = 1) :
    ∀ ε : ℝ,
      Multiset.map (Matrix.IsHermitian.eigenvalues hB) Finset.univ.val =
        Multiset.map (fun i : n => 1 - Matrix.IsHermitian.eigenvalues hA i) Finset.univ.val ∧
      (Finset.univ.filter
          (fun i : n => ε < Matrix.IsHermitian.eigenvalues hA i ∧
            Matrix.IsHermitian.eigenvalues hA i < 1 - ε)).card =
        (Finset.univ.filter
          (fun i : n => ε < Matrix.IsHermitian.eigenvalues hB i ∧
            Matrix.IsHermitian.eigenvalues hB i < 1 - ε)).card := by
  intro ε
  have hcharB : B.charpoly = ∏ i : n,
      (Polynomial.X - Polynomial.C (RCLike.ofReal (1 - hA.eigenvalues i))) := by
    calc
      B.charpoly = (U * (1 - A) * star U).charpoly := by rw [hBU]
      _ = (1 - A).charpoly := p184_charpoly_conj U (1 - A) hUU hU'U
      _ = _ := p184_charpoly_one_sub A hA
  have hprodne : (∏ i : n,
      (Polynomial.X - Polynomial.C (RCLike.ofReal (1 - hA.eigenvalues i) : ℂ) : Polynomial ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact Polynomial.X_sub_C_ne_zero _
  let rootsB : n → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  let rootsA : n → ℂ := fun i => RCLike.ofReal (1 - hA.eigenvalues i)
  have hmapC : Multiset.map rootsB Finset.univ.val =
      Multiset.map rootsA Finset.univ.val := by
    calc
      Multiset.map rootsB Finset.univ.val = B.charpoly.roots := by
        simpa only [rootsB, Function.comp_apply] using hB.roots_charpoly_eq_eigenvalues.symm
      _ = (∏ i : n,
          (Polynomial.X - Polynomial.C (RCLike.ofReal (1 - hA.eigenvalues i)) : Polynomial ℂ)).roots := by
            rw [hcharB]
      _ = Multiset.map rootsA Finset.univ.val := by
            rw [Polynomial.roots_prod (R := ℂ) (fun i : n =>
              (Polynomial.X - Polynomial.C
                (RCLike.ofReal (1 - hA.eigenvalues i) : ℂ) : Polynomial ℂ))
              Finset.univ hprodne]
            simp only [← Polynomial.C_1, ← Polynomial.C_sub,
              Polynomial.roots_X_sub_C, Multiset.bind_singleton]
            simp [rootsA]
  have hspec :
      Multiset.map (fun i : n => hB.eigenvalues i) Finset.univ.val =
        Multiset.map (fun i : n => 1 - hA.eigenvalues i) Finset.univ.val := by
    have h := congrArg (Multiset.map Complex.re) hmapC
    simpa [rootsB, rootsA, Multiset.map_map] using h
  have hreflect (x : ℝ) :
      (ε < 1 - x ∧ 1 - x < 1 - ε) ↔ (ε < x ∧ x < 1 - ε) := by
    constructor <;> intro hx <;> constructor <;> linarith
  have hcounts := congrArg
      (Multiset.countP (fun x : ℝ => ε < x ∧ x < 1 - ε)) hspec
  have hcounts' :
      (Finset.univ.filter (fun i : n => ε < hB.eigenvalues i ∧
        hB.eigenvalues i < 1 - ε)).card =
      (Finset.univ.filter (fun i : n => ε < hA.eigenvalues i ∧
        hA.eigenvalues i < 1 - ε)).card := by
    simpa only [Multiset.countP_map, Finset.card_def, Finset.filter_val, hreflect] using hcounts
  exact ⟨hspec, hcounts'.symm⟩


end SphereLib.Slepian.Internal.Reflection.Spectrum.Proof
