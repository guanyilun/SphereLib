import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SphereOperator.Proof
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.BandCoefs
import SphereLib.Slepian.Internal.TotalVariance.CosParseval
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity

/-! The proof of `Slepian.CapVariance` (goal CAPVAR of the Lean service). -/

namespace SphereLib.Slepian.Internal.CapVariance.Proof

noncomputable def capvarY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def capvarG (Θ : ℝ) (L : ℕ) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
      (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..Θ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    capvarY L a θ φ * star (capvarY L b θ φ) * (Real.sin θ : ℂ)

theorem capvar_trace_submatrix {n m : Type} [Fintype n] [Fintype m] {R : Type} [AddCommMonoid R]
    (X : Matrix m m R) (e : n ≃ m) : Matrix.trace (X.submatrix e e) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun j => X j j)

theorem capvar_submatrix_sub {n m : Type} {R : Type} [AddCommGroup R]
    (X Y : Matrix m m R) (e : n ≃ m) :
    X.submatrix e e - Y.submatrix e e = (X - Y).submatrix e e := rfl

theorem capvar_sum_Icc1 (L : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 L, f m) = ∑ m ∈ Finset.range L, f (m + 1) := by
  refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range]
    simp only [Finset.mem_Icc] at ha
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro a ha
    congr 1
    simp only [Finset.mem_Icc] at ha
    omega

theorem capvar_sum_fin_succ (L : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin L, f (i.val + 1)) = ∑ m ∈ Finset.Icc 1 L, f m :=
  (Fin.sum_univ_eq_sum_range (fun m : ℕ => f (m + 1)) L).trans (capvar_sum_Icc1 L f).symm

theorem capvar_blockvar_split (Θ : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1) ⊕ Fin L,
      SphereLib.Slepian.blockVariance Θ L
        (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L k)) =
      SphereLib.Slepian.totalVariance Θ L := by
  have hsplit : (∑ k : Fin (L + 1) ⊕ Fin L,
      SphereLib.Slepian.blockVariance Θ L
        (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L k)) =
      (∑ m : Fin (L + 1), SphereLib.Slepian.blockVariance Θ L m) +
        (∑ m : Fin L, SphereLib.Slepian.blockVariance Θ L (m.val + 1)) := by
    rw [Fintype.sum_sum_type]
    congr 1
  rw [hsplit]
  have h1 : (∑ m : Fin (L + 1), SphereLib.Slepian.blockVariance Θ L m) =
      SphereLib.Slepian.blockVariance Θ L 0 +
        ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockVariance Θ L m := by
    rw [Fin.sum_univ_succ]
    congr 1
    exact capvar_sum_fin_succ L (fun m => SphereLib.Slepian.blockVariance Θ L m)
  have h2 : (∑ m : Fin L, SphereLib.Slepian.blockVariance Θ L (m.val + 1)) =
      ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockVariance Θ L m :=
    capvar_sum_fin_succ L (fun m => SphereLib.Slepian.blockVariance Θ L m)
  rw [h1, h2]
  simp only [SphereLib.Slepian.totalVariance]
  ring

theorem capvar_trace (Θ : ℝ) (L : ℕ) :
    (capvarG Θ L - capvarG Θ L * capvarG Θ L).trace.re
      = SphereLib.Slepian.totalVariance Θ L := by
  have hg : capvarG Θ L = SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ := rfl
  rw [hg, SphereLib.Slepian.Internal.SphereOperator.Proof.sph_block_form L Θ]
  rw [Matrix.submatrix_mul_equiv, capvar_submatrix_sub, capvar_trace_submatrix]
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
  rw [Matrix.trace_blockDiagonal']
  have hre : (∑ q : Fin (L + 1) ⊕ Fin L,
      Matrix.trace (SphereLib.Slepian.capBlock Θ L
          (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) -
        SphereLib.Slepian.capBlock Θ L
            (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) *
          SphereLib.Slepian.capBlock Θ L
            (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q))).re =
      ∑ q : Fin (L + 1) ⊕ Fin L,
        (Matrix.trace (SphereLib.Slepian.capBlock Θ L
            (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) -
          SphereLib.Slepian.capBlock Θ L
              (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) *
            SphereLib.Slepian.capBlock Θ L
              (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q))).re :=
    map_sum Complex.reCLM (fun q : Fin (L + 1) ⊕ Fin L =>
      Matrix.trace (SphereLib.Slepian.capBlock Θ L
          (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) -
        SphereLib.Slepian.capBlock Θ L
            (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) *
          SphereLib.Slepian.capBlock Θ L
            (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q))) Finset.univ
  exact hre.trans (capvar_blockvar_split Θ L)

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
  let V : ℕ → ℝ := fun L =>
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Matrix ι ι ℂ := fun a b =>
      ∫ θ in (0 : ℝ)..Θ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    (G - G * G).trace.re
  Filter.Tendsto (fun L : ℕ => V L / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2)) := by
  intro Θ hΘ hΘ'
  exact (show Filter.Tendsto
      (fun L : ℕ => (capvarG Θ L - capvarG Θ L * capvarG Θ L).trace.re / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2)) from
    Filter.Tendsto.congr
      (fun L : ℕ =>
        (congrArg (fun x : ℝ => x / (L * Real.log L)) (capvar_trace Θ L)).symm)
      (SphereLib.Slepian.totalVarianceLaw Θ hΘ hΘ'))


end SphereLib.Slepian.Internal.CapVariance.Proof
