import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.CAPTOTMOM_whole
open Matrix

/-! leaf CAPREGMOM_whole of blueprint CAPREGMOM -/

namespace SphereLib.Internal.Service.lean_service.CAPREGMOM_whole

theorem capreg_submatrix_pow {s t : Type} [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (A : Matrix t t ℂ) (e : s ≃ t) (k : ℕ) :
    (Matrix.submatrix A e e) ^ k = Matrix.submatrix (A ^ k) e e := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero]
      exact (Matrix.submatrix_one_equiv e).symm
  | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      exact Matrix.submatrix_mul_equiv (A ^ k) A e e e

theorem capreg_sub_matrix_trace {s t : Type} [Fintype s] [Fintype t] [DecidableEq s] [DecidableEq t]
    (D : Matrix t t ℂ) (e : s ≃ t) (k : ℕ) :
    ((Matrix.submatrix D e e - Matrix.submatrix D e e * Matrix.submatrix D e e) ^ k).trace.re
      = ((D - D * D) ^ k).trace.re := by
  have h1 : Matrix.submatrix D e e * Matrix.submatrix D e e = Matrix.submatrix (D * D) e e :=
    Matrix.submatrix_mul_equiv D D e e e
  have h2 : Matrix.submatrix D e e - Matrix.submatrix (D * D) e e
      = Matrix.submatrix (D - D * D) e e :=
    SphereLib.Slepian.Internal.CapVariance.Proof.capvar_submatrix_sub D (D * D) e
  rw [h1, h2, capreg_submatrix_pow,
    SphereLib.Slepian.Internal.CapVariance.Proof.capvar_trace_submatrix]

theorem capreg_trace_blocks {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i, Matrix (m i) (m i) ℂ) (k : ℕ) :
    ((Matrix.blockDiagonal' B - Matrix.blockDiagonal' B * Matrix.blockDiagonal' B) ^ k).trace.re
      = ∑ i : ι, ((B i - B i * B i) ^ k).trace.re := by
  have h1 : Matrix.blockDiagonal' B - Matrix.blockDiagonal' B * Matrix.blockDiagonal' B
      = Matrix.blockDiagonal' (fun i => B i - B i * B i) := by
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
    exact congrArg Matrix.blockDiagonal' (funext fun i => rfl)
  rw [h1, ← Matrix.blockDiagonal'_pow, Matrix.trace_blockDiagonal', Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem capreg_block_sum (L : ℕ) (f : ℕ → ℝ) :
    (∑ q : Fin (L + 1) ⊕ Fin L,
      f (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q))
      = f 0 + 2 * ∑ m ∈ Finset.Icc 1 L, f m := by
  have hsplit : (∑ q : Fin (L + 1) ⊕ Fin L,
        f (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q))
      = (∑ a : Fin (L + 1), f (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L (Sum.inl a)))
        + (∑ b : Fin L, f (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L (Sum.inr b))) :=
    Fintype.sum_sum_type _
  rw [hsplit]
  have hinl : ∀ a : Fin (L + 1),
      SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L (Sum.inl a) = a.val := fun a => rfl
  have hinr : ∀ b : Fin L,
      SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L (Sum.inr b) = b.val + 1 := fun b => rfl
  simp only [hinl, hinr]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => f x) (L + 1),
    Fin.sum_univ_eq_sum_range (fun x : ℕ => f (x + 1)) L,
    Finset.sum_range_succ' (fun x : ℕ => f x) L,
    ← SphereLib.Slepian.Internal.CapVariance.Proof.capvar_sum_Icc1 L f]
  ring

theorem capreg_trace_core (Θ : ℝ) (L k : ℕ) :
    ((SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ
        - SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ
          * SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ) ^ k).trace.re
      = ∑ q : Fin (L + 1) ⊕ Fin L,
          ((SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)
              - SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)
                * SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)) ^ k).trace.re := by
  rw [SphereLib.Slepian.Internal.SphereOperator.Proof.sph_block_form L Θ,
    capreg_sub_matrix_trace, capreg_trace_blocks]

theorem capreg_moment_id (Θ : ℝ) (L n : ℕ) (h0 : 0 ≤ Θ) (hπ : Θ ≤ Real.pi) :
    SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n
      = SphereLib.Slepian.symMoment Θ L 0 n
        + 2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n := by
  have hgram : SphereLib.Slepian.regionGram {p : ℝ × ℝ | p.1 ≤ Θ} L
      = SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ := by
    have h1 : SphereLib.Slepian.regionGram {p : ℝ × ℝ | p.1 ≤ Θ} L
        = SphereLib.Slepian.Internal.GeneralVariance.Proof.myG L {p : ℝ × ℝ | p.1 ≤ Θ} := rfl
    have h2 := SphereLib.Slepian.Internal.GeneralVariance.Proof.my_cap_eq L Θ h0 hπ
    have h3 : SphereLib.Slepian.Internal.CapVariance.Proof.capvarG Θ L
        = SphereLib.Slepian.Internal.SphereOperator.Proof.sphG L Θ := rfl
    rw [h1, h2, h3]
  show ((SphereLib.Slepian.regionGram {p : ℝ × ℝ | p.1 ≤ Θ} L
        - SphereLib.Slepian.regionGram {p : ℝ × ℝ | p.1 ≤ Θ} L
          * SphereLib.Slepian.regionGram {p : ℝ × ℝ | p.1 ≤ Θ} L) ^ n).trace.re = _
  rw [hgram, capreg_trace_core Θ L n]
  have hterm : ∀ q : Fin (L + 1) ⊕ Fin L,
      ((SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)
          - SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)
            * SphereLib.Slepian.capBlock Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q)) ^ n).trace.re
        = SphereLib.Slepian.symMoment Θ L (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) n :=
    fun q => SphereLib.Slepian.Internal.Zones.TotalMoments.Proof.zt_sym_trace Θ L
      (SphereLib.Slepian.Internal.SphereOperator.Proof.sphOrd L q) n
  exact (Finset.sum_congr rfl fun q _ => hterm q).trans
    (capreg_block_sum L (fun m => SphereLib.Slepian.symMoment Θ L m n))

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  Filter.Tendsto
    (fun L : ℕ => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n / (L * Real.log L))
    Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := by
  intro Θ hΘ hΘπ n hn
  have key : ∀ L : ℕ, SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n
      = SphereLib.Slepian.symMoment Θ L 0 n
        + 2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n :=
    fun L => capreg_moment_id Θ L n (le_of_lt hΘ) (le_of_lt hΘπ)
  refine Filter.Tendsto.congr' ?_ (SphereLib.Internal.Service.lean_service.CAPTOTMOM_whole.main Θ hΘ hΘπ n hn)
  exact Filter.Eventually.of_forall fun L =>
    (congrArg (fun x : ℝ => x / (L * Real.log L)) (key L)).symm


end SphereLib.Internal.Service.lean_service.CAPREGMOM_whole
