import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Internal.Spin.WignerSmallDLadderDerivative
import SphereLib.Internal.Spin.WignerSmallDLoweringDerivative.WignerSmallDLoweringFormula

/-! leaf EBRANK_whole of blueprint EBRANK -/

namespace SphereLib.Internal.Spin.SpinReflectionRankBound.SpinReflectionRankEstimate

noncomputable def ebF (l : ℕ) (m n : ℤ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m n t

noncomputable def ebC (l : ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (((l : ℝ) + n) * ((l : ℝ) - n + 1))

noncomputable def ebA (m n : ℤ) (t : ℝ) : ℝ :=
  ((n : ℝ) * Real.cos t - m) / Real.sin t

theorem ebF_neg (l : ℕ) (m n : ℤ) (t : ℝ) :
    ebF l (-m) (-n) t = (-1 : ℝ) ^ (m - n).natAbs * ebF l m n t := by
  rw [ebF, SphereLib.Wigner.smallD_neg, ebF]
  ring

theorem eb_lower (l : ℕ) (m n : ℤ) (t : ℝ) (ht : 0 < t) (hp : t < Real.pi) :
    HasDerivAt (ebF l m n) (ebC l n * ebF l m (n - 1) t - ebA m n t * ebF l m n t) t := by
  change HasDerivAt (fun b => Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
    SphereLib.Wigner.smallD l m n b) _ t
  convert (SphereLib.Internal.Spin.WignerSmallDLadderDerivative.main l m n t ht hp).const_mul
    (Real.sqrt ((2 * (l : ℝ) + 1) / 2)) using 1
  simp only [ebF, ebC, ebA]
  ring

theorem eb_upper (l : ℕ) (m n : ℤ) (t : ℝ) (ht : 0 < t) (hp : t < Real.pi) :
    HasDerivAt (ebF l m (n - 1))
      (-ebC l n * ebF l m n t + ebA m (n - 1) t * ebF l m (n - 1) t) t := by
  change HasDerivAt (fun b => Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
    SphereLib.Wigner.smallD l m (n - 1) b) _ t
  convert (SphereLib.Internal.Spin.WignerSmallDLoweringDerivative.WignerSmallDLoweringFormula.main l m n t ht hp).const_mul
    (Real.sqrt ((2 * (l : ℝ) + 1) / 2)) using 1
  simp only [ebF, ebC, ebA]
  push_cast
  ring

theorem eb_cont (l : ℕ) (m n : ℤ) : Continuous (ebF l m n) :=
  (SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth.main l m n).continuous.const_mul _

noncomputable def ebG (Θ : ℝ) (m n : ℤ) (l k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..Θ, ebF l m n t * ebF k m n t * Real.sin t

theorem ebG_symm (Θ : ℝ) (m n : ℤ) (l k : ℕ) : ebG Θ m n l k = ebG Θ m n k l := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_comm (ebF l m n t) (ebF k m n t)]

theorem eb_cross (Θ : ℝ) (m n : ℤ) (l k : ℕ) (hΘ : 0 < Θ) (hp : Θ < Real.pi) :
    ebC l n * ebG Θ m (n - 1) l k - ebG Θ m n l k * ebC k n =
      Real.sin Θ * ebF l m n Θ * ebF k m (n - 1) Θ := by
  let f := fun t => (ebC l n * (ebF l m (n - 1) t * ebF k m (n - 1) t * Real.sin t)) -
      (ebF l m n t * ebF k m n t * Real.sin t) * ebC k n
  let F := fun t => Real.sin t * ebF l m n t * ebF k m (n - 1) t
  have hcont : Continuous F := (Real.continuous_sin.mul (eb_cont l m n)).mul (eb_cont k m (n - 1))
  have h₁ : Continuous (fun t => ebC l n * (ebF l m (n - 1) t * ebF k m (n - 1) t * Real.sin t)) :=
    (((eb_cont l m (n - 1)).mul (eb_cont k m (n - 1))).mul Real.continuous_sin).const_mul _
  have h₂ : Continuous (fun t => (ebF l m n t * ebF k m n t * Real.sin t) * ebC k n) :=
    (((eb_cont l m n).mul (eb_cont k m n)).mul Real.continuous_sin).mul_const _
  have hd : ∀ t ∈ Set.Ioo 0 Θ, HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htp : t < Real.pi := ht.2.trans hp
    have hsin := (Real.sin_pos_of_pos_of_lt_pi ht0 htp).ne'
    convert ((Real.hasDerivAt_sin t).mul (eb_lower l m n t ht0 htp)).mul
      (eb_upper k m n t ht0 htp) using 1
    dsimp only [f, ebA, Pi.mul_apply]
    push_cast
    field_simp
    <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΘ.le hcont.continuousOn hd
    ((h₁.sub h₂).intervalIntegrable 0 Θ)
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, sub_zero] at H
  unfold f at H
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at H
  exact H

theorem eb_rank_add {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem eb_rank_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (X : Matrix ι ι ℂ) (hc : ∀ i, c i ≠ 0) :
    X.rank ≤ (Matrix.diagonal c * X).rank := by
  have he : Matrix.diagonal (fun i => (c i)⁻¹) * Matrix.diagonal c = (1 : Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hc i]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have h := Matrix.rank_mul_le_right (Matrix.diagonal (fun i => (c i)⁻¹)) (Matrix.diagonal c * X)
  simpa only [← mul_assoc, he, one_mul] using h

theorem eb_rank_rec {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ℕ → Matrix ι ι ℂ)
    (c u v : ℕ → ι → ℂ) (a : ℂ) (N : ℕ)
    (hE : E 0 = 0) (h0 : u 0 = v 0)
    (hsym : ∀ n i j, E n i j = E n j i)
    (hc : ∀ n < N, ∀ i, c n i ≠ 0)
    (hstep : ∀ n < N, ∀ i j, c n i * E (n + 1) i j = E n i j * c n j +
      a * (u n i * u (n + 1) j + v n i * v (n + 1) j)) :
    (E N).rank ≤ N := by
  have base : 1 ≤ N → (E 1).rank ≤ 1 := by
    intro hn
    have he : Matrix.diagonal (c 0) * E 1 = Matrix.vecMulVec (u 0)
        (fun j => a * (u 1 j + v 1 j)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.vecMulVec_apply, hstep 0 (by omega : 0 < N) i j]
      simp only [hE, Matrix.zero_apply, zero_mul, zero_add, ← h0]
      ring
    exact (eb_rank_scale _ _ (hc 0 (by omega))).trans (he ▸ Matrix.rank_vecMulVec_le _ _)
  have step (n : ℕ) (hn : n + 2 ≤ N) : (E (n + 2)).rank ≤ (E n).rank + 2 := by
    let B := Matrix.diagonal (c n) * E n * Matrix.diagonal (fun j => c (n + 1) j / c n j)
    let U := Matrix.vecMulVec (u (n + 1)) (fun j => a * (u n j * (c (n + 1) j / c n j) + u (n + 2) j))
    let V := Matrix.vecMulVec (v (n + 1)) (fun j => a * (v n j * (c (n + 1) j / c n j) + v (n + 2) j))
    have he : Matrix.diagonal (c (n + 1)) * E (n + 2) = B + U + V := by
      ext i j
      have hprev := hstep n (by omega) j i
      rw [← hsym (n + 1) i j, ← hsym n i j] at hprev
      have hm : E (n + 1) i j =
          (c n i * E n i j + a * (u (n + 1) i * u n j + v (n + 1) i * v n j)) / c n j := by
        apply (eq_div_iff (hc n (by omega) j)).2
        linear_combination hprev
      simp only [B, U, V, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.vecMulVec_apply]
      rw [hstep (n + 1) (by omega) i j, hm]
      ring
    have hB : B.rank ≤ (E n).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hU : U.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hV : V.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hBV := eb_rank_add (B + U) V
    have hBU := eb_rank_add B U
    have ht := eb_rank_scale _ (E (n + 2)) (hc (n + 1) (by omega))
    rw [he] at ht
    omega
  suffices H : ∀ n ≤ N, (E n).rank ≤ n from H N le_rfl
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [hE, Matrix.rank_zero]
  | one => exact base
  | more n ih _ =>
    intro hn
    have h := ih (by omega)
    have h' := step n hn
    omega

noncomputable def ebDiff (Θ : ℝ) (m : ℤ) (n l k : ℕ) : ℝ :=
  ebG Θ m (-(n : ℤ)) l k - ebG Θ m (n : ℤ) l k

theorem eb_diff_step (Θ : ℝ) (m : ℤ) (n l k : ℕ) (hΘ : 0 < Θ) (hp : Θ < Real.pi) :
    ebC l ((n : ℤ) + 1) * ebDiff Θ m (n + 1) l k =
      ebDiff Θ m n l k * ebC k ((n : ℤ) + 1) + Real.sin Θ *
        (ebF l m (n : ℤ) Θ * ebF k m ((n : ℤ) + 1) Θ +
         ebF l m (-(n : ℤ)) Θ * ebF k m (-((n : ℤ) + 1)) Θ) := by
  have hC (x : ℕ) : ebC x (-(n : ℤ)) = ebC x ((n : ℤ) + 1) := by
    unfold ebC
    push_cast
    congr 1
    ring
  have hn : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by omega
  have hpos := eb_cross Θ m ((n : ℤ) + 1) k l hΘ hp
  rw [add_sub_cancel_right, ebG_symm Θ m (n : ℤ) k l,
    ebG_symm Θ m ((n : ℤ) + 1) k l] at hpos
  have hneg := eb_cross Θ m (-(n : ℤ)) l k hΘ hp
  rw [hn, hC l, hC k] at hneg
  unfold ebDiff
  push_cast
  linear_combination hpos + hneg

theorem ebC_step_ne (n l : ℕ) (hn : n < l) : ebC l ((n : ℤ) + 1) ≠ 0 := by
  have h : (n : ℝ) < l := by exact_mod_cast hn
  unfold ebC
  push_cast
  apply (Real.sqrt_pos.2 (mul_pos ?_ ?_)).ne'
  · positivity
  · linarith

theorem ebG_flip (Θ : ℝ) (m n : ℤ) (l k : ℕ) :
    ebG Θ (-m) (-n) l k = ebG Θ m n l k := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [ebF_neg, ebF_neg]
  let a : ℝ := (-1 : ℝ) ^ (m - n).natAbs
  have ha : a * a = 1 := by dsimp [a]; rw [← mul_pow]; norm_num
  change a * ebF l m n t * (a * ebF k m n t) * Real.sin t = _
  linear_combination (ebF l m n t * ebF k m n t * Real.sin t) * ha

theorem eb_block_entry (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ)
    (i j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    SphereLib.Slepian.spinBlock s Θ L m i j = (ebG Θ m (-(s : ℤ))
      (SphereLib.Slepian.spinStart s m + i.val) (SphereLib.Slepian.spinStart s m + j.val) : ℂ) := rfl

theorem eb_fin_val {a b : ℕ} (h : a = b) (i : Fin b) :
    ((finCongr h).symm i).val = i.val := by
  subst b
  rfl

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ), 0 < Θ → Θ < Real.pi →
    (SphereLib.Slepian.spinBlock s Θ L m -
      Matrix.reindex
        (finCongr (by simp [SphereLib.Slepian.spinStart] :
          L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (finCongr (by simp [SphereLib.Slepian.spinStart] :
          L + 1 - SphereLib.Slepian.spinStart s (-m) = L + 1 - SphereLib.Slepian.spinStart s m))
        (SphereLib.Slepian.spinBlock s Θ L (-m))).rank ≤ s := by
  intro s Θ L m hΘ hp
  let ι := Fin (L + 1 - SphereLib.Slepian.spinStart s m)
  let l : ι → ℕ := fun i => SphereLib.Slepian.spinStart s m + i.val
  let E : ℕ → Matrix ι ι ℂ := fun n i j => (ebDiff Θ m n (l i) (l j) : ℂ)
  let c : ℕ → ι → ℂ := fun n i => (ebC (l i) ((n : ℤ) + 1) : ℂ)
  let u : ℕ → ι → ℂ := fun n i => (ebF (l i) m (n : ℤ) Θ : ℂ)
  let v : ℕ → ι → ℂ := fun n i => (ebF (l i) m (-(n : ℤ)) Θ : ℂ)
  have hw : L + 1 - SphereLib.Slepian.spinStart s (-m) =
      L + 1 - SphereLib.Slepian.spinStart s m := by simp [SphereLib.Slepian.spinStart]
  let e : Fin (L + 1 - SphereLib.Slepian.spinStart s (-m)) ≃ ι := finCongr hw
  change (SphereLib.Slepian.spinBlock s Θ L m -
    Matrix.reindex e e (SphereLib.Slepian.spinBlock s Θ L (-m))).rank ≤ s
  have heq : (SphereLib.Slepian.spinBlock s Θ L m -
      Matrix.reindex e e (SphereLib.Slepian.spinBlock s Θ L (-m))) = E s := by
    ext i j : 1
    rw [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      eb_block_entry, eb_block_entry]
    have hi : (e.symm i).val = i.val := eb_fin_val hw i
    have hj : (e.symm j).val = j.val := eb_fin_val hw j
    rw [hi, hj]
    simp only [SphereLib.Slepian.spinStart, Int.natAbs_neg, E, l, ebDiff,
      Complex.ofReal_sub, ebG_flip]
  rw [heq]
  apply eb_rank_rec E c u v (Real.sin Θ : ℂ) s
  · ext i j : 1
    simp [E, ebDiff]
  · funext i
    simp [u, v]
  · intro n i j
    simp only [E, ebDiff]
    rw [ebG_symm Θ m (-(n : ℤ)) (l i) (l j), ebG_symm Θ m (n : ℤ) (l i) (l j)]
  · intro n hn i
    apply Complex.ofReal_ne_zero.mpr
    have hstart : s ≤ SphereLib.Slepian.spinStart s m := le_max_right _ _
    exact ebC_step_ne n (l i) (by dsimp [l]; omega)
  · intro n hn i j
    simpa only [E, c, u, v, Complex.ofReal_mul, Complex.ofReal_add, Int.natCast_succ] using
      congrArg Complex.ofReal (eb_diff_step Θ m n (l i) (l j) hΘ hp)


end SphereLib.Internal.Spin.SpinReflectionRankBound.SpinReflectionRankEstimate
