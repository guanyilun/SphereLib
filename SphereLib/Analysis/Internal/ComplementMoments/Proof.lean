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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
open ComplexOrder

/-! Machine-found proof (Lean service goal ZMATRIX_whole); see PROVENANCE.md. -/

namespace SphereLib.Analysis.Internal.ComplementMoments.Proof

theorem zm_factor {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ, star U = U ∧ U * U = A := by
  let := Matrix.instPartialOrder (n := Fin N) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := Fin N) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := Fin N) (𝕜 := ℂ)
  let U := CFC.sqrt A
  exact ⟨U, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg⟩

theorem zm_variance {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef) : (A - A * A).PosSemidef := by
  let := Matrix.instPartialOrder (n := Fin N) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := Fin N) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := Fin N) (𝕜 := ℂ)
  let := Matrix.instOrderClosedTopology (n := Fin N) (𝕜 := ℂ)
  have hc : Commute A (1 - A) := by
    unfold Commute SemiconjBy
    noncomm_ring
  have h := Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hA.nonneg hAc.nonneg hc)
  rwa [mul_sub, mul_one] at h

theorem zm_trace_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.trace.re := (RCLike.nonneg_iff.mp hA.trace_nonneg).1

theorem zm_trace_mul_nonneg {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨U, hU, rfl⟩ := zm_factor hB
  rw [Matrix.trace_mul_cycle']
  exact zm_trace_nonneg (by simpa only [← Matrix.star_eq_conjTranspose, hU, mul_assoc] using
    hA.mul_mul_conjTranspose_same U)

theorem zm_trace_mul_mono {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (h : (B - A).PosSemidef) (hC : C.PosSemidef) : (A * C).trace.re ≤ (B * C).trace.re := by
  simpa only [sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using zm_trace_mul_nonneg h hC

noncomputable def zmHS {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.sqrt (M * star M).trace.re

theorem zm_hs_entries {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    zmHS M = Real.sqrt (∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2) := by
  unfold zmHS
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm]
  simp [Complex.normSq_apply]

theorem zm_cs {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |(A * B).trace.re| ≤ zmHS A * zmHS B := by
  rw [zm_hs_entries, zm_hs_entries, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2)]
  apply (Complex.abs_re_le_norm _).trans
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => A p.1 p.2 * B p.2 p.1)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ =>
    norm_mul_le (A p.1 p.2) (B p.2 p.1)).trans ?_)
  simpa only [Fintype.sum_prod_type] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin N × Fin N => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)

def zmContract {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (1 - star A * A).PosSemidef ∧ (1 - A * star A).PosSemidef

theorem zm_contract_one (N : ℕ) : zmContract (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp [zmContract, Matrix.PosSemidef.zero]

theorem zm_contract_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : zmContract A) (hB : zmContract B) : zmContract (A * B) := by
  constructor
  · have h := hB.1.add (hA.1.conjTranspose_mul_mul_same B)
    convert h using 1
    rw [← Matrix.star_eq_conjTranspose, star_mul]
    noncomm_ring
  · have h := hA.2.add (hB.2.mul_mul_conjTranspose_same A)
    convert h using 1
    rw [← Matrix.star_eq_conjTranspose, star_mul]
    noncomm_ring

theorem zm_contract_psd {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef) : zmContract A := by
  have hs : star A = A := hA.isHermitian
  have h := hAc.add (zm_variance hA hAc)
  have he : (1 - A) + (A - A * A) = 1 - A * A := by noncomm_ring
  simpa only [zmContract, hs, and_self, he] using h

theorem zm_hs_left {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : zmContract A) (B : Matrix (Fin N) (Fin N) ℂ) : zmHS (A * B) ≤ zmHS B := by
  have hB : (B * star B).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  have h := zm_trace_mul_mono hA.1 hB
  apply Real.sqrt_le_sqrt
  rw [star_mul, mul_assoc A, ← mul_assoc B, Matrix.trace_mul_comm A, mul_assoc,
    ← Matrix.trace_mul_comm (star A * A) (B * star B)]
  simpa only [one_mul] using h

theorem zm_hs_psd {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef) : zmHS A ≤ Real.sqrt A.trace.re := by
  have hs : star A = A := hA.isHermitian
  have h := zm_trace_nonneg (zm_variance hA hAc)
  simp only [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h
  simpa only [zmHS, hs] using Real.sqrt_le_sqrt h

theorem zm_hs_mul_psd {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (hBc : (1 - B).PosSemidef) :
    zmHS (A * B) ≤ Real.sqrt (A * B).trace.re := by
  have ha : star A = A := hA.isHermitian
  have hb : star B = B := hB.isHermitian
  have he : ((A * B) * (B * A)).trace = ((A * A) * (B * B)).trace := by
    rw [mul_assoc A, ← mul_assoc B, Matrix.trace_mul_cycle', mul_assoc]
  unfold zmHS
  rw [star_mul, ha, hb, he]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (A * (B * B)).trace.re :=
      zm_trace_mul_mono (zm_variance hA hAc) (by simpa only [pow_two] using hB.pow 2)
    _ ≤ _ := by
      rw [Matrix.trace_mul_comm A (B * B), Matrix.trace_mul_comm A B]
      exact zm_trace_mul_mono (zm_variance hB hBc) hA

theorem zm_contract_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : zmContract A) (k : ℕ) : zmContract (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using zm_contract_one N
  | succ k ih => rw [pow_succ]; exact zm_contract_mul ih hA

theorem zm_mixed {N : ℕ} {A B M : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (hBc : (1 - B).PosSemidef) (hM : zmContract M) (k : ℕ) :
    |(A ^ (k + 1) * B * M).trace.re| ≤ Real.sqrt (A * B).trace.re * Real.sqrt A.trace.re := by
  have ha := zm_contract_pow (zm_contract_psd hA hAc) k
  obtain ⟨U, hU, hu⟩ := zm_factor hA
  obtain ⟨V, hV, hv⟩ := zm_factor hB
  have hcV : zmContract V := by simpa only [zmContract, hV, hv, and_self] using hBc
  have hNorm : zmHS (U * V) = Real.sqrt (A * B).trace.re := by
    unfold zmHS
    rw [star_mul, hU, hV, mul_assoc U V, ← mul_assoc V, hv,
      Matrix.trace_mul_comm U, mul_assoc, hu, Matrix.trace_mul_comm B A]
  have he : (A ^ (k + 1) * B * M).trace = ((U * V) * (V * M * A ^ k * U)).trace := by
    calc
      _ = ((A ^ k * U) * (U * V * V * M)).trace := by
        rw [pow_succ, ← hv]
        nth_rw 2 [← hu]
        congr 1
        simp only [mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_comm]
        congr 1
        simp only [mul_assoc]
  rw [he]
  apply (zm_cs _ _).trans
  rw [hNorm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    zmHS (V * M * A ^ k * U) ≤ zmHS U :=
      zm_hs_left (zm_contract_mul (zm_contract_mul hcV hM) ha) U
    _ = _ := by simp only [zmHS, hU, hu]

theorem zm_overlap {N : ℕ} {P R : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef)
    (hR : R.PosSemidef) (hRc : (1 - R).PosSemidef)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    |((P * R + R * P) * Y).trace.re| ≤ 2 * Real.sqrt (P * R).trace.re * zmHS Y := by
  have h1 := (zm_cs (P * R) Y).trans
    (mul_le_mul_of_nonneg_right (zm_hs_mul_psd hP hPc hR hRc) (Real.sqrt_nonneg _))
  have h2 := (zm_cs (R * P) Y).trans
    (mul_le_mul_of_nonneg_right (zm_hs_mul_psd hR hRc hP hPc) (Real.sqrt_nonneg _))
  rw [Matrix.trace_mul_comm R P] at h2
  simp only [add_mul, Matrix.trace_add, Complex.add_re]
  exact (abs_add_le _ _).trans (by linarith)

theorem zm_hs_power_product {N : ℕ} {A M : Matrix (Fin N) (Fin N) ℂ}
    (hA : zmContract A) (hM : zmContract M) (k : ℕ) :
    zmHS (M * A ^ (k + 1)) ≤ zmHS A := by
  rw [pow_succ, ← mul_assoc]
  exact zm_hs_left (zm_contract_mul hM (zm_contract_pow hA k)) A

def zmDelta {N : ℕ} (X A B : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ := X ^ k - A ^ k - B ^ k

theorem zm_step {N : ℕ} {X A B F M : Matrix (Fin N) (Fin N) ℂ} {r : ℝ}
    (hX : X = A + B - F) (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (hBc : (1 - B).PosSemidef) (hM : zmContract M)
    (hr : 0 ≤ r) (hAB : Real.sqrt (A * B).trace.re ≤ r)
    (hF : ∀ Y, |(F * Y).trace.re| ≤ 2 * r * zmHS Y) (k : ℕ) :
    |(zmDelta X A B (k + 2) * M).trace.re| ≤
      |(zmDelta X A B (k + 1) * (X * M)).trace.re| +
        3 * (r * (Real.sqrt A.trace.re + Real.sqrt B.trace.re)) := by
  have hmA := (zm_mixed hA hAc hB hBc hM k).trans
    (mul_le_mul_of_nonneg_right hAB (Real.sqrt_nonneg _))
  have hBA : Real.sqrt (B * A).trace.re ≤ r := by rwa [Matrix.trace_mul_comm B A]
  have hmB := (zm_mixed hB hBc hA hAc hM k).trans
    (mul_le_mul_of_nonneg_right hBA (Real.sqrt_nonneg _))
  have hbA : |(A ^ (k + 1) * F * M).trace.re| ≤ 2 * r * Real.sqrt A.trace.re := by
    rw [mul_assoc, Matrix.trace_mul_comm (A ^ (k + 1)), mul_assoc]
    have hh : zmHS (M * A ^ (k + 1)) ≤ zmHS A :=
      zm_hs_power_product (zm_contract_psd hA hAc) hM k
    exact (hF (M * A ^ (k + 1))).trans (mul_le_mul_of_nonneg_left
      (hh.trans (zm_hs_psd hA hAc)) (mul_nonneg (by norm_num) hr))
  have hbB : |(B ^ (k + 1) * F * M).trace.re| ≤ 2 * r * Real.sqrt B.trace.re := by
    rw [mul_assoc, Matrix.trace_mul_comm (B ^ (k + 1)), mul_assoc]
    have hh : zmHS (M * B ^ (k + 1)) ≤ zmHS B :=
      zm_hs_power_product (zm_contract_psd hB hBc) hM k
    exact (hF (M * B ^ (k + 1))).trans (mul_le_mul_of_nonneg_left
      (hh.trans (zm_hs_psd hB hBc)) (mul_nonneg (by norm_num) hr))
  have he : zmDelta X A B (k + 2) * M = zmDelta X A B (k + 1) * (X * M) +
      A ^ (k + 1) * B * M + B ^ (k + 1) * A * M -
      A ^ (k + 1) * F * M - B ^ (k + 1) * F * M := by
    unfold zmDelta
    rw [show k + 2 = k + 1 + 1 from rfl, pow_succ X (k + 1),
      pow_succ A (k + 1), pow_succ B (k + 1), hX]
    noncomm_ring
  rw [he]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  rcases abs_le.mp hmA with ⟨hlA, huA⟩
  rcases abs_le.mp hmB with ⟨hlB, huB⟩
  rcases abs_le.mp hbA with ⟨hflA, hfuA⟩
  rcases abs_le.mp hbB with ⟨hflB, hfuB⟩
  generalize (zmDelta X A B (k + 1) * (X * M)).trace.re = d
  have hd1 := le_abs_self d
  have hd2 := neg_abs_le d
  apply abs_le.mpr
  constructor <;> linarith only [hlA, huA, hlB, huB, hflA, hfuA, hflB, hfuB, hd1, hd2]

theorem zm_iterate {N : ℕ} {X A B F : Matrix (Fin N) (Fin N) ℂ} {r : ℝ}
    (hX : X = A + B - F) (hXC : zmContract X)
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (hBc : (1 - B).PosSemidef)
    (hr : 0 ≤ r) (hAB : Real.sqrt (A * B).trace.re ≤ r)
    (hF : ∀ Y, |(F * Y).trace.re| ≤ 2 * r * zmHS Y) (k : ℕ)
    (M : Matrix (Fin N) (Fin N) ℂ) (hM : zmContract M)
    (hMF : zmHS M ≤ Real.sqrt A.trace.re + Real.sqrt B.trace.re) :
    |(zmDelta X A B (k + 1) * M).trace.re| ≤
      3 * ((k : ℝ) + 1) * (r * (Real.sqrt A.trace.re + Real.sqrt B.trace.re)) := by
  induction k generalizing M with
  | zero =>
    have he : zmDelta X A B 1 * M = -(F * M) := by
      simp only [zmDelta, pow_one, hX]
      noncomm_ring
    rw [he, Matrix.trace_neg, Complex.neg_re, abs_neg]
    have hw := (hF M).trans (mul_le_mul_of_nonneg_left hMF (mul_nonneg (by norm_num) hr))
    have hh : 0 ≤ r * (Real.sqrt A.trace.re + Real.sqrt B.trace.re) := by positivity
    push_cast
    linarith only [hw, hh]
  | succ j ih =>
    have hshift := ih (X * M) (zm_contract_mul hXC hM) ((zm_hs_left hXC M).trans hMF)
    have hz := (zm_step hX hA hAc hB hBc hM hr hAB hF j).trans
      (add_le_add_left hshift _)
    refine hz.trans (le_of_eq ?_)
    push_cast
    ring

theorem zm_three_mul_le_pow (k : ℕ) : 3 * (k : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num) (n := k)
    push_cast
    rw [pow_succ]
    linarith only [hk, ih]

theorem zm_finish {N : ℕ} {X A B F : Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hX : X = A + B - F) (hXP : X.PosSemidef) (hXc : (1 - X).PosSemidef)
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef)
    (hB : B.PosSemidef) (hBc : (1 - B).PosSemidef)
    (ht : 0 ≤ t) (hFt : F.trace.re = 2 * t) (hAB : Real.sqrt (A * B).trace.re ≤ Real.sqrt t)
    (hF : ∀ Y, |(F * Y).trace.re| ≤ 2 * Real.sqrt t * zmHS Y)
    (n : ℕ) (hn : 1 ≤ n) :
    |(zmDelta X A B n).trace.re| ≤
      4 ^ n * (t + Real.sqrt t * (Real.sqrt A.trace.re + Real.sqrt B.trace.re)) := by
  let e := Real.sqrt t * (Real.sqrt A.trace.re + Real.sqrt B.trace.re)
  have he : 0 ≤ e := by dsimp [e]; positivity
  change _ ≤ 4 ^ n * (t + e)
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hd : zmDelta X A B 1 = -F := by
        simp only [zmDelta, pow_one, hX]
        noncomm_ring
      rw [hd, Matrix.trace_neg, Complex.neg_re, abs_neg, hFt, abs_of_nonneg (by positivity)]
      norm_num
      linarith only [ht, he]
    | succ k =>
      have htr : X.trace.re ≤ A.trace.re + B.trace.re := by
        rw [hX, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hFt]
        linarith only [ht]
      have hXF : zmHS X ≤ Real.sqrt A.trace.re + Real.sqrt B.trace.re := by
        apply (zm_hs_psd hXP hXc).trans
        apply (Real.sqrt_le_sqrt htr).trans
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith only [Real.sq_sqrt (zm_trace_nonneg hA), Real.sq_sqrt (zm_trace_nonneg hB),
          mul_nonneg (Real.sqrt_nonneg A.trace.re) (Real.sqrt_nonneg B.trace.re)]
      have hXC := zm_contract_psd hXP hXc
      have h0 := zm_iterate hX hXC hA hAc hB hBc (Real.sqrt_nonneg t) hAB hF k X hXC hXF
      have h1 := zm_step hX hA hAc hB hBc (zm_contract_one N) (Real.sqrt_nonneg t) hAB hF k
      simp only [mul_one] at h1
      have h2 : |(zmDelta X A B (k + 2)).trace.re| ≤ 3 * ((k + 2 : ℕ) : ℝ) * e := by
        change |(zmDelta X A B (k + 2)).trace.re| ≤ _ at h1
        change _ ≤ 3 * ((k : ℝ) + 1) * e at h0
        change _ ≤ _ + 3 * e at h1
        exact h1.trans ((add_le_add_left h0 (3 * e)).trans (le_of_eq (by push_cast; ring)))
      exact h2.trans ((mul_le_mul_of_nonneg_right (zm_three_mul_le_pow (k + 2)) he).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (by positivity)))

theorem zm_variance_compl {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hAc : (1 - A).PosSemidef) : (1 - (A - A * A)).PosSemidef := by
  rw [show 1 - (A - A * A) = (1 - A) + A * A by noncomm_ring]
  exact hAc.add (by simpa only [pow_two] using hA.pow 2)

theorem main : ∀ (N : ℕ) (P R : Matrix (Fin N) (Fin N) ℂ),
    P.PosSemidef → R.PosSemidef → (1 - P - R).PosSemidef →
    ∀ n : ℕ, 1 ≤ n →
      |(((1 - P - R) - (1 - P - R) * (1 - P - R)) ^ n).trace.re -
          ((P - P * P) ^ n).trace.re - ((R - R * R) ^ n).trace.re| ≤
        4 ^ n * ((P * R).trace.re + Real.sqrt (P * R).trace.re *
          (Real.sqrt (P - P * P).trace.re + Real.sqrt (R - R * R).trace.re)) := by
  intro N P R hP hR hQ n hn
  let Q := 1 - P - R
  let A := P - P * P
  let B := R - R * R
  let X := Q - Q * Q
  let F := P * R + R * P
  let t := (P * R).trace.re
  have hPc : (1 - P).PosSemidef := by
    rw [show 1 - P = Q + R by dsimp only [Q]; noncomm_ring]
    exact hQ.add hR
  have hRc : (1 - R).PosSemidef := by
    rw [show 1 - R = Q + P by dsimp only [Q]; noncomm_ring]
    exact hQ.add hP
  have hQc : (1 - Q).PosSemidef := by
    rw [show 1 - Q = P + R by dsimp only [Q]; noncomm_ring]
    exact hP.add hR
  have hA : A.PosSemidef := zm_variance hP hPc
  have hB : B.PosSemidef := zm_variance hR hRc
  have hX : X = A + B - F := by dsimp only [X, Q, A, B, F]; noncomm_ring
  have hFt : F.trace.re = 2 * t := by
    dsimp only [F, t]
    rw [Matrix.trace_add, Matrix.trace_mul_comm R P, Complex.add_re, two_mul]
  have ht : 0 ≤ t := zm_trace_mul_nonneg hP hR
  have hPA : (P - A).PosSemidef := by
    rw [show P - A = P ^ 2 by dsimp only [A]; noncomm_ring]
    exact hP.pow 2
  have hRB : (R - B).PosSemidef := by
    rw [show R - B = R ^ 2 by dsimp only [B]; noncomm_ring]
    exact hR.pow 2
  have hAB : Real.sqrt (A * B).trace.re ≤ Real.sqrt t := by
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (P * B).trace.re := zm_trace_mul_mono hPA hB
      _ ≤ t := by
        change (P * B).trace.re ≤ (P * R).trace.re
        rw [Matrix.trace_mul_comm P B, Matrix.trace_mul_comm P R]
        exact zm_trace_mul_mono hRB hP
  have hf : ∀ Y, |(F * Y).trace.re| ≤ 2 * Real.sqrt t * zmHS Y := zm_overlap hP hPc hR hRc
  have h := zm_finish hX (zm_variance hQ hQc) (zm_variance_compl hQ hQc)
    hA (zm_variance_compl hP hPc) hB (zm_variance_compl hR hRc) ht hFt hAB hf n hn
  change |(X ^ n).trace.re - (A ^ n).trace.re - (B ^ n).trace.re| ≤
    4 ^ n * (t + Real.sqrt t * (Real.sqrt A.trace.re + Real.sqrt B.trace.re))
  simpa only [zmDelta, Matrix.trace_sub, Complex.sub_re] using h


end SphereLib.Analysis.Internal.ComplementMoments.Proof
