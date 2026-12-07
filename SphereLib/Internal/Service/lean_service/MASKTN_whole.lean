import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Service.lean_service.ADDDEG_whole
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.MULTHS_whole
import SphereLib.Internal.Service.lean_service.SEPADD_whole
import SphereLib.Internal.Service.lean_service.RGRAM_whole
import SphereLib.Internal.Service.lean_service.SCALARSIGN_whole
open Matrix

/-! leaf MASKTN_whole of blueprint MASKTN -/

namespace SphereLib.Internal.Service.lean_service.MASKTN_whole

-- MASKTN_whole: WS trace-norm mask bound.  Helper lemmas + theorem main.


abbrev mpsd {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  @Matrix.PosSemidef ι ℂ _ RCLike.toPartialOrder _ A

noncomputable def hs {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt ((M * Matrix.conjTranspose M).trace.re)

abbrev contract {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  mpsd (1 - Matrix.conjTranspose M * M) ∧ mpsd (1 - M * Matrix.conjTranspose M)

theorem hs_entries {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) :
    hs M = Real.sqrt (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) := by
  let := RCLike.toPartialOrder (K := ℂ)
  unfold hs
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm]
  simp [Complex.normSq_apply]

theorem hs_cs {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ‖(A * B).trace‖ ≤ hs A * hs B := by
  rw [hs_entries, hs_entries, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (fun p : ι × ι => A p.1 p.2 * B p.2 p.1)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ =>
    norm_mul_le (A p.1 p.2) (B p.2 p.1)).trans ?_)
  simpa only [Fintype.sum_prod_type] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : ι × ι => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)

theorem hs_conj {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) :
    hs (Matrix.conjTranspose M) = hs M := by
  let := RCLike.toPartialOrder (K := ℂ)
  unfold hs
  rw [Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm]

theorem trace_conj_nonneg {ι : Type} [Fintype ι] {C A : Matrix ι ι ℂ}
    (hC : mpsd C) : 0 ≤ ((A * C * Matrix.conjTranspose A).trace.re) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  exact (RCLike.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg
    (hC.mul_mul_conjTranspose_same A))).1

theorem hs_alg {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (A * B) * (Matrix.conjTranspose B * Matrix.conjTranspose A)
      = A * Matrix.conjTranspose A
        - A * (1 - B * Matrix.conjTranspose B) * Matrix.conjTranspose A := by
  noncomm_ring

theorem hs_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hC : mpsd (1 - B * Matrix.conjTranspose B)) :
    ((A * B) * Matrix.conjTranspose (A * B)).trace.re
      ≤ (A * Matrix.conjTranspose A).trace.re := by
  let := RCLike.toPartialOrder (K := ℂ)
  have hnn : 0 ≤ (A * (1 - B * Matrix.conjTranspose B) * Matrix.conjTranspose A).trace.re :=
    trace_conj_nonneg (A := A) hC
  rw [Matrix.conjTranspose_mul, hs_alg, Matrix.trace_sub, Complex.sub_re]
  linarith

theorem contract_conj {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : contract A) : contract (Matrix.conjTranspose A) := by
  refine And.intro ?_ ?_
  · rw [Matrix.conjTranspose_conjTranspose]; exact hA.2
  · rw [Matrix.conjTranspose_conjTranspose]; exact hA.1

theorem hs_mul_right {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : contract B) (A : Matrix ι ι ℂ) : hs (A * B) ≤ hs A :=
  Real.sqrt_le_sqrt (hs_mul_le hB.2)

theorem hs_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : contract A) (B : Matrix ι ι ℂ) : hs (A * B) ≤ hs B := by
  have h1 : hs (A * B) = hs (Matrix.conjTranspose (A * B)) := (hs_conj _).symm
  rw [h1, Matrix.conjTranspose_mul]
  have h2 := hs_mul_right (contract_conj hA) (Matrix.conjTranspose B)
  rw [hs_conj] at h2
  exact h2

theorem contract_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    contract (1 : Matrix ι ι ℂ) := by
  let := RCLike.toPartialOrder (K := ℂ)
  refine And.intro ?_ ?_
  · have h : (1 : Matrix ι ι ℂ) - Matrix.conjTranspose 1 * 1 = 0 := by
      rw [Matrix.conjTranspose_one]; noncomm_ring
    rw [h]; exact Matrix.PosSemidef.zero
  · have h : (1 : Matrix ι ι ℂ) - 1 * Matrix.conjTranspose 1 = 0 := by
      rw [Matrix.conjTranspose_one]; noncomm_ring
    rw [h]; exact Matrix.PosSemidef.zero

theorem contract_mul {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : contract A) (hB : contract B) : contract (A * B) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  refine And.intro ?_ ?_
  · have h := hB.1.add (hA.1.conjTranspose_mul_mul_same B)
    have he : (1 - Matrix.conjTranspose (A * B) * (A * B))
        = (1 - Matrix.conjTranspose B * B)
          + Matrix.conjTranspose B * (1 - Matrix.conjTranspose A * A) * B := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [he]
    simpa only [Matrix.conjTranspose_mul] using h
  · have h := hA.2.add (hB.2.mul_mul_conjTranspose_same A)
    have he : (1 - (A * B) * Matrix.conjTranspose (A * B))
        = (1 - A * Matrix.conjTranspose A)
          + A * (1 - B * Matrix.conjTranspose B) * Matrix.conjTranspose A := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [he]
    simpa only [Matrix.conjTranspose_mul] using h

theorem contract_pow {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : contract A) (k : ℕ) : contract (A ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact contract_one
  | succ k ih => rw [pow_succ]; exact contract_mul ih hA

theorem psd_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : mpsd A) (hAc : mpsd (1 - A)) : mpsd (A - A * A) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := ι) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := ι) (𝕜 := ℂ)
  let := Matrix.instOrderClosedTopology (n := ι) (𝕜 := ℂ)
  have hc : Commute A (1 - A) := by
    unfold Commute SemiconjBy
    noncomm_ring
  have h := Matrix.nonneg_iff_posSemidef.mp
    (Commute.mul_nonneg hA.nonneg hAc.nonneg hc)
  rwa [mul_sub, mul_one] at h

theorem contract_psd {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : mpsd A) (hAc : mpsd (1 - A)) : contract A := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  have hst : Matrix.conjTranspose A = A := hA.isHermitian
  have h := hAc.add (psd_sq_le hA hAc)
  have he : (1 - A) + (A - A * A) = 1 - A * A := by noncomm_ring
  refine And.intro ?_ ?_
  · rw [hst]; rw [← he]; exact h
  · rw [hst]; rw [← he]; exact h

theorem star_mul_self (x : ℂ) :
    star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem contract_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : ∀ i, ‖d i‖ ≤ 1) : contract (Matrix.diagonal d) := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  have hconj : Matrix.conjTranspose (Matrix.diagonal d)
      = Matrix.diagonal (fun i => star (d i)) := by
    rw [Matrix.diagonal_conjTranspose]
    rfl
  have hcalc : ∀ i : ι, star (d i) * d i = ((‖d i‖ ^ 2 : ℝ) : ℂ) := fun i => star_mul_self _
  have hcalc' : ∀ i : ι, d i * star (d i) = ((‖d i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [mul_comm]
    exact star_mul_self _
  have hkey : ∀ i : ι, (1 - star (d i) * d i : ℂ) = ((1 - ‖d i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [hcalc i]
    push_cast
    ring
  have hkey' : ∀ i : ι, (1 - d i * star (d i) : ℂ) = ((1 - ‖d i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [hcalc' i]
    push_cast
    ring
  have hbound : ∀ i : ι, (0 : ℂ) ≤ 1 - star (d i) * d i := by
    intro i
    have h1 : 0 ≤ ‖d i‖ := norm_nonneg _
    have h2 : 0 ≤ 1 - ‖d i‖ ^ 2 := by nlinarith [hd i]
    rw [hkey i]
    exact RCLike.ofReal_nonneg.mpr h2
  have hbound' : ∀ i : ι, (0 : ℂ) ≤ 1 - d i * star (d i) := by
    intro i
    have h1 : 0 ≤ ‖d i‖ := norm_nonneg _
    have h2 : 0 ≤ 1 - ‖d i‖ ^ 2 := by nlinarith [hd i]
    rw [hkey' i]
    exact RCLike.ofReal_nonneg.mpr h2
  refine And.intro ?_ ?_
  · have he : (1 : Matrix ι ι ℂ) - Matrix.conjTranspose (Matrix.diagonal d) * Matrix.diagonal d
        = Matrix.diagonal (fun i => 1 - star (d i) * d i) := by
      rw [hconj, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h]
    rw [he]
    exact Matrix.PosSemidef.diagonal hbound
  · have he : (1 : Matrix ι ι ℂ) - Matrix.diagonal d * Matrix.conjTranspose (Matrix.diagonal d)
        = Matrix.diagonal (fun i => 1 - d i * star (d i)) := by
      rw [hconj, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h]
    rw [he]
    exact Matrix.PosSemidef.diagonal hbound'

-- Key trace bound: |tr(F G F M)| ≤ (F G F).trace.re for F Hermitian, G PSD, M contract.
theorem key_trace {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Matrix ι ι ℂ}
    (hF : Matrix.conjTranspose F = F) (hG : mpsd G)
    (M : Matrix ι ι ℂ) (hM : contract M) :
    ‖(F * G * F * M).trace‖ ≤ ((F * G * F).trace).re := by
  let := RCLike.toPartialOrder (K := ℂ)
  let := RCLike.toStarOrderedRing (K := ℂ)
  let := RCLike.toIsOrderedAddMonoid (K := ℂ)
  let := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := ι) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := ι) (𝕜 := ℂ)
  have hsq : ∃ U : Matrix ι ι ℂ, Matrix.conjTranspose U = U ∧ U * U = G := by
    let U : Matrix ι ι ℂ := CFC.sqrt G
    have h1 : Matrix.conjTranspose U = U :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)).star_eq
    have h2 : U * U = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
    exact ⟨U, h1, h2⟩
  obtain ⟨U, hU, hUU⟩ := hsq
  have hXX : (F * U) * Matrix.conjTranspose (F * U) = F * G * F := by
    rw [Matrix.conjTranspose_mul, hU, hF]
    rw [← Matrix.mul_assoc, ← hUU]
    noncomm_ring
  have hmain : (F * G * F * M).trace
      = ((F * U) * (Matrix.conjTranspose (F * U) * M)).trace := by
    rw [← hXX]
    noncomm_ring
  rw [hmain]
  refine le_trans (hs_cs (F * U) (Matrix.conjTranspose (F * U) * M)) ?_
  have hright : hs (Matrix.conjTranspose (F * U) * M) ≤ hs (Matrix.conjTranspose (F * U)) :=
    hs_mul_right hM (Matrix.conjTranspose (F * U))
  have hconj : hs (Matrix.conjTranspose (F * U)) = hs (F * U) := hs_conj (F * U)
  rw [hconj] at hright
  have hnn : 0 ≤ hs (F * U) := Real.sqrt_nonneg _
  have hmul : hs (F * U) * hs (Matrix.conjTranspose (F * U) * M)
      ≤ hs (F * U) * hs (F * U) :=
    mul_le_mul_of_nonneg_left hright hnn
  have hsq2 : hs (F * U) * hs (F * U)
      = ((F * U) * Matrix.conjTranspose (F * U)).trace.re := by
    unfold hs
    exact Real.mul_self_sqrt ((RCLike.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg
      (Matrix.posSemidef_self_mul_conjTranspose (F * U)))).1)
  rw [hsq2, hXX] at hmul
  exact hmul

-- Part 1: the weighted trace identity tr(F G_Ω F) = kappa * area(Ω).

noncomputable def areaS (A : Set (ℝ × ℝ)) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ

noncomputable def kappa (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ l ∈ Finset.range (L + 1), (f l) ^ 2 * (2 * (l : ℝ) + 1)) / (4 * Real.pi)

theorem mt_diag_trace {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (A : Matrix ι ι ℂ) :
    (Matrix.diagonal d * A * Matrix.diagonal d).trace = ∑ i : ι, d i * A i i * d i := by
  have h1 : (Matrix.diagonal d * A * Matrix.diagonal d).trace
      = ∑ i : ι, (Matrix.diagonal d * A * Matrix.diagonal d) i i := by
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [h1]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem mt_fin_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (h : ℕ → M) :
    (∑ l : Fin n, h (l : ℕ)) = ∑ l ∈ Finset.range n, h l := by
  symm
  refine Finset.sum_bij (fun l hl => (⟨l, Finset.mem_range.mp hl⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro l hl; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ hab; exact congrArg Fin.val hab
  · intro b hb; exact ⟨(b : ℕ), Finset.mem_range.mpr b.isLt, rfl⟩
  · intro l hl; rfl

theorem mt_sigma_ite {α : Type} [Fintype α] [DecidableEq α] {β : α → Type} [∀ a, Fintype (β a)]
    (l : α) (g : (Σ a : α, β a) → ℝ) :
    (∑ x : Σ a : α, β a, (if x.1 = l then g x else 0)) = ∑ b : β l, g ⟨l, b⟩ := by
  rw [Fintype.sum_sigma]
  have h : ∀ a : α, (∑ b : β a, (if a = l then g ⟨a, b⟩ else 0))
      = if a = l then ∑ b : β a, g ⟨a, b⟩ else 0 := by
    intro a
    by_cases h : a = l
    · subst h; simp
    · simp [h]
  conv_lhs => simp only [h]
  have h2 : ∑ a : α, (if a = l then ∑ b : β a, g ⟨a, b⟩ else 0) = ∑ b : β l, g ⟨l, b⟩ := by
    rw [Finset.sum_ite_eq']
    simp
  exact h2

theorem mt_fiber_filter (L : ℕ) (l : Fin (L + 1)) (g : SphereLib.Slepian.HarmonicIndex L → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
      g a) = ∑ k : Fin (2 * (l : ℕ) + 1), g ⟨l, k⟩ := by
  rw [Finset.sum_filter]
  have hiff : ∀ a : SphereLib.Slepian.HarmonicIndex L, ((a.1 : ℕ) = l) ↔ (a.1 = l) := by
    intro a
    rw [← Fin.val_eq_val]
  have h2 : (∑ a : SphereLib.Slepian.HarmonicIndex L, (if (a.1 : ℕ) = l then g a else 0))
      = ∑ a : SphereLib.Slepian.HarmonicIndex L, (if a.1 = l then g a else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [hiff]
  rw [h2]
  exact mt_sigma_ite l g

theorem mt_harmonic_fiber (L : ℕ) (l : Fin (L + 1)) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (∑ k : Fin (2 * (l : ℕ) + 1),
      ‖SphereLib.Slepian.sphericalHarmonic (⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L) θ φ‖ ^ 2)
      = (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
  have hadd := SphereLib.Internal.Service.lean_service.ADDDEG_whole.main L (l : ℕ) θ φ θ φ
    (Nat.lt_succ_iff.mp l.isLt) hθ0 hθπ hθ0 hθπ
  have hcos : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ * Real.cos (φ - φ) = 1 := by
    rw [sub_self, Real.cos_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hcos, SphereLib.Slepian.Internal.CapGram.t1_endpoint, mul_one] at hadd
  have hterm : ∀ a : SphereLib.Slepian.HarmonicIndex L,
      SphereLib.Slepian.sphericalHarmonic a θ φ * star (SphereLib.Slepian.sphericalHarmonic a θ φ)
        = ((‖SphereLib.Slepian.sphericalHarmonic a θ φ‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [mul_comm]
    exact star_mul_self _
  have hconv : (∑ a ∈ Finset.univ.filter
        (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
        SphereLib.Slepian.sphericalHarmonic a θ φ *
          star (SphereLib.Slepian.sphericalHarmonic a θ φ))
      = ((∑ a ∈ Finset.univ.filter
        (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
        ‖SphereLib.Slepian.sphericalHarmonic a θ φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact hterm a
  rw [hconv] at hadd
  have hkey : (∑ a ∈ Finset.univ.filter
        (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
        ‖SphereLib.Slepian.sphericalHarmonic a θ φ‖ ^ 2)
      = (2 * (l : ℝ) + 1) / (4 * Real.pi) :=
    Complex.ofReal_inj.mp hadd
  rw [← hkey]
  exact (mt_fiber_filter L l
    (fun a => ‖SphereLib.Slepian.sphericalHarmonic a θ φ‖ ^ 2)).symm

theorem mt_harmonic_full (L : ℕ) (f : ℕ → ℝ) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (∑ i : SphereLib.Slepian.HarmonicIndex L,
      (f (i.1 : ℕ)) ^ 2 * ‖SphereLib.Slepian.sphericalHarmonic i θ φ‖ ^ 2)
      = ∑ l ∈ Finset.range (L + 1), (f l) ^ 2 * (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
  rw [Fintype.sum_sigma]
  have h : ∀ l : Fin (L + 1),
      (∑ k : Fin (2 * (l : ℕ) + 1),
        (f ((⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L).1 : ℕ)) ^ 2 *
          ‖SphereLib.Slepian.sphericalHarmonic (⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L) θ φ‖ ^ 2)
      = (f (l : ℕ)) ^ 2 * (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
    intro l
    have h2 : (∑ k : Fin (2 * (l : ℕ) + 1),
        (f ((⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L).1 : ℕ)) ^ 2 *
          ‖SphereLib.Slepian.sphericalHarmonic (⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L) θ φ‖ ^ 2)
        = (f (l : ℕ)) ^ 2 *
            ∑ k : Fin (2 * (l : ℕ) + 1),
              ‖SphereLib.Slepian.sphericalHarmonic (⟨l, k⟩ : SphereLib.Slepian.HarmonicIndex L) θ φ‖ ^ 2 := by
      conv_lhs => simp only [Sigma.eta]
      rw [Finset.mul_sum]
    rw [h2, mt_harmonic_fiber L l θ φ hθ0 hθπ]
    ring
  simp only [h]
  exact mt_fin_sum_range (L + 1)
    (fun n => (f n) ^ 2 * (2 * (n : ℝ) + 1) / (4 * Real.pi))


-- Part 2: tr(F G_Ω F) = kappa * area(Ω).


theorem mt_pgI2_ofReal (g : ℝ → ℝ → ℝ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (fun θ φ => ((g θ φ : ℝ) : ℂ))
      = (((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ : ℝ) : ℂ)) := by
  show (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((g θ φ : ℝ) : ℂ))
    = (((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ : ℝ) : ℂ))
  have hfun : (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ((g θ φ : ℝ) : ℂ))
      = (fun θ : ℝ => (((∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ : ℝ) : ℂ))) :=
    funext fun θ => intervalIntegral.integral_ofReal
  rw [hfun]
  exact intervalIntegral.integral_ofReal

theorem mt_gram_diag (Ω : Set (ℝ × ℝ)) (L : ℕ) (i : SphereLib.Slepian.HarmonicIndex L) :
    SphereLib.Slepian.regionGram Ω L i i =
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
        (fun θ φ => ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ)) := by
  show SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA L Ω i i) = _
  apply SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_congr
  intro θ φ
  show ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ : ℝ) : ℂ) *
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ *
      star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ) *
      (Real.sin θ : ℂ)
    = (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ))
  have h1 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ *
      star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ)
      = ((‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]
    exact star_mul_self _
  have hall : ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ : ℝ) : ℂ) *
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ *
      star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ) *
      (Real.sin θ : ℂ)
      = (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ)) := by
    have hg : ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ : ℝ) : ℂ) *
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ *
        star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ) * (Real.sin θ : ℂ)
        = ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ : ℝ) : ℂ) *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ *
            star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ)) * (Real.sin θ : ℂ) := by
      ring
    rw [hg, h1, Complex.ofReal_mul, Complex.ofReal_mul]
  exact hall

theorem mt_pgI2_const_right (c : ℂ) (F : ℝ → ℝ → ℂ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (fun θ φ => F θ φ * c)
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 F * c := by
  have h : (fun θ φ => F θ φ * c) = (fun θ φ => c * F θ φ) := by
    funext θ φ; ring
  rw [h, SphereLib.Internal.Service.lean_service.MULTHS_whole.pgI2_const_mul]
  ring

theorem mt_pgI2_sum {ι : Type} [Fintype ι] (G : ι → ℝ → ℝ → ℂ)
    (h : ∀ i, MeasureTheory.Integrable
      (fun p : ℝ × ℝ => G i p.1 p.2) SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (fun θ φ => ∑ i : ι, G i θ φ)
      = ∑ i : ι, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 (G i) := by
  have hsum : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => ∑ i : ι, G i p.1 p.2)
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => h i)
  rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ hsum]
  have h2 : (∫ p : ℝ × ℝ, (∑ i : ι, G i p.1 p.2)
      ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox)
      = ∑ i : ι, (∫ p : ℝ × ℝ, G i p.1 p.2
        ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) :=
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ => h i)
  rw [h2]
  apply Finset.sum_congr rfl
  intro i _
  exact (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq (G i) (h i)).symm

theorem mt_pgI2_congr_box {F G : ℝ → ℝ → ℂ}
    (hF : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => F p.1 p.2) SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox)
    (hG : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => G p.1 p.2) SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox)
    (h : ∀ θ φ, 0 ≤ θ → θ ≤ Real.pi → F θ φ = G θ φ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 F
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2 G := by
  rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ hF,
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ hG]
  refine MeasureTheory.integral_congr_ae ?_
  have hmem : ∀ᵐ p : ℝ × ℝ
      ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox,
      p ∈ Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi) := by
    have he : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox
        = MeasureTheory.volume.restrict
            (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
      rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox,
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgM,
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgN,
        MeasureTheory.Measure.prod_restrict,
        MeasureTheory.Measure.volume_eq_prod]
    rw [he]
    exact MeasureTheory.ae_restrict_mem
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)
  refine hmem.mono ?_
  intro p hp
  exact h p.1 p.2 (le_of_lt hp.1.1) hp.1.2

theorem mt_norm_ofReal (x : ℝ) : ‖((x : ℝ) : ℂ)‖ = |x| := by simp

theorem mt_chi_nonneg (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) :
    0 ≤ SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ := by
  change 0 ≤ Set.indicator Ω (fun _ => (1 : ℝ)) (θ, φ)
  exact Set.indicator_nonneg (fun a _ => zero_le_one) (θ, φ)

theorem mt_chi_le_one (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ ≤ 1 := by
  by_cases h : (θ, φ) ∈ Ω
  · simp [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, h]
  · have := mt_chi_nonneg Ω θ φ
    simp [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, h] at this ⊢

theorem mt_chi_abs (Ω : Set (ℝ × ℝ)) (θ φ : ℝ) :
    |SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ|
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ :=
  abs_of_nonneg (mt_chi_nonneg Ω θ φ)

theorem mt_chi_meas {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) :
    Measurable (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2) := by
  have h : (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2)
      = (fun p : ℝ × ℝ => Ω.indicator (fun _ => (1 : ℝ)) p) := by
    funext p
    rfl
  rw [h]
  exact Measurable.indicator measurable_const hΩ

theorem mt_integ_measurable (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (i : SphereLib.Slepian.HarmonicIndex L) :
    Measurable (fun p : ℝ × ℝ =>
      ((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ)) : ℝ) : ℂ)) := by
  have hy : Measurable (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2) :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY_measurable L i
  have hn2 : Measurable (fun p : ℝ × ℝ =>
      ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2) := by
    have h : (fun p : ℝ × ℝ =>
        ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2)
        = (fun p : ℝ × ℝ =>
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖) := by
      funext p; ring
    rw [h]
    exact (continuous_norm.measurable.comp hy).mul (continuous_norm.measurable.comp hy)
  have hb : Measurable (fun p : ℝ × ℝ =>
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
        ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
        Real.sin p.1) :=
    Measurable.mul (Measurable.mul (mt_chi_meas hΩ) hn2)
      (Real.measurable_sin.comp measurable_fst)
  have h1 : (fun p : ℝ × ℝ =>
      ((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ)) : ℝ) : ℂ))
      = (fun p : ℝ × ℝ =>
        (((((f (i.1 : ℕ)) ^ 2) : ℝ) : ℂ)) *
          (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
            Real.sin p.1 : ℝ) : ℂ))) := by
    funext p
    rw [Complex.ofReal_mul]
  rw [h1]
  exact Measurable.mul (measurable_const (a := (((((f (i.1 : ℕ)) ^ 2) : ℝ) : ℂ))))
    (Complex.measurable_ofReal.comp hb)

theorem mt_integ_bound (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ))
    (i : SphereLib.Slepian.HarmonicIndex L) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ,
      ‖((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ)) : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgU_bound L i i
  refine ⟨|((f (i.1 : ℕ)) ^ 2)| * M, ?_⟩
  intro p
  have hY : ‖star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2) *
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2 * ((Real.sin p.1 : ℝ) : ℂ)‖
      = ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 * |Real.sin p.1| := by
    have h2 : star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2) *
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2
        = ((‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 : ℝ) : ℂ) :=
      star_mul_self _
    have hg : star (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2) *
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2 * ((Real.sin p.1 : ℝ) : ℂ)
        = (((‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ) : ℂ)) := by
      rw [h2, Complex.ofReal_mul]
    rw [hg, mt_norm_ofReal, abs_mul,
      abs_of_nonneg (sq_nonneg ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖)]
  have hnorm : ‖((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ)) : ℝ) : ℂ)‖
      = |((f (i.1 : ℕ)) ^ 2)| *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
            |Real.sin p.1|) := by
    rw [mt_norm_ofReal, abs_mul, abs_mul, abs_mul, mt_chi_abs,
      abs_of_nonneg (sq_nonneg ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖)]
  rw [hnorm]
  have hprod : 0 ≤ ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
      |Real.sin p.1| :=
    mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hle : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
      ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 * |Real.sin p.1|
      ≤ ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 * |Real.sin p.1| := by
    nlinarith [mt_chi_le_one Ω p.1 p.2, hprod]
  have hfin : |((f (i.1 : ℕ)) ^ 2)| *
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
        ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 * |Real.sin p.1|)
      ≤ |((f (i.1 : ℕ)) ^ 2)| * (‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2
        * |Real.sin p.1|) :=
    mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hlast : |((f (i.1 : ℕ)) ^ 2)| * (‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2
      * |Real.sin p.1|) ≤ |((f (i.1 : ℕ)) ^ 2)| * M := by
    have this := hM p.1 p.2
    rw [hY] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  linarith

theorem mt_integ_integrable (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (i : SphereLib.Slepian.HarmonicIndex L) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      ((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i p.1 p.2‖ ^ 2 *
          Real.sin p.1 : ℝ)) : ℝ) : ℂ))
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox := by
  obtain ⟨M, hM⟩ := mt_integ_bound L f Ω i
  exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box
    (mt_integ_measurable L f Ω hΩ i) hM

theorem mt_entry (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) (i : SphereLib.Slepian.HarmonicIndex L) :
    (((f (i.1 : ℕ) : ℝ) : ℂ)) * SphereLib.Slepian.regionGram Ω L i i * (((f (i.1 : ℕ) : ℝ) : ℂ))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => ((((f (i.1 : ℕ)) ^ 2 *
            (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
              ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
              Real.sin θ : ℝ)) : ℝ) : ℂ)) := by
  rw [mt_gram_diag]
  have h1 : (((((f (i.1 : ℕ) : ℝ) : ℂ))) *
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ)) *
        (((((f (i.1 : ℕ) : ℝ) : ℂ)))))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => (((((f (i.1 : ℕ) : ℝ) : ℂ))) *
            (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
              ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 * Real.sin θ : ℝ) : ℂ)) *
            (((((f (i.1 : ℕ) : ℝ) : ℂ)))))) := by
    rw [← SphereLib.Internal.Service.lean_service.MULTHS_whole.pgI2_const_mul,
      ← mt_pgI2_const_right]
  rw [h1]
  apply SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_congr
  intro θ φ
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact Complex.ofReal_inj.mpr (by ring)

theorem mt_pgY_eq (L : ℕ) (i : SphereLib.Slepian.HarmonicIndex L) (θ φ : ℝ) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ
      = SphereLib.Slepian.sphericalHarmonic i θ φ := rfl

theorem mt_pointwise (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (∑ i : SphereLib.Slepian.HarmonicIndex L,
      ((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
          Real.sin θ : ℝ)) : ℝ) : ℂ))
      = ((((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ * kappa L f *
            Real.sin θ : ℝ) : ℝ) : ℂ)) := by
  have hreal : (∑ i : SphereLib.Slepian.HarmonicIndex L,
      ((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
          Real.sin θ)))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ * kappa L f * Real.sin θ := by
    have hfac : ∀ i : SphereLib.Slepian.HarmonicIndex L,
        ((f (i.1 : ℕ)) ^ 2 *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
            Real.sin θ))
          = (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ * Real.sin θ) *
            ((f (i.1 : ℕ)) ^ 2 *
              ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2) := by
      intro i
      ring
    conv_lhs => simp only [hfac]
    rw [← Finset.mul_sum]
    have h3 : (∑ i : SphereLib.Slepian.HarmonicIndex L,
        (f (i.1 : ℕ)) ^ 2 * ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2)
        = kappa L f := by
      simp only [mt_pgY_eq]
      have hmain := mt_harmonic_full L f θ φ hθ0 hθπ
      rw [hmain]
      unfold kappa
      rw [← Finset.sum_div]
    rw [h3]
    ring
  rw [← Complex.ofReal_sum]
  exact Complex.ofReal_inj.mpr hreal

theorem mt_weighted_trace (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) :
    ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L *
        SphereLib.Slepian.degreeMultiplier L f).trace)
      = (((kappa L f * areaS Ω : ℝ) : ℂ)) := by
  let d : SphereLib.Slepian.HarmonicIndex L → ℂ := fun a => ((f (a.1 : ℕ) : ℝ) : ℂ)
  have hF : SphereLib.Slepian.degreeMultiplier L f = Matrix.diagonal d := rfl
  rw [hF, mt_diag_trace]
  have hterm : ∀ i : SphereLib.Slepian.HarmonicIndex L,
      d i * SphereLib.Slepian.regionGram Ω L i i * d i
        = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
            (fun θ φ => ((((f (i.1 : ℕ)) ^ 2 *
              (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
                ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
                Real.sin θ : ℝ)) : ℝ) : ℂ)) := by
    intro i
    have hd : d i = (((f (i.1 : ℕ) : ℝ) : ℂ)) := rfl
    rw [hd]
    exact mt_entry L f Ω i
  conv_lhs => simp only [hterm]
  have hsum : (∑ i : SphereLib.Slepian.HarmonicIndex L,
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => ((((f (i.1 : ℕ)) ^ 2 *
            (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
              ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
              Real.sin θ : ℝ)) : ℝ) : ℂ)))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => ∑ i : SphereLib.Slepian.HarmonicIndex L,
            ((((f (i.1 : ℕ)) ^ 2 *
              (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
                ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
                Real.sin θ : ℝ)) : ℝ) : ℂ)) := by
    symm
    exact mt_pgI2_sum
      (fun i θ φ => ((((f (i.1 : ℕ)) ^ 2 *
        (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
          Real.sin θ : ℝ)) : ℝ) : ℂ))
      (fun i => mt_integ_integrable L f Ω hΩ i)
  rw [hsum]
  have hpoint : ∀ θ φ, 0 ≤ θ → θ ≤ Real.pi →
      (∑ i : SphereLib.Slepian.HarmonicIndex L,
        ((((f (i.1 : ℕ)) ^ 2 *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
            Real.sin θ : ℝ)) : ℝ) : ℂ))
      = ((((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ * kappa L f *
            Real.sin θ : ℝ) : ℝ) : ℂ)) := by
    intro θ φ h0 h1
    exact mt_pointwise L f Ω θ φ h0 h1
  have hfour : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (fun θ φ => ∑ i : SphereLib.Slepian.HarmonicIndex L,
        ((((f (i.1 : ℕ)) ^ 2 *
          (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            ‖SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgY L i θ φ‖ ^ 2 *
            Real.sin θ : ℝ)) : ℝ) : ℂ))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => ((((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            kappa L f * Real.sin θ : ℝ) : ℝ) : ℂ))) := by
    refine mt_pgI2_congr_box ?_ ?_ hpoint
    · exact MeasureTheory.integrable_finsetSum Finset.univ
        (fun i _ => mt_integ_integrable L f Ω hΩ i)
    · have hmeas : Measurable (fun p : ℝ × ℝ =>
          (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            kappa L f * Real.sin p.1 : ℝ) : ℂ))) :=
        Complex.measurable_ofReal.comp
          (Measurable.mul (Measurable.mul (mt_chi_meas hΩ) measurable_const)
            (Real.measurable_sin.comp measurable_fst))
      have hbound : ∀ p : ℝ × ℝ,
          ‖((((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            kappa L f * Real.sin p.1 : ℝ) : ℂ)))‖ ≤ |kappa L f| := by
        intro p
        rw [mt_norm_ofReal]
        have h1 : |SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            kappa L f * Real.sin p.1|
            = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
              |kappa L f| * |Real.sin p.1| := by
          rw [abs_mul, abs_mul, mt_chi_abs]
        rw [h1]
        have hb1 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            |kappa L f| ≤ |kappa L f| := by
          nlinarith [mt_chi_le_one Ω p.1 p.2, mt_chi_nonneg Ω p.1 p.2,
            abs_nonneg (kappa L f)]
        have hb2 : (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω p.1 p.2 *
            |kappa L f|) * |Real.sin p.1| ≤ |kappa L f| := by
          have h3 := mul_le_mul hb1 (Real.abs_sin_le_one p.1)
            (abs_nonneg (Real.sin p.1)) (abs_nonneg (kappa L f))
          rw [mul_one] at h3
          exact h3
        exact hb2
      exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box hmeas hbound
  rw [hfour]
  have hconst : (fun θ φ => ((((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
          kappa L f * Real.sin θ : ℝ) : ℝ) : ℂ)))
      = (fun θ φ => (((kappa L f : ℝ) : ℂ)) *
          (((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi Ω θ φ *
            Real.sin θ : ℝ) : ℂ))) := by
    funext θ φ
    simp only [Complex.ofReal_mul]
    ring
  rw [hconst, SphereLib.Internal.Service.lean_service.MULTHS_whole.pgI2_const_mul]
  rw [mt_pgI2_ofReal]
  rw [Complex.ofReal_mul]
  rfl

-- Part 3: matrix algebra infrastructure for the trace telescope.

-- 3a: contractions of the letters.

theorem mt_psd_gram (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    mpsd (SphereLib.Slepian.regionGram Ω L) := by
  have h := SphereLib.Internal.Service.lean_service.SEPADD_whole.pgG_pos L Ω hΩ
  rw [SphereLib.Internal.Service.lean_service.RGRAM_whole.regionGram_eq_pgG]
  exact h

theorem mt_psd_gram_compl (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    mpsd ((1 : Matrix (SphereLib.Slepian.HarmonicIndex L)
        (SphereLib.Slepian.HarmonicIndex L) ℂ) - SphereLib.Slepian.regionGram Ω L) := by
  have hcompl := SphereLib.Internal.Service.lean_service.RGRAM_whole.gram_add_compl Ω L hΩ
  have h1 : SphereLib.Slepian.regionGram Ωᶜ L
      = (1 : Matrix (SphereLib.Slepian.HarmonicIndex L)
          (SphereLib.Slepian.HarmonicIndex L) ℂ) - SphereLib.Slepian.regionGram Ω L :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hcompl)
  rw [← h1]
  exact mt_psd_gram Ωᶜ L (MeasurableSet.compl hΩ)

theorem mt_contract_gram (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    contract (SphereLib.Slepian.regionGram Ω L) :=
  contract_psd (mt_psd_gram Ω L hΩ) (mt_psd_gram_compl Ω L hΩ)

theorem mt_herm_F (L : ℕ) (f : ℕ → ℝ) :
    Matrix.conjTranspose (SphereLib.Slepian.degreeMultiplier L f)
      = SphereLib.Slepian.degreeMultiplier L f :=
  SphereLib.Internal.Service.lean_service.SCALARSIGN_whole.sc_star_dmul L f

theorem mt_contract_F (L : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    contract (SphereLib.Slepian.degreeMultiplier L f) := by
  have hd : SphereLib.Slepian.degreeMultiplier L f
      = Matrix.diagonal (fun a : SphereLib.Slepian.HarmonicIndex L =>
        (((f (a.1 : ℕ) : ℝ) : ℂ))) := rfl
  rw [hd]
  refine contract_diagonal (fun i => ?_)
  rw [mt_norm_ofReal, abs_of_nonneg (hf (i.1 : ℕ)).1]
  exact (hf (i.1 : ℕ)).2

-- 3b: cyclic trace for powers and the power telescope.

theorem mt_pow_swap {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (k : ℕ) :
    ((A * B) ^ (k + 1)) = A * (B * A) ^ k * B := by
  induction k with
  | zero => rw [pow_zero, pow_one, mul_one]
  | succ m ihm =>
    rw [pow_succ, ihm, pow_succ]
    noncomm_ring

theorem mt_trace_swap_pow {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => rw [pow_zero, pow_zero]
  | succ m =>
    rw [mt_pow_swap A B m]
    rw [Matrix.trace_mul_comm]
    rw [← Matrix.mul_assoc, ← pow_succ']

theorem mt_tel_gen {n : Type} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) (k : ℕ) :
    P ^ k - Q ^ k = ∑ j ∈ Finset.range k, Q ^ j * (P - Q) * P ^ (k - 1 - j) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, sub_self, Finset.range_zero, Finset.sum_empty]
  | succ m ihm =>
    have hstep : P ^ (m + 1) - Q ^ (m + 1)
        = (P ^ m - Q ^ m) * P + Q ^ m * (P - Q) := by noncomm_ring
    rw [hstep, ihm]
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range m,
        (Q ^ j * (P - Q) * P ^ (m - 1 - j)) * P
          = Q ^ j * (P - Q) * P ^ ((m + 1) - 1 - j) := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      have hpow : P ^ (m - 1 - j) * P = P ^ ((m + 1) - 1 - j) := by
        rw [← pow_succ]
        have h1 : (m - 1 - j) + 1 = m - j := by omega
        have h2 : (m + 1) - 1 - j = m - j := by omega
        rw [h1, h2]
      rw [mul_assoc, hpow]
    have hsum : (∑ j ∈ Finset.range m, (Q ^ j * (P - Q) * P ^ (m - 1 - j)) * P)
        = ∑ j ∈ Finset.range m, Q ^ j * (P - Q) * P ^ ((m + 1) - 1 - j) :=
      Finset.sum_congr rfl hterm
    rw [hsum]
    have hm : (m + 1) - 1 - m = 0 := by omega
    have hlast : Q ^ m * (P - Q) = Q ^ m * (P - Q) * P ^ ((m + 1) - 1 - m) := by
      rw [hm, pow_zero, mul_one]
    rw [hlast, ← Finset.sum_range_succ]

theorem mt_two_factor {n : Type} [Fintype n] [DecidableEq n]
    (A B B' : Matrix n n ℂ) (k : ℕ) :
    ((A * B) ^ k).trace - ((A * B') ^ k).trace
      = ∑ j ∈ Finset.range k,
        (((A * B') ^ j * A * (B - B')) * (A * B) ^ (k - 1 - j)).trace := by
  have hdiff : (A * B) - (A * B') = A * (B - B') := by noncomm_ring
  have hgen := mt_tel_gen (A * B) (A * B') k
  rw [hdiff] at hgen
  have htr := congrArg Matrix.trace hgen
  rw [Matrix.trace_sub, Matrix.trace_sum] at htr
  refine htr.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [← mul_assoc]

-- 3c: cyclic rotations of trace products and the two-sided key bound.

theorem mt_rot3 {n : Type} [Fintype n] [DecidableEq n]
    (X Y Z : Matrix n n ℂ) : (X * Y * Z).trace = (Y * Z * X).trace := by
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc]

theorem mt_key2 {n : Type} [Fintype n] [DecidableEq n]
    {F G : Matrix n n ℂ} (hF : Matrix.conjTranspose F = F) (hG : mpsd G)
    (M1 M2 : Matrix n n ℂ) (hM1 : contract M1) (hM2 : contract M2) :
    ‖((M1 * (F * G * F)) * M2).trace‖ ≤ ((F * G * F).trace).re := by
  have hrot : ((M1 * (F * G * F)) * M2).trace = ((F * G * F) * (M2 * M1)).trace := by
    rw [mt_rot3]
    congr 1
    rw [mul_assoc]
  rw [hrot]
  exact key_trace hF hG (M2 * M1) (contract_mul hM2 hM1)

-- 3d: Gram additivity and Gram differences.

theorem mt_gram_union (L : ℕ) (A B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hDisj : Disjoint A B) :
    SphereLib.Slepian.regionGram (A ∪ B) L
      = SphereLib.Slepian.regionGram A L + SphereLib.Slepian.regionGram B L :=
  SphereLib.Internal.Service.lean_service.SEPADD_whole.pgG_union L A B hA hB hDisj

theorem mt_set_split (A B : Set (ℝ × ℝ)) :
    A = (A \ B) ∪ (A ∩ B) := by
  apply Set.ext
  intro x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  tauto

theorem mt_disj_sdiff_inter (A B : Set (ℝ × ℝ)) :
    Disjoint (A \ B) (A ∩ B) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.ext
  intro x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]
  tauto

theorem mt_gram_diff (L : ℕ) (A B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    SphereLib.Slepian.regionGram A L - SphereLib.Slepian.regionGram B L
      = SphereLib.Slepian.regionGram (A \ B) L - SphereLib.Slepian.regionGram (B \ A) L := by
  have hd1 : Disjoint (A \ B) (A ∩ B) := mt_disj_sdiff_inter A B
  have hBA : B ∩ A = A ∩ B := by ext x; simp [and_comm]
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [← hBA]
    exact mt_disj_sdiff_inter B A
  have hsA : MeasurableSet (A \ B) := MeasurableSet.diff hA hB
  have hsB : MeasurableSet (B \ A) := MeasurableSet.diff hB hA
  have hi : MeasurableSet (A ∩ B) := MeasurableSet.inter hA hB
  have hAeq : SphereLib.Slepian.regionGram A L
      = SphereLib.Slepian.regionGram (A \ B) L + SphereLib.Slepian.regionGram (A ∩ B) L := by
    conv_lhs => rw [mt_set_split A B]
    exact mt_gram_union L (A \ B) (A ∩ B) hsA hi hd1
  have hBeq : SphereLib.Slepian.regionGram B L
      = SphereLib.Slepian.regionGram (B \ A) L + SphereLib.Slepian.regionGram (A ∩ B) L := by
    conv_lhs => rw [mt_set_split B A]
    rw [hBA]
    exact mt_gram_union L (B \ A) (A ∩ B) hsB hi hd2
  rw [hAeq, hBeq]
  abel

-- 3e: area additivity (through the pgI2 machinery of Part 2).

theorem mt_area_pgi2 (A : Set (ℝ × ℝ)) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (fun θ φ => (((A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ : ℝ) : ℂ)))
      = (((areaS A : ℝ) : ℂ)) :=
  mt_pgI2_ofReal (fun θ φ => A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ)

theorem mt_area_integrable (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      (((A.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ)))
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      (((A.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ))) :=
    Complex.measurable_ofReal.comp
      (Measurable.mul (mt_chi_meas hA) (Real.measurable_sin.comp measurable_fst))
  have hbound : ∀ p : ℝ × ℝ,
      ‖((((A.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ)))‖ ≤ 1 := by
    intro p
    rw [mt_norm_ofReal, abs_mul]
    show |SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi A p.1 p.2| * |Real.sin p.1| ≤ 1
    rw [mt_chi_abs]
    nlinarith [mt_chi_le_one A p.1 p.2, mt_chi_nonneg A p.1 p.2,
      Real.abs_sin_le_one p.1, abs_nonneg (Real.sin p.1)]
  exact SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box hmeas hbound

theorem mt_chi_union (A B : Set (ℝ × ℝ)) (hDisj : Disjoint A B) (θ φ : ℝ) :
    ((A ∪ B).indicator (fun _ => (1 : ℝ)) (θ, φ))
      = A.indicator (fun _ => (1 : ℝ)) (θ, φ) + B.indicator (fun _ => (1 : ℝ)) (θ, φ) := by
  by_cases h1 : (θ, φ) ∈ A
  · have h2 : (θ, φ) ∉ B := by
      intro hb
      have hbot : (θ, φ) ∈ (⊥ : Set (ℝ × ℝ)) := hDisj.le_bot ⟨h1, hb⟩
      simp at hbot
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_union, h1, h2]
  · by_cases h2 : (θ, φ) ∈ B
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_union, h1, h2]
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_union, h1, h2]

theorem mt_area_add (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hDisj : Disjoint A B) : areaS (A ∪ B) = areaS A + areaS B := by
  have hpoint : ∀ p : ℝ × ℝ,
      (((((A ∪ B).indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ)))
        = (((A.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ))
          + (((B.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ)) := by
    intro p
    rw [mt_chi_union A B hDisj p.1 p.2, add_mul]
    simp only [Complex.ofReal_add]
  have hsum : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      (((A.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ))
        + (((B.indicator (fun _ => (1 : ℝ)) (p.1, p.2) * Real.sin p.1 : ℝ) : ℂ)))
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox :=
    (mt_area_integrable A hA).add (mt_area_integrable B hB)
  have hkey : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (fun θ φ => (((A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ : ℝ) : ℂ)))
        + SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
      (fun θ φ => (((B.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ : ℝ) : ℂ)))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2
          (fun θ φ => (((((A ∪ B).indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ : ℝ) : ℂ)))) := by
    rw [SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ (mt_area_integrable A hA),
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ (mt_area_integrable B hB),
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI2_eq _ (mt_area_integrable (A ∪ B) (MeasurableSet.union hA hB))]
    have hadd := MeasureTheory.integral_add (mt_area_integrable A hA) (mt_area_integrable B hB)
    rw [← hadd]
    refine MeasureTheory.integral_congr_ae ?_
    exact MeasureTheory.ae_of_all _ (fun p => (hpoint p).symm)
  have h2 : (((areaS A + areaS B : ℝ) : ℂ))
      = (((areaS (A ∪ B) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, ← mt_area_pgi2 A, ← mt_area_pgi2 B,
      ← mt_area_pgi2 (A ∪ B)]
    exact hkey
  exact (Complex.ofReal_inj.mp h2).symm

theorem mt_area_symm (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    areaS (symmDiff A B) = areaS (A \ B) + areaS (B \ A) := by
  have hdef : symmDiff A B = (A \ B) ∪ (B \ A) := by
    rw [symmDiff_def]
    rfl
  rw [hdef]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    apply Set.ext
    intro x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]
    tauto
  exact mt_area_add (A \ B) (B \ A) (MeasurableSet.diff hA hB) (MeasurableSet.diff hB hA)
    hdisj

theorem mt_area_nonneg (A : Set (ℝ × ℝ)) : 0 ≤ areaS A := by
  unfold areaS
  refine intervalIntegral.integral_nonneg Real.pi_nonneg ?_
  intro θ hθ
  have hsin : 0 ≤ Real.sin θ := by
    exact Real.sin_nonneg_of_mem_Icc ⟨(Set.mem_Icc.mp hθ).1, (Set.mem_Icc.mp hθ).2⟩
  refine intervalIntegral.integral_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) ?_
  intro φ hφ
  exact mul_nonneg (Set.indicator_nonneg (fun a _ => zero_le_one) (θ, φ)) hsin

-- 3f: the weighted trace identity, real form.

theorem mt_weighted_trace_re (L : ℕ) (f : ℕ → ℝ) (Ω : Set (ℝ × ℝ))
    (hΩ : MeasurableSet Ω) :
    ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L *
        SphereLib.Slepian.degreeMultiplier L f).trace).re
      = kappa L f * areaS Ω := by
  have h := mt_weighted_trace L f Ω hΩ
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  exact h2

-- 3g: kappa bound.

theorem mt_kappa_le (L : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    kappa L f
      ≤ ((∑ l ∈ (Finset.range (L + 1)).filter (fun l => f l ≠ 0),
        (2 * (l : ℝ) + 1)) / (4 * Real.pi)) := by
  unfold kappa
  have hterm : ∀ l ∈ Finset.range (L + 1),
      (f l) ^ 2 * (2 * (l : ℝ) + 1)
        ≤ (if f l ≠ 0 then (2 * (l : ℝ) + 1) else 0) := by
    intro l hl
    by_cases h : f l = 0
    · rw [h]
      simp
    · rw [if_pos h]
      have h1 : (f l) ^ 2 ≤ 1 := by
        have h2 := (hf l).2
        have h3 := (hf l).1
        nlinarith
      have h4 : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
      nlinarith
  have hsum : (∑ l ∈ Finset.range (L + 1), (f l) ^ 2 * (2 * (l : ℝ) + 1))
      ≤ ∑ l ∈ Finset.range (L + 1), (if f l ≠ 0 then (2 * (l : ℝ) + 1) else 0) :=
    Finset.sum_le_sum hterm
  have hfilter : (∑ l ∈ Finset.range (L + 1),
        (if f l ≠ 0 then (2 * (l : ℝ) + 1) else 0))
      = (∑ l ∈ (Finset.range (L + 1)).filter (fun l => f l ≠ 0), (2 * (l : ℝ) + 1)) := by
    rw [Finset.sum_filter]
  rw [hfilter] at hsum
  refine div_le_div_of_nonneg_right hsum ?_
  positivity

-- 3h: the generic term bound.

theorem mt_term_le (L : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1)
    (S T : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (GX GY GY' : Matrix (SphereLib.Slepian.HarmonicIndex L)
      (SphereLib.Slepian.HarmonicIndex L) ℂ)
    (hGX : contract GX) (hGY : contract GY) (hGY' : contract GY')
    (hdiff : GY - GY' = SphereLib.Slepian.regionGram S L
      - SphereLib.Slepian.regionGram T L)
    (j m : ℕ) :
    ‖((((GX * SphereLib.Slepian.degreeMultiplier L f)
          * (GY' * SphereLib.Slepian.degreeMultiplier L f)) ^ j
        * (GX * SphereLib.Slepian.degreeMultiplier L f)
        * ((GY * SphereLib.Slepian.degreeMultiplier L f)
          - (GY' * SphereLib.Slepian.degreeMultiplier L f)))
        * ((GX * SphereLib.Slepian.degreeMultiplier L f)
          * (GY * SphereLib.Slepian.degreeMultiplier L f)) ^ m).trace‖ ≤
      kappa L f * (areaS S + areaS T) := by
  set Fm := SphereLib.Slepian.degreeMultiplier L f with hFm
  set A := GX * Fm with hA
  set B := GY * Fm with hB
  set B' := GY' * Fm with hB'
  set GS := SphereLib.Slepian.regionGram S L with hGS
  set GT := SphereLib.Slepian.regionGram T L with hGT
  have hF : Matrix.conjTranspose Fm = Fm := mt_herm_F L f
  have hGSm : mpsd GS := mt_psd_gram S L hS
  have hGTm : mpsd GT := mt_psd_gram T L hT
  have hFmC : contract Fm := mt_contract_F L f hf
  have hAc : contract A := contract_mul hGX hFmC
  have hB'c : contract B' := contract_mul hGY' hFmC
  have hBc : contract B := contract_mul hGY hFmC
  have hQc : contract (A * B') := contract_mul hAc hB'c
  have hPc : contract (A * B) := contract_mul hAc hBc
  have hQM : contract ((A * B') ^ j * GX) :=
    contract_mul (contract_pow hQc j) hGX
  have hPM : contract ((A * B) ^ m) := contract_pow hPc m
  have hterm : (((A * B') ^ j * A * (B - B')) * (A * B) ^ m)
      = (((A * B') ^ j * GX) * (Fm * GS * Fm)) * (A * B) ^ m
        - (((A * B') ^ j * GX) * (Fm * GT * Fm)) * (A * B) ^ m := by
    have e1 : (A * B') ^ j * A * (B - B') = (A * B') ^ j * (A * (B - B')) :=
      Matrix.mul_assoc _ _ _
    have e2 : A * (B - B') = GX * (Fm * (GY - GY') * Fm) := by
      rw [hA, hB, hB']
      noncomm_ring
    have e3 : (A * B') ^ j * (GX * (Fm * (GY - GY') * Fm))
        = ((A * B') ^ j * GX) * (Fm * (GY - GY') * Fm) :=
      (Matrix.mul_assoc _ _ _).symm
    have e4 : Fm * (GY - GY') * Fm = Fm * GS * Fm - Fm * GT * Fm := by
      rw [hdiff]
      noncomm_ring
    rw [e1, e2, e3, e4]
    noncomm_ring
  rw [hterm, Matrix.trace_sub]
  refine le_trans (norm_sub_le _ _) ?_
  have h1 : ‖((((A * B') ^ j * GX) * (Fm * GS * Fm)) * (A * B) ^ m).trace‖
      ≤ ((Fm * GS * Fm).trace).re :=
    mt_key2 hF hGSm ((A * B') ^ j * GX) ((A * B) ^ m) hQM hPM
  have h1b : ‖((((A * B') ^ j * GX) * (Fm * GS * Fm)) * (A * B) ^ m).trace‖
      ≤ (kappa L f * areaS S) := by
    refine le_trans h1 ?_
    rw [hFm, hGS]
    rw [mt_weighted_trace_re L f S hS]
  have h2 : ‖((((A * B') ^ j * GX) * (Fm * GT * Fm)) * (A * B) ^ m).trace‖
      ≤ ((Fm * GT * Fm).trace).re :=
    mt_key2 hF hGTm ((A * B') ^ j * GX) ((A * B) ^ m) hQM hPM
  have h2b : ‖((((A * B') ^ j * GX) * (Fm * GT * Fm)) * (A * B) ^ m).trace‖
      ≤ (kappa L f * areaS T) := by
    refine le_trans h2 ?_
    rw [hFm, hGT]
    rw [mt_weighted_trace_re L f T hT]
  linarith

-- Part 4: the two telescopes and final assembly.

theorem mt_swap_I (I O : Set (ℝ × ℝ)) (L n : ℕ) (f : ℕ → ℝ) :
    ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L) ^ n).trace
      = ((((SphereLib.Slepian.regionGram O L * SphereLib.Slepian.degreeMultiplier L f)
          * (SphereLib.Slepian.regionGram I L * SphereLib.Slepian.degreeMultiplier L f)) ^ n).trace) := by
  set Fm := SphereLib.Slepian.degreeMultiplier L f with hFm
  set GO := SphereLib.Slepian.regionGram O L with hGO
  set GI := SphereLib.Slepian.regionGram I L with hGI
  have e0 : Fm * GO * Fm * GI = Fm * (GO * Fm * GI) := by noncomm_ring
  rw [e0]
  have e1 : (GO * Fm * GI) * Fm = (GO * Fm) * (GI * Fm) := by noncomm_ring
  rw [← e1]
  exact mt_trace_swap_pow Fm (GO * Fm * GI) n

theorem mt_swap_U (I O : Set (ℝ × ℝ)) (L n : ℕ) (f : ℕ → ℝ) :
    ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L) ^ n).trace
      = ((((SphereLib.Slepian.regionGram I L * SphereLib.Slepian.degreeMultiplier L f)
          * (SphereLib.Slepian.regionGram O L * SphereLib.Slepian.degreeMultiplier L f)) ^ n).trace) := by
  set Fm := SphereLib.Slepian.degreeMultiplier L f with hFm
  set GO := SphereLib.Slepian.regionGram O L with hGO
  set GI := SphereLib.Slepian.regionGram I L with hGI
  have e0 : Fm * GO * Fm * GI = (Fm * GO * Fm) * GI := by noncomm_ring
  rw [e0]
  have e1 : GI * (Fm * GO * Fm) = (GI * Fm) * (GO * Fm) := by noncomm_ring
  rw [← e1]
  exact mt_trace_swap_pow (Fm * GO * Fm) GI n

theorem mt_norm_sum_le {ι : Type} (s : Finset ι) (g : ι → ℂ) (C : ℝ)
    (h : ∀ i ∈ s, ‖g i‖ ≤ C) : ‖∑ i ∈ s, g i‖ ≤ (s.card : ℝ) * C := by
  refine le_trans (norm_sum_le _ _) ?_
  have h2 : ∑ i ∈ s, ‖g i‖ ≤ ∑ i ∈ s, C := Finset.sum_le_sum h
  rw [Finset.sum_const] at h2
  rw [nsmul_eq_mul] at h2
  exact h2

theorem mt_main_core (I I' O O' : Set (ℝ × ℝ)) (L n : ℕ) (f : ℕ → ℝ)
    (hI : MeasurableSet I) (hI' : MeasurableSet I') (hO : MeasurableSet O) (hO' : MeasurableSet O')
    (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    ‖((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
          SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L) ^ n).trace
      - ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O' L *
          SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I' L) ^ n).trace‖ ≤
      (n : ℝ) * kappa L f * (areaS (symmDiff I I') + areaS (symmDiff O O')) := by
  set Fm := SphereLib.Slepian.degreeMultiplier L f with hFm
  set GO := SphereLib.Slepian.regionGram O L with hGO
  set GO' := SphereLib.Slepian.regionGram O' L with hGO'
  set GI := SphereLib.Slepian.regionGram I L with hGI
  set GI' := SphereLib.Slepian.regionGram I' L with hGI'
  have hA1 : ((Fm * GO * Fm * GI) ^ n).trace
      = (((GO * Fm) * (GI * Fm)) ^ n).trace := mt_swap_I I O L n f
  have hA2 : ((Fm * GO * Fm * GI') ^ n).trace
      = (((GO * Fm) * (GI' * Fm)) ^ n).trace := mt_swap_I I' O L n f
  have hA3 : ((Fm * GO * Fm * GI') ^ n).trace
      = (((GI' * Fm) * (GO * Fm)) ^ n).trace := mt_swap_U I' O L n f
  have hA4 : ((Fm * GO' * Fm * GI') ^ n).trace
      = (((GI' * Fm) * (GO' * Fm)) ^ n).trace := mt_swap_U I' O' L n f
  have hV23 : (((GO * Fm) * (GI' * Fm)) ^ n).trace
      = (((GI' * Fm) * (GO * Fm)) ^ n).trace := (hA2.symm).trans hA3
  have hsplit : ((Fm * GO * Fm * GI) ^ n).trace - ((Fm * GO' * Fm * GI') ^ n).trace
      = ((((GO * Fm) * (GI * Fm)) ^ n).trace - (((GO * Fm) * (GI' * Fm)) ^ n).trace)
        + ((((GI' * Fm) * (GO * Fm)) ^ n).trace - (((GI' * Fm) * (GO' * Fm)) ^ n).trace) := by
    rw [hA1, hA4, hV23]
    ring
  have htel1 : (((GO * Fm) * (GI * Fm)) ^ n).trace - (((GO * Fm) * (GI' * Fm)) ^ n).trace
      = ∑ j ∈ Finset.range n,
        (((((GO * Fm) * (GI' * Fm)) ^ j * (GO * Fm) * ((GI * Fm) - (GI' * Fm)))
          * ((GO * Fm) * (GI * Fm)) ^ (n - 1 - j)).trace) :=
    mt_two_factor (GO * Fm) (GI * Fm) (GI' * Fm) n
  have htel2 : (((GI' * Fm) * (GO * Fm)) ^ n).trace - (((GI' * Fm) * (GO' * Fm)) ^ n).trace
      = ∑ j ∈ Finset.range n,
        (((((GI' * Fm) * (GO' * Fm)) ^ j * (GI' * Fm) * ((GO * Fm) - (GO' * Fm)))
          * ((GI' * Fm) * (GO * Fm)) ^ (n - 1 - j)).trace) :=
    mt_two_factor (GI' * Fm) (GO * Fm) (GO' * Fm) n
  have hdiffI : GI - GI' = SphereLib.Slepian.regionGram (I \ I') L
      - SphereLib.Slepian.regionGram (I' \ I) L := mt_gram_diff L I I' hI hI'
  have hdiffO : GO - GO' = SphereLib.Slepian.regionGram (O \ O') L
      - SphereLib.Slepian.regionGram (O' \ O) L := mt_gram_diff L O O' hO hO'
  have hper1 : ∀ j ∈ Finset.range n,
      ‖(((((GO * Fm) * (GI' * Fm)) ^ j * (GO * Fm) * ((GI * Fm) - (GI' * Fm)))
          * ((GO * Fm) * (GI * Fm)) ^ (n - 1 - j)).trace)‖
        ≤ kappa L f * areaS (symmDiff I I') := by
    intro j hj
    have h := mt_term_le L f hf (I \ I') (I' \ I) (MeasurableSet.diff hI hI')
      (MeasurableSet.diff hI' hI) GO GI GI'
      (mt_contract_gram O L hO) (mt_contract_gram I L hI) (mt_contract_gram I' L hI')
      hdiffI j (n - 1 - j)
    rw [← mt_area_symm I I' hI hI'] at h
    exact h
  have hper2 : ∀ j ∈ Finset.range n,
      ‖(((((GI' * Fm) * (GO' * Fm)) ^ j * (GI' * Fm) * ((GO * Fm) - (GO' * Fm)))
          * ((GI' * Fm) * (GO * Fm)) ^ (n - 1 - j)).trace)‖
        ≤ kappa L f * areaS (symmDiff O O') := by
    intro j hj
    have h := mt_term_le L f hf (O \ O') (O' \ O) (MeasurableSet.diff hO hO')
      (MeasurableSet.diff hO' hO) GI' GO GO'
      (mt_contract_gram I' L hI') (mt_contract_gram O L hO) (mt_contract_gram O' L hO')
      hdiffO j (n - 1 - j)
    rw [← mt_area_symm O O' hO hO'] at h
    exact h
  have hsum1 : ‖(((GO * Fm) * (GI * Fm)) ^ n).trace - (((GO * Fm) * (GI' * Fm)) ^ n).trace‖
      ≤ (n : ℝ) * (kappa L f * areaS (symmDiff I I')) := by
    rw [htel1]
    have h := mt_norm_sum_le (Finset.range n) _ (kappa L f * areaS (symmDiff I I')) hper1
    rw [Finset.card_range] at h
    exact h
  have hsum2 : ‖(((GI' * Fm) * (GO * Fm)) ^ n).trace - (((GI' * Fm) * (GO' * Fm)) ^ n).trace‖
      ≤ (n : ℝ) * (kappa L f * areaS (symmDiff O O')) := by
    rw [htel2]
    have h := mt_norm_sum_le (Finset.range n) _ (kappa L f * areaS (symmDiff O O')) hper2
    rw [Finset.card_range] at h
    exact h
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hsum : ((n : ℝ) * (kappa L f * areaS (symmDiff I I')))
      + ((n : ℝ) * (kappa L f * areaS (symmDiff O O')))
      = (n : ℝ) * kappa L f * (areaS (symmDiff I I') + areaS (symmDiff O O')) := by ring
  linarith [hsum]

theorem main : ∀ (I I' O O' : Set (ℝ × ℝ)) (L n : ℕ) (f : ℕ → ℝ),
  MeasurableSet I → MeasurableSet I' → MeasurableSet O → MeasurableSet O' → (∀ l, 0 ≤ f l ∧ f l ≤ 1) →
  let area : Set (ℝ × ℝ) → ℝ := fun A => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    A.indicator (fun _ => (1 : ℝ)) (θ, φ) * Real.sin θ
  let D : ℝ := ∑ l ∈ (Finset.range (L + 1)).filter (fun l => f l ≠ 0), (2 * (l : ℝ) + 1)
  let F := SphereLib.Slepian.degreeMultiplier L f
  let R := SphereLib.Slepian.regionGram
  ‖((F * R O L * F * R I L) ^ n).trace - ((F * R O' L * F * R I' L) ^ n).trace‖ ≤
    n * D * (area (symmDiff I I') + area (symmDiff O O')) / (4 * Real.pi) := by
  intro I I' O O' L n f hI hI' hO hO' hf
  show ‖((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L) ^ n).trace
      - ((SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O' L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I' L) ^ n).trace‖ ≤
    (n : ℝ) * ((∑ l ∈ (Finset.range (L + 1)).filter (fun l => f l ≠ 0), (2 * (l : ℝ) + 1)))
      * (areaS (symmDiff I I') + areaS (symmDiff O O')) / (4 * Real.pi)
  have hcore := mt_main_core I I' O O' L n f hI hI' hO hO' hf
  have hk := mt_kappa_le L f hf
  have hX0 : 0 ≤ areaS (symmDiff I I') + areaS (symmDiff O O') :=
    add_nonneg (mt_area_nonneg _) (mt_area_nonneg _)
  have hnn : 0 ≤ (n : ℝ) * (areaS (symmDiff I I') + areaS (symmDiff O O')) :=
    mul_nonneg (Nat.cast_nonneg n) hX0
  set Dsum := (∑ l ∈ (Finset.range (L + 1)).filter (fun l => f l ≠ 0), (2 * (l : ℝ) + 1)) with hD
  set X := areaS (symmDiff I I') + areaS (symmDiff O O') with hX
  have hkey : (n : ℝ) * kappa L f * X = ((n : ℝ) * X) * kappa L f := by ring
  have hkey2 : (n : ℝ) * (Dsum / (4 * Real.pi)) * X
      = ((n : ℝ) * X) * (Dsum / (4 * Real.pi)) := by ring
  have h2 : (n : ℝ) * kappa L f * X ≤ (n : ℝ) * (Dsum / (4 * Real.pi)) * X := by
    rw [hkey, hkey2]
    exact mul_le_mul_of_nonneg_left hk hnn
  have h3 : (n : ℝ) * (Dsum / (4 * Real.pi)) * X
      = (n : ℝ) * Dsum * X / (4 * Real.pi) := by
    have hq : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp [hq]
  have hall : (n : ℝ) * kappa L f * X ≤ (n : ℝ) * Dsum * X / (4 * Real.pi) := by
    rw [← h3]
    exact h2
  rw [hX, hD] at hall
  exact le_trans hcore hall


end SphereLib.Internal.Service.lean_service.MASKTN_whole
