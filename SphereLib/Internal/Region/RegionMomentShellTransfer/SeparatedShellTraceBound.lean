import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.SeparatedShellTraceBound

-- dd_assemble: combine the decoupling bound dd_abs with the per-trace bounds dd_eta/dd_lam,
-- the degree-multiplier/trace setup (sf_psd, gram_add_compl), and the weight facts
-- dd_disj/dd_unit, via the psd square roots dd_roots.  The final sqrt(stM) <= stM step
-- is the sd_sqrt_le / sd_strengthen argument.

theorem sd_sqrt_le (L : ℕ) : Real.sqrt (stM L) ≤ (stM L : ℝ) := by
  have h1 : (0:ℝ) ≤ stM L := by exact_mod_cast (Nat.zero_le _)
  have h2 : (1:ℝ) ≤ stM L := by exact_mod_cast (SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.stM_ge_one L)
  have h3 : (1:ℝ) ≤ Real.sqrt (stM L) := (Real.one_le_sqrt).2 h2
  have h4 : (Real.sqrt (stM L)) ^ 2 = (stM L : ℝ) := Real.sq_sqrt h1
  nlinarith [mul_self_nonneg (Real.sqrt (stM L) - 1)]

theorem sd_strengthen :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
          - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
        ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P →
        SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
          - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
        ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹) := by
  rintro ⟨C, hC0, hC⟩
  refine ⟨C, hC0, ?_⟩
  intro Ω P L n hΩ hP hcb hn
  have h := hC Ω P L n hΩ hP hcb hn
  have h2b : (0:ℝ) ≤ ((2:ℝ) ^ stB L)⁻¹ := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hq : (0:ℝ) ≤ (stQ L : ℝ) ^ (2 * n) := pow_nonneg (by exact_mod_cast (Nat.zero_le _)) _
  have hL1 : (0:ℝ) ≤ (L:ℝ) + 1 := by positivity
  have hprod : (0:ℝ) ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L:ℝ) + 1) * (((2:ℝ) ^ stB L)⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hq) hP) hL1) h2b
  have hsm : Real.sqrt (stM L) ≤ (stM L : ℝ) := sd_sqrt_le L
  calc |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
          - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
      ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := h
    _ ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := by
        have key : C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
            = (C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹)) * Real.sqrt (stM L : ℝ) := by
          ring
        have key2 : C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
            = (C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹)) * (stM L : ℝ) := by
          ring
        rw [key, key2]
        exact mul_le_mul_of_nonneg_left hsm hprod

theorem main :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) → ∃ U : Matrix ι ι ℂ, star U = U ∧ U * U = A) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G S S' : Matrix ι ι ℂ) (k n : ℕ) (d : Fin k → ι → ℝ) (η Λ : ℝ),
      star S = S → star S' = S' → S * S = G → S' * S' = 1 - G →
      (∀ a i, 0 ≤ d a i ∧ d a i ≤ 1) → (∀ a b i, a ≠ b → d a i * d b i = 0) → 2 ≤ n → 0 ≤ η → 0 ≤ Λ →
      (∀ a b, a ≠ b → (Matrix.diagonal (fun i => (d a i : ℂ)) * G * Matrix.diagonal (fun i => (d b i : ℂ)) * G).trace.re ≤ η ^ 2) →
      (∀ a, (Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G).trace.re ≤ Λ ^ 2) →
      |((Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => ∑ a, (d a i : ℂ)) * G) ^ n).trace.re
          - ∑ a, ((Matrix.diagonal (fun i => (d a i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d a i : ℂ)) * G) ^ n).trace.re|
        ≤ ((k : ℝ) ^ (2 * n) - k) * η * Λ) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → (SphereLib.Slepian.regionGram Ω L).IsHermitian ∧
      ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ, 0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re) →
    (∀ (Ω : Set (ℝ × ℝ)) (L : ℕ), MeasurableSet Ω → SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a b : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → a ≠ b →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re
        ≤ C * P * ((L : ℝ) + 1) * (((2 : ℝ) ^ stB L)⁻¹) ^ 2) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L a : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L).trace.re ≤ C * P * ((L : ℝ) + 1) * (stM L : ℝ)) →
    (∀ (L a b l : ℕ), a ≠ b → stTrim L a l * stTrim L b l = 0) →
    (∀ (L a l : ℕ), 0 ≤ stTrim L a l ∧ stTrim L a l ≤ 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
        |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
            - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
          ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := by
  intro h_roots h_abs h_psd h_gc h_eta h_lam h_disj h_unit
  obtain ⟨C₁, hC1, hEta⟩ := h_eta
  obtain ⟨C₂, hC2, hLam⟩ := h_lam
  have hsqrt : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P →
      SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
      |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
        - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
      ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹ := by
    refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_nonneg _, ?_⟩
    intro Ω P L n hΩ hP hcb hn
    classical
    have hΩc : MeasurableSet Ωᶜ := hΩ.compl
    have hgSum : SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 := h_gc Ω L hΩ
    have hgC : SphereLib.Slepian.regionGram Ωᶜ L = (1:Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ) - SphereLib.Slepian.regionGram Ω L :=
      eq_sub_of_add_eq' hgSum
    have hGh : (SphereLib.Slepian.regionGram Ω L).IsHermitian := (h_psd Ω L hΩ).1
    have hGp : ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ,
        0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ω L *ᵥ x)).re := (h_psd Ω L hΩ).2
    have hGCh : (SphereLib.Slepian.regionGram Ωᶜ L).IsHermitian := (h_psd Ωᶜ L hΩc).1
    have hGCp : ∀ x : SphereLib.Slepian.HarmonicIndex L → ℂ,
        0 ≤ (star x ⬝ᵥ (SphereLib.Slepian.regionGram Ωᶜ L *ᵥ x)).re := (h_psd Ωᶜ L hΩc).2
    obtain ⟨S, hSs, hSq⟩ := h_roots (SphereLib.Slepian.regionGram Ω L) hGh hGp
    obtain ⟨T, hTs, hTq⟩ := h_roots (SphereLib.Slepian.regionGram Ωᶜ L) hGCh hGCp
    have hTq' : T * T = (1:Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ) - SphereLib.Slepian.regionGram Ω L := by
      rw [hTq, hgC]
    -- weight family
    set w : Fin (stQ L) → SphereLib.Slepian.HarmonicIndex L → ℝ := (fun a i => stTrim L a (i.1)) with hw0
    have hwunit : ∀ (a : Fin (stQ L)) (i : SphereLib.Slepian.HarmonicIndex L), 0 ≤ w a i ∧ w a i ≤ 1 := by
      intro a i
      exact h_unit L (a : ℕ) (i.1 : ℕ)
    have hwdisj : ∀ (a b : Fin (stQ L)) (i : SphereLib.Slepian.HarmonicIndex L), a ≠ b → w a i * w b i = 0 := by
      intro a b i hab
      exact h_disj L (a : ℕ) (b : ℕ) (i.1 : ℕ) (fun he => hab (Fin.ext he))
    -- diagonal bridging
    have hd : ∀ a : Fin (stQ L),
        Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ))
          = SphereLib.Slepian.degreeMultiplier L (stTrim L a) := by
      intro a
      refine Matrix.diagonal_eq_diagonal_iff.mpr ?_
      intro i
      rfl
    -- sum bridging: ∑ over Fin (stQ L) of stTrim  ->  ∑ over range (stQ L) of stTrim
    have hsum : ∀ i : SphereLib.Slepian.HarmonicIndex L,
        (∑ a : Fin (stQ L), ((stTrim L a (i.1) : ℝ) : ℂ))
          = (((∑ a ∈ Finset.range (stQ L), stTrim L a (i.1) : ℝ)) : ℂ) := by
      intro i
      have h1 : (∑ a : Fin (stQ L), ((stTrim L a (i.1) : ℝ) : ℂ))
          = (((∑ a : Fin (stQ L), stTrim L a (i.1) : ℝ)) : ℂ) :=
        (Complex.ofReal_sum (Finset.univ : Finset (Fin (stQ L))) (fun (a : Fin (stQ L)) => stTrim L a (i.1))).symm
      rw [h1]
      have h2 : (∑ a : Fin (stQ L), stTrim L a (i.1)) = ∑ a ∈ Finset.range (stQ L), stTrim L a (i.1) :=
        Fin.sum_univ_eq_sum_range (fun a => stTrim L a (i.1)) (stQ L)
      rw [h2]
    have hdSum : Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a : Fin (stQ L), (w a i : ℂ))
        = SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l) := by
      refine Matrix.diagonal_eq_diagonal_iff.mpr (fun i => ?_)
      exact hsum i
    -- eta / lambda
    set η : ℝ := Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * ((2:ℝ) ^ stB L)⁻¹ with hη0
    set Λ : ℝ := Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ)) with hΛ0
    have hηnn : 0 ≤ η := by positivity
    have hΛnn : 0 ≤ Λ := by positivity
    have hηsq : η ^ 2 = C₁ * P * ((L:ℝ) + 1) * (((2:ℝ) ^ stB L)⁻¹) ^ 2 := by
      rw [hη0, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ C₁ * P * ((L:ℝ) + 1))]
    have hΛsq : Λ ^ 2 = C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ) := by
      rw [hΛ0, Real.sq_sqrt (by positivity : 0 ≤ C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ))]
    -- trace hypotheses for dd_abs
    have htrη : ∀ (a b : Fin (stQ L)), a ≠ b →
        (Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) * SphereLib.Slepian.regionGram Ω L *
          Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w b i : ℂ)) * SphereLib.Slepian.regionGram Ω L).trace.re
          ≤ η ^ 2 := by
      intro a b hab
      rw [hd a, hd b, hηsq]
      exact hEta Ω P L (a : ℕ) (b : ℕ) hΩ hP hcb (fun he => hab (Fin.ext he))
    have htrΛ : ∀ (a : Fin (stQ L)),
        (Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) * (1 - SphereLib.Slepian.regionGram Ω L) *
          Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) * SphereLib.Slepian.regionGram Ω L).trace.re
          ≤ Λ ^ 2 := by
      intro a
      rw [hd a, hgC.symm, hΛsq]
      exact hLam Ω P L (a : ℕ) hΩ hP hcb
    -- apply dd_abs
    have habs : |((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
          (1 - SphereLib.Slepian.regionGram Ω L) *
          Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
          SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
        - ∑ a : Fin (stQ L),
            ((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
              (1 - SphereLib.Slepian.regionGram Ω L) *
              Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
              SphereLib.Slepian.regionGram Ω L) ^ n).trace.re|
        ≤ (((stQ L : ℝ) ^ (2 * n) - (stQ L : ℝ)) * η * Λ) :=
      h_abs (SphereLib.Slepian.regionGram Ω L) S T (stQ L) n w η Λ hSs hTs hSq hTq' hwunit hwdisj hn hηnn hΛnn htrη htrΛ
    -- first term = stMom of the sum
    have hA : ((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
          (1 - SphereLib.Slepian.regionGram Ω L) *
          Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
          SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
        = stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l) := by
      rw [hdSum, hgC.symm]
      rfl
    -- second term = sum of stMom
    have hB : (∑ a : Fin (stQ L),
          ((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
            (1 - SphereLib.Slepian.regionGram Ω L) *
            Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
            SphereLib.Slepian.regionGram Ω L) ^ n).trace.re)
        = ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a) := by
      have e1 : ∀ a : Fin (stQ L),
          ((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
            (1 - SphereLib.Slepian.regionGram Ω L) *
            Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
            SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
          = stMom Ω L n (stTrim L a) := by
        intro a
        rw [hd a, hgC.symm]
        rfl
      rw [Finset.sum_congr rfl (fun a _ => e1 a)]
      exact Fin.sum_univ_eq_sum_range (fun b => stMom Ω L n (stTrim L b)) (stQ L)
    -- eta * lambda identity
    have hcore : Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ))
        = Real.sqrt (C₁ * C₂) * (P * ((L:ℝ) + 1)) * Real.sqrt (stM L : ℝ) := by
      have hA1 : 0 ≤ C₁ * P * ((L:ℝ) + 1) := by positivity
      have hB1 : 0 ≤ C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ) := by positivity
      have hC12 : 0 ≤ C₁ * C₂ := by positivity
      have hM : 0 ≤ (stM L : ℝ) := by positivity
      have hL : 0 ≤ Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ)) := by positivity
      have hR : 0 ≤ Real.sqrt (C₁ * C₂) * (P * ((L:ℝ) + 1)) * Real.sqrt (stM L : ℝ) := by positivity
      have hs : (Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ))) ^ 2
          = (Real.sqrt (C₁ * C₂) * (P * ((L:ℝ) + 1)) * Real.sqrt (stM L : ℝ)) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hA1, Real.sq_sqrt hB1, Real.sq_sqrt hC12, Real.sq_sqrt hM]
        ring
      exact (pow_left_inj₀ hL hR (by norm_num)).mp hs
    have hηΛ : η * Λ = Real.sqrt (C₁ * C₂) * P * ((L:ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2:ℝ) ^ stB L)⁻¹ := by
      rw [hη0, hΛ0]
      have hrearr : Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * ((2:ℝ) ^ stB L)⁻¹ * Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ))
          = Real.sqrt (C₁ * P * ((L:ℝ) + 1)) * Real.sqrt (C₂ * P * ((L:ℝ) + 1) * (stM L : ℝ)) * ((2:ℝ) ^ stB L)⁻¹ := by ring
      rw [hrearr, hcore]
      ring
    -- assemble
    have hk0 : (0:ℝ) ≤ (stQ L : ℝ) := by exact_mod_cast (Nat.zero_le _)
    have hsub : ((stQ L : ℝ) ^ (2 * n) - (stQ L : ℝ)) ≤ (stQ L : ℝ) ^ (2 * n) := sub_le_self _ hk0
    have hkn : (((stQ L : ℝ) ^ (2 * n) - (stQ L : ℝ)) * η * Λ) ≤ ((stQ L : ℝ) ^ (2 * n) * η * Λ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hηnn) hΛnn
    have hrewrite : ((stQ L : ℝ) ^ (2 * n) * η * Λ)
        = Real.sqrt (C₁ * C₂) * (stQ L : ℝ) ^ (2 * n) * P * ((L:ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2:ℝ) ^ stB L)⁻¹ := by
      have hassoc : ((stQ L : ℝ) ^ (2 * n) * η * Λ) = ((stQ L : ℝ) ^ (2 * n) * (η * Λ)) := by ring
      rw [hassoc, hηΛ]
      ring
    rw [← hA, ← hB]
    calc |((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
            (1 - SphereLib.Slepian.regionGram Ω L) *
            Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => ∑ a, (w a i : ℂ)) *
            SphereLib.Slepian.regionGram Ω L) ^ n).trace.re
          - ∑ a : Fin (stQ L),
              ((Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
                (1 - SphereLib.Slepian.regionGram Ω L) *
                Matrix.diagonal (fun i : SphereLib.Slepian.HarmonicIndex L => (w a i : ℂ)) *
                SphereLib.Slepian.regionGram Ω L) ^ n).trace.re|
        ≤ ((stQ L : ℝ) ^ (2 * n) - (stQ L : ℝ)) * η * Λ := habs
      _ ≤ (stQ L : ℝ) ^ (2 * n) * η * Λ := hkn
      _ = Real.sqrt (C₁ * C₂) * (stQ L : ℝ) ^ (2 * n) * P * ((L:ℝ) + 1) * Real.sqrt (stM L : ℝ) * ((2:ℝ) ^ stB L)⁻¹ := hrewrite
  exact sd_strengthen hsqrt


end SphereLib.Internal.Region.RegionMomentShellTransfer.SeparatedShellTraceBound
