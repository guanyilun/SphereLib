import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
open Matrix

/-! leaf ADDDEG_whole of blueprint ADDDEG -/

namespace SphereLib.Internal.Region.HarmonicAdditionByDegree

-- ADDDEG_whole: per-degree addition theorem for SphereLib.Slepian.sphericalHarmonic.
-- Route: the termwise product equals the library's `YY`, the sigma-type sum splits via
-- `SphereLib.Slepian.Internal.AdditionTheorem.Proof.sum_split`, the degree-l slice collapses,
-- and the per-degree identity is `y_prod` + `pair_sum` + `per_l` (the ingredients of the
-- library's proof of `SphereLib.Slepian.addition_theorem`).

theorem term_eq (L : ℕ) (a : SphereLib.Slepian.HarmonicIndex L) (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphericalHarmonic a θ φ * star (SphereLib.Slepian.sphericalHarmonic a θ' φ') =
      SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ' := by
  rfl

theorem per_deg (l : ℕ) (θ φ θ' φ' : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hθ'0 : 0 ≤ θ') (hθ'π : θ' ≤ Real.pi) :
    (∑ k ∈ Finset.range (2 * l + 1),
        SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY l k θ φ θ' φ') =
      (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
          (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) := by
  have hx : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ), le_of_abs_le (Real.abs_cos_le_one θ)⟩
  have hy : Real.cos θ' ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨neg_le_of_abs_le (Real.abs_cos_le_one θ'), le_of_abs_le (Real.abs_cos_le_one θ')⟩
  have hsqθ : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθπ⟩)]
  have hsqθ' : Real.sqrt (1 - Real.cos θ' ^ 2) = Real.sin θ' := by
    have h1 : 1 - Real.cos θ' ^ 2 = Real.sin θ' ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ']
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ'0, hθ'π⟩)]
  have step1 : (∑ k ∈ Finset.range (2 * l + 1),
        SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY l k θ φ θ' φ') =
      ∑ k ∈ Finset.range (2 * l + 1),
        (((SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l
              (Int.natAbs (SphereLib.Slepian.Internal.AdditionTheorem.Proof.mOf l k))
              (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((SphereLib.Slepian.Internal.AdditionTheorem.Proof.mOf l k) : ℂ) * (((φ - φ') : ℝ) : ℂ)) :=
    Finset.sum_congr rfl
      (fun k _ => SphereLib.Slepian.Internal.AdditionTheorem.Proof.y_prod l k θ φ θ' φ')
  have step2 : (∑ k ∈ Finset.range (2 * l + 1),
        (((SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l
              (Int.natAbs (SphereLib.Slepian.Internal.AdditionTheorem.Proof.mOf l k))
              (Real.cos θ) (Real.cos θ')) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((SphereLib.Slepian.Internal.AdditionTheorem.Proof.mOf l k) : ℂ) * (((φ - φ') : ℝ) : ℂ))) =
      (((SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l 0 (Real.cos θ) (Real.cos θ') +
          2 * ∑ m ∈ Finset.Icc 1 l,
            SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l m (Real.cos θ) (Real.cos θ') *
              Real.cos ((m : ℝ) * (φ - φ'))) : ℝ) : ℂ) :=
    SphereLib.Slepian.Internal.AdditionTheorem.Proof.pair_sum l
      (fun j => SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l j (Real.cos θ) (Real.cos θ'))
      (φ - φ')
  have step3 : (((SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l 0 (Real.cos θ) (Real.cos θ') +
          2 * ∑ m ∈ Finset.Icc 1 l,
            SphereLib.Slepian.Internal.AdditionTheorem.Proof.tOf l m (Real.cos θ) (Real.cos θ') *
              Real.cos ((m : ℝ) * (φ - φ'))) : ℝ) : ℂ) =
      (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
          (SphereLib.Slepian.legendrePoly l).eval
            (Real.cos θ * Real.cos θ' +
              Real.sqrt (1 - Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos θ' ^ 2) * Real.cos (φ - φ')) : ℝ) : ℂ) := by
    rw [SphereLib.Slepian.Internal.AdditionTheorem.Proof.per_l l
      (Real.cos θ) (Real.cos θ') (φ - φ') hx hy]
  rw [step1, step2, step3, hsqθ, hsqθ']

theorem main :
    ∀ (L l : ℕ) (θ φ θ' φ' : ℝ), l ≤ L → 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
      (∑ a ∈ Finset.univ.filter (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
          SphereLib.Slepian.sphericalHarmonic a θ φ *
            star (SphereLib.Slepian.sphericalHarmonic a θ' φ')) =
        (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
            (SphereLib.Slepian.legendrePoly l).eval
              (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) : ℝ) : ℂ) := by
  intro L l θ φ θ' φ' hl hθ0 hθπ hθ'0 hθ'π
  have hkey : (∑ a ∈ Finset.univ.filter (fun a : SphereLib.Slepian.HarmonicIndex L => (a.1 : ℕ) = l),
        SphereLib.Slepian.sphericalHarmonic a θ φ * star (SphereLib.Slepian.sphericalHarmonic a θ' φ')) =
      ∑ a : SphereLib.Slepian.HarmonicIndex L,
        if (a.1 : ℕ) = l then
          SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ' else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun a _ => by rw [term_eq L a θ φ θ' φ'])
  rw [hkey]
  have hsplit : (∑ a : SphereLib.Slepian.HarmonicIndex L,
        if (a.1 : ℕ) = l then
          SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY (a.1 : ℕ) (a.2 : ℕ) θ φ θ' φ' else 0) =
      ∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (2 * j + 1),
        if j = l then SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY j k θ φ θ' φ' else 0 :=
    SphereLib.Slepian.Internal.AdditionTheorem.Proof.sum_split L
      (fun j k => if j = l then
        SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY j k θ φ θ' φ' else 0)
  rw [hsplit]
  have hcollapse : (∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (2 * j + 1),
        if j = l then SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY j k θ φ θ' φ' else 0) =
      ∑ k ∈ Finset.range (2 * l + 1),
        SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY l k θ φ θ' φ' := by
    have hmem : l ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    have hzero : ∀ j ∈ Finset.range (L + 1), j ≠ l →
        (∑ k ∈ Finset.range (2 * j + 1),
          if j = l then SphereLib.Slepian.Internal.AdditionTheorem.Proof.YY j k θ φ θ' φ' else 0) = 0 := by
      intro j hj hjl
      exact Finset.sum_eq_zero (fun k _ => ite_eq_right hjl)
    have hsingle := Finset.sum_eq_single_of_mem l hmem hzero
    rw [hsingle]
    exact Finset.sum_congr rfl (fun k _ => ite_eq_left rfl)
  rw [hcollapse]
  exact per_deg l θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π


end SphereLib.Internal.Region.HarmonicAdditionByDegree
