import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.CycleSpanCoordinateChange

/-! leaf P099_whole of blueprint P099 -/

namespace SphereLib.Internal.CapLaw.CycleSpanIntegralLaw.CycleSpanIntegralFormula

theorem main :
  ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ℓ : ℝ), 0 ≤ ℓ → ∀ (K : ℝ → ℝ), Continuous K →
  let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
    (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
  (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, K (x i - x (finRotate n i))) =
    ∫ z : Fin (n - 1) → ℝ,
      max 0 (ℓ - span z) *
        ∏ i : Fin n,
          K (((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
            (if h : (finRotate n i).val < n - 1 then
              z ⟨(finRotate n i).val, h⟩ else 0))) := by
  classical
  intro n hn ℓ hℓ K hK span
  let last : Fin n := ⟨n - 1, by omega⟩
  let F : (Fin (n - 1) → ℝ) → ℝ := fun z =>
    ∏ i : Fin n, K ((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
      (if h : (finRotate n i).val < n - 1 then
        z ⟨(finRotate n i).val, h⟩ else 0))
  have hfactor (i : Fin n) : Continuous (fun z : Fin (n - 1) → ℝ =>
      K ((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
        (if h : (finRotate n i).val < n - 1 then
          z ⟨(finRotate n i).val, h⟩ else 0))) := by
    by_cases hi : i.val < n - 1
    · by_cases hr : (finRotate n i).val < n - 1
      · simp only [dif_pos hi, dif_pos hr]
        fun_prop
      · simp only [dif_pos hi, dif_neg hr]
        fun_prop
    · by_cases hr : (finRotate n i).val < n - 1
      · simp only [dif_neg hi, dif_pos hr]
        fun_prop
      · simp only [dif_neg hi, dif_neg hr]
        fun_prop
  have hF : Continuous F := by
    dsimp [F]
    simpa [finRotate] using continuous_finsetProd (Finset.univ : Finset (Fin n))
      (by
        intro i hi
        simpa [finRotate] using hfactor i)
  have hP := SphereLib.Internal.CapLaw.CycleSpanCoordinateChange.main n hn ℓ hℓ F hF
  have hprod (x : Fin n → ℝ) :
      F (fun i : Fin (n - 1) => x ⟨i.val, by omega⟩ - x last) =
        ∏ i : Fin n, K (x i - x (finRotate n i)) := by
    dsimp [F]
    apply Finset.prod_congr rfl
    intro i hi
    apply congrArg K
    by_cases hi' : i.val < n - 1
    · by_cases hr : (finRotate n i).val < n - 1
      · simp only [if_pos hi', if_pos hr]
        ring
      · have hrot : finRotate n i = last := by
          apply Fin.ext
          dsimp [last]
          omega
        simp only [if_pos hi', if_neg hr]
        rw [hrot]
        ring
    · have hilast : i = last := by
        apply Fin.ext
        dsimp [last]
        omega
      by_cases hr : (finRotate n i).val < n - 1
      · simp only [if_neg hi', if_pos hr]
        rw [hilast]
        ring
      · have hrot : finRotate n i = last := by
          apply Fin.ext
          dsimp [last]
          omega
        simp only [if_neg hi', if_neg hr]
        rw [hrot, hilast]
        ring
  have hbox : MeasurableSet
      (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ)) := by
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  calc
    (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
        ∏ i : Fin n, K (x i - x (finRotate n i))) =
      ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
        F (fun i : Fin (n - 1) => x ⟨i.val, by omega⟩ - x last) := by
          apply MeasureTheory.setIntegral_congr_fun hbox
          intro x hx
          exact (hprod x).symm
    _ = ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := by
          simpa [last] using hP
    _ = ∫ z : Fin (n - 1) → ℝ,
        max 0 (ℓ - span z) *
          ∏ i : Fin n,
            K ((if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0) -
              (if h : (finRotate n i).val < n - 1 then
                z ⟨(finRotate n i).val, h⟩ else 0)) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with z
          rfl


end SphereLib.Internal.CapLaw.CycleSpanIntegralLaw.CycleSpanIntegralFormula
