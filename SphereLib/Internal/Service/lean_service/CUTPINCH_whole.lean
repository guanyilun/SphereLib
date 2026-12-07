import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.PATCHGRAM_whole
import SphereLib.Internal.Service.lean_service.MULTHS
import SphereLib.Internal.Service.lean_service.CROSSMASS_whole
import SphereLib.Internal.Service.lean_service.PINCH_whole
import SphereLib.Internal.Service.lean_service.SEPADD_whole
import SphereLib.Internal.Service.lean_service.RGRAM_whole
import SphereLib.Internal.Service.lean_service.SCALARSIGN_whole
import SphereLib.Internal.Service.lean_service.MASKTN_whole
open Matrix

/-! leaf CUTPINCH_whole of blueprint CUTPINCH -/

namespace SphereLib.Internal.Service.lean_service.CUTPINCH_whole

noncomputable def cutK (L : ℕ) (f : ℕ → ℝ) : ℝ → ℝ :=
  fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t

noncomputable def cutG (A B : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun θ φ θ' φ' =>
    A.indicator (fun _ => (1 : ℝ)) (θ, φ) * B.indicator (fun _ => (1 : ℝ)) (θ', φ') *
      cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
      Real.sin θ * Real.sin θ'

theorem trace_eq (I O : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) (hI : MeasurableSet I)
    (hO : MeasurableSet O) :
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace =
      ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R (cutG I O L f) : ℝ) : ℂ) :=
  SphereLib.Internal.Service.lean_service.MULTHS.whole I O L f hI hO

theorem ind_one {α : Type} (s : Set α) (x : α) (hx : x ∈ s) :
    s.indicator (fun _ => (1 : ℝ)) x = 1 :=
  Set.indicator_of_mem hx _

theorem ind_zero {α : Type} (s : Set α) (x : α) (hx : x ∉ s) :
    s.indicator (fun _ => (1 : ℝ)) x = 0 := by
  classical
  simp [Set.indicator_apply, hx]

theorem ind_inter (A B : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    (A ∩ B).indicator (fun _ => (1 : ℝ)) x
      = A.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
  · simp [ind_one, hx, hy, Set.mem_inter_iff]
  · simp [ind_zero, ind_one, hx, hy, Set.mem_inter_iff]
  · simp [ind_zero, ind_one, hx, hy, Set.mem_inter_iff]
  · simp [ind_zero, hx, hy, Set.mem_inter_iff]

theorem ind_prod (C : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    (C ×ˢ C).indicator (fun _ => (1 : ℝ)) (x, y)
      = C.indicator (fun _ => (1 : ℝ)) x * C.indicator (fun _ => (1 : ℝ)) y := by
  classical
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simp [ind_one, hx, hy, Set.mem_prod]
  · simp [ind_zero, ind_one, hx, hy, Set.mem_prod]
  · simp [ind_zero, ind_one, hx, hy, Set.mem_prod]
  · simp [ind_zero, hx, hy, Set.mem_prod]

theorem sum_ind {k : ℕ} (T : Fin k → Set ((ℝ × ℝ) × (ℝ × ℝ)))
    (h : ∀ i j : Fin k, i ≠ j → ∀ p : (ℝ × ℝ) × (ℝ × ℝ), p ∈ T i → p ∉ T j)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∑ i, (T i).indicator (fun _ => (1 : ℝ)) p = (⋃ i, T i).indicator (fun _ => (1 : ℝ)) p := by
  by_cases hex : ∃ i, p ∈ T i
  · obtain ⟨i₀, hi₀⟩ := hex
    have hall : ∀ i : Fin k, i ≠ i₀ → p ∉ T i := by
      intro i hi hh
      exact h i i₀ hi p hh hi₀
    have hsum : ∑ i, (T i).indicator (fun _ => (1 : ℝ)) p
        = (T i₀).indicator (fun _ => (1 : ℝ)) p :=
      Finset.sum_eq_single i₀
        (fun b _ hb => ind_zero (T b) p (hall b hb))
        (fun hh => (hh (Finset.mem_univ i₀)).elim)
    rw [hsum, ind_one (T i₀) p hi₀]
    exact (ind_one (⋃ i, T i) p (Set.mem_iUnion.mpr ⟨i₀, hi₀⟩)).symm
  · have hsum : ∑ i, (T i).indicator (fun _ => (1 : ℝ)) p = 0 :=
      Finset.sum_eq_zero (fun i _ => ind_zero (T i) p (fun hh => (hex ⟨i, hh⟩).elim))
    rw [hsum]
    exact (ind_zero (⋃ i, T i) p (fun hh => (hex (Set.mem_iUnion.mp hh)).elim)).symm

theorem cell_sum_ind {k : ℕ} (cell : Fin k → Set (ℝ × ℝ))
    (hdisj : Pairwise fun i j => Disjoint (cell i) (cell j)) (x y : ℝ × ℝ) :
    ∑ i, (cell i).indicator (fun _ => (1 : ℝ)) x * (cell i).indicator (fun _ => (1 : ℝ)) y
      = (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) (x, y) := by
  have hswap : ∀ i : Fin k,
      (cell i).indicator (fun _ => (1 : ℝ)) x * (cell i).indicator (fun _ => (1 : ℝ)) y
        = ((cell i) ×ˢ (cell i)).indicator (fun _ => (1 : ℝ)) (x, y) :=
    fun i => (ind_prod (cell i) x y).symm
  have hsum : ∑ i, (cell i).indicator (fun _ => (1 : ℝ)) x * (cell i).indicator (fun _ => (1 : ℝ)) y
      = ∑ i, ((cell i) ×ˢ (cell i)).indicator (fun _ => (1 : ℝ)) (x, y) :=
    Finset.sum_congr rfl (fun i _ => hswap i)
  rw [hsum]
  refine sum_ind (fun i => (cell i) ×ˢ (cell i)) ?_ (x, y)
  intro i j hij p hp hpj
  have hi : p.1 ∈ cell i ∧ p.2 ∈ cell i := Set.mem_prod.mp hp
  have hj : p.1 ∈ cell j ∧ p.2 ∈ cell j := Set.mem_prod.mp hpj
  have hboth : p.1 ∈ cell i ∩ cell j := Set.mem_inter hi.1 hj.1
  have hdis : Disjoint (cell i) (cell j) := hdisj hij
  exact ((Set.mem_empty_iff_false p.1).mp ((Set.disjoint_iff.mp hdis) hboth)).elim

theorem pointwise_id (I O : Set (ℝ × ℝ)) (L k : ℕ) (f : ℕ → ℝ) (cell : Fin k → Set (ℝ × ℝ))
    (hdisj : Pairwise fun i j => Disjoint (cell i) (cell j))
    (θ φ θ' φ' : ℝ) :
    cutG I O L f θ φ θ' φ' - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ'
      = I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
          cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
          Real.sin θ * Real.sin θ' := by
  have hcell : ∀ i,
      cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ'
        = I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
            (cell i).indicator (fun _ => (1 : ℝ)) (θ, φ) *
            (cell i).indicator (fun _ => (1 : ℝ)) (θ', φ') *
            cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ' := by
    intro i
    change (I ∩ cell i).indicator (fun _ => (1 : ℝ)) (θ, φ) *
        (O ∩ cell i).indicator (fun _ => (1 : ℝ)) (θ', φ') *
        cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
        Real.sin θ * Real.sin θ'
      = I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          (cell i).indicator (fun _ => (1 : ℝ)) (θ, φ) *
          (cell i).indicator (fun _ => (1 : ℝ)) (θ', φ') *
          cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
          Real.sin θ * Real.sin θ'
    rw [ind_inter I (cell i) (θ, φ), ind_inter O (cell i) (θ', φ')]
    ring
  have hcell2 : ∀ i,
      cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ'
        = (I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
            cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ') *
            ((cell i).indicator (fun _ => (1 : ℝ)) (θ, φ) *
              (cell i).indicator (fun _ => (1 : ℝ)) (θ', φ')) := by
    intro i
    rw [hcell]
    ring
  have hsum : ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ'
      = (I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
          Real.sin θ * Real.sin θ') *
          (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ')) := by
    rw [Finset.sum_congr rfl (fun i _ => hcell2 i),
      ← Finset.mul_sum, cell_sum_ind cell hdisj (θ, φ) (θ', φ')]
  have hg : cutG I O L f θ φ θ' φ'
      = I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
          cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
          Real.sin θ * Real.sin θ' := rfl
  rw [hg, hsum]
  ring


theorem ind_abs_le_one {α : Type} (s : Set α) (x : α) :
    |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  classical
  by_cases hx : x ∈ s
  · rw [ind_one s x hx]
    simp
  · rw [ind_zero s x hx]
    simp

noncomputable def cutPoly (L : ℕ) (f : ℕ → ℝ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (L + 1),
    Polynomial.C ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) * SphereLib.Slepian.legendrePoly l

theorem cutK_eval (L : ℕ) (f : ℕ → ℝ) (t : ℝ) : cutK L f t = (cutPoly L f).eval t := by
  have h := map_sum (Polynomial.evalRingHom t)
      (fun (l : ℕ) => Polynomial.C ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
        SphereLib.Slepian.legendrePoly l)
      (Finset.range (L + 1))
  have h2 : (∑ l ∈ Finset.range (L + 1),
        (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t)
      = ∑ l ∈ Finset.range (L + 1),
          (Polynomial.C ((2 * (l : ℝ) + 1) / (4 * Real.pi) * f l) *
            SphereLib.Slepian.legendrePoly l).eval t :=
    Finset.sum_congr rfl (fun l _ => by rw [Polynomial.eval_mul, Polynomial.eval_C])
  change (∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t)
    = (cutPoly L f).eval t
  rw [cutPoly]
  exact h2.trans h.symm

theorem cutK_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (cutK L f) := by
  have h : (cutK L f) = fun t => (cutPoly L f).eval t := by
    funext t
    exact cutK_eval L f t
  rw [h]
  exact Polynomial.continuous (cutPoly L f)

theorem dot_cont : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 * Real.cos (w.1.2 - w.2.2) := by
  have c1 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.1 :=
    Real.continuous_cos.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.2.1 :=
    Real.continuous_cos.comp (continuous_fst.comp continuous_snd)
  have s1 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 :=
    Real.continuous_sin.comp (continuous_fst.comp continuous_fst)
  have s2 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1 :=
    Real.continuous_sin.comp (continuous_fst.comp continuous_snd)
  have d1 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.1.2 :=
    continuous_snd.comp continuous_fst
  have d2 : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.2 :=
    continuous_snd.comp continuous_snd
  have cc : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos (w.1.2 - w.2.2) :=
    Real.continuous_cos.comp (d1.sub d2)
  exact (c1.mul c2).add ((s1.mul s2).mul cc)

theorem cutG_meas (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (L : ℕ) (f : ℕ → ℝ) :
    Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => cutG A B L f w.1.1 w.1.2 w.2.1 w.2.2 := by
  change Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    A.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) * B.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2) *
      cutK L f (Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 *
        Real.cos (w.1.2 - w.2.2)) ^ 2 * Real.sin w.1.1 * Real.sin w.2.1
  have m1 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => A.indicator (fun _ => (1 : ℝ)) w.1 :=
    (measurable_const.indicator hA).comp measurable_fst
  have m2 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => B.indicator (fun _ => (1 : ℝ)) w.2 :=
    (measurable_const.indicator hB).comp measurable_snd
  have m1' : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      A.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) := m1
  have m2' : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      B.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2) := m2
  have mk : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      cutK L f (Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 *
        Real.cos (w.1.2 - w.2.2)) ^ 2 := by
    have h : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        cutK L f (Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 *
          Real.cos (w.1.2 - w.2.2)) :=
      (cutK_cont L f).measurable.comp dot_cont.measurable
    have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        cutK L f (Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 *
          Real.cos (w.1.2 - w.2.2)) ^ 2)
        = fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          cutK L f (Real.cos w.1.1 * Real.cos w.2.1 + Real.sin w.1.1 * Real.sin w.2.1 *
            Real.cos (w.1.2 - w.2.2)) * cutK L f (Real.cos w.1.1 * Real.cos w.2.1 +
            Real.sin w.1.1 * Real.sin w.2.1 * Real.cos (w.1.2 - w.2.2)) := by
      funext w
      ring
    rw [heq]
    exact h.mul h
  have ns1 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 :=
    Real.continuous_sin.measurable.comp (continuous_fst.comp continuous_fst).measurable
  have ns2 : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1 :=
    Real.continuous_sin.measurable.comp (continuous_fst.comp continuous_snd).measurable
  exact (((m1'.mul m2').mul mk).mul ns1).mul ns2

theorem cutG_meas_c (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (L : ℕ) (f : ℕ → ℝ) :
    Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((cutG A B L f w.1.1 w.1.2 w.2.1 w.2.2 : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (cutG_meas A B hA hB L f)

theorem cutG_slice_meas_c (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (L : ℕ) (f : ℕ → ℝ) (θ φ : ℝ) :
    Measurable fun q : ℝ × ℝ => ((cutG A B L f θ φ q.1 q.2 : ℝ) : ℂ) := by
  have h := cutG_meas_c A B hA hB L f
  have heq : (fun q : ℝ × ℝ => ((cutG A B L f θ φ q.1 q.2 : ℝ) : ℂ))
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((cutG A B L f w.1.1 w.1.2 w.2.1 w.2.2 : ℝ) : ℂ)) ∘
        (fun q : ℝ × ℝ => ((θ, φ), q)) := rfl
  rw [heq]
  exact h.comp (Measurable.prod measurable_const measurable_id)

theorem cutK_bdd (L : ℕ) (f : ℕ → ℝ) : ∃ B : ℝ, ∀ t : ℝ, |t| ≤ 1 → |cutK L f t| ≤ B := by
  obtain ⟨x, hx, hmax⟩ := IsCompact.exists_isMaxOn
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (Set.nonempty_Icc.mpr (by norm_num))
      ((cutK_cont L f).continuousOn.abs)
  refine ⟨|cutK L f x|, ?_⟩
  intro t ht
  have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht
  exact hmax hmem

theorem cutG_abs_le (A B : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) (B0 : ℝ)
    (hB0 : ∀ t : ℝ, |t| ≤ 1 → |cutK L f t| ≤ B0) (θ φ θ' φ' : ℝ) :
    |cutG A B L f θ φ θ' φ'| ≤ B0 ^ 2 := by
  have hd : |Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')| ≤ 1 :=
    SphereLib.Internal.Service.lean_service.CROSSMASS_whole.cm_dot_mem θ φ θ' φ'
  have hkk : |cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ'))|
      ≤ B0 := hB0 _ hd
  have hB0nn : 0 ≤ B0 := le_trans (abs_nonneg _) hkk
  have hkk2 : |cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2|
      ≤ B0 ^ 2 := by
    rw [abs_pow, sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) hkk
  have ha : |A.indicator (fun _ => (1 : ℝ)) (θ, φ)| ≤ 1 := ind_abs_le_one A (θ, φ)
  have hb : |B.indicator (fun _ => (1 : ℝ)) (θ', φ')| ≤ 1 := ind_abs_le_one B (θ', φ')
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
  have hle : |A.indicator (fun _ => (1 : ℝ)) (θ, φ) * B.indicator (fun _ => (1 : ℝ)) (θ', φ') *
      cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
      Real.sin θ * Real.sin θ'|
      ≤ 1 * 1 * B0 ^ 2 * 1 * 1 := by
    simp only [abs_mul]
    have e1 : 0 ≤ |B.indicator (fun _ => (1 : ℝ)) (θ', φ')| := abs_nonneg _
    have e2 : 0 ≤ |cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2| := abs_nonneg _
    have e3 : 0 ≤ |Real.sin θ| := abs_nonneg _
    have e4 : 0 ≤ |Real.sin θ'| := abs_nonneg _
    have e5 : 0 ≤ (B0 ^ 2 : ℝ) := sq_nonneg _
    gcongr
  have hmul : (1 : ℝ) * 1 * B0 ^ 2 * 1 * 1 = B0 ^ 2 := by ring
  have hcut : cutG A B L f θ φ θ' φ'
      = A.indicator (fun _ => (1 : ℝ)) (θ, φ) * B.indicator (fun _ => (1 : ℝ)) (θ', φ') *
        cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
        Real.sin θ * Real.sin θ' := rfl
  rw [hcut]
  rw [hmul] at hle
  exact hle

theorem cutG_bnd_c (A B : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) :
    ∃ M : ℝ, ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      ‖((cutG A B L f w.1.1 w.1.2 w.2.1 w.2.2 : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨B0, hB0⟩ := cutK_bdd L f
  refine ⟨B0 ^ 2, ?_⟩
  intro w
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cutG_abs_le A B L f B0 hB0 w.1.1 w.1.2 w.2.1 w.2.2

theorem cutG_slice_bnd_c (A B : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) (θ φ : ℝ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, ‖((cutG A B L f θ φ q.1 q.2 : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨B0, hB0⟩ := cutK_bdd L f
  refine ⟨B0 ^ 2, ?_⟩
  intro q
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact cutG_abs_le A B L f B0 hB0 θ φ q.1 q.2


theorem pgI4_sub_sum {k : ℕ} (G₀ : ℝ → ℝ → ℝ → ℝ → ℂ) (G : Fin k → ℝ → ℝ → ℝ → ℝ → ℂ)
    (h0 : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G₀ w.1.1 w.1.2 w.2.1 w.2.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4))
    (h0s : ∀ θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => G₀ θ φ q.1 q.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox))
    (hG : ∀ p, MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G p w.1.1 w.1.2 w.2.1 w.2.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4))
    (hGs : ∀ p θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => G p θ φ q.1 q.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox)) :
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' => G₀ θ φ θ' φ' - ∑ p, G p θ φ θ' φ')
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 G₀
          - ∑ p, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (G p) := by
  have hsum : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun p _ => hG p)
  have hsub : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        G₀ w.1.1 w.1.2 w.2.1 w.2.2 - ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) := h0.sub hsum
  have hssum : ∀ θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => ∑ p, G p θ φ q.1 q.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := fun θ φ =>
    MeasureTheory.integrable_finsetSum Finset.univ (fun p _ => hGs p θ φ)
  have hsubs : ∀ θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => G₀ θ φ q.1 q.2 - ∑ p, G p θ φ q.1 q.2)
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := fun θ φ =>
    (h0s θ φ).sub (hssum θ φ)
  have e1 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' => G₀ θ φ θ' φ' - ∑ p, G p θ φ θ' φ')
      = ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          (G₀ w.1.1 w.1.2 w.2.1 w.2.2 - ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2)
            ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4 :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_eq _ hsub hsubs
  have e2 : (∫ w : (ℝ × ℝ) × (ℝ × ℝ),
        (G₀ w.1.1 w.1.2 w.2.1 w.2.2 - ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2)
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4)
      = (∫ w : (ℝ × ℝ) × (ℝ × ℝ), G₀ w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4)
        - (∫ w : (ℝ × ℝ) × (ℝ × ℝ), ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) :=
    MeasureTheory.integral_sub h0 hsum
  have e3 : (∫ w : (ℝ × ℝ) × (ℝ × ℝ), ∑ p, G p w.1.1 w.1.2 w.2.1 w.2.2
        ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4)
      = ∑ p, (∫ w : (ℝ × ℝ) × (ℝ × ℝ), G p w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) :=
    MeasureTheory.integral_finsetSum Finset.univ (fun p _ => hG p)
  have e4 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 G₀
      = ∫ w : (ℝ × ℝ) × (ℝ × ℝ), G₀ w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4 :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_eq G₀ h0 h0s
  have e5 : ∀ p, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (G p)
      = ∫ w : (ℝ × ℝ) × (ℝ × ℝ), G p w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4 :=
    fun p => SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_eq (G p) (hG p) (hGs p)
  have e6 : ∑ p, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4 (G p)
      = ∑ p, (∫ w : (ℝ × ℝ) × (ℝ × ℝ), G p w.1.1 w.1.2 w.2.1 w.2.2
          ∂SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) :=
    Finset.sum_congr rfl (fun p _ => e5 p)
  rw [e1, e2, e3, e4, e6]

theorem pinch_n1 (I O : Set (ℝ × ℝ)) (L k : ℕ) (f : ℕ → ℝ) (cell : Fin k → Set (ℝ × ℝ))
    (hI : MeasurableSet I) (hO : MeasurableSet O) (hc : ∀ i, MeasurableSet (cell i))
    (hdisj : Pairwise fun i j => Disjoint (cell i) (cell j)) :
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram O L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram I L).trace
        - ∑ i, (SphereLib.Slepian.degreeMultiplier L f *
            SphereLib.Slepian.regionGram (O ∩ cell i) L *
            SphereLib.Slepian.degreeMultiplier L f *
            SphereLib.Slepian.regionGram (I ∩ cell i) L).trace
      = ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R (fun θ φ θ' φ' =>
          I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
            (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
            cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ') : ℝ) : ℂ) := by
  have hsumtr : ∑ i, (SphereLib.Slepian.degreeMultiplier L f *
          SphereLib.Slepian.regionGram (O ∩ cell i) L *
          SphereLib.Slepian.degreeMultiplier L f *
          SphereLib.Slepian.regionGram (I ∩ cell i) L).trace
      = ∑ i, ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
          (cutG (I ∩ cell i) (O ∩ cell i) L f) : ℝ) : ℂ) :=
    Finset.sum_congr rfl (fun i _ =>
      trace_eq (I ∩ cell i) (O ∩ cell i) L f (hI.inter (hc i)) (hO.inter (hc i)))
  rw [trace_eq I O L f hI hO, hsumtr]
  have h0i : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((cutG I O L f w.1.1 w.1.2 w.2.1 w.2.2 : ℝ) : ℂ))
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box4
      (cutG_meas_c I O hI hO L f) (cutG_bnd_c I O L f).choose_spec
  have h0is : ∀ θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => ((cutG I O L f θ φ q.1 q.2 : ℝ) : ℂ))
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := fun θ φ =>
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box
      (cutG_slice_meas_c I O hI hO L f θ φ) (cutG_slice_bnd_c I O L f θ φ).choose_spec
  have hGi : ∀ p : Fin k, MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((cutG (I ∩ cell p) (O ∩ cell p) L f w.1.1 w.1.2 w.2.1 w.2.2 : ℝ) : ℂ))
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox4) := fun p =>
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box4
      (cutG_meas_c (I ∩ cell p) (O ∩ cell p) (hI.inter (hc p)) (hO.inter (hc p)) L f)
      (cutG_bnd_c (I ∩ cell p) (O ∩ cell p) L f).choose_spec
  have hGis : ∀ p θ φ, MeasureTheory.Integrable
      (fun q : ℝ × ℝ => ((cutG (I ∩ cell p) (O ∩ cell p) L f θ φ q.1 q.2 : ℝ) : ℂ))
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgBox) := fun p θ φ =>
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pg_integrable_box
      (cutG_slice_meas_c (I ∩ cell p) (O ∩ cell p) (hI.inter (hc p)) (hO.inter (hc p)) L f θ φ)
      (cutG_slice_bnd_c (I ∩ cell p) (O ∩ cell p) L f θ φ).choose_spec
  have hA : ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
        (fun θ φ θ' φ' => cutG I O L f θ φ θ' φ'
          - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ') : ℝ) : ℂ)
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
          (fun θ φ θ' φ' =>
            ((cutG I O L f θ φ θ' φ' - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ' : ℝ) : ℂ)) :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_ofReal _
  have hA2 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' =>
          ((cutG I O L f θ φ θ' φ' - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ' : ℝ) : ℂ))
      = SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
          (fun θ φ θ' φ' =>
            ((cutG I O L f θ φ θ' φ' : ℝ) : ℂ)
              - ∑ i, ((cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ' : ℝ) : ℂ)) :=
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_congr (fun θ φ θ' φ' => by
      rw [Complex.ofReal_sub, Complex.ofReal_sum])
  have hA3 := pgI4_sub_sum
      (fun θ φ θ' φ' => ((cutG I O L f θ φ θ' φ' : ℝ) : ℂ))
      (fun p θ φ θ' φ' => ((cutG (I ∩ cell p) (O ∩ cell p) L f θ φ θ' φ' : ℝ) : ℂ))
      h0i h0is hGi hGis
  have hA4 : (∑ p : Fin k,
        SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
          (fun θ φ θ' φ' => ((cutG (I ∩ cell p) (O ∩ cell p) L f θ φ θ' φ' : ℝ) : ℂ)))
      = ∑ i, ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
          (cutG (I ∩ cell i) (O ∩ cell i) L f) : ℝ) : ℂ) :=
    Finset.sum_congr rfl (fun p _ =>
      (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_ofReal
        (cutG (I ∩ cell p) (O ∩ cell p) L f)).symm)
  have hA5 : SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4
        (fun θ φ θ' φ' => ((cutG I O L f θ φ θ' φ' : ℝ) : ℂ))
      = ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R (cutG I O L f) : ℝ) : ℂ) :=
    (SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4_ofReal (cutG I O L f)).symm
  have hlin : ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
        (fun θ φ θ' φ' => cutG I O L f θ φ θ' φ'
          - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ') : ℝ) : ℂ)
      = ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R (cutG I O L f) : ℝ) : ℂ)
          - ∑ i, ((SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R
            (cutG (I ∩ cell i) (O ∩ cell i) L f) : ℝ) : ℂ) := by
    rw [hA, hA2, hA3, hA5, hA4]
  rw [← hlin]
  have hpoint : (fun θ φ θ' φ' => cutG I O L f θ φ θ' φ'
        - ∑ i, cutG (I ∩ cell i) (O ∩ cell i) L f θ φ θ' φ')
      = (fun θ φ θ' φ' =>
          I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
            (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
            cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ') := by
    funext θ φ θ' φ'
    exact pointwise_id I O L k f cell hdisj θ φ θ' φ'
  rw [hpoint]

theorem gst_nonneg (I O : Set (ℝ × ℝ)) (L k : ℕ) (f : ℕ → ℝ) (cell : Fin k → Set (ℝ × ℝ))
    (θ φ θ' φ' : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) (hθ' : θ' ∈ Set.Icc 0 Real.pi) :
    0 ≤ I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
        (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
        cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
        Real.sin θ * Real.sin θ' := by
  have h1 : 0 ≤ I.indicator (fun _ => (1 : ℝ)) (θ, φ) := by
    classical
    by_cases hx : (θ, φ) ∈ I <;> simp [ind_one, ind_zero, hx]
  have h2 : 0 ≤ O.indicator (fun _ => (1 : ℝ)) (θ', φ') := by
    classical
    by_cases hx : (θ', φ') ∈ O <;> simp [ind_one, ind_zero, hx]
  have h3 : 0 ≤ (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) := by
    classical
    by_cases hx : ((θ, φ), (θ', φ')) ∈ (⋃ i, cell i ×ˢ cell i) <;> simp [ind_one, ind_zero, hx]
  have h4 : 0 ≤ cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 :=
    sq_nonneg _
  have h5 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have h6 : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_mem_Icc hθ'
  apply_rules [mul_nonneg, h1, h2, h3, h4, h5, h6]

theorem pgI4R_nonneg (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ θ φ θ' φ', θ ∈ Set.Icc 0 Real.pi → θ' ∈ Set.Icc 0 Real.pi → 0 ≤ g θ φ θ' φ') :
    0 ≤ SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R g := by
  change 0 ≤ (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), g θ φ θ' φ')
  have inn : ∀ θ φ θ', θ ∈ Set.Icc 0 Real.pi → θ' ∈ Set.Icc 0 Real.pi →
      0 ≤ ∫ φ' in (0 : ℝ)..(2 * Real.pi), g θ φ θ' φ' := by
    intro θ φ θ' hθ hθ'
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le
      (fun u _ => h θ φ θ' u hθ hθ')
  have lvl2 : ∀ θ φ, θ ∈ Set.Icc 0 Real.pi →
      0 ≤ ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), g θ φ θ' φ' := by
    intro θ φ hθ
    exact intervalIntegral.integral_nonneg Real.pi_nonneg
      (fun u hu => inn θ φ u hθ hu)
  have lvl3 : ∀ θ, θ ∈ Set.Icc 0 Real.pi →
      0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..Real.pi,
        ∫ φ' in (0 : ℝ)..(2 * Real.pi), g θ φ θ' φ' := by
    intro θ hθ
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le
      (fun u _ => lvl2 θ u hθ)
  exact intervalIntegral.integral_nonneg Real.pi_nonneg (fun u hu => lvl3 u hu)

theorem cpRectTrace {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a b ℂ) (B : Matrix b a ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ((A * B)^n).trace = ((B * A)^n).trace := by
  have h (m : ℕ) : (A * B)^m * A = A * (B * A)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [pow_succ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((A * B)^m) A (B * A), ih, Matrix.mul_assoc]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [pow_succ (A * B), ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

theorem cpDot {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ) (z : b → ℂ) :
    star (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = star z ⬝ᵥ ((Aᴴ * A) *ᵥ z) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

def cpContr {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ) : Prop :=
  ∀ z : b → ℂ, (star (A *ᵥ z) ⬝ᵥ (A *ᵥ z)).re ≤ (star z ⬝ᵥ z).re

theorem cpContrMul {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    {A : Matrix a b ℂ} {B : Matrix b c ℂ} (hA : cpContr A) (hB : cpContr B) : cpContr (A * B) := by
  intro z
  rw [← Matrix.mulVec_mulVec]
  exact (hA _).trans (hB _)

theorem cpContrReindex {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    {A : Matrix a b ℂ} (ha : cpContr A) (e : c ≃ a) (f : d ≃ b) : cpContr (A.submatrix e f) := by
  intro z
  let u : b → ℂ := z ∘ f.symm
  have hu (i : d) : u (f i) = z i := by simp [u]
  have hv (i : c) : (A.submatrix e f *ᵥ z) i = (A *ᵥ u) (e i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    simpa only [hu] using f.sum_comp (fun j => A (e i) j * u j)
  have he (v : a → ℂ) : (star (v ∘ e) ⬝ᵥ (v ∘ e)) = star v ⬝ᵥ v :=
    e.sum_comp (fun i => star (v i) * v i)
  have hf : star z ⬝ᵥ z = star u ⬝ᵥ u := by
    simpa only [hu, dotProduct, Pi.star_apply] using f.sum_comp (fun i => star (u i) * u i)
  rw [show A.submatrix e f *ᵥ z = (A *ᵥ u) ∘ e from funext hv, he, hf]
  exact ha u

theorem cpContrAdj {a b : Type} [Fintype a] [Fintype b] {A : Matrix a b ℂ}
    (h : cpContr A) : cpContr Aᴴ := by
  classical
  let e := (Fintype.equivFin a).symm
  let f := (Fintype.equivFin b).symm
  have hh : SphereLib.Internal.Service.lean_service.PINCH_whole.cn (A.submatrix e f) :=
    cpContrReindex h e f
  have h' := SphereLib.Internal.Service.lean_service.PINCH_whole.cn_conjTranspose hh
  rw [Matrix.conjTranspose_submatrix] at h'
  have h'' := cpContrReindex (show cpContr (Aᴴ.submatrix f e) from h') f.symm e.symm
  have he : (Aᴴ.submatrix f e).submatrix f.symm e.symm = Aᴴ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rwa [he] at h''

theorem cpTraceSq {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ) :
    (Aᴴ * A).trace = ((∑ i : a, ∑ j : b, ‖A i j‖^2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_sum]

theorem cpDContr {b : Type} [Fintype b] [DecidableEq b] (f : b → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : cpContr (Matrix.diagonal fun i => (f i : ℂ)) := by
  intro z
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_mul, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show (starRingEnd ℂ (z i) * (f i : ℂ) * ((f i : ℂ) * z i)) =
      ((f i ^ 2 : ℝ) : ℂ) * (z i * starRingEnd ℂ (z i)) by push_cast; ring,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [mul_comm (starRingEnd ℂ (z i)), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  apply mul_le_of_le_one_left
  · positivity
  · nlinarith [(hf i).1, (hf i).2, mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2)]

noncomputable def cpDiag {b c : Type} [DecidableEq c] (X : Matrix (b × c) (b × c) ℂ) :
    Matrix (b × c) (b × c) ℂ :=
  Matrix.blockDiagonal (fun i => X.submatrix (fun a => (a,i)) (fun a => (a,i)))

theorem cpPinch {b c : Type} [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (X : Matrix (b × c) (b × c) ℂ) (hX : cpContr X) (n : ℕ) :
    ‖((Xᴴ * X)^n).trace - (((cpDiag X)ᴴ * cpDiag X)^n).trace‖ ≤
      n * (2 * n - 1) * (∑ i, ∑ j, ‖(X - cpDiag X) i j‖^2) := by
  classical
  let e := (Fintype.equivFin (b × c)).symm
  let d := (Fintype.equivFin c).symm
  let P (i : Fin (Fintype.card c)) : Matrix (Fin (Fintype.card (b × c))) _ ℂ :=
    Matrix.diagonal (fun a => if (e a).2 = d i then 1 else 0)
  have hP1 (i : Fin (Fintype.card c)) : (P i)ᴴ = P i := by
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    split <;> simp_all
  have hP2 (i j : Fin (Fintype.card c)) : P i * P j = if i = j then P i else 0 := by
    by_cases h : i = j
    · subst j
      simp only [if_pos rfl, P, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      split <;> simp_all
    · simp only [if_neg h, P, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      funext a
      by_cases h' : (e a).2 = d i
      · have h'' : (e a).2 ≠ d j := fun u => h (d.injective (h'.symm.trans u))
        simp [h', h'', h]
      · simp [h']
  have hP3 : ∑ i, P i = 1 := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.sum_apply, P, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst b
      simp only [if_pos rfl]
      rw [Finset.sum_eq_single (d.symm (e a).2)]
      · simp
      · intro i _ hi
        have hh : (e a).2 ≠ d i := by
          intro H
          apply hi
          apply d.injective
          simpa using H.symm
        simp [hh]
      · simp
    · simp [h]
  let X' := X.submatrix e e
  let Y' := (cpDiag X).submatrix e e
  have hY : Y' = ∑ i, P i * X' * P i := by
    apply Matrix.ext
    intro a b
    simp only [Y', cpDiag, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      Matrix.sum_apply, P, Matrix.diagonal_mul, Matrix.mul_diagonal, X']
    by_cases h : (e a).2 = (e b).2
    · rw [if_pos h, Finset.sum_eq_single (d.symm (e a).2)]
      · simp only [Equiv.apply_symm_apply, ← h, if_pos rfl, if_true, one_mul, mul_one, Prod.eta]
        exact congrArg (X (e a)) (Prod.ext rfl h)
      · intro i _ hi
        have hh : (e a).2 ≠ d i := by
          intro H
          apply hi
          apply d.injective
          simpa using H.symm
        simp [hh]
      · simp
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : (e a).2 = d i
      · have hj : (e b).2 ≠ d i := fun hj => h (hi.trans hj.symm)
        simp [hj]
      · simp [hi]
  have hpin := SphereLib.Internal.Service.lean_service.PINCH_whole.pin_master (n := n)
    X' P P hP1 hP2 hP3 hP1 hP2 hP3 (cpContrReindex hX e e) Y' hY
  have hpow (M : Matrix (b × c) (b × c) ℂ) :
      (((M.submatrix e e)ᴴ * M.submatrix e e)^n).trace = ((Mᴴ * M)^n).trace := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    exact SphereLib.Internal.Service.lean_service.SEPADD_whole.submatrix_pow_trace e _ n
  have hh : (∑ i, ∑ j, ‖(X' - Y') i j‖^2) = ∑ i, ∑ j, ‖(X - cpDiag X) i j‖^2 := by
    change (∑ i, ∑ j, ‖(X - cpDiag X) (e i) (e j)‖^2) = _
    calc
      _ = ∑ i, ∑ j, ‖(X - cpDiag X) (e i) j‖^2 :=
        Finset.sum_congr rfl (fun i _ => e.sum_comp (fun j => ‖(X - cpDiag X) (e i) j‖^2))
      _ = _ := e.sum_comp (fun i => ∑ j, ‖(X - cpDiag X) i j‖^2)
  simpa only [SphereLib.Internal.Service.lean_service.PINCH_whole.hs_sq, hh, X', Y', hpow] using hpin

theorem cpDiagTrace {b c : Type} [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (X : Matrix (b × c) (b × c) ℂ) (n : ℕ) :
    (((cpDiag X)ᴴ * cpDiag X)^n).trace = ∑ i : c,
      (((X.submatrix (fun a => (a,i)) (fun a => (a,i)))ᴴ *
        X.submatrix (fun a => (a,i)) (fun a => (a,i)))^n).trace := by
  rw [cpDiag, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_pow, Matrix.trace_blockDiagonal]
  rfl

theorem cpHsDiff {b c : Type} [Fintype b] [Fintype c] [DecidableEq c]
    (X : Matrix (b × c) (b × c) ℂ) :
    (Xᴴ * X).trace - ((cpDiag X)ᴴ * cpDiag X).trace =
      ((∑ i, ∑ j, ‖(X - cpDiag X) i j‖^2 : ℝ) : ℂ) := by
  rw [cpTraceSq, cpTraceSq, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.2 = j.2
  · have he : cpDiag X i j = X i j := by
      simp only [cpDiag, Matrix.blockDiagonal_apply, if_pos h, Matrix.submatrix_apply, Prod.eta]
      exact congrArg (X i) (Prod.ext rfl h)
    simp [Matrix.sub_apply, he]
  · simp [cpDiag, Matrix.blockDiagonal_apply, h]
theorem cpFact {b : Type} [Fintype b] [DecidableEq b] (A : Matrix b b ℂ)
    (hA : @Matrix.PosSemidef b ℂ _ Complex.partialOrder _ A) : ∃ U : Matrix b b ℂ, Uᴴ * U = A := by
  let := Matrix.instPartialOrder (n := b) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := b) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := b) (𝕜 := ℂ)
  let U := CFC.sqrt A
  refine ⟨U, ?_⟩
  rw [← Matrix.star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq]
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

def cpStack {b c : Type} (U : c → Matrix b b ℂ) : Matrix (b × c) b ℂ :=
  Matrix.of (fun i j => U i.2 i.1 j)

theorem cpStackGram {b c : Type} [Fintype b] [Fintype c] (U : c → Matrix b b ℂ) :
    (cpStack U)ᴴ * cpStack U = ∑ i, (U i)ᴴ * U i := by
  ext a d
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cpStack,
    Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem cpContrOfGram {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (U : Matrix a b ℂ) (hU : @Matrix.PosSemidef b ℂ _ Complex.partialOrder _ (1 - Uᴴ * U)) : cpContr U := by
  intro z
  rw [cpDot]
  let := Complex.partialOrder
  have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU).2 z
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hh
  have hre := (Complex.nonneg_iff.mp hh).1
  rw [Complex.sub_re] at hre
  exact sub_nonneg.mp hre

theorem cpRealTrace {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (U V : Matrix a b ℂ) (F : Matrix b b ℂ) (hF : Fᴴ = F) (n : ℕ) (hn : 1 ≤ n) :
    ((((U * F * Vᴴ)ᴴ) * (U * F * Vᴴ))^n).trace =
      ((F * (Uᴴ * U) * F * (Vᴴ * V))^n).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF]
  calc
    _ = ((V * ((F * (Uᴴ * U) * F) * Vᴴ))^n).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [cpRectTrace V _ n hn, Matrix.mul_assoc (F * (Uᴴ * U) * F)]

theorem cpRealBlock {b c : Type} [Fintype b] [Fintype c]
    (U V : c → Matrix b b ℂ) (F : Matrix b b ℂ) (i : c) :
    (cpStack U * F * (cpStack V)ᴴ).submatrix (fun a => (a,i)) (fun a => (a,i)) =
      U i * F * (V i)ᴴ := by
  ext a d
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    cpStack, Matrix.of_apply]
def cpPart {k : ℕ} (S : Set (ℝ × ℝ)) (cell : Fin k → Set (ℝ × ℝ)) (b : Bool) :
    Fin k ⊕ Bool → Set (ℝ × ℝ)
  | Sum.inl i => S ∩ cell i
  | Sum.inr t => if t = b then S \ (⋃ i, cell i) else ∅

theorem cpPartMeas {k : ℕ} {S : Set (ℝ × ℝ)} {cell : Fin k → Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hc : ∀ i, MeasurableSet (cell i)) (b : Bool) (i : Fin k ⊕ Bool) :
    MeasurableSet (cpPart S cell b i) := by
  cases i with
  | inl i => exact hS.inter (hc i)
  | inr t =>
      simp only [cpPart]
      split
      · exact hS.diff (MeasurableSet.iUnion hc)
      · exact MeasurableSet.empty

theorem cpPartSub {k : ℕ} (S : Set (ℝ × ℝ)) (cell : Fin k → Set (ℝ × ℝ))
    (b : Bool) (i : Fin k ⊕ Bool) : cpPart S cell b i ⊆ S := by
  cases i with
  | inl i => exact Set.inter_subset_left
  | inr t =>
    simp only [cpPart]
    split
    · exact Set.diff_subset
    · exact Set.empty_subset _

theorem cpPartHit {k : ℕ} (S : Set (ℝ × ℝ)) (cell : Fin k → Set (ℝ × ℝ))
    (hd : Pairwise fun i j => Disjoint (cell i) (cell j))
    (b : Bool) {p : ℝ × ℝ} (hp : p ∈ S) : ∃! i, p ∈ cpPart S cell b i := by
  classical
  by_cases hu : p ∈ ⋃ i, cell i
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
    refine ⟨Sum.inl j, ⟨hp,hj⟩, ?_⟩
    intro i hi
    cases i with
    | inl i =>
      congr 1
      by_contra h
      exact Set.disjoint_left.mp (hd h) hi.2 hj
    | inr t => by_cases h : t = b <;> simp [cpPart, h, hu] at hi
  · refine ⟨Sum.inr b, by simp [cpPart, hp, hu], ?_⟩
    intro i hi
    cases i with
    | inl i => exact (hu (Set.mem_iUnion.mpr ⟨i,hi.2⟩)).elim
    | inr t =>
      by_cases h : t = b
      · simp [h]
      · simp [cpPart, h] at hi

abbrev cpH (L : ℕ) := SphereLib.Slepian.HarmonicIndex L

theorem cpGramParts (L : ℕ) {k : ℕ} (S : Set (ℝ × ℝ)) (cell : Fin k → Set (ℝ × ℝ))
    (hS : MeasurableSet S) (hc : ∀ i, MeasurableSet (cell i))
    (hd : Pairwise fun i j => Disjoint (cell i) (cell j)) (b : Bool) :
    (∑ i, SphereLib.Slepian.regionGram (cpPart S cell b i) L) = SphereLib.Slepian.regionGram S L := by
  classical
  simp only [SphereLib.Internal.Service.lean_service.RGRAM_whole.regionGram_eq_pgG]
  apply Matrix.ext
  intro a d
  simp only [Matrix.sum_apply]
  rw [SphereLib.Internal.Service.lean_service.SEPADD_whole.entry_int L S hS]
  let G := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA
  have hi (i : Fin k ⊕ Bool) := cpPartMeas hS hc b i
  simp_rw [SphereLib.Internal.Service.lean_service.SEPADD_whole.entry_int L _ (hi _) a d]
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ =>
    SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA_integrable L _ (hi i) a d)]
  apply MeasureTheory.integral_congr_ae
  refine MeasureTheory.ae_of_all _ fun p => ?_
  change ∑ i, G L (cpPart S cell b i) a d p.1 p.2 = G L S a d p.1 p.2
  have ge (A : Set (ℝ × ℝ)) : G L A a d p.1 p.2 =
      if p ∈ A then G L Set.univ a d p.1 p.2 else 0 := by
    by_cases h : p ∈ A <;> simp [G, SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgA,
      SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgChi, h]
  by_cases hp : p ∈ S
  · obtain ⟨j,hj,hu⟩ := cpPartHit S cell hd b hp
    rw [Finset.sum_eq_single j, ge (cpPart S cell b j), if_pos hj, ge S, if_pos hp]
    · intro i _ hij
      rw [ge (cpPart S cell b i), if_neg fun h => hij (hu i h)]
    · simp
  · rw [ge S, if_neg hp]
    exact Finset.sum_eq_zero fun i _ => by
      rw [ge (cpPart S cell b i), if_neg fun h => hp (cpPartSub S cell b i h)]

theorem cpGramEmpty (L : ℕ) : SphereLib.Slepian.regionGram ∅ L = 0 := by
  ext i j
  simp [SphereLib.Slepian.regionGram]

theorem cpZeroTrace {b : Type} [Fintype b] [DecidableEq b] (F A B : Matrix b b ℂ)
    (n : ℕ) (hn : 1 ≤ n) (h : A = 0 ∨ B = 0) : ((F * A * F * B)^n).trace = 0 := by
  rcases h with rfl | rfl <;> simp [zero_pow (by omega : n ≠ 0)]
noncomputable def cpMoment (I O : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  let F := SphereLib.Slepian.degreeMultiplier L f
  ((F * SphereLib.Slepian.regionGram O L * F * SphereLib.Slepian.regionGram I L)^n).trace

theorem main : ∀ (I O : Set (ℝ × ℝ)) (L n k : ℕ) (f : ℕ → ℝ) (cell : Fin k → Set (ℝ × ℝ)),
    MeasurableSet I → MeasurableSet O → (∀ i, MeasurableSet (cell i)) →
    Pairwise (fun i j => Disjoint (cell i) (cell j)) → (∀ l, 0 ≤ f l ∧ f l ≤ 1) → 1 ≤ n →
    let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
    let F := SphereLib.Slepian.degreeMultiplier L f
    let R := SphereLib.Slepian.regionGram
    ‖((F * R O L * F * R I L) ^ n).trace -
        ∑ i, ((F * R (O ∩ cell i) L * F * R (I ∩ cell i) L) ^ n).trace‖ ≤
      n * (2 * n - 1) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
            (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
            K (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
            Real.sin θ * Real.sin θ' := by
  intro I O L n k f cell hI hO hc hd hf hn
  classical
  let E := SphereLib.Internal.Service.lean_service.PATCHGRAM_whole.pgI4R (fun θ φ θ' φ' =>
    I.indicator (fun _ => (1 : ℝ)) (θ, φ) * O.indicator (fun _ => (1 : ℝ)) (θ', φ') *
      (1 - (⋃ i, cell i ×ˢ cell i).indicator (fun _ => (1 : ℝ)) ((θ, φ), (θ', φ'))) *
      cutK L f (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')) ^ 2 *
      Real.sin θ * Real.sin θ')
  change ‖cpMoment I O L f n - ∑ i, cpMoment (I ∩ cell i) (O ∩ cell i) L f n‖ ≤
    n * (2 * n - 1) * E
  let P := cpPart O cell false
  let Q := cpPart I cell true
  let R := fun S => SphereLib.Slepian.regionGram S L
  let F := SphereLib.Slepian.degreeMultiplier L f
  have htF : Fᴴ = F := SphereLib.Internal.Service.lean_service.SCALARSIGN_whole.sc_star_dmul L f
  have hFc : cpContr F := cpDContr (fun a : cpH L => f a.1.val) (fun a => hf a.1.val)
  have hU (i : Fin k ⊕ Bool) : ∃ U : Matrix (cpH L) (cpH L) ℂ, Uᴴ * U = R (P i) :=
    cpFact _ (SphereLib.Internal.Service.lean_service.MASKTN_whole.mt_psd_gram _ L
      (cpPartMeas hO hc false i))
  have hV (i : Fin k ⊕ Bool) : ∃ V : Matrix (cpH L) (cpH L) ℂ, Vᴴ * V = R (Q i) :=
    cpFact _ (SphereLib.Internal.Service.lean_service.MASKTN_whole.mt_psd_gram _ L
      (cpPartMeas hI hc true i))
  choose U hU using hU
  choose V hV using hV
  have hUg : (cpStack U)ᴴ * cpStack U = R O := by
    rw [cpStackGram]
    simp_rw [hU]
    exact cpGramParts L O cell hO hc hd false
  have hVg : (cpStack V)ᴴ * cpStack V = R I := by
    rw [cpStackGram]
    simp_rw [hV]
    exact cpGramParts L I cell hI hc hd true
  have hUc : cpContr (cpStack U) := cpContrOfGram _ (by
    rw [hUg]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.mt_psd_gram_compl O L hO)
  have hVc : cpContr (cpStack V) := cpContrOfGram _ (by
    rw [hVg]
    exact SphereLib.Internal.Service.lean_service.MASKTN_whole.mt_psd_gram_compl I L hI)
  let X := cpStack U * F * (cpStack V)ᴴ
  have hXc : cpContr X := cpContrMul (cpContrMul hUc hFc) (cpContrAdj hVc)
  have hx (m : ℕ) (hm : 1 ≤ m) : ((Xᴴ * X)^m).trace = cpMoment I O L f m := by
    dsimp only [X, cpMoment]
    rw [cpRealTrace _ _ _ htF m hm, hUg, hVg]
  have hy (m : ℕ) (hm : 1 ≤ m) : (((cpDiag X)ᴴ * cpDiag X)^m).trace =
      ∑ i, cpMoment (I ∩ cell i) (O ∩ cell i) L f m := by
    rw [cpDiagTrace]
    have h (i : Fin k ⊕ Bool) :
        (((X.submatrix (fun a => (a,i)) (fun a => (a,i)))ᴴ *
          X.submatrix (fun a => (a,i)) (fun a => (a,i)))^m).trace =
          cpMoment (Q i) (P i) L f m := by
      rw [show _ = U i * F * (V i)ᴴ from cpRealBlock U V F i,
        cpRealTrace _ _ _ htF m hm, hU, hV]
      rfl
    simp_rw [h]
    rw [Fintype.sum_sum_type]
    have hz (b : Bool) : cpMoment (Q (Sum.inr b)) (P (Sum.inr b)) L f m = 0 := by
      apply cpZeroTrace _ _ _ m hm
      cases b
      · right
        simpa [Q, cpPart, R] using cpGramEmpty L
      · left
        simpa [P, cpPart, R] using cpGramEmpty L
    simp only [hz, Finset.sum_const_zero, add_zero]
    rfl
  have h1 : (Xᴴ * X).trace - ((cpDiag X)ᴴ * cpDiag X).trace = (E : ℂ) := by
    have hx1 := hx 1 le_rfl
    have hy1 := hy 1 le_rfl
    rw [← pow_one (Xᴴ * X), ← pow_one ((cpDiag X)ᴴ * cpDiag X), hx1, hy1]
    simpa only [cpMoment, pow_one] using pinch_n1 I O L k f cell hI hO hc hd
  have he : (∑ i, ∑ j, ‖(X - cpDiag X) i j‖^2) = E :=
    Complex.ofReal_injective ((cpHsDiff X).symm.trans h1)
  simpa only [hx n hn, hy n hn, he] using cpPinch X hXc n


end SphereLib.Internal.Service.lean_service.CUTPINCH_whole
