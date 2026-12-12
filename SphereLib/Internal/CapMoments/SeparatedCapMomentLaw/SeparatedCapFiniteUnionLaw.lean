import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_finset_law of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw

theorem fl_union_meas (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (S : Finset (Fin m)) :
    MeasurableSet (⋃ i ∈ S, csCap (c i) (Θ i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.csCap_measurable (c j) (Θ j)).union ih

noncomputable def flY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def flG (L : ℕ) (Ω : Set (ℝ × ℝ)) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) : ℝ) : ℂ) *
        flY L a θ φ * star (flY L b θ φ) * (Real.sin θ : ℂ)

theorem fl_csT_eq (L n : ℕ) (Ω : Set (ℝ × ℝ)) :
    csT L n Ω = ((flG L Ω - flG L Ω * flG L Ω) ^ n).trace.re := rfl

theorem flG_empty (L : ℕ) : flG L (∅ : Set (ℝ × ℝ)) = 0 := by
  ext a b
  simp [flG]

theorem fl_csT_empty (L n : ℕ) (hn : 1 ≤ n) : csT L n (∅ : Set (ℝ × ℝ)) = 0 := by
  rw [fl_csT_eq, flG_empty, zero_mul, sub_zero, zero_pow (by omega : n ≠ 0)]
  simp

theorem fl_cap_rot (L n : ℕ) (c : ℝ × ℝ) (Θ : ℝ) (h0 : 0 < Θ) (hπ : Θ < Real.pi) (hn : 1 ≤ n) :
    csT L n (csCap c Θ) = csT L n {p | p.1 ≤ Θ} :=
  SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.main L n Θ c.1 c.2 h0 hπ hn

theorem fl_sep (L : ℕ) (hL : 1 ≤ L) (A B : Set (ℝ × ℝ)) (δ : ℝ) (n : ℕ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hDisj : Disjoint A B)
    (hδ0 : 0 < δ) (hδπ : δ < Real.pi) (hn : 1 ≤ n)
    (hsep : ∀ p ∈ A, ∀ q ∈ B, csCd p q ≤ Real.cos δ) :
    |csT L n (A ∪ B) - csT L n A - csT L n B| ≤
      4 ^ n * (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2) +
        Real.sqrt (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2)) *
          (Real.sqrt (csT L 1 A) + Real.sqrt (csT L 1 B))) :=
  SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity.main L hL A B δ n hA hB hDisj hδ0 hδπ hn hsep

theorem fl_union_disj (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hsep : ∀ i j : Fin m, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    Disjoint (csCap (c j) (Θ j)) (⋃ i ∈ S, csCap (c i) (Θ i)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hq' : ∃ i ∈ S, p ∈ csCap (c i) (Θ i) := by simpa using hq
  obtain ⟨i, hi, hpi⟩ := hq'
  have hij : i ≠ j := fun hh => hj (hh ▸ hi)
  have h1 : csCd p p ≤ Real.cos δ := hsep i j hij p hpi p hp
  have h2 : csCd p p = 1 :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.csCd_self p
  have h3 : Real.cos δ < 1 :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.cos_lt_one_of_mem δ hδ hδπ
  linarith

theorem fl_union_sep (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ)
    (hsep : ∀ i j : Fin m, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    ∀ p ∈ csCap (c j) (Θ j), ∀ q ∈ ⋃ i ∈ S, csCap (c i) (Θ i), csCd p q ≤ Real.cos δ := by
  intro p hp q hq
  have hq' : ∃ i ∈ S, q ∈ csCap (c i) (Θ i) := by simpa using hq
  obtain ⟨i, hi, hqi⟩ := hq'
  have hij : i ≠ j := fun hh => hj (hh ▸ hi)
  exact hsep j i (Ne.symm hij) p hp q hqi

theorem fl_squeeze (u b : ℕ → ℝ) (hb : ∀ L, |u L| ≤ b L)
    (h : Filter.Tendsto b Filter.atTop (nhds 0)) : Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun L => norm_nonneg _) ?_)
  intro L
  show ‖u L‖ ≤ b L
  rw [Real.norm_eq_abs]
  exact hb L

theorem fl_inv_log_le (L : ℕ) (hL : 2 ≤ L) :
    (1:ℝ) / Real.log L ≤ (1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := by
  have hlog2 : (0:ℝ) < Real.log 2 :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
  have h2L : Real.log 2 ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  have hLlog : (0:ℝ) < Real.log (L : ℝ) := lt_of_lt_of_le hlog2 h2L
  have hs : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (L : ℝ)) := Real.sqrt_le_sqrt h2L
  have hss : Real.sqrt (Real.log (L : ℝ)) * Real.sqrt (Real.log (L : ℝ)) = Real.log (L : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hLlog)
  have hsq : Real.sqrt ((Real.log L)⁻¹) = 1 / Real.sqrt (Real.log (L : ℝ)) := by
    rw [Real.sqrt_inv, inv_eq_one_div]
  have hstep : (1:ℝ) / Real.sqrt (Real.log L) ≤ 1 / Real.sqrt (Real.log 2) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog2) hs
  have h1 : (1:ℝ) / Real.log L = (1 / Real.sqrt (Real.log L)) * (1 / Real.sqrt (Real.log L)) := by
    rw [one_div_mul_one_div, hss]
  rw [hsq, h1]
  exact mul_le_mul_of_nonneg_right hstep (by positivity)

theorem fl_sqrt_prod (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (L : ℕ) (hL : 2 ≤ L) :
    Real.sqrt (K * (L : ℝ)) * Real.sqrt (C * ((L : ℝ) * Real.log L)) =
      Real.sqrt (K * C) * (L : ℝ) * Real.sqrt (Real.log L) := by
  have hL0 : (0:ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 0 ≤ L)
  have hnn : 0 ≤ K * (L : ℝ) := mul_nonneg hK hL0
  calc Real.sqrt (K * (L:ℝ)) * Real.sqrt (C * ((L:ℝ) * Real.log L))
        = Real.sqrt ((K * (L:ℝ)) * (C * ((L:ℝ) * Real.log L))) := (Real.sqrt_mul hnn _).symm
    _ = Real.sqrt (K * C * ((L:ℝ) ^ 2 * Real.log L)) := by congr 1; ring
    _ = Real.sqrt (K * C) * Real.sqrt ((L:ℝ) ^ 2 * Real.log L) :=
          Real.sqrt_mul (mul_nonneg hK hC) _
    _ = Real.sqrt (K * C) * (Real.sqrt ((L:ℝ) ^ 2) * Real.sqrt (Real.log L)) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (K * C) * ((L:ℝ) * Real.sqrt (Real.log L)) := by rw [Real.sqrt_sq hL0]
    _ = Real.sqrt (K * C) * (L:ℝ) * Real.sqrt (Real.log L) := by ring

theorem fl_cs_step (n : ℕ) (X Y Z a b t : ℕ → ℝ) (c C : ℝ)
    (hbound : ∀ L : ℕ, 2 ≤ L → |X L - Y L - Z L| ≤ 4 ^ n * (t L + Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L))))
    (ht : ∀ L : ℕ, 2 ≤ L → 0 ≤ t L ∧ t L ≤ c * L)
    (hab : ∀ L : ℕ, 2 ≤ L → a L ≤ C * (L * Real.log L) ∧ b L ≤ C * (L * Real.log L)) :
    Filter.Tendsto (fun L : ℕ => (X L - Y L - Z L) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  set K := max c 0
  set K' := max C 0
  have hK : 0 ≤ K := le_max_right c 0
  have hK' : 0 ≤ K' := le_max_right C 0
  have hden : ∀ L : ℕ, 2 ≤ L → (0:ℝ) < (L : ℝ) * Real.log (L : ℝ) :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.logL_pos
  have hkey : ∀ L : ℕ, 2 ≤ L →
      |X L - Y L - Z L| ≤ 4 ^ n * (K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
    intro L hL
    have ht' := ht L hL
    have hab' := hab L hL
    have hL0 : (0:ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 0 ≤ L)
    have hLlog : (0:ℝ) ≤ Real.log (L : ℝ) :=
      le_of_lt (lt_of_lt_of_le SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
        (Real.log_le_log (by norm_num) (by exact_mod_cast hL)))
    have hct : t L ≤ K * L := le_trans ht'.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hL0)
    have ha : a L ≤ K' * ((L:ℝ) * Real.log L) :=
      le_trans hab'.1 (mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt (hden L hL)))
    have hb : b L ≤ K' * ((L:ℝ) * Real.log L) :=
      le_trans hab'.2 (mul_le_mul_of_nonneg_right (le_max_left C 0) (le_of_lt (hden L hL)))
    have hst : Real.sqrt (t L) ≤ Real.sqrt (K * (L:ℝ)) := Real.sqrt_le_sqrt hct
    have hsa : Real.sqrt (a L) ≤ Real.sqrt (K' * ((L:ℝ) * Real.log L)) := Real.sqrt_le_sqrt ha
    have hsb : Real.sqrt (b L) ≤ Real.sqrt (K' * ((L:ℝ) * Real.log L)) := Real.sqrt_le_sqrt hb
    have hsum : Real.sqrt (a L) + Real.sqrt (b L) ≤ 2 * Real.sqrt (K' * ((L:ℝ) * Real.log L)) := by
      linarith
    have hprod : Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
        2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
      have hnn : 0 ≤ Real.sqrt (t L) := Real.sqrt_nonneg _
      have p1 : Real.sqrt (t L) * Real.sqrt (a L) ≤
          Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L)) :=
        mul_le_mul hst hsa (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have p2 : Real.sqrt (t L) * Real.sqrt (b L) ≤
          Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L)) :=
        mul_le_mul hst hsb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h1 : Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
          Real.sqrt (K * (L:ℝ)) * (2 * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := by
        rw [mul_add]
        nlinarith [p1, p2]
      calc Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L))
            ≤ Real.sqrt (K * (L:ℝ)) * (2 * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := h1
        _ = 2 * (Real.sqrt (K * (L:ℝ)) * Real.sqrt (K' * ((L:ℝ) * Real.log L))) := by ring
        _ = 2 * (Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
              rw [fl_sqrt_prod K K' hK hK' L hL]
        _ = 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by ring
    have hfin : t L + Real.sqrt (t L) * (Real.sqrt (a L) + Real.sqrt (b L)) ≤
        K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
      linarith
    exact le_trans (hbound L hL)
      (mul_le_mul_of_nonneg_left hfin (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n))
  refine fl_squeeze (fun L => (X L - Y L - Z L) / (L * Real.log L))
    (fun L => (4:ℝ) ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) *
      Real.sqrt ((Real.log (L:ℝ))⁻¹)) ?_ ?_
  · intro L
    by_cases hL : 2 ≤ L
    · have hLlog : (0:ℝ) < Real.log (L : ℝ) :=
        lt_of_lt_of_le SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.log_two_pos
          (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
      have hdenL := hden L hL
      have habs : |(X L - Y L - Z L) / ((L:ℝ) * Real.log L)| =
          |X L - Y L - Z L| / ((L:ℝ) * Real.log L) := by
        rw [abs_div, abs_of_pos hdenL]
      have hnum := hkey L hL
      have h3 : ((4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L))) *
          ((L:ℝ) * Real.log L) =
          4 ^ n * (K * (L:ℝ) + 2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L)) := by
        have hA : (K / Real.log L) * ((L:ℝ) * Real.log L) = K * (L:ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hLlog.ne']
        have hB : (2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) * ((L:ℝ) * Real.log L) =
            2 * Real.sqrt (K * K') * (L:ℝ) * Real.sqrt (Real.log L) := by
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, Real.div_sqrt]
          try ring
        rw [mul_assoc, add_mul, hA, hB]
        try ring
      have hdiv : |X L - Y L - Z L| / ((L:ℝ) * Real.log L) ≤
          (4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) := by
        rw [div_le_iff₀ hdenL, h3]
        exact hnum
      have hk : K / Real.log L ≤ (K / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        have h1 : (1:ℝ) / Real.log L ≤
            (1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := fl_inv_log_le L hL
        calc K / Real.log L = K * (1 / Real.log L) := by ring
          _ ≤ K * ((1 / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹)) :=
                mul_le_mul_of_nonneg_left h1 hK
          _ = (K / Real.sqrt (Real.log 2)) * Real.sqrt ((Real.log L)⁻¹) := by
                rw [← mul_assoc, mul_one_div]
      have hsq : 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L) =
          2 * Real.sqrt (K * K') * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        rw [Real.sqrt_inv, inv_eq_one_div, mul_one_div]
      have hre : (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) ≤
          (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        rw [add_mul, ← hsq]
        exact add_le_add hk (le_of_eq rfl)
      have hfin2 : (4:ℝ) ^ n * (K / Real.log L + 2 * Real.sqrt (K * K') / Real.sqrt (Real.log L)) ≤
          4 ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')) * Real.sqrt ((Real.log (L:ℝ))⁻¹) := by
        have h5 := mul_le_mul_of_nonneg_left hre (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n)
        simpa [mul_assoc] using h5
      rw [habs]
      exact le_trans hdiv hfin2
    · have hsmall : L = 0 ∨ L = 1 := by omega
      rcases hsmall with h0 | h1
      · subst h0
        simp [Real.log_zero]
      · subst h1
        simp [Real.log_one]
  · have hcont : Filter.Tendsto Real.sqrt (nhds (0:ℝ)) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero] at hcont
    have h1 : Filter.Tendsto (fun L : ℕ => (Real.log (L:ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop))
    have h2 : Filter.Tendsto (fun L : ℕ => Real.sqrt ((Real.log (L:ℝ))⁻¹)) Filter.atTop (nhds 0) :=
      hcont.comp h1
    have h3 := h2.const_mul ((4:ℝ) ^ n * (K / Real.sqrt (Real.log 2) + 2 * Real.sqrt (K * K')))
    simpa using h3

theorem main :
    ∀ (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ) (n : ℕ), 0 < δ → δ < Real.pi →
    1 ≤ n → (∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
    (∀ i j, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ) →
    ∀ S : Finset (Fin m),
      Filter.Tendsto (fun L : ℕ => (csT L n (⋃ i ∈ S, csCap (c i) (Θ i)) -
          ∑ i ∈ S, csT L n {p | p.1 ≤ Θ i}) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  intro m c Θ δ n hδ hδπ hn hΘ hsep
  have hcosδ : Real.cos δ < 1 :=
    SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.cos_lt_one_of_mem δ hδ hδπ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h : (fun L : ℕ => (csT L n (⋃ i ∈ (∅ : Finset (Fin m)), csCap (c i) (Θ i)) -
        ∑ i ∈ (∅ : Finset (Fin m)), csT L n {p | p.1 ≤ Θ i}) / (L * Real.log L)) = fun _ => 0 := by
      funext L
      simp [fl_csT_empty L n hn]
    rw [h]
    exact tendsto_const_nhds
  | insert j S hj ih =>
    have hAmeas : MeasurableSet (csCap (c j) (Θ j)) :=
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.csCap_measurable (c j) (Θ j)
    have hBmeas : MeasurableSet (⋃ i ∈ S, csCap (c i) (Θ i)) := fl_union_meas m c Θ S
    have hDisj : Disjoint (csCap (c j) (Θ j)) (⋃ i ∈ S, csCap (c i) (Θ i)) :=
      fl_union_disj m c Θ δ hδ hδπ hsep S j hj
    have hsepAB : ∀ p ∈ csCap (c j) (Θ j), ∀ q ∈ ⋃ i ∈ S, csCap (c i) (Θ i), csCd p q ≤ Real.cos δ :=
      fl_union_sep m c Θ δ hsep S j hj
    obtain ⟨CA, _, hCA⟩ :=
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.cap_bound (c j) (Θ j) (hΘ j).1 (hΘ j).2
    obtain ⟨CB, hCB⟩ :=
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.main m c Θ δ hδ hδπ hΘ hsep S
    have hLL : ∀ L : ℕ, 2 ≤ L → (0:ℝ) < (L : ℝ) * Real.log L :=
      SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound.logL_pos
    have hab : ∀ L : ℕ, 2 ≤ L →
        csT L 1 (csCap (c j) (Θ j)) ≤ (max CA CB) * (L * Real.log L) ∧
        csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i)) ≤ (max CA CB) * (L * Real.log L) := by
      intro L hL
      exact ⟨le_trans (hCA L hL)
          (mul_le_mul_of_nonneg_right (le_max_left CA CB) (le_of_lt (hLL L hL))),
        le_trans (hCB L hL)
          (mul_le_mul_of_nonneg_right (le_max_right CA CB) (le_of_lt (hLL L hL)))⟩
    have ht : ∀ L : ℕ, 2 ≤ L →
        0 ≤ ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2) ∧
          ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2) ≤ (4 / (1 - Real.cos δ) ^ 2) * L := by
      intro L hL
      have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
      have hLne : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      have hden : (0:ℝ) < (L:ℝ) * (1 - Real.cos δ) ^ 2 := by positivity
      have hnum : ((L:ℝ) + 1) ^ 2 ≤ 4 * (L:ℝ) ^ 2 := by nlinarith [hLr]
      constructor
      · exact div_nonneg (sq_nonneg _) (le_of_lt hden)
      · have h1 : ((L:ℝ) + 1) ^ 2 / ((L:ℝ) * (1 - Real.cos δ) ^ 2) ≤
            (4 * (L:ℝ) ^ 2) / ((L:ℝ) * (1 - Real.cos δ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden)
        have h2 : (4 * (L:ℝ) ^ 2) / ((L:ℝ) * (1 - Real.cos δ) ^ 2) = (4 / (1 - Real.cos δ) ^ 2) * L := by
          have e1 : (4 * (L:ℝ) ^ 2) / ((L:ℝ) * (1 - Real.cos δ) ^ 2) =
              ((4 * (L:ℝ) ^ 2) / (L:ℝ)) / (1 - Real.cos δ) ^ 2 := by rw [div_mul_eq_div_div]
          have e2 : (4 * (L:ℝ) ^ 2) / (L:ℝ) = 4 * (L:ℝ) := by
            rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ hLne]
          rw [e1, e2, div_mul_eq_mul_div]
        linarith
    have hsepb : ∀ L : ℕ, 2 ≤ L →
        |csT L n (csCap (c j) (Θ j) ∪ ⋃ i ∈ S, csCap (c i) (Θ i)) -
            csT L n (csCap (c j) (Θ j)) - csT L n (⋃ i ∈ S, csCap (c i) (Θ i))| ≤
          4 ^ n * (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2) +
            Real.sqrt (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2)) *
              (Real.sqrt (csT L 1 (csCap (c j) (Θ j))) + Real.sqrt (csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))))) := by
      intro L hL
      exact fl_sep L (by omega : 1 ≤ L) (csCap (c j) (Θ j)) (⋃ i ∈ S, csCap (c i) (Θ i)) δ n
        hAmeas hBmeas hDisj hδ hδπ hn hsepAB
    have hstep : Filter.Tendsto (fun L : ℕ =>
        (csT L n (csCap (c j) (Θ j) ∪ ⋃ i ∈ S, csCap (c i) (Θ i)) -
          csT L n (csCap (c j) (Θ j)) - csT L n (⋃ i ∈ S, csCap (c i) (Θ i))) / (L * Real.log L))
        Filter.atTop (nhds 0) :=
      fl_cs_step n
        (fun L => csT L n (csCap (c j) (Θ j) ∪ ⋃ i ∈ S, csCap (c i) (Θ i)))
        (fun L => csT L n (csCap (c j) (Θ j)))
        (fun L => csT L n (⋃ i ∈ S, csCap (c i) (Θ i)))
        (fun L => csT L 1 (csCap (c j) (Θ j)))
        (fun L => csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i)))
        (fun L => ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2))
        (4 / (1 - Real.cos δ) ^ 2) (max CA CB) hsepb ht hab
    have hnum : ∀ L : ℕ,
        (csT L n (⋃ i ∈ insert j S, csCap (c i) (Θ i)) -
            ∑ i ∈ insert j S, csT L n {p | p.1 ≤ Θ i}) =
          (csT L n (csCap (c j) (Θ j) ∪ ⋃ i ∈ S, csCap (c i) (Θ i)) -
            csT L n (csCap (c j) (Θ j)) - csT L n (⋃ i ∈ S, csCap (c i) (Θ i))) +
          (csT L n (⋃ i ∈ S, csCap (c i) (Θ i)) - ∑ i ∈ S, csT L n {p | p.1 ≤ Θ i}) := by
      intro L
      rw [Finset.sum_insert hj, Finset.set_biUnion_insert j S (fun i => csCap (c i) (Θ i)),
        fl_cap_rot L n (c j) (Θ j) (hΘ j).1 (hΘ j).2 hn]
      ring
    have hfun : (fun L : ℕ => (csT L n (⋃ i ∈ insert j S, csCap (c i) (Θ i)) -
            ∑ i ∈ insert j S, csT L n {p | p.1 ≤ Θ i}) / (L * Real.log L)) =
        (fun L : ℕ => (csT L n (csCap (c j) (Θ j) ∪ ⋃ i ∈ S, csCap (c i) (Θ i)) -
            csT L n (csCap (c j) (Θ j)) - csT L n (⋃ i ∈ S, csCap (c i) (Θ i))) / (L * Real.log L)) +
        (fun L : ℕ => (csT L n (⋃ i ∈ S, csCap (c i) (Θ i)) -
            ∑ i ∈ S, csT L n {p | p.1 ≤ Θ i}) / (L * Real.log L)) := by
      funext L
      rw [hnum L]
      exact add_div _ _ _
    rw [hfun]
    have hadd := Filter.Tendsto.add hstep ih
    rw [zero_add] at hadd
    exact hadd


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapFiniteUnionLaw
