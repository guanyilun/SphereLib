import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.CapMoments.CapMomentAsymptotic.Proof
import SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity
open Matrix
open SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.Defs

/-! leaf CAPSLAW3_cs_union_T1 of blueprint CAPSLAW3 -/

namespace SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound

-- cumulative scratch proof file
theorem csCd_self (p : ℝ × ℝ) : csCd p p = 1 := by
  unfold csCd
  rw [sub_self, Real.cos_zero, mul_one]
  nlinarith [Real.sin_sq_add_cos_sq p.1]

theorem csCd_continuous_right (q : ℝ × ℝ) : Continuous (fun p : ℝ × ℝ => csCd p q) := by
  unfold csCd
  fun_prop

theorem csCap_measurable (c : ℝ × ℝ) (Θ : ℝ) : MeasurableSet (csCap c Θ) := by
  have h : csCap c Θ = (fun p : ℝ × ℝ => csCd p c) ⁻¹' Set.Ici (Real.cos Θ) := rfl
  rw [h]
  exact measurableSet_Ici.preimage (csCd_continuous_right c).measurable

theorem cos_lt_one_of_mem (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi) : Real.cos δ < 1 := by
  have hne : Real.cos δ ≠ 1 := by
    intro hc
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hc
    linarith
  exact Ne.lt_of_le hne (Real.cos_le_one δ)

theorem csT_cap_rotate (L : ℕ) (Θ : ℝ) (c : ℝ × ℝ) (h : 0 < Θ) (h' : Θ < Real.pi) :
    csT L 1 (csCap c Θ) = csT L 1 {p | p.1 ≤ Θ} :=
  SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.main L 1 Θ c.1 c.2 h h' (by norm_num)

theorem logL_pos (L : ℕ) (hL : 2 ≤ L) : 0 < (L : ℝ) * Real.log L := by
  have h1 : (1:ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  exact mul_pos (by exact_mod_cast (by omega : 0 < L)) (Real.log_pos h1)

theorem sqrt_le_of_le {x y : ℝ} (h : x ≤ y) (_hy : 0 ≤ y) : Real.sqrt x ≤ Real.sqrt y := by
  by_cases hx : 0 ≤ x
  · exact Real.sqrt_le_sqrt h
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
    exact Real.sqrt_nonneg y

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)

theorem le_sqrt_log (x : ℝ) (h : Real.log 2 ≤ x) : Real.sqrt x ≤ x / Real.sqrt (Real.log 2) := by
  have hxpos : 0 < x := lt_of_lt_of_le log_two_pos h
  have hle : Real.sqrt x * Real.sqrt (Real.log 2) ≤ x := by
    have h1 : Real.sqrt x * Real.sqrt (Real.log 2) = Real.sqrt (x * Real.log 2) :=
      (Real.sqrt_mul (le_of_lt hxpos) (Real.log 2)).symm
    rw [h1]
    have h2 : x * Real.log 2 ≤ x * x := mul_le_mul_of_nonneg_left h (le_of_lt hxpos)
    have h3 : Real.sqrt (x * x) = x := Real.sqrt_mul_self (le_of_lt hxpos)
    exact le_trans (Real.sqrt_le_sqrt h2) (le_of_eq h3)
  have hp : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr log_two_pos
  exact (le_div_iff₀ hp).mpr hle

theorem sqrt_log_bound (L : ℕ) (hL : 2 ≤ L) :
    Real.sqrt (Real.log L) ≤ Real.log L / Real.sqrt (Real.log 2) := by
  have h2L : (2:ℝ) ≤ L := by exact_mod_cast hL
  exact le_sqrt_log (Real.log L) (Real.log_le_log (by norm_num : (0:ℝ) < 2) h2L)

theorem polar_bound (Θ : ℝ) (h : 0 < Θ) (h' : Θ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → csT L 1 {p | p.1 ≤ Θ} ≤ C * (L * Real.log L) := by
  set κ := 2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant 1 with hk
  have ht : Filter.Tendsto (fun L : ℕ =>
      SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L 1 / (L * Real.log L))
      Filter.atTop (nhds κ) := by
    rw [hk]
    exact SphereLib.Internal.CapMoments.CapMomentAsymptotic.Proof.main Θ h h' 1 (by norm_num)
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp ht 1 (by norm_num : (0:ℝ) < 1)
  let f : ℕ → ℝ := fun L => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L 1 / (L * Real.log L)
  have hne : (Finset.Icc 2 (L₀ + 2)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
  set Cfin := (Finset.Icc 2 (L₀ + 2)).sup' hne f
  refine ⟨max 0 (max (κ + 1) Cfin), le_max_left 0 _, ?_⟩
  intro L hL
  have hLLpos : 0 < (L : ℝ) * Real.log L := logL_pos L hL
  have hT : csT L 1 {p | p.1 ≤ Θ} = SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L 1 := rfl
  rw [hT]
  have hreg : SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L 1 =
      f L * ((L : ℝ) * Real.log L) := by
    unfold f
    exact (div_mul_cancel₀ _ (ne_of_gt hLLpos)).symm
  rw [hreg]
  apply mul_le_mul_of_nonneg_right ?_ (le_of_lt hLLpos)
  by_cases hbig : L₀ ≤ L
  · have hd := hL₀ L hbig
    simp only [Real.dist_eq] at hd
    have hlt : f L < κ + 1 := by
      have : |f L - κ| < 1 := hd
      linarith [abs_lt.mp this]
    exact le_trans (le_of_lt hlt) (le_trans (le_max_left (κ + 1) Cfin) (le_max_right 0 _))
  · have hmem : L ∈ Finset.Icc 2 (L₀ + 2) := Finset.mem_Icc.mpr ⟨hL, by omega⟩
    exact le_trans (Finset.le_sup' f hmem) (le_trans (le_max_right (κ + 1) Cfin) (le_max_right 0 _))

theorem cap_bound (c : ℝ × ℝ) (Θ : ℝ) (h : 0 < Θ) (h' : Θ < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → csT L 1 (csCap c Θ) ≤ C * (L * Real.log L) := by
  obtain ⟨C, hC0, hC⟩ := polar_bound Θ h h'
  refine ⟨C, hC0, ?_⟩
  intro L hL
  rw [csT_cap_rotate L Θ c h h']
  exact hC L hL

theorem regionGram_empty (L : ℕ) : SphereLib.Slepian.regionGram (∅ : Set (ℝ × ℝ)) L = 0 := by
  ext a b
  simp only [Matrix.zero_apply]
  unfold SphereLib.Slepian.regionGram
  simp

theorem csT_empty (L : ℕ) : csT L 1 (∅ : Set (ℝ × ℝ)) = 0 := by
  have h : csT L 1 (∅ : Set (ℝ × ℝ)) = SphereLib.Slepian.regionMoment (∅ : Set (ℝ × ℝ)) L 1 := rfl
  rw [h]
  unfold SphereLib.Slepian.regionMoment
  rw [regionGram_empty L]
  simp

theorem union_arith (L : ℕ) (hL : 2 ≤ L) (d CA CB X Y : ℝ)
    (hd : 0 < d) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hX : X ≤ CA * ((L : ℝ) * Real.log L)) (hY : Y ≤ CB * ((L : ℝ) * Real.log L)) :
    X + Y + 4 * ((((L : ℝ) + 1) ^ 2 / ((L : ℝ) * d ^ 2))
        + Real.sqrt (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * d ^ 2)) * (Real.sqrt X + Real.sqrt Y))
      ≤ (CA + CB + 16 / (d ^ 2 * Real.log 2)
          + 8 * (Real.sqrt CA + Real.sqrt CB) / (d * Real.sqrt (Real.log 2))) * ((L : ℝ) * Real.log L) := by
  set t : ℝ := ((L : ℝ) + 1) ^ 2 / ((L : ℝ) * d ^ 2) with htdef
  set LL : ℝ := (L : ℝ) * Real.log L with hLLdef
  have hLrpos : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLLpos : 0 < LL := by rw [hLLdef]; exact logL_pos L hL
  have hLLnng : 0 ≤ LL := le_of_lt hLLpos
  have hlog2pos : 0 < Real.log 2 := log_two_pos
  have hlogL2 : Real.log 2 ≤ Real.log L :=
    Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hL)
  have hlogLpos : 0 < Real.log L := lt_of_lt_of_le hlog2pos hlogL2
  have hden : 0 < (L : ℝ) * d ^ 2 := mul_pos hLrpos (sq_pos_of_ne_zero (ne_of_gt hd))
  have ht0 : 0 ≤ t := by rw [htdef]; exact div_nonneg (sq_nonneg _) (le_of_lt hden)
  -- (1) t ≤ 4 L / d^2
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hstep : ((L : ℝ) + 1) ^ 2 ≤ (2 * (L : ℝ)) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ) + 1), abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (L:ℝ))]
    linarith [hLr]
  have hnum : ((L : ℝ) + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
    have h4 : (2 * (L : ℝ)) ^ 2 = 4 * (L : ℝ) ^ 2 := by ring
    linarith
  have ht1 : t ≤ 4 * (L : ℝ) ^ 2 / ((L : ℝ) * d ^ 2) := by
    rw [htdef]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
  have ht2 : 4 * (L : ℝ) ^ 2 / ((L : ℝ) * d ^ 2) = 4 * (L : ℝ) / d ^ 2 := by
    field_simp [ne_of_gt hLrpos, ne_of_gt hd]
  have htle : t ≤ 4 * (L : ℝ) / d ^ 2 := by rw [← ht2]; exact ht1
  -- (2) 4 t ≤ Kt * LL
  have h4t : 4 * t ≤ 16 * (L : ℝ) / d ^ 2 := by
    have h := mul_le_mul_of_nonneg_left htle (by norm_num : (0:ℝ) ≤ 4)
    have heq : 4 * (4 * (L : ℝ) / d ^ 2) = 16 * (L : ℝ) / d ^ 2 := by ring
    linarith
  have hLle : (L : ℝ) ≤ LL / Real.log 2 := by
    rw [hLLdef]
    exact (le_div_iff₀ hlog2pos).mpr (mul_le_mul_of_nonneg_left hlogL2 (le_of_lt hLrpos))
  have hkt : 16 * (L : ℝ) / d ^ 2 ≤ (16 / (d ^ 2 * Real.log 2)) * LL := by
    have h1 : 16 * (L : ℝ) / d ^ 2 = (16 / d ^ 2) * (L : ℝ) := by ring
    have h2 : (16 / d ^ 2) * (LL / Real.log 2) = (16 / (d ^ 2 * Real.log 2)) * LL := by
      field_simp [ne_of_gt hd, ne_of_gt hlog2pos, ne_of_gt hLLpos]
    have h3 : 0 ≤ (16:ℝ) / d ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have h4 : (16 / d ^ 2) * (L : ℝ) ≤ (16 / d ^ 2) * (LL / Real.log 2) :=
      mul_le_mul_of_nonneg_left hLle h3
    rw [h1, ← h2]
    exact h4
  -- (3) cross bound
  have hcross (a x : ℝ) (ha : 0 ≤ a) (hx : x ≤ a * LL) :
      4 * Real.sqrt t * Real.sqrt x ≤ (8 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL := by
    have hsx : Real.sqrt x ≤ Real.sqrt (a * LL) := sqrt_le_of_le hx (mul_nonneg ha hLLnng)
    have hmul : Real.sqrt t * Real.sqrt x ≤ Real.sqrt t * Real.sqrt (a * LL) :=
      mul_le_mul_of_nonneg_left hsx (Real.sqrt_nonneg t)
    have hsq : Real.sqrt t * Real.sqrt (a * LL) = Real.sqrt a * Real.sqrt (t * LL) := by
      rw [Real.sqrt_mul ha LL, Real.sqrt_mul ht0 LL]
      ring
    have hpr : t * LL ≤ (4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2 := by
      have h := mul_le_mul_of_nonneg_right htle hLLnng
      have heq : (4 * (L : ℝ) / d ^ 2) * LL = (4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2 := by
        rw [hLLdef]; ring
      rw [heq] at h
      exact h
    have hs2 : Real.sqrt ((4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2)
        = 2 * (L : ℝ) * Real.sqrt (Real.log L) / d := by
      have key : (2 * (L : ℝ) * Real.sqrt (Real.log L) / d) ^ 2
          = (4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2 := by
        simp only [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hlogLpos)]
        ring
      have hpos : 0 ≤ 2 * (L : ℝ) * Real.sqrt (Real.log L) / d := by positivity
      calc Real.sqrt ((4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2)
          = Real.sqrt ((2 * (L : ℝ) * Real.sqrt (Real.log L) / d) ^ 2) := by rw [key]
        _ = 2 * (L : ℝ) * Real.sqrt (Real.log L) / d := Real.sqrt_sq hpos
    have h3 : Real.sqrt a * Real.sqrt (t * LL)
        ≤ Real.sqrt a * Real.sqrt ((4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2) :=
      mul_le_mul_of_nonneg_left (sqrt_le_of_le hpr (by positivity)) (Real.sqrt_nonneg a)
    have h4 : Real.sqrt a * Real.sqrt ((4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2)
        = 2 * Real.sqrt a * (L : ℝ) * Real.sqrt (Real.log L) / d := by rw [hs2]; ring
    have h5 : 2 * Real.sqrt a * (L : ℝ) * Real.sqrt (Real.log L) / d
        ≤ 2 * Real.sqrt a * (L : ℝ) * (Real.log L / Real.sqrt (Real.log 2)) / d := by
      have hs := sqrt_log_bound L hL
      have hnn : 0 ≤ 2 * Real.sqrt a * (L : ℝ) / d := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hs hnn
      have heq1 : 2 * Real.sqrt a * (L : ℝ) / d * Real.sqrt (Real.log L)
          = 2 * Real.sqrt a * (L : ℝ) * Real.sqrt (Real.log L) / d := by ring
      have heq2 : 2 * Real.sqrt a * (L : ℝ) / d * (Real.log L / Real.sqrt (Real.log 2))
          = 2 * Real.sqrt a * (L : ℝ) * (Real.log L / Real.sqrt (Real.log 2)) / d := by ring
      rw [← heq1, ← heq2]
      exact hmul2
    have h6 : 2 * Real.sqrt a * (L : ℝ) * (Real.log L / Real.sqrt (Real.log 2)) / d
        = (2 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL := by
      rw [hLLdef]
      field_simp [ne_of_gt hd, Real.sqrt_ne_zero'.mpr hlog2pos]
    have h8 : Real.sqrt t * Real.sqrt x ≤ (2 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL := by
      calc Real.sqrt t * Real.sqrt x
          ≤ Real.sqrt t * Real.sqrt (a * LL) := hmul
        _ = Real.sqrt a * Real.sqrt (t * LL) := hsq
        _ ≤ Real.sqrt a * Real.sqrt ((4 * (L : ℝ) ^ 2 * Real.log L) / d ^ 2) := h3
        _ = 2 * Real.sqrt a * (L : ℝ) * Real.sqrt (Real.log L) / d := h4
        _ ≤ 2 * Real.sqrt a * (L : ℝ) * (Real.log L / Real.sqrt (Real.log 2)) / d := h5
        _ = (2 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL := h6
    calc 4 * Real.sqrt t * Real.sqrt x
        = 4 * (Real.sqrt t * Real.sqrt x) := by ring
      _ ≤ 4 * ((2 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL) :=
        mul_le_mul_of_nonneg_left h8 (by norm_num)
      _ = (8 * Real.sqrt a / (d * Real.sqrt (Real.log 2))) * LL := by ring
  have hx1 := hcross CA X hCA hX
  have hy1 := hcross CB Y hCB hY
  have heq : X + Y + 4 * (t + Real.sqrt t * (Real.sqrt X + Real.sqrt Y))
      = X + Y + 4 * t + 4 * Real.sqrt t * Real.sqrt X + 4 * Real.sqrt t * Real.sqrt Y := by ring
  rw [heq]
  have hre : (CA + CB + 16 / (d ^ 2 * Real.log 2)
        + 8 * (Real.sqrt CA + Real.sqrt CB) / (d * Real.sqrt (Real.log 2))) * LL
      = CA * LL + CB * LL + (16 / (d ^ 2 * Real.log 2)) * LL
        + (8 * Real.sqrt CA / (d * Real.sqrt (Real.log 2))) * LL
        + (8 * Real.sqrt CB / (d * Real.sqrt (Real.log 2))) * LL := by ring
  rw [hre]
  have hX2 : X ≤ CA * LL := by simpa only [hLLdef] using hX
  have hY2 : Y ≤ CB * LL := by simpa only [hLLdef] using hY
  have h4t2 : 4 * t ≤ (16 / (d ^ 2 * Real.log 2)) * LL := le_trans h4t hkt
  linarith

theorem main : ∀ (m : ℕ) (c : Fin m → ℝ × ℝ) (Θ : Fin m → ℝ) (δ : ℝ), 0 < δ → δ < Real.pi →
(∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
(∀ i j, i ≠ j → ∀ p ∈ csCap (c i) (Θ i), ∀ q ∈ csCap (c j) (Θ j), csCd p q ≤ Real.cos δ) →
∀ S : Finset (Fin m), ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
  csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i)) ≤ C * (L * Real.log L) := by
  intro m c Θ δ hδ0 hδπ hΘ hsep
  have hcos : Real.cos δ < 1 := cos_lt_one_of_mem δ hδ0 hδπ
  have hdpos : 0 < 1 - Real.cos δ := by linarith
  have key : ∀ (T : Finset (Fin m)), ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L →
      csT L 1 (⋃ i ∈ T, csCap (c i) (Θ i)) ≤ C * (L * Real.log L) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨0, le_refl 0, ?_⟩
      intro L hL
      have h : (⋃ i ∈ (∅ : Finset (Fin m)), csCap (c i) (Θ i)) = (∅ : Set (ℝ × ℝ)) := by simp
      rw [h, csT_empty, zero_mul]
    | insert j S hj ih =>
      obtain ⟨CA, hCA0, hCA⟩ := cap_bound (c j) (Θ j) (hΘ j).1 (hΘ j).2
      obtain ⟨CB, hCB0, hCB⟩ := ih
      refine ⟨CA + CB + 16 / ((1 - Real.cos δ) ^ 2 * Real.log 2)
          + 8 * (Real.sqrt CA + Real.sqrt CB) / ((1 - Real.cos δ) * Real.sqrt (Real.log 2)),
          by positivity, ?_⟩
      intro L hL
      have hAm : MeasurableSet (csCap (c j) (Θ j)) := csCap_measurable (c j) (Θ j)
      have hBm : MeasurableSet (⋃ i ∈ S, csCap (c i) (Θ i)) :=
        Finset.measurableSet_biUnion S (fun i _ => csCap_measurable (c i) (Θ i))
      have hdj : Disjoint (csCap (c j) (Θ j)) (⋃ i ∈ S, csCap (c i) (Θ i)) := by
        rw [Set.disjoint_left]
        intro p hp hq
        simp only [Set.mem_iUnion, Finset.mem_coe] at hq
        obtain ⟨i, hi, hqi⟩ := hq
        have hne : j ≠ i := by
          intro heq
          rw [← heq] at hi
          exact hj hi
        have hdd := hsep j i hne p hp p hqi
        rw [csCd_self p] at hdd
        linarith
      have hsepp : ∀ p ∈ csCap (c j) (Θ j), ∀ q ∈ (⋃ i ∈ S, csCap (c i) (Θ i)), csCd p q ≤ Real.cos δ := by
        intro p hp q hq
        simp only [Set.mem_iUnion, Finset.mem_coe] at hq
        obtain ⟨i, hi, hqi⟩ := hq
        have hne : j ≠ i := by
          intro heq
          rw [← heq] at hi
          exact hj hi
        exact hsep j i hne p hp q hqi
      have hsepadd : |csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
          - csT L 1 (csCap (c j) (Θ j)) - csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))|
          ≤ 4 * ((((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2))
              + Real.sqrt (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2)) *
                (Real.sqrt (csT L 1 (csCap (c j) (Θ j))) + Real.sqrt (csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))))) := by
        have h1 := SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity.main L (by omega : 1 ≤ L)
          (csCap (c j) (Θ j)) (⋃ i ∈ S, csCap (c i) (Θ i)) δ 1 hAm hBm hdj hδ0 hδπ (by norm_num) hsepp
        rw [pow_one] at h1
        exact h1
      have hunion : (⋃ i ∈ insert j S, csCap (c i) (Θ i))
          = csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)) :=
        Finset.set_biUnion_insert j S (fun i => csCap (c i) (Θ i))
      rw [hunion]
      have htri : csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
          ≤ csT L 1 (csCap (c j) (Θ j)) + csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))
            + |csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
                - csT L 1 (csCap (c j) (Θ j)) - csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))| := by
        have hA : csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
            - csT L 1 (csCap (c j) (Θ j)) - csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))
            ≤ |csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
                - csT L 1 (csCap (c j) (Θ j)) - csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))| := le_abs_self _
        linarith
      have hfin : csT L 1 (csCap (c j) (Θ j)) + csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))
            + |csT L 1 (csCap (c j) (Θ j) ∪ (⋃ i ∈ S, csCap (c i) (Θ i)))
                - csT L 1 (csCap (c j) (Θ j)) - csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))|
          ≤ csT L 1 (csCap (c j) (Θ j)) + csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))
            + 4 * ((((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2))
              + Real.sqrt (((L : ℝ) + 1) ^ 2 / ((L : ℝ) * (1 - Real.cos δ) ^ 2)) *
                (Real.sqrt (csT L 1 (csCap (c j) (Θ j))) + Real.sqrt (csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i))))) := by
        linarith [hsepadd]
      exact le_trans htri (le_trans hfin (union_arith L hL (1 - Real.cos δ) CA CB
        (csT L 1 (csCap (c j) (Θ j))) (csT L 1 (⋃ i ∈ S, csCap (c i) (Θ i)))
        hdpos hCA0 hCB0 (hCA L hL) (hCB L hL)))
  intro S
  obtain ⟨C, _, hC⟩ := key S
  exact ⟨C, hC⟩


end SphereLib.Internal.CapMoments.SeparatedCapMomentLaw.SeparatedCapUnionFirstMomentBound
