import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.COUPLE_whole
import SphereLib.Internal.Service.lean_service.CROSSMASS_whole
import SphereLib.Internal.Service.lean_service.SHELLDISJ_whole
import SphereLib.Internal.Service.lean_service.ROWE1_whole
open Matrix

/-! leaf BLOCKWEIGHT_whole of blueprint BLOCKWEIGHT -/

namespace SphereLib.Internal.Service.lean_service.BLOCKWEIGHT_whole

theorem telesc (a : ℕ → ℝ) (N : ℕ) : (∑ l ∈ Finset.range N, (a l - a (l + 1))) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem abs_telesc_le (a : ℕ → ℝ) (N : ℕ) (h : ∀ l, l < N → a (l + 1) ≤ a l) :
    (∑ l ∈ Finset.range N, |a (l + 1) - a l|) ≤ a 0 - a N := by
  have h1 : (∑ l ∈ Finset.range N, |a (l + 1) - a l|) = (∑ l ∈ Finset.range N, (a l - a (l + 1))) := by
    apply Finset.sum_congr rfl
    intro l hl
    have h2 : a (l + 1) - a l ≤ 0 := by linarith [h l (Finset.mem_range.mp hl)]
    rw [abs_of_nonpos h2]
    ring
  rw [h1, telesc]

theorem cq_profile_le_one (x : ℝ) : |SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile x| ≤ 1 := by
  unfold SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile
  split_ifs with hp
  · have hz : Real.logb 2 x ≤ 1 + Real.logb 2 x := by linarith
    have h1 : 0 ≤ Real.smoothTransition (1 + Real.logb 2 x) - Real.smoothTransition (Real.logb 2 x) := by
      have := Real.smoothTransition.monotone hz
      linarith
    rw [abs_of_nonneg h1]
    have h2 : Real.smoothTransition (1 + Real.logb 2 x) ≤ 1 := Real.smoothTransition.le_one _
    have h3 : 0 ≤ Real.smoothTransition (Real.logb 2 x) := Real.smoothTransition.nonneg _
    linarith
  · rw [abs_zero]; norm_num

theorem geom_two_sum (N : ℕ) : (∑ i ∈ Finset.range N, ((2:ℝ) ^ i)⁻¹) = 2 - 2 * ((2:ℝ) ^ N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : ((2:ℝ) ^ (N + 1))⁻¹ = ((2:ℝ) ^ N)⁻¹ * 2⁻¹ := by
      rw [pow_succ]; field_simp
    rw [h2]
    ring

theorem geom_two_le (T : Finset ℕ) : (∑ i ∈ T, ((2:ℝ) ^ i)⁻¹) ≤ 2 := by
  let N := T.sup (fun i => i + 1)
  have hsub : T ⊆ Finset.range N := by
    intro i hi
    have : i + 1 ≤ T.sup (fun i => i + 1) := Finset.le_sup (f := fun i => i + 1) hi
    exact Finset.mem_range.mpr (by omega)
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := T) (t := Finset.range N)
    (f := fun i : ℕ => ((2:ℝ) ^ i)⁻¹) hsub (fun i _ _ => by positivity)
  rw [geom_two_sum N] at this
  have hN : 0 ≤ 2 * ((2:ℝ) ^ N)⁻¹ := by positivity
  linarith

theorem geom_two_shift (S : Finset ℕ) (j₀ : ℕ) (h : ∀ j ∈ S, j₀ ≤ j) :
    (∑ j ∈ S, ((2:ℝ) ^ j)⁻¹) ≤ 2 * ((2:ℝ) ^ j₀)⁻¹ := by
  have hkey : (∑ j ∈ S, ((2:ℝ) ^ j)⁻¹) = ((2:ℝ) ^ j₀)⁻¹ * (∑ j ∈ S, ((2:ℝ) ^ (j - j₀))⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j₀ ≤ j := h j hj
    have h3 : (2:ℝ) ^ j = 2 ^ j₀ * 2 ^ (j - j₀) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h3]
    field_simp
  rw [hkey]
  have h3 : (∑ j ∈ S, ((2:ℝ) ^ (j - j₀))⁻¹) = (∑ i ∈ S.image (fun j => j - j₀), ((2:ℝ) ^ i)⁻¹) := by
    refine (Finset.sum_image (g := fun j => j - j₀) (s := S) (f := fun i => ((2:ℝ) ^ i)⁻¹) ?_).symm
    intro j1 hj1 j2 hj2 hje
    have hj1' : j₀ ≤ j1 := h j1 hj1
    have hj2' : j₀ ≤ j2 := h j2 hj2
    have hje2 : j1 - j₀ = j2 - j₀ := hje
    omega
  rw [h3]
  have h2 : (∑ i ∈ S.image (fun j => j - j₀), ((2:ℝ) ^ i)⁻¹) ≤ 2 := geom_two_le _
  have h4 : 0 ≤ ((2:ℝ) ^ j₀)⁻¹ := by positivity
  nlinarith

theorem shell_step (L j : ℕ) (hi : 4 * (2:ℕ) ^ j ≤ L + 1) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, |deriv SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile x| ≤ M) :
    (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
      (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      ≤ 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j := by
  have hdiff : Differentiable ℝ SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile :=
    SphereLib.Internal.Service.lean_service.COUPLE_whole.cq_profile_smooth.differentiable (by norm_num)
  have hprof : ∀ l : ℕ, SphereLib.Slepian.shellWeight L j l =
      SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile (((L:ℝ) + 1 - l) / (2:ℝ) ^ j) :=
    fun l => SphereLib.Internal.Service.lean_service.COUPLE_whole.cq_weight_profile L j l hi
  have hpow : 0 < (2:ℝ) ^ j := by positivity
  -- max step size
  have hstep : ∀ l : ℕ, |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|
      ≤ M / (2:ℝ) ^ j := by
    intro l
    rw [hprof (l + 1), hprof l]
    simp only [Nat.cast_add_one]
    have hxy := SphereLib.Internal.Service.lean_service.COUPLE_whole.cq_mvt
      SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile M hdiff hM
      (((L:ℝ) + 1 - ((l:ℝ) + 1)) / (2:ℝ) ^ j) (((L:ℝ) + 1 - l) / (2:ℝ) ^ j)
    have hdiff2 : ((L:ℝ) + 1 - l) / (2:ℝ) ^ j - ((L:ℝ) + 1 - ((l:ℝ) + 1)) / (2:ℝ) ^ j = 1 / (2:ℝ) ^ j := by
      have : ((L:ℝ) + 1 - ((l:ℝ) + 1)) = ((L:ℝ) + 1 - l) - 1 := by ring
      rw [this]
      field_simp
      ring
    have habs2 : |((L:ℝ) + 1 - l) / (2:ℝ) ^ j - ((L:ℝ) + 1 - ((l:ℝ) + 1)) / (2:ℝ) ^ j| = 1 / (2:ℝ) ^ j := by
      rw [hdiff2, abs_of_nonneg (by positivity)]
    rw [habs2] at hxy
    have hmul : M * (1 / (2:ℝ) ^ j) = M / (2:ℝ) ^ j := by ring
    rw [hmul] at hxy
    rw [abs_sub_comm]
    exact hxy
  -- monotone pieces
  have hxpos : ∀ l : ℕ, l ≤ L → 0 < ((L:ℝ) + 1 - l) / (2:ℝ) ^ j := by
    intro l hl
    have hcl : (l:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr hl
    have : (0:ℝ) < ((L:ℝ) + 1 - l) := by linarith
    positivity
  have hy_mono : ∀ l : ℕ, l < L →
      Real.logb 2 (((L:ℝ) + 1 - (l + 1)) / (2:ℝ) ^ j) ≤ Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j) := by
    intro l hl
    have h1 : ((L:ℝ) + 1 - (l + 1)) / (2:ℝ) ^ j ≤ ((L:ℝ) + 1 - l) / (2:ℝ) ^ j := by
      have hc : (l:ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ l)
      have : ((L:ℝ) + 1 - (l + 1)) ≤ (L:ℝ) + 1 - l := by linarith
      exact div_le_div_of_nonneg_right this (le_of_lt hpow)
    have hxp1 : 0 < ((L:ℝ) + 1 - (l + 1)) / (2:ℝ) ^ j := by
      have h := hxpos (l + 1) (by omega)
      rw [Nat.cast_add_one] at h
      exact h
    have hxp2 : 0 < ((L:ℝ) + 1 - l) / (2:ℝ) ^ j := hxpos l (by omega)
    exact (Real.logb_le_logb (by norm_num) hxp1 hxp2).mpr h1
  -- sequences
  have hCmono : ∀ l : ℕ, l < L →
      Real.smoothTransition (1 + Real.logb 2 (((L:ℝ) + 1 - ((l + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j))
        ≤ Real.smoothTransition (1 + Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j)) := by
    intro l hl
    have hkey : Real.logb 2 (((L:ℝ) + 1 - ((l + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j) ≤
        Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j) := by
      have := hy_mono l hl
      exact_mod_cast this
    exact Real.smoothTransition.monotone (by linarith)
  have hDmono : ∀ l : ℕ, l < L →
      Real.smoothTransition (Real.logb 2 (((L:ℝ) + 1 - ((l + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j))
        ≤ Real.smoothTransition (Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j)) := by
    intro l hl
    have hkey : Real.logb 2 (((L:ℝ) + 1 - ((l + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j) ≤
        Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j) := by
      have := hy_mono l hl
      exact_mod_cast this
    exact Real.smoothTransition.monotone hkey
  set Ca : ℕ → ℝ := (fun l => Real.smoothTransition (1 + Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j))) with hCdef
  set Da : ℕ → ℝ := (fun l => Real.smoothTransition (Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j))) with hDdef
  have hCmono' : ∀ l : ℕ, l < L → Ca (l + 1) ≤ Ca l := by
    intro l hl
    exact hCmono l hl
  have hDmono' : ∀ l : ℕ, l < L → Da (l + 1) ≤ Da l := by
    intro l hl
    exact hDmono l hl
  have hCval : ∀ l : ℕ, Ca l = Real.smoothTransition (1 + Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j)) := by
    intro l
    rfl
  have hDval : ∀ l : ℕ, Da l = Real.smoothTransition (Real.logb 2 (((L:ℝ) + 1 - l) / (2:ℝ) ^ j)) := by
    intro l
    rfl
  have hCbound : Ca 0 ≤ 1 ∧ 0 ≤ Ca L := ⟨Real.smoothTransition.le_one _, Real.smoothTransition.nonneg _⟩
  have hDbound : Da 0 ≤ 1 ∧ 0 ≤ Da L := ⟨Real.smoothTransition.le_one _, Real.smoothTransition.nonneg _⟩
  have htvC : (∑ l ∈ Finset.range L, abs (Ca (l + 1) - Ca l)) ≤ 1 := by
    have := abs_telesc_le Ca L hCmono'
    linarith
  have htvD : (∑ l ∈ Finset.range L, abs (Da (l + 1) - Da l)) ≤ 1 := by
    have := abs_telesc_le Da L hDmono'
    linarith
  have hwa : ∀ l : ℕ, l ≤ L →
      SphereLib.Slepian.shellWeight L j l = Ca l - Da l := by
    intro l hl
    rw [hprof]
    have h0 : 0 < ((L:ℝ) + 1 - l) / (2:ℝ) ^ j := hxpos l hl
    unfold SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile
    rw [if_pos h0]
  have htv : (∑ l ∈ Finset.range (L + 1),
      |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|) ≤ 3 := by
    rw [Finset.sum_range_succ]
    have hlast : |SphereLib.Slepian.shellWeight L j (L + 1) - SphereLib.Slepian.shellWeight L j L| ≤ 1 := by
      have h1 : SphereLib.Slepian.shellWeight L j (L + 1) = 0 := by
        have h2 := hprof (L + 1)
        have h3 : ((L:ℝ) + 1 - ((L + 1 : ℕ) : ℝ)) / (2:ℝ) ^ j = 0 := by push_cast; ring
        rw [h2, h3]
        unfold SphereLib.Internal.Service.lean_service.COUPLE_whole.cqProfile
        rw [if_neg (by norm_num)]
      have h2 : |SphereLib.Slepian.shellWeight L j L| ≤ 1 := by
        rw [hprof]
        exact cq_profile_le_one _
      rw [h1, zero_sub, abs_neg]
      exact h2
    have hkey : ∀ l ∈ Finset.range L,
        abs (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)
          ≤ abs (Ca (l + 1) - Ca l) + abs (Da (l + 1) - Da l) := by
      intro l hl
      have hlt : l < L := Finset.mem_range.mp hl
      rw [hwa (l + 1) (by omega), hwa l (by omega)]
      have h2 : (Ca (l + 1) - Da (l + 1)) - (Ca l - Da l) = (Ca (l + 1) - Ca l) - (Da (l + 1) - Da l) := by ring
      rw [h2]
      have h3 := abs_sub_le (Ca (l + 1) - Ca l) (0:ℝ) (Da (l + 1) - Da l)
      simpa only [sub_zero, zero_sub, abs_neg] using h3
    have hsplit : (∑ l ∈ Finset.range L,
        abs (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
        ≤ (∑ l ∈ Finset.range L, abs (Ca (l + 1) - Ca l)) + (∑ l ∈ Finset.range L, abs (Da (l + 1) - Da l)) := by
      have hA : (∑ l ∈ Finset.range L,
          abs (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
          ≤ (∑ l ∈ Finset.range L, (abs (Ca (l + 1) - Ca l) + abs (Da (l + 1) - Da l))) :=
        Finset.sum_le_sum hkey
      have hB : (∑ l ∈ Finset.range L, (abs (Ca (l + 1) - Ca l) + abs (Da (l + 1) - Da l)))
          = (∑ l ∈ Finset.range L, abs (Ca (l + 1) - Ca l)) + (∑ l ∈ Finset.range L, abs (Da (l + 1) - Da l)) :=
        Finset.sum_add_distrib
      linarith
    linarith
  -- combine
  set g : ℕ → ℝ := (fun l => SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) with hgdef
  have hgval : ∀ l : ℕ, g l = SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l :=
    fun l => rfl
  have hS1 : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (g l) ^ 2)
      ≤ (∑ l ∈ Finset.range (L + 1), ((L:ℝ) + 1) * (g l) ^ 2) := by
    apply Finset.sum_le_sum
    intro l hl
    have h2 : l ≤ L := by
      have := Finset.mem_range.mp hl
      omega
    have : (l:ℝ) + 1 ≤ (L:ℝ) + 1 := by
      have h3 : (l:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr h2
      linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hS2 : (∑ l ∈ Finset.range (L + 1), ((L:ℝ) + 1) * (g l) ^ 2)
      = ((L:ℝ) + 1) * (∑ l ∈ Finset.range (L + 1), (g l) ^ 2) := by rw [← Finset.mul_sum]
  have hS3 : (∑ l ∈ Finset.range (L + 1), (g l) ^ 2)
      ≤ (∑ l ∈ Finset.range (L + 1), (M / (2:ℝ) ^ j) * |g l|) := by
    apply Finset.sum_le_sum
    intro l hl
    have hst := hstep l
    have h3 : (g l) ^ 2 = |g l| ^ 2 := by rw [← sq_abs]
    rw [h3, pow_two]
    exact mul_le_mul_of_nonneg_right hst (abs_nonneg _)
  have hS4 : (∑ l ∈ Finset.range (L + 1), (M / (2:ℝ) ^ j) * |g l|)
      = (M / (2:ℝ) ^ j) * (∑ l ∈ Finset.range (L + 1), |g l|) := by rw [← Finset.mul_sum]
  have hS5 : (∑ l ∈ Finset.range (L + 1), |g l|) ≤ 3 := by
    have : (∑ l ∈ Finset.range (L + 1), |g l|)
        = (∑ l ∈ Finset.range (L + 1), |SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l|) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hgval]
    rw [this]
    exact htv
  have hS6 : (M / (2:ℝ) ^ j) * (∑ l ∈ Finset.range (L + 1), |g l|) ≤ (M / (2:ℝ) ^ j) * 3 :=
    mul_le_mul_of_nonneg_left hS5 (by positivity)
  have hS7 : ((L:ℝ) + 1) * (∑ l ∈ Finset.range (L + 1), (g l) ^ 2)
      ≤ ((L:ℝ) + 1) * ((M / (2:ℝ) ^ j) * 3) := by
    have h8 : (∑ l ∈ Finset.range (L + 1), (g l) ^ 2) ≤ (M / (2:ℝ) ^ j) * 3 := hS3.trans (hS4.le.trans hS6)
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hS8 : ((L:ℝ) + 1) * ((M / (2:ℝ) ^ j) * 3) = 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j := by ring
  calc
    (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (g l) ^ 2)
        ≤ (∑ l ∈ Finset.range (L + 1), ((L:ℝ) + 1) * (g l) ^ 2) := hS1
    _ = ((L:ℝ) + 1) * (∑ l ∈ Finset.range (L + 1), (g l) ^ 2) := hS2
    _ ≤ ((L:ℝ) + 1) * ((M / (2:ℝ) ^ j) * 3) := hS7
    _ = 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j := hS8

theorem weight_sq (u : ℝ) (hu : 0 ≤ u) (hπ : u ≤ Real.pi) :
    u ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos u) := by
  have h := SphereLib.Internal.Service.lean_service.CROSSMASS_whole.cm_u_le u hu hπ
  have ha : 0 ≤ 1 - Real.cos u := by
    have := Real.cos_le_one u
    linarith
  have hroot : (Real.sqrt (1 - Real.cos u)) ^ 2 = 1 - Real.cos u := Real.sq_sqrt ha
  have hbase : (Real.pi / Real.sqrt 2) ^ 2 = Real.pi ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    try ring
  have hkey : (Real.pi / Real.sqrt 2 * Real.sqrt (1 - Real.cos u)) ^ 2
      = (Real.pi ^ 2 / 2) * (1 - Real.cos u) := by
    rw [mul_pow, hroot, hbase]
    try ring
  have hsq : u ^ 2 ≤ (Real.pi / Real.sqrt 2 * Real.sqrt (1 - Real.cos u)) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hu h
  linarith

theorem card_two_supp (L l : ℕ) (A : Finset ℕ)
    (hmem : ∀ j ∈ A, SphereLib.Slepian.shellWeight L j l ≠ 0) : A.card ≤ 2 := by
  by_cases hA : A = ∅
  · rw [hA]
    simp
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hm0 : ∃ m, m ∈ A := hne
    obtain ⟨m0, hm⟩ := hm0
    have hmin : ∀ j ∈ A, A.min' hne ≤ j := fun j hj => Finset.min'_le A j hj
    have hsubset : A ⊆ Finset.Icc (A.min' hne) (A.min' hne + 1) := by
      intro j hj
      have h1 : A.min' hne ≤ j := hmin j hj
      have h2 : j ≤ A.min' hne + 1 := by
        by_contra hc
        rw [not_le] at hc
        have h3 : A.min' hne + 2 ≤ j := by omega
        have h4 := SphereLib.Internal.Service.lean_service.SHELLDISJ_whole.main L (A.min' hne) j l h3
        have h5 := hmem (A.min' hne) (Finset.min'_mem A hne)
        have h6 := hmem j hj
        exact absurd h4 (mul_ne_zero h5 h6)
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hcard := Finset.card_le_card hsubset
    rw [Nat.card_Icc] at hcard
    omega

theorem sum_sq_le_four (L : ℕ) (S : Finset ℕ) (l : ℕ) (t : ℕ → ℝ)
    (ht : ∀ j ∈ S, |t j| ≤ 1) :
    (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ 4 * (∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
  set T : Finset ℕ := S.filter (fun j => (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ≠ 0) with hT
  have hTsum : (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
      = (∑ j ∈ T, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) := by
    have hsub : T ⊆ S := Finset.filter_subset (fun j => (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ≠ 0) S
    have heq : (∑ j ∈ T, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
        = (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) :=
      Finset.sum_subset hsub (fun j hjS hjT => by
        have hjT2 : ¬ (j ∈ S ∧ (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ≠ 0) := by
          rw [hT] at hjT
          simpa [Finset.mem_filter] using hjT
        have hne : ¬ (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ≠ 0 :=
          fun hc => hjT2 ⟨hjS, hc⟩
        rw [not_not] at hne
        rw [hne]
        ring)
    exact heq.symm
  have hcardT : T.card ≤ 4 := by
    set A : Finset ℕ := S.filter (fun j => SphereLib.Slepian.shellWeight L j l ≠ 0) with hA
    set B : Finset ℕ := S.filter (fun j => SphereLib.Slepian.shellWeight L j (l + 1) ≠ 0) with hB
    have hmemA : ∀ j ∈ A, SphereLib.Slepian.shellWeight L j l ≠ 0 := by
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    have hmemB : ∀ j ∈ B, SphereLib.Slepian.shellWeight L j (l + 1) ≠ 0 := by
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    have hA2 : A.card ≤ 2 := card_two_supp L l A hmemA
    have hB2 : B.card ≤ 2 := card_two_supp L (l + 1) B hmemB
    have hsub : T ⊆ A ∪ B := by
      intro j hj
      have hj2 := Finset.mem_filter.mp hj
      rcases hj2 with ⟨hjS, hne⟩
      by_cases h2 : SphereLib.Slepian.shellWeight L j (l + 1) ≠ 0
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hjS, h2⟩))
      · rw [not_not] at h2
        have h3 : SphereLib.Slepian.shellWeight L j l ≠ 0 := by
          by_contra hc
          apply hne
          rw [h2, hc]
          ring
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hjS, h3⟩))
    have hcardU : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    have := Finset.card_le_card hsub
    omega
  have hsumle : (∑ j ∈ T, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
      ≤ 4 * (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := T)
      (f := fun j => t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
    have h2 : (∑ j ∈ T, (t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2)
        ≤ (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have htj : |t j| ≤ 1 := ht j hjS
      have h4 : (t j) ^ 2 ≤ 1 := by
        have h5 : |t j| * |t j| ≤ (1:ℝ) * 1 := mul_self_le_mul_self (abs_nonneg (t j)) htj
        have h6 : |t j| * |t j| = (t j) ^ 2 := by rw [← sq_abs]; ring
        have h7 : (1:ℝ) * 1 = 1 := by ring
        rw [h6, h7] at h5
        exact h5
      have h6 : 0 ≤ (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := sq_nonneg _
      have h7 : (t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
          = (t j) ^ 2 * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by ring
      rw [h7]
      have h8 := mul_le_mul_of_nonneg_right h4 h6
      have h9 : (1:ℝ) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2
          = (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2 := by ring
      rw [h9] at h8
      exact h8
    have hcard : (T.card : ℝ) ≤ 4 := by exact_mod_cast hcardT
    have ha : (T.card : ℝ) * (∑ j ∈ T, (t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2)
        ≤ (T.card : ℝ) * (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have hb : (T.card : ℝ) * (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
        ≤ 4 * (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact le_trans h1 (le_trans ha hb)
  rw [hTsum]
  have hfin : (∑ j ∈ T, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
      ≤ (∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by positivity)
  nlinarith

theorem main : ∃ C : ℝ, ∀ (L j₀ : ℕ) (S : Finset ℕ) (t : ℕ → ℝ),
  (∀ j ∈ S, j₀ ≤ j ∧ (2 : ℝ) ^ j ≤ ((L : ℝ) + 1) / 4 ∧ |t j| ≤ 1) →
  let f : ℕ → ℝ := fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l
  let K : ℝ → ℝ := fun t => ∑ l ∈ Finset.range (L + 1),
    (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l * (SphereLib.Slepian.legendrePoly l).eval t
  ∫ u in (0 : ℝ)..Real.pi, K (Real.cos u) ^ 2 * u ^ 2 * Real.sin u ≤ C * ((L : ℝ) + 1) / 2 ^ j₀ := by
  obtain ⟨M, hM0, hM, _⟩ := SphereLib.Internal.Service.lean_service.COUPLE_whole.cq_deriv_bounds
  refine ⟨2 * M, ?_⟩
  intro L j₀ S t hyp
  change (∫ u in (0 : ℝ)..Real.pi,
      (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) *
        (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u)) ^ 2 * u ^ 2 * Real.sin u)
    ≤ 2 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀
  set f : ℕ → ℝ := (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) with hf
  set G : ℝ → ℝ := (fun x => ∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * f l * (SphereLib.Slepian.legendrePoly l).eval x) with hG
  have hK : ∀ u : ℝ,
      (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) *
        (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u))
      = G (Real.cos u) / (4 * Real.pi) := by
    intro u
    rw [hG]
    show (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) *
        (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u))
      = (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * f l *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u)) / (4 * Real.pi)
    rw [hf, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  -- rewrite the goal with hK
  have hgoal : (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u)
      ≤ 2 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by
    -- step 1: weight inequality
    have hmono : (∫ u in (0:ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u)
        ≤ (∫ u in (0:ℝ)..Real.pi, (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := by
      have hcont1 : Continuous (fun u : ℝ => (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u) := by
        rw [hG]
        fun_prop
      have hcont2 : Continuous (fun u : ℝ => (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := by
        rw [hG]
        fun_prop
      refine intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := Real.pi) (le_of_lt Real.pi_pos) ?_ ?_ ?_
      · exact hcont1.intervalIntegrable _ _
      · exact hcont2.intervalIntegrable _ _
      · intro u hu
        have h1 : 0 ≤ (G (Real.cos u) / (4 * Real.pi)) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc hu
        have h3 : u ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos u) := weight_sq u hu.1 hu.2
        have h4 : (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u
            = ((G (Real.cos u) / (4 * Real.pi)) ^ 2 * Real.sin u) * u ^ 2 := by ring
        have h5 : (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u
            = ((G (Real.cos u) / (4 * Real.pi)) ^ 2 * Real.sin u) * ((Real.pi ^ 2 / 2) * (1 - Real.cos u)) := by ring
        rw [h4, h5]
        exact mul_le_mul_of_nonneg_left h3 (mul_nonneg h1 h2)
    -- step 2: substitution
    have hsub : (∫ u in (0:ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u)
        = (∫ x in (-1:ℝ)..1, (G x / (4 * Real.pi)) ^ 2 * (1 - x)) := by
      have hcont : Continuous (fun x : ℝ => (G x / (4 * Real.pi)) ^ 2 * (1 - x)) := by
        rw [hG]
        fun_prop
      have h := SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst
        (fun x : ℝ => (G x / (4 * Real.pi)) ^ 2 * (1 - x)) Real.pi hcont
      rw [Real.cos_pi] at h
      exact h
    -- step 3: constant factor
    have hGpow : (∫ x in (-1:ℝ)..1, (G x / (4 * Real.pi)) ^ 2 * (1 - x))
        = (1 / (16 * Real.pi ^ 2)) * (∫ x in (-1:ℝ)..1, G x ^ 2 * (1 - x)) := by
      have hpoint : ∀ x : ℝ, (G x / (4 * Real.pi)) ^ 2 * (1 - x)
          = (1 / (16 * Real.pi ^ 2)) * (G x ^ 2 * (1 - x)) := by
        intro x
        field_simp
        ring
      have h2 : (∫ x in (-1:ℝ)..1, (G x / (4 * Real.pi)) ^ 2 * (1 - x))
          = (∫ x in (-1:ℝ)..1, (1 / (16 * Real.pi ^ 2)) * (G x ^ 2 * (1 - x))) :=
        intervalIntegral.integral_congr (fun x _ => hpoint x)
      rw [h2, intervalIntegral.integral_const_mul]
    -- step 4: ROWE1 identity
    have hrowe : (∫ x in (-1:ℝ)..1, G x ^ 2 * (1 - x))
        = 2 * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
            (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) -
              SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2) := by
      rw [hG]
      exact SphereLib.Internal.Service.lean_service.ROWE1_whole.rowe_core L f
    -- step 5: roweG simplification
    have hf0 : f (L + 1) = 0 := by
      have h : ∀ j ∈ S, t j * SphereLib.Slepian.shellWeight L j (L + 1) = 0 := by
        intro j hj
        rw [SphereLib.Internal.Service.lean_service.SHELLDISJ_whole.shellw_zero_of_lt L j (L + 1) (Nat.lt_succ_self L)]
        ring
      have h2 : (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j (L + 1)) = 0 := Finset.sum_eq_zero h
      rw [hf]
      exact h2
    have hroweG : ∀ l ∈ Finset.range (L + 1),
        SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) -
          SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l
          = f (l + 1) - f l := by
      intro l hl
      have hlt : l < L + 1 := Finset.mem_range.mp hl
      have h1 : SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l = f l :=
        SphereLib.Internal.Service.lean_service.ROWE1_whole.rowe_g_of_le L f l (by omega)
      have h2 : SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) = f (l + 1) := by
        by_cases h : l + 1 ≤ L
        · exact SphereLib.Internal.Service.lean_service.ROWE1_whole.rowe_g_of_le L f (l + 1) h
        · have : l = L := by omega
          subst this
          rw [SphereLib.Internal.Service.lean_service.ROWE1_whole.rowe_g_succ_zero, hf0]
      rw [h1, h2]
    -- step 6: f difference
    have hfdiff : ∀ l : ℕ,
        f (l + 1) - f l
          = ∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) := by
      intro l
      rw [hf]
      show (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j (l + 1)) -
          (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l)
          = ∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)
      have hR : (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l))
          = (∑ j ∈ S, (t j * SphereLib.Slepian.shellWeight L j (l + 1) - t j * SphereLib.Slepian.shellWeight L j l)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_sub]
      rw [hR, ← Finset.sum_sub_distrib]
    -- step 7: sum bound
    have hsum : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (f (l + 1) - f l) ^ 2)
        ≤ 24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by
      have h0 : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (f (l + 1) - f l) ^ 2)
          = (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
              (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hfdiff]
      rw [h0]
      have h1 : ∀ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
          (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2
          ≤ ((l:ℝ) + 1) * (4 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
        intro l hl
        have h1a := sum_sq_le_four L S l t (fun j hj => (hyp j hj).2.2)
        exact mul_le_mul_of_nonneg_left h1a (by positivity)
      have h1b : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
          (∑ j ∈ S, t j * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l)) ^ 2)
          ≤ (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (4 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)) :=
        Finset.sum_le_sum h1
      have h2 : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (4 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
          = 4 * (∑ j ∈ S, ∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2) := by
        have hA : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (4 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
            = (∑ l ∈ Finset.range (L + 1), ∑ j ∈ S, 4 * (((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [hA, Finset.sum_comm]
        have hB2 : (4 * (∑ j ∈ S, ∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
            = (∑ j ∈ S, 4 * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)) := by
          rw [← Finset.mul_sum]
        rw [hB2]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.mul_sum]
      have h3 : ∀ j ∈ S, (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
          ≤ 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j := by
        intro j hj
        have hle : (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4 := (hyp j hj).2.1
        have hcast : ((4 * 2 ^ j : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
          push_cast
          have h7 : (4:ℝ) * (2:ℝ) ^ j ≤ 4 * (((L:ℝ) + 1) / 4) := mul_le_mul_of_nonneg_left hle (by norm_num)
          have h8 : (4:ℝ) * (((L:ℝ) + 1) / 4) = (L:ℝ) + 1 := by ring
          rw [h8] at h7
          exact h7
        have hi : 4 * (2:ℕ) ^ j ≤ L + 1 := Nat.cast_le.mp hcast
        exact shell_step L j hi M hM0 hM
      have h4 : (∑ j ∈ S, ∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
          ≤ (∑ j ∈ S, 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j) := Finset.sum_le_sum h3
      have h5 : (∑ j ∈ S, 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j)
          = 3 * M * ((L:ℝ) + 1) * (∑ j ∈ S, ((2:ℝ) ^ j)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        field_simp
      have h6 : (∑ j ∈ S, ((2:ℝ) ^ j)⁻¹) ≤ 2 * ((2:ℝ) ^ j₀)⁻¹ :=
        geom_two_shift S j₀ (fun j hj => (hyp j hj).1)
      have h7 : 3 * M * ((L:ℝ) + 1) * (∑ j ∈ S, ((2:ℝ) ^ j)⁻¹)
          ≤ 3 * M * ((L:ℝ) + 1) * (2 * ((2:ℝ) ^ j₀)⁻¹) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h9 : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (4 * ∑ j ∈ S, (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2))
          ≤ 24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by
        rw [h2]
        have i2 : (4:ℝ) * (∑ j ∈ S, 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j)
            ≤ (4:ℝ) * (3 * M * ((L:ℝ) + 1) * (2 * ((2:ℝ) ^ j₀)⁻¹)) :=
          mul_le_mul_of_nonneg_left (le_trans (le_of_eq h5) h7) (by norm_num)
        have i3 : (4:ℝ) * (3 * M * ((L:ℝ) + 1) * (2 * ((2:ℝ) ^ j₀)⁻¹)) = 24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by
          have j1 : ((2:ℝ) ^ j₀)⁻¹ = 1 / (2:ℝ) ^ j₀ := by rw [one_div]
          rw [j1]
          field_simp
          ring
        have i4 : (4:ℝ) * (∑ j ∈ S, ∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
            ≤ (4:ℝ) * (∑ j ∈ S, 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
        calc
          (4:ℝ) * (∑ j ∈ S, ∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (SphereLib.Slepian.shellWeight L j (l + 1) - SphereLib.Slepian.shellWeight L j l) ^ 2)
              ≤ (4:ℝ) * (∑ j ∈ S, 3 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j) := i4
          _ ≤ (4:ℝ) * (3 * M * ((L:ℝ) + 1) * (2 * ((2:ℝ) ^ j₀)⁻¹)) := i2
          _ = 24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := i3
      exact le_trans h1b h9
    -- final chain
    have hchain : (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u)
        ≤ (1 / 16) * (24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀) := by
      have hA : (∫ u in (0 : ℝ)..Real.pi, (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u)
          = (Real.pi ^ 2 / 2) * (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := by
        have hA1 : ∀ u : ℝ, ((Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u)
            = (Real.pi ^ 2 / 2) * ((G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := by
          intro u
          ring
        have hA2 : (∫ u in (0 : ℝ)..Real.pi, (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u)
            = (∫ u in (0 : ℝ)..Real.pi, (Real.pi ^ 2 / 2) * ((G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u)) :=
          intervalIntegral.integral_congr (fun u _ => hA1 u)
        rw [hA2, intervalIntegral.integral_const_mul]
      have hB : (Real.pi ^ 2 / 2) * ((1 / (16 * Real.pi ^ 2)) * (2 * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
          (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) - SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2)))
          = (1 / 16) * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
          (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) - SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2) := by
        field_simp
        try ring
      have hC : (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
          (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) - SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2)
          = (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (f (l + 1) - f l) ^ 2) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hroweG l hl]
      calc
        (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u)
            ≤ (∫ u in (0:ℝ)..Real.pi, (Real.pi ^ 2 / 2) * (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := hmono
        _ = (Real.pi ^ 2 / 2) * (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * (1 - Real.cos u) * Real.sin u) := hA
        _ = (Real.pi ^ 2 / 2) * (∫ x in (-1:ℝ)..1, (G x / (4 * Real.pi)) ^ 2 * (1 - x)) := by rw [hsub]
        _ = (Real.pi ^ 2 / 2) * ((1 / (16 * Real.pi ^ 2)) * (∫ x in (-1:ℝ)..1, G x ^ 2 * (1 - x))) := by rw [hGpow]
        _ = (Real.pi ^ 2 / 2) * ((1 / (16 * Real.pi ^ 2)) * (2 * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
            (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) - SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2))) := by rw [hrowe]
        _ = (1 / 16) * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) *
            (SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f (l + 1) - SphereLib.Internal.Service.lean_service.ROWE1_whole.roweG L f l) ^ 2) := hB
        _ = (1 / 16) * (∑ l ∈ Finset.range (L + 1), ((l:ℝ) + 1) * (f (l + 1) - f l) ^ 2) := by rw [hC]
        _ ≤ (1 / 16) * (24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hfinal : (1 / 16) * (24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀) ≤ 2 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by
      have hz : 0 ≤ M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by positivity
      have ha : (24:ℝ) * (M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀) = 24 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by ring
      have hb : (2:ℝ) * (M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀) = 2 * M * ((L:ℝ) + 1) / (2:ℝ) ^ j₀ := by ring
      rw [← ha, ← hb]
      nlinarith
    exact le_trans hchain hfinal
  -- rewrite goal with hK
  have hrew : (∫ u in (0 : ℝ)..Real.pi,
      (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) *
        (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u)) ^ 2 * u ^ 2 * Real.sin u)
      = (∫ u in (0 : ℝ)..Real.pi, (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u) := by
    apply intervalIntegral.integral_congr
    intro u _
    show (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) / (4 * Real.pi) *
        (∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) *
        (SphereLib.Slepian.legendrePoly l).eval (Real.cos u)) ^ 2 * u ^ 2 * Real.sin u
      = (G (Real.cos u) / (4 * Real.pi)) ^ 2 * u ^ 2 * Real.sin u
    rw [hK]
  rw [hrew]
  exact hgoal


end SphereLib.Internal.Service.lean_service.BLOCKWEIGHT_whole
