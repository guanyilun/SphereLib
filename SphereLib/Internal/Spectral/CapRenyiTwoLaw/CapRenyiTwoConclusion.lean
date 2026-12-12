import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral

/-! leaf RENYI2_whole of blueprint RENYI2 -/

namespace SphereLib.Internal.Spectral.CapRenyiTwoLaw.CapRenyiTwoConclusion

noncomputable def r2g (σ : ℝ) : ℝ := if σ = 0 then 2 else -Real.log (1 - 2 * σ) / σ

theorem r2g_mul (σ : ℝ) : σ * r2g σ = -Real.log (1 - 2 * σ) := by
  rcases eq_or_ne σ 0 with h | h
  · subst h
    simp [r2g]
  · have h1 : r2g σ = -Real.log (1 - 2 * σ) / σ := by
      simp only [r2g]
      rw [if_neg h]
    rw [h1]
    field_simp [h]

theorem r2g_zero : r2g 0 = 2 := by
  simp [r2g]

theorem r2g_near (σ : ℝ) (h : σ ∈ Set.Icc 0 (1 / 4)) : |r2g σ - 2| ≤ 8 * σ := by
  rcases eq_or_ne σ 0 with h0 | h0
  · subst h0
    simp [r2g]
  · have hσpos : 0 < σ := lt_of_le_of_ne h.1 (Ne.symm h0)
    have hu : 0 < 1 - 2 * σ := by nlinarith [h.2]
    have hlo : 2 * σ ≤ -Real.log (1 - 2 * σ) := by
      have := Real.log_le_sub_one_of_pos hu
      linarith
    have hhi : -Real.log (1 - 2 * σ) ≤ 2 * σ + 8 * σ ^ 2 := by
      have hle : Real.log ((1 - 2 * σ)⁻¹) ≤ (1 - 2 * σ)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
      rw [Real.log_inv] at hle
      have hden : (1 - 2 * σ)⁻¹ - 1 = 2 * σ / (1 - 2 * σ) := by
        field_simp
        ring
      rw [hden] at hle
      have hstep : 2 * σ / (1 - 2 * σ) - 2 * σ = 4 * σ ^ 2 / (1 - 2 * σ) := by
        field_simp [hu]
        ring
      have hbound : 4 * σ ^ 2 / (1 - 2 * σ) ≤ 8 * σ ^ 2 := by
        have hcmp := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ 4 * σ ^ 2) (by norm_num : (0:ℝ) < 1 / 2)
          (by nlinarith [h.2] : (1 / 2:ℝ) ≤ 1 - 2 * σ)
        have h8 : (4 * σ ^ 2) / (1 / 2:ℝ) = 8 * σ ^ 2 := by
          field_simp
          ring
        linarith
      nlinarith
    have hg : r2g σ = -Real.log (1 - 2 * σ) / σ := by
      simp only [r2g]
      rw [if_neg h0]
    rw [hg]
    have h2 : (2:ℝ) ≤ -Real.log (1 - 2 * σ) / σ := by
      have h := div_le_div_of_nonneg_right hlo (le_of_lt hσpos)
      have heq : 2 * σ / σ = (2:ℝ) := by field_simp [h0]
      rwa [heq] at h
    have h3 : -Real.log (1 - 2 * σ) / σ ≤ 2 + 8 * σ := by
      have h := div_le_div_of_nonneg_right hhi (le_of_lt hσpos)
      have heq : (2 * σ + 8 * σ ^ 2) / σ = 2 + 8 * σ := by
        field_simp [h0]
      rwa [heq] at h
    have hnn : 0 ≤ -Real.log (1 - 2 * σ) / σ - 2 := by linarith
    rw [abs_of_nonneg hnn]
    linarith

theorem r2g_cont : ContinuousOn r2g (Set.Icc 0 (1 / 4)) := by
  intro σ hσ
  rcases eq_or_ne σ 0 with h0 | h0
  · subst h0
    have hlo : Filter.Tendsto (fun x : ℝ => 2 - 8 * x)
        (nhdsWithin (0:ℝ) (Set.Icc 0 (1 / 4))) (nhds 2) := by
      have h : Filter.Tendsto (fun x : ℝ => 2 - 8 * x) (nhds (0:ℝ)) (nhds 2) := by
        have hc : Continuous (fun x : ℝ => 2 - 8 * x) := by fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    have hhi : Filter.Tendsto (fun x : ℝ => 2 + 8 * x)
        (nhdsWithin (0:ℝ) (Set.Icc 0 (1 / 4))) (nhds 2) := by
      have h : Filter.Tendsto (fun x : ℝ => 2 + 8 * x) (nhds (0:ℝ)) (nhds 2) := by
        have hc : Continuous (fun x : ℝ => 2 + 8 * x) := by fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Icc 0 (1 / 4)),
        2 - 8 * x ≤ r2g x ∧ r2g x ≤ 2 + 8 * x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := r2g_near x hx
      rw [abs_sub_le_iff] at this
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    have h : Filter.Tendsto r2g (nhdsWithin (0:ℝ) (Set.Icc 0 (1 / 4))) (nhds 2) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (by filter_upwards [hle] with x hx using hx.1)
        (by filter_upwards [hle] with x hx using hx.2)
    change Filter.Tendsto r2g (nhdsWithin (0:ℝ) (Set.Icc 0 (1 / 4))) (nhds (r2g 0))
    rw [r2g_zero]
    exact h
  · have h1 : 1 - 2 * σ ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hq : ContinuousAt (fun x : ℝ => -Real.log (1 - 2 * x) / x) σ := by
      have hinner : ContinuousAt (fun x : ℝ => 1 - 2 * x) σ := by fun_prop
      have hlog : ContinuousAt (fun x : ℝ => Real.log (1 - 2 * x)) σ := hinner.log h1
      apply ContinuousAt.div
      · exact hlog.neg
      · exact continuousAt_id
      · exact h0
    have hEq : r2g =ᶠ[nhdsWithin σ (Set.Icc 0 (1 / 4))]
        (fun x : ℝ => -Real.log (1 - 2 * x) / x) := by
      filter_upwards [inter_mem_nhdsWithin (Set.Icc 0 (1 / 4)) (isOpen_ne.mem_nhds h0)] with x hx
      have hx0 : x ≠ 0 := hx.2
      show r2g x = -Real.log (1 - 2 * x) / x
      simp only [r2g]
      rw [if_neg hx0]
    refine (hq.continuousWithinAt).congr_of_eventuallyEq hEq ?_
    show r2g σ = -Real.log (1 - 2 * σ) / σ
    simp only [r2g]
    rw [if_neg h0]

theorem r2g_integral : ∫ t in (0:ℝ)..1, r2g (t * (1 - t)) = Real.pi ^ 2 / 4 := by
  have key : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 →
      r2g (t * (1 - t)) = -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) := by
    intro t ht
    have hσ : t * (1 - t) ≠ 0 := mul_ne_zero (ne_of_gt ht.1) (by nlinarith [ht.1, ht.2])
    simp only [r2g]
    rw [if_neg hσ]
    have h1 : 1 - 2 * (t * (1 - t)) = t ^ 2 + (1 - t) ^ 2 := by ring
    rw [h1]
  have heq : (∫ t in (0:ℝ)..1, r2g (t * (1 - t))) =
      ∫ t in (0:ℝ)..1, -Real.log (t ^ 2 + (1 - t) ^ 2) / (t * (1 - t)) := by
    refine intervalIntegral.integral_congr_uIoo (fun t ht => ?_)
    have ht' : t ∈ Set.Ioo (0:ℝ) 1 := by
      rwa [Set.uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact key t ht'
  rw [heq]
  exact SphereLib.Internal.Spectral.RenyiTwoEntropyIntegral.whole

theorem r2_const : (1 / (2 * Real.pi ^ 2) * (Real.pi ^ 2 / 4) : ℝ) = 1 / 8 := by
  have h : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [h] <;> ring

noncomputable def r2br (Θ : ℝ) (L m : ℕ) : ℝ :=
  ∑ i : Fin (L + 1 - m),
    -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2)

theorem r2_summand (Θ : ℝ) (L m : ℕ) (i : Fin (L + 1 - m)) :
    ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
      r2g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) =
    -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2) := by
  set v := (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i
  have h1 : 1 - 2 * (v * (1 - v)) = v ^ 2 + (1 - v) ^ 2 := by ring
  rw [← h1]
  exact r2g_mul (v * (1 - v))

theorem r2br_eq (Θ : ℝ) (L m : ℕ) :
    r2br Θ L m =
      ∑ i : Fin (L + 1 - m),
        ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
          r2g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) := by
  unfold r2br
  exact Finset.sum_congr rfl (fun i _ => (r2_summand Θ L m i).symm)

theorem r2br_bulk_law (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) :
    ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) → |r2br Θ L m / Real.log (L : ℝ) - 1 / 8| ≤ η := by
  intro δ hδ η hη
  filter_upwards [SphereLib.Slepian.spectral_block_law Θ hΘ hΘ' r2g r2g_cont δ hδ η hη] with L hL
  intro m hm
  have h := hL m hm
  rw [← r2br_eq Θ L m] at h
  rw [r2g_integral] at h
  rw [r2_const] at h
  exact h

theorem r2_log_bound (σ : ℝ) (h1 : 0 ≤ σ) (h2 : σ ≤ 1 / 4) : -Real.log (1 - 2 * σ) ≤ 4 * σ := by
  have hu : 0 < 1 - 2 * σ := by nlinarith
  have hle : Real.log ((1 - 2 * σ)⁻¹) ≤ (1 - 2 * σ)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hle
  have hden : (1 - 2 * σ)⁻¹ - 1 = 2 * σ / (1 - 2 * σ) := by
    field_simp
    ring
  rw [hden] at hle
  have hcmp := div_le_div_of_nonneg_left (by nlinarith : 0 ≤ 2 * σ)
    (by norm_num : (0:ℝ) < 1 / 2) (by nlinarith [h2] : (1 / 2:ℝ) ≤ 1 - 2 * σ)
  have h4 : 2 * σ / (1 / 2:ℝ) = 4 * σ := by
    field_simp
    ring
  linarith

theorem r2_log_nonneg (σ : ℝ) (h1 : 0 ≤ σ) (h2 : σ ≤ 1 / 2) : 0 ≤ -Real.log (1 - 2 * σ) := by
  refine neg_nonneg.mpr (Real.log_nonpos ?_ ?_)
  · nlinarith
  · nlinarith

theorem r2_point (Θ : ℝ) (L m : ℕ) (i : Fin (L + 1 - m)) :
    0 ≤ -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2) ∧
      -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2) ≤
        4 * ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) := by
  set v := (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i with hv
  have h : 0 ≤ v ∧ v ≤ 1 := by
    rw [hv]
    exact SphereLib.Slepian.spectrumInUnit Θ L m i
  have hσ1 : 0 ≤ v * (1 - v) := by nlinarith [h.1, h.2]
  have hσ2 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hkey : v ^ 2 + (1 - v) ^ 2 = 1 - 2 * (v * (1 - v)) := by ring
  rw [hkey]
  refine ⟨?_, ?_⟩
  · exact r2_log_nonneg (v * (1 - v)) hσ1 (by nlinarith [hσ2])
  · exact r2_log_bound (v * (1 - v)) hσ1 hσ2

theorem r2br_nonneg (Θ : ℝ) (L m : ℕ) : 0 ≤ r2br Θ L m := by
  unfold r2br
  exact Finset.sum_nonneg (fun i _ => (r2_point Θ L m i).1)

theorem r2br_abs_le (Θ : ℝ) (L m : ℕ) :
    |r2br Θ L m| ≤ 4 * SphereLib.Slepian.blockVariance Θ L m := by
  have hVar : SphereLib.Slepian.blockVariance Θ L m =
      ∑ i : Fin (L + 1 - m),
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) := by
    unfold SphereLib.Slepian.blockVariance
    rw [SphereLib.Slepian.re_trace_sub_mul_self_eq_sum (Fin (L + 1 - m))
      (SphereLib.Slepian.capBlock Θ L m) (SphereLib.Slepian.capBlock_isHermitian Θ L m)]
  have hnonneg : 0 ≤ r2br Θ L m := r2br_nonneg Θ L m
  rw [abs_of_nonneg hnonneg]
  calc
    r2br Θ L m ≤ ∑ i : Fin (L + 1 - m),
        4 * ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) := by
      unfold r2br
      exact Finset.sum_le_sum (fun i _ => (r2_point Θ L m i).2)
    _ = 4 * SphereLib.Slepian.blockVariance Θ L m := by rw [← Finset.mul_sum, hVar]

theorem r2_floor_le (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (L : ℕ) : Nat.floor (a * (L : ℝ)) ≤ L := by
  have hf : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ a * (L : ℝ) :=
    Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg L))
  have hle : a * (L : ℝ) ≤ (L : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg L)
  exact_mod_cast hf.trans hle

theorem r2_Dpos (L : ℕ) (hL : 2 ≤ L) : 0 < (L : ℝ) * Real.log (L : ℝ) := by
  apply mul_pos
  · exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
  · exact Real.log_pos (by exact_mod_cast (by omega : 1 < L))

theorem r2_split (Θ : ℝ) (a : ℝ) (L : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, r2br Θ L m) =
      (r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), r2br Θ L m) +
        2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m := by
  rw [SphereLib.Slepian.CapPlungeLaw.sum_Icc_split (r2_floor_le a ha ha1 L) (fun m => r2br Θ L m)]
  ring

theorem r2_vsplit (Θ : ℝ) (a : ℝ) (L : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    SphereLib.Slepian.totalVariance Θ L =
      (SphereLib.Slepian.blockVariance Θ L 0 +
        2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m) +
        2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, SphereLib.Slepian.blockVariance Θ L m := by
  rw [SphereLib.Slepian.CapPlungeLaw.variance_split L (Nat.floor (a * (L : ℝ))) (r2_floor_le a ha ha1 L)]

theorem r2_edge_bound (Θ : ℝ) (a : ℝ) (L : ℕ) :
    0 ≤ 2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m ∧
      |2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m| ≤
        4 * (2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
          SphereLib.Slepian.blockVariance Θ L m) := by
  have hnonneg : 0 ≤ ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m :=
    Finset.sum_nonneg (fun m _ => r2br_nonneg Θ L m)
  have hsumle : ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m ≤
      4 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, SphereLib.Slepian.blockVariance Θ L m := by
    calc
      ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m ≤
          ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            4 * SphereLib.Slepian.blockVariance Θ L m :=
        Finset.sum_le_sum (fun m _ => le_trans (le_abs_self _) (r2br_abs_le Θ L m))
      _ = 4 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
          SphereLib.Slepian.blockVariance Θ L m :=
        (Finset.mul_sum _ _ _).symm
  refine ⟨mul_nonneg (by norm_num) hnonneg, ?_⟩
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)]
  nlinarith [hsumle]

theorem r2_budget (r s γ : ℝ) (hr : 0 < r) (hs : 0 < s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    (hγle : γ ≤ r / 8) : γ * s / 4 ≤ r / 8 ∧ 4 * (γ * s / Real.pi ^ 2) ≤ r / 8 := by
  have hpi : (4:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hgs : γ * s ≤ r / 8 := by
    have h1 : γ * s ≤ γ * 1 := mul_le_mul_of_nonneg_left hs1 hγ
    nlinarith [h1, hγle]
  refine ⟨?_, ?_⟩
  · nlinarith [hgs, hr]
  · have hstep : 4 * (γ * s / Real.pi ^ 2) ≤ 4 * ((r / 8) / Real.pi ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right hgs (by positivity)
    have h4 : 4 * ((r / 8) / Real.pi ^ 2) = r / 2 / Real.pi ^ 2 := by
      field_simp
      ring
    have h5 : r / 2 / Real.pi ^ 2 ≤ r / 8 := by
      have hcmp := div_le_div_of_nonneg_left (by positivity : 0 ≤ r / 2)
        (by norm_num : (0:ℝ) < 4) hpi
      have h6 : (r / 2) / (4:ℝ) = r / 8 := by
        field_simp
        ring
      linarith
    linarith

theorem r2_combine {bp edge x y r : ℝ} (hr : 0 < r) (hBP : |bp - x| < r / 4) (hedge : |edge| ≤ 3 * r / 8)
    (hshift : |x - y| ≤ r / 8) : |bp + edge - y| < r := by
  have htri : |bp + edge - y| ≤ |bp - x| + |edge| + |x - y| := by
    calc
      |bp + edge - y| = |(bp - x) + (edge + (x - y))| := by congr 1 <;> ring
      _ ≤ |bp - x| + |edge + (x - y)| := abs_add_le _ _
      _ ≤ |bp - x| + (|edge| + |x - y|) := by
        have := abs_add_le edge (x - y)
        linarith
      _ = |bp - x| + |edge| + |x - y| := by ring
  linarith

theorem r2_bulk_var_tendsto (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (a γ : ℝ)
    (ha : 0 ≤ a) (hγ : 0 < γ) (haeq : a = (1 - γ) * Real.sin Θ) :
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.blockVariance Θ L 0 +
      2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m) /
      ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (2 * a * (1 / (2 * Real.pi ^ 2)))) := by
  have hVarLaw := SphereLib.Slepian.bulkVarianceLaw Θ hΘ hΘ'
  have hwCut : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) →
        |SphereLib.Slepian.blockVariance Θ L m / Real.log (L : ℝ) - 1 / (2 * Real.pi ^ 2)| ≤ η := by
    intro η hη
    filter_upwards [hVarLaw γ hγ η hη] with L hL
    intro m hm
    apply hL m
    rw [haeq] at hm
    exact hm
  exact SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a (1 / (2 * Real.pi ^ 2)) ha
    (fun L m => SphereLib.Slepian.blockVariance Θ L m) hwCut

theorem r2_edge_var_tendsto (Θ : ℝ) (hΘ : 0 < Θ) (hΘ' : Θ ≤ Real.pi / 2) (a γ : ℝ)
    (ha : 0 ≤ a) (hγ : 0 < γ) (haeq : a = (1 - γ) * Real.sin Θ) :
    Filter.Tendsto (fun L : ℕ =>
      (SphereLib.Slepian.totalVariance Θ L -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (γ * Real.sin Θ / Real.pi ^ 2)) := by
  have htotal : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L /
      ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2)) :=
    SphereLib.Slepian.totalVarianceLaw Θ hΘ hΘ'
  have hsort := r2_bulk_var_tendsto Θ hΘ hΘ' a γ ha hγ haeq
  have hdiff := htotal.sub hsort
  have hlim : (Real.sin Θ / Real.pi ^ 2 - 2 * a * (1 / (2 * Real.pi ^ 2)) : ℝ) =
      γ * Real.sin Θ / Real.pi ^ 2 := by
    have hpi : Real.pi ^ 2 ≠ 0 := by positivity
    rw [haeq]
    field_simp [hpi]
    ring
  rw [hlim] at hdiff
  have hzEq : (fun L : ℕ =>
      (SphereLib.Slepian.totalVariance Θ L -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ))) =
      (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / ((L : ℝ) * Real.log (L : ℝ)) -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m) /
          ((L : ℝ) * Real.log (L : ℝ))) := by
    funext L
    exact sub_div _ _ _
  rw [hzEq]
  exact hdiff

theorem r2_close_one (Θ : ℝ) (a γ r : ℝ) (L : ℕ) (hL2 : 2 ≤ L) (hr : 0 < r)
    (hγ : 0 < γ) (hγle : γ ≤ r / 8) (hsPos : 0 < Real.sin Θ) (hsLe : Real.sin Θ ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (haeq : a = (1 - γ) * Real.sin Θ)
    (hBPabs : |(r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), r2br Θ L m) /
        ((L : ℝ) * Real.log (L : ℝ)) - 2 * a * (1 / 8)| < r / 4)
    (hZabs : |(SphereLib.Slepian.totalVariance Θ L -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ)) - γ * Real.sin Θ / Real.pi ^ 2| < r / 16) :
    |(r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, r2br Θ L m) /
        ((L : ℝ) * Real.log (L : ℝ)) - Real.sin Θ / 4| < r := by
  have hDposL : 0 < (L : ℝ) * Real.log (L : ℝ) := r2_Dpos L hL2
  have hZedge : (SphereLib.Slepian.totalVariance Θ L -
      (SphereLib.Slepian.blockVariance Θ L 0 +
        2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) =
      2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, SphereLib.Slepian.blockVariance Θ L m := by
    rw [r2_vsplit Θ a L ha ha1]
    ring
  have hEdgeNorm : |2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m| /
      ((L : ℝ) * Real.log (L : ℝ)) ≤ 4 *
        ((SphereLib.Slepian.totalVariance Θ L -
          (SphereLib.Slepian.blockVariance Θ L 0 +
            2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
          ((L : ℝ) * Real.log (L : ℝ))) := by
    have hEdge := (r2_edge_bound Θ a L).2
    calc
      |2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m| / ((L : ℝ) * Real.log (L : ℝ)) ≤
          (4 * (2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            SphereLib.Slepian.blockVariance Θ L m)) / ((L : ℝ) * Real.log (L : ℝ)) :=
        div_le_div_of_nonneg_right hEdge (le_of_lt hDposL)
      _ = 4 * ((2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            SphereLib.Slepian.blockVariance Θ L m) / ((L : ℝ) * Real.log (L : ℝ))) := by ring
      _ = 4 * ((SphereLib.Slepian.totalVariance Θ L -
          (SphereLib.Slepian.blockVariance Θ L 0 +
            2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
          ((L : ℝ) * Real.log (L : ℝ))) := by rw [← hZedge]
  have hshift : |2 * a * (1 / 8) - Real.sin Θ / 4| ≤ r / 8 := by
    have h1 : 2 * a * (1 / 8) - Real.sin Θ / 4 = -((γ * Real.sin Θ) / 4) := by
      rw [haeq]
      ring
    rw [h1, abs_neg]
    have hb := r2_budget r (Real.sin Θ) γ hr hsPos hsLe (le_of_lt hγ) hγle
    have h2 : (0:ℝ) ≤ γ * Real.sin Θ / 4 :=
      div_nonneg (mul_nonneg (le_of_lt hγ) (le_of_lt hsPos)) (by norm_num)
    rw [abs_of_nonneg h2]
    exact hb.1
  have hedgeSmall : |(2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m) /
      ((L : ℝ) * Real.log (L : ℝ))| ≤ 3 * r / 8 := by
    have hconv : |(2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m) /
        ((L : ℝ) * Real.log (L : ℝ))| =
        |2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, r2br Θ L m| /
          ((L : ℝ) * Real.log (L : ℝ)) := by
      rw [abs_div, abs_of_pos hDposL]
    rw [hconv]
    have hb := r2_budget r (Real.sin Θ) γ hr hsPos hsLe (le_of_lt hγ) hγle
    have hz : (SphereLib.Slepian.totalVariance Θ L -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ)) < γ * Real.sin Θ / Real.pi ^ 2 + r / 16 := by
      have := abs_lt.mp hZabs
      linarith
    have h4 : 4 * ((SphereLib.Slepian.totalVariance Θ L -
        (SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ))) < 3 * r / 8 := by
      nlinarith [hz, hb.2]
    exact le_of_lt (lt_of_le_of_lt hEdgeNorm h4)
  rw [r2_split Θ a L ha ha1, add_div]
  exact r2_combine hr hBPabs hedgeSmall hshift

theorem main :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    let blockRenyi : ℕ → ℕ → ℝ := fun L m =>
      ∑ i, -Real.log ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ^ 2 +
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ^ 2)
    Filter.Tendsto (fun L : ℕ => (blockRenyi L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockRenyi L m) / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / 4)) := by
  intro Θ hΘ hΘpi
  show Filter.Tendsto (fun L : ℕ => (r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, r2br Θ L m) /
      ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (Real.sin Θ / 4))
  have hsPos : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [hΘpi, Real.pi_pos])
  have hsLe : Real.sin Θ ≤ 1 := Real.sin_le_one Θ
  have hbulk := r2br_bulk_law Θ hΘ hΘpi
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  let γ : ℝ := min (1 / 2) (r / 8)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγle : γ ≤ r / 8 := min_le_right _ _
  have hγhalf : γ ≤ 1 / 2 := min_le_left _ _
  let a : ℝ := (1 - γ) * Real.sin Θ
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (by linarith [hγhalf]) (le_of_lt hsPos)
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have h : (1 - γ) * Real.sin Θ ≤ Real.sin Θ :=
      (mul_le_mul_of_nonneg_right (by linarith [hγhalf]) (le_of_lt hsPos)).trans_eq (one_mul _)
    linarith [hsLe]
  have haeq : a = (1 - γ) * Real.sin Θ := rfl
  have hbulkCut : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |r2br Θ L m / Real.log (L : ℝ) - 1 / 8| ≤ η := by
    intro η hη
    filter_upwards [hbulk γ hγ η hη] with L hL
    intro m hm
    apply hL m
    rw [haeq] at hm
    exact hm
  have hbp0 := SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a (1 / 8) ha
    (fun L m => r2br Θ L m) hbulkCut
  have hbp : Filter.Tendsto (fun L : ℕ => (r2br Θ L 0 +
      2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), r2br Θ L m) /
      ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (2 * a * (1 / 8))) := hbp0
  have hZ := r2_edge_var_tendsto Θ hΘ hΘpi a γ ha hγ haeq
  rcases Metric.tendsto_atTop.1 hbp (r / 4) (by positivity) with ⟨Nb, hNb⟩
  rcases Metric.tendsto_atTop.1 hZ (r / 16) (by positivity) with ⟨Nz, hNz⟩
  refine ⟨max Nb (max Nz 2), ?_⟩
  intro L hLN
  have hLb : Nb ≤ L := le_trans (le_max_left _ _) hLN
  have hLz : Nz ≤ L := le_trans (le_max_left Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hLN)
  have hL2 : 2 ≤ L := le_trans (le_max_right Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hLN)
  have hBPabs : |(r2br Θ L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), r2br Θ L m) /
      ((L : ℝ) * Real.log (L : ℝ)) - 2 * a * (1 / 8)| < r / 4 := by
    simpa only [Real.dist_eq] using hNb L hLb
  have hZabs : |(SphereLib.Slepian.totalVariance Θ L -
      (SphereLib.Slepian.blockVariance Θ L 0 +
        2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m)) /
        ((L : ℝ) * Real.log (L : ℝ)) - γ * Real.sin Θ / Real.pi ^ 2| < r / 16 := by
    simpa only [Real.dist_eq] using hNz L hLz
  have hclose := r2_close_one Θ a γ r L hL2 hr hγ hγle hsPos hsLe ha ha1 haeq hBPabs hZabs
  rw [Real.dist_eq]
  exact hclose


end SphereLib.Internal.Spectral.CapRenyiTwoLaw.CapRenyiTwoConclusion
