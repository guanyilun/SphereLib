import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity
import SphereLib.Internal.Region.RegionMomentShellTransfer.HemisphereCrossingEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.ExcludedCellMomentLimit
import SphereLib.Internal.Region.RegionMomentShellTransfer.RampMomentDecoupling
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
import SphereLib.Internal.Region.RegionMomentShellTransfer.CellMomentPinchingEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.FiniteInitialCellBound
import SphereLib.Internal.Crossing.HemisphereCellCondition
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! node SHELLTRANS3 assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer

theorem st_identity : ∀ (Ω : Set (ℝ × ℝ)) (L n : ℕ), MeasurableSet Ω → 1 ≤ n →
    SphereLib.Slepian.regionMoment Ω L n = stMom Ω L n (fun _ => 1) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.main <;> assumption)

theorem st_decouple : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RampMomentDecoupling.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RampMomentDecoupling.main <;> assumption)

theorem st_excluded : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    Filter.Tendsto (fun L : ℕ => (∑ a ∈ (Finset.range (stQ L)).filter (fun a => ¬ stRet L a),
        stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.ExcludedCellMomentLimit.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.ExcludedCellMomentLimit.main <;> assumption)

theorem tk_pinch : ∀ (X : Set (ℝ × ℝ)) (PX κ τ C : ℝ) (n : ℕ), MeasurableSet X → 0 < PX → 0 < τ →
    SphereLib.Slepian.cellCondition X PX κ τ C → 1 ≤ n →
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ L₀ : ℕ, ∀ L a : ℕ, L₀ ≤ L → stRet L a → a < stQ L →
      ∃ m : ℕ, |(m : ℝ) - PX / tkDelta L a| ≤ C ∧
        |stMom X L n (stRamp L a) - (m : ℝ) * tkMu (tkDelta L a) L a n| ≤ K₁ * (((L : ℝ) + 1) / (stM L : ℝ)) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.CellMomentPinchingEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.CellMomentPinchingEstimate.main <;> assumption)

theorem tk_cell : ∀ n : ℕ, 1 ≤ n → ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ L a : ℕ, stRet L a → a < stQ L →
    |tkMu (tkDelta L a) L a n| ≤ K₂ * (((L : ℝ) + 1) / (stM L : ℝ)) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellMomentBound.main <;> assumption)

theorem tk_finite : ∀ (x : ℕ → ℕ → ℝ) (L₀ : ℕ), ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ L a : ℕ, L < L₀ → a < stQ L →
    |x L a| ≤ K₀ * (((L : ℝ) + 1) / (stM L : ℝ)) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.FiniteInitialCellBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.FiniteInitialCellBound.main <;> assumption)

theorem abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

theorem tk_count (L a : ℕ) (m mH : ℕ) (μ rΩ rH sΩ sH : ℝ) (P δ C Bμ E1 F1 RΩ RH K : ℝ)
    (hP : 0 < P) (hδ : 0 < δ) (hC : 0 ≤ C) (hBμ : 0 ≤ Bμ) (hE1 : 0 ≤ E1) (hF1 : 0 ≤ F1)
    (hRΩ : 0 ≤ RΩ) (hRH : 0 ≤ RH)
    (hm : |(m : ℝ) - P / δ| ≤ C) (hmH : |(mH : ℝ) - 2 * Real.pi / δ| ≤ C)
    (hμ : |μ| ≤ Bμ) (hrΩ : |rΩ| ≤ RΩ) (hrH : |rH| ≤ RH)
    (hΩ : |sΩ - ((m : ℝ) * μ + rΩ)| ≤ E1) (hH : |sH - ((mH : ℝ) * μ + rH)| ≤ F1)
    (hb : E1 + (P / (2 * Real.pi)) * F1 + RΩ + (P / (2 * Real.pi)) * RH
        + (C * (1 + P / (2 * Real.pi))) * Bμ ≤ K * (((L : ℝ) + 1) / (stM L : ℝ))) :
    |sΩ - (P / (2 * Real.pi)) * sH| ≤ K * (((L : ℝ) + 1) / (stM L : ℝ)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by
    have hpi := Real.pi_pos
    positivity
  have h2pine : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi
  have hcoef : 0 ≤ P / (2 * Real.pi) := div_nonneg (le_of_lt hP) (le_of_lt h2pi)
  have hcancel : (P / (2 * Real.pi)) * ((2 * Real.pi) / δ) = P / δ := by
    field_simp [h2pine, hδ.ne']
  have hcount : |(m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)| ≤ C * (1 + P / (2 * Real.pi)) := by
    have h1 : (m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)
        = ((m : ℝ) - P / δ) + (P / (2 * Real.pi)) * ((2 * Real.pi) / δ - (mH : ℝ)) := by
      rw [mul_sub, hcancel]
      ring
    rw [h1]
    have h3 : |(P / (2 * Real.pi)) * ((2 * Real.pi) / δ - (mH : ℝ))|
        = (P / (2 * Real.pi)) * |(mH : ℝ) - (2 * Real.pi) / δ| := by
      rw [abs_mul, abs_of_nonneg hcoef, abs_sub_comm]
    have h2 := abs_add_le ((m : ℝ) - P / δ) ((P / (2 * Real.pi)) * ((2 * Real.pi) / δ - (mH : ℝ)))
    rw [h3] at h2
    have h4 : (P / (2 * Real.pi)) * |(mH : ℝ) - (2 * Real.pi) / δ|
        ≤ (P / (2 * Real.pi)) * C := mul_le_mul_of_nonneg_left hmH hcoef
    have h5 : C * (1 + P / (2 * Real.pi)) = C + (P / (2 * Real.pi)) * C := by ring
    rw [h5]
    linarith [hm, h2, h4]
  have hdec : sΩ - (P / (2 * Real.pi)) * sH
      = (sΩ - ((m : ℝ) * μ + rΩ))
        + (((m : ℝ) * μ + rΩ) - (P / (2 * Real.pi)) * ((mH : ℝ) * μ + rH))
        + (P / (2 * Real.pi)) * (((mH : ℝ) * μ + rH) - sH) := by
    ring
  have hmid : ((m : ℝ) * μ + rΩ) - (P / (2 * Real.pi)) * ((mH : ℝ) * μ + rH)
      = ((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ + (rΩ - (P / (2 * Real.pi)) * rH) := by
    ring
  have hC1 : |rΩ - (P / (2 * Real.pi)) * rH| ≤ |rΩ| + |(P / (2 * Real.pi)) * rH| := by
    have h := abs_add_le rΩ (-(P / (2 * Real.pi)) * rH)
    have hg : rΩ + (-(P / (2 * Real.pi)) * rH) = rΩ - (P / (2 * Real.pi)) * rH := by ring
    have hrr : |-(P / (2 * Real.pi)) * rH| = |(P / (2 * Real.pi)) * rH| := by
      rw [neg_mul, abs_neg]
    rw [hg, hrr] at h
    exact h
  have hD : |(P / (2 * Real.pi)) * rH| = (P / (2 * Real.pi)) * |rH| := by
    rw [abs_mul, abs_of_nonneg hcoef]
  have hE : |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
      ≤ (C * (1 + P / (2 * Real.pi))) * Bμ := by
    rw [abs_mul]
    exact mul_le_mul hcount hμ (abs_nonneg μ) (mul_nonneg hC (by positivity))
  have hF : |rΩ| + (P / (2 * Real.pi)) * |rH| ≤ RΩ + (P / (2 * Real.pi)) * RH := by
    have h1 : (P / (2 * Real.pi)) * |rH| ≤ (P / (2 * Real.pi)) * RH :=
      mul_le_mul_of_nonneg_left hrH hcoef
    linarith [hrΩ]
  have hmidabs : |((m : ℝ) * μ + rΩ) - (P / (2 * Real.pi)) * ((mH : ℝ) * μ + rH)|
      ≤ (C * (1 + P / (2 * Real.pi))) * Bμ + RΩ + (P / (2 * Real.pi)) * RH := by
    rw [hmid]
    have hB : |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ + (rΩ - (P / (2 * Real.pi)) * rH)|
        ≤ |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
          + (|rΩ| + |(P / (2 * Real.pi)) * rH|) := by
      have h := abs_add_le (((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ)
        (rΩ - (P / (2 * Real.pi)) * rH)
      linarith [h, hC1]
    have hB2 : |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
          + (|rΩ| + |(P / (2 * Real.pi)) * rH|)
        = |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
          + (|rΩ| + (P / (2 * Real.pi)) * |rH|) := by
      rw [hD]
    calc |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ + (rΩ - (P / (2 * Real.pi)) * rH)|
        ≤ |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
          + (|rΩ| + |(P / (2 * Real.pi)) * rH|) := hB
      _ = |((m : ℝ) - (P / (2 * Real.pi)) * (mH : ℝ)) * μ|
          + (|rΩ| + (P / (2 * Real.pi)) * |rH|) := hB2
      _ ≤ (C * (1 + P / (2 * Real.pi))) * Bμ + RΩ + (P / (2 * Real.pi)) * RH := by
          linarith [hE, hF]
  have hlast : |(P / (2 * Real.pi)) * (((mH : ℝ) * μ + rH) - sH)|
      ≤ (P / (2 * Real.pi)) * F1 := by
    rw [abs_mul, abs_of_nonneg hcoef]
    have h1 : |((mH : ℝ) * μ + rH) - sH| = |sH - ((mH : ℝ) * μ + rH)| := abs_sub_comm _ _
    rw [h1]
    exact mul_le_mul_of_nonneg_left hH hcoef
  have hall : |sΩ - (P / (2 * Real.pi)) * sH|
      ≤ E1 + ((C * (1 + P / (2 * Real.pi))) * Bμ + RΩ + (P / (2 * Real.pi)) * RH)
        + (P / (2 * Real.pi)) * F1 := by
    rw [hdec]
    have h3 := abs_add3 (sΩ - ((m : ℝ) * μ + rΩ))
      (((m : ℝ) * μ + rΩ) - (P / (2 * Real.pi)) * ((mH : ℝ) * μ + rH))
      ((P / (2 * Real.pi)) * (((mH : ℝ) * μ + rH) - sH))
    linarith [h3, hΩ, hmidabs, hlast]
  have hfin : E1 + ((C * (1 + P / (2 * Real.pi))) * Bμ + RΩ + (P / (2 * Real.pi)) * RH)
        + (P / (2 * Real.pi)) * F1
      = E1 + (P / (2 * Real.pi)) * F1 + RΩ + (P / (2 * Real.pi)) * RH
        + (C * (1 + P / (2 * Real.pi))) * Bμ := by
    ring
  rw [hfin] at hall
  linarith [hall, hb]


theorem tr_key : ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ) (n : ℕ), MeasurableSet Ω → 0 < P → 0 < τ →
    SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C → 1 ≤ n →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L a : ℕ, stRet L a → a < stQ L →
      |stMom Ω L n (stRamp L a) - P / (2 * Real.pi) *
          stMom {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n (stRamp L a)| ≤ K * (((L : ℝ) + 1) / (stM L : ℝ)) := by
  intro Ω P κ τ C n hΩ hP hτ _hG1 hG3 hn
  obtain ⟨K1, hK1, L1, hpin⟩ := tk_pinch Ω P κ τ C n hΩ hP hτ hG3 hn
  obtain ⟨τH, CH, hτH, hccH⟩ := SphereLib.Internal.Crossing.HemisphereCellCondition.main
  have hHm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} :=
    measurableSet_le measurable_fst measurable_const
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨KH, hKH, LH, hpinH⟩ := tk_pinch {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} (2 * Real.pi) 0 τH CH n hHm h2pi hτH hccH hn
  obtain ⟨K2, hK2, hmu⟩ := tk_cell n hn
  obtain ⟨K0, hK0, hfin⟩ := tk_finite (fun L a => stMom Ω L n (stRamp L a) - P / (2 * Real.pi) *
      stMom {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n (stRamp L a)) (max L1 LH)
  set C0 : ℝ := max 0 (max C CH) with hC0
  have hC0n : 0 ≤ C0 := le_max_left 0 _
  have hq : 0 ≤ P / (2 * Real.pi) := by positivity
  set Kb : ℝ := K1 + P / (2 * Real.pi) * KH + C0 * (1 + P / (2 * Real.pi)) * K2 with hKb
  have hKbn : 0 ≤ Kb := by positivity
  refine ⟨K0 + Kb, by positivity, ?_⟩
  intro L a hret hlt
  have hM1 : (1 : ℝ) ≤ (stM L : ℝ) := by
    exact_mod_cast SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_stM_ge_one L
  have hB : 0 ≤ ((L : ℝ) + 1) / (stM L : ℝ) := by positivity
  by_cases hL : L < max L1 LH
  · have h := hfin L a hL hlt
    have : K0 * (((L : ℝ) + 1) / (stM L : ℝ)) ≤ (K0 + Kb) * (((L : ℝ) + 1) / (stM L : ℝ)) := by
      nlinarith [mul_nonneg hKbn hB]
    exact h.trans this
  · push_neg at hL
    have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
    have hLH : LH ≤ L := le_trans (le_max_right _ _) hL
    obtain ⟨m, hm, hdec⟩ := hpin L a hL1 hret hlt
    obtain ⟨mH, hmH, hdecH⟩ := hpinH L a hLH hret hlt
    have hδ : 0 < tkDelta L a := by
      unfold tkDelta
      exact div_pos (by linarith) (pow_pos (by norm_num) _)
    have h1 : |(m : ℝ) - P / tkDelta L a| ≤ C0 :=
      le_trans hm (le_trans (le_max_left C CH) (le_max_right 0 _))
    have h2 : |(mH : ℝ) - 2 * Real.pi / tkDelta L a| ≤ C0 :=
      le_trans hmH (le_trans (le_max_right C CH) (le_max_right 0 _))
    have h3 : |stMom Ω L n (stRamp L a) - ((m : ℝ) * tkMu (tkDelta L a) L a n + 0)|
        ≤ K1 * (((L : ℝ) + 1) / (stM L : ℝ)) := by simpa using hdec
    have h4 : |stMom {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n (stRamp L a)
        - ((mH : ℝ) * tkMu (tkDelta L a) L a n + 0)| ≤ KH * (((L : ℝ) + 1) / (stM L : ℝ)) := by
      simpa using hdecH
    have h0 : |(0 : ℝ)| ≤ 0 := by simp
    have hmu' := hmu L a hret hlt
    have hb : K1 * (((L : ℝ) + 1) / (stM L : ℝ)) + (P / (2 * Real.pi)) * (KH * (((L : ℝ) + 1) / (stM L : ℝ)))
        + 0 + (P / (2 * Real.pi)) * 0 + (C0 * (1 + P / (2 * Real.pi))) * (K2 * (((L : ℝ) + 1) / (stM L : ℝ)))
        ≤ (K0 + Kb) * (((L : ℝ) + 1) / (stM L : ℝ)) := by
      have heq : K1 * (((L : ℝ) + 1) / (stM L : ℝ)) + (P / (2 * Real.pi)) * (KH * (((L : ℝ) + 1) / (stM L : ℝ)))
          + 0 + (P / (2 * Real.pi)) * 0 + (C0 * (1 + P / (2 * Real.pi))) * (K2 * (((L : ℝ) + 1) / (stM L : ℝ)))
          = Kb * (((L : ℝ) + 1) / (stM L : ℝ)) := by rw [hKb]; ring
      rw [heq]
      nlinarith [mul_nonneg hK0 hB]
    exact tk_count L a m mH (tkMu (tkDelta L a) L a n) 0 0
      (stMom Ω L n (stRamp L a)) (stMom {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n (stRamp L a))
      P (tkDelta L a) C0 (K2 * (((L : ℝ) + 1) / (stM L : ℝ)))
      (K1 * (((L : ℝ) + 1) / (stM L : ℝ))) (KH * (((L : ℝ) + 1) / (stM L : ℝ))) 0 0 (K0 + Kb)
      hP hδ hC0n (mul_nonneg hK2 hB) (mul_nonneg hK1 hB) (mul_nonneg hKH hB) (le_refl 0) (le_refl 0)
      h1 h2 hmu' h0 h0 h3 h4 hb


theorem tr_sum : ∀ (K : ℝ) (x : ℕ → ℕ → ℝ), 0 ≤ K →
    (∀ L a : ℕ, stRet L a → a < stQ L → |x L a| ≤ K * (((L : ℝ) + 1) / (stM L : ℝ))) →
    Filter.Tendsto (fun L : ℕ => (∑ a ∈ (Finset.range (stQ L)).filter (fun a => stRet L a), x L a) /
      (L * Real.log L)) Filter.atTop (nhds 0) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.main <;> assumption)

theorem st_hemicross : SphereLib.Slepian.crossingBound {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} (2 * Real.pi) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.HemisphereCrossingEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.HemisphereCrossingEstimate.main <;> assumption)

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
    SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C → ∀ n : ℕ, 1 ≤ n →
    Filter.Tendsto
      (fun L : ℕ => (SphereLib.Slepian.regionMoment Ω L n -
          P / (2 * Real.pi) * SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n) / (L * Real.log L))
      Filter.atTop (nhds 0) := by
  intro Ω P κ τ C hΩ hP hτ hG1 hG3 n hn
  set H : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} with hHdef
  have hH : MeasurableSet H := measurableSet_le measurable_fst measurable_const
  have hc : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have dΩ := st_decouple Ω P n hΩ hP.le hG1 hn
  have dH := st_decouple H (2 * Real.pi) n hH hc st_hemicross hn
  have eΩ := st_excluded Ω P n hΩ hP.le hG1 hn
  have eH := st_excluded H (2 * Real.pi) n hH hc st_hemicross hn
  have tr : Filter.Tendsto (fun L : ℕ => (∑ a ∈ (Finset.range (stQ L)).filter (fun a => stRet L a),
      (stMom Ω L n (stRamp L a) - P / (2 * Real.pi) * stMom H L n (stRamp L a))) / (L * Real.log L))
      Filter.atTop (nhds 0) := by
    obtain ⟨K, hK, hb⟩ := tr_key Ω P κ τ C n hΩ hP hτ hG1 hG3 hn
    exact tr_sum K _ hK (fun L a hr ha => hb L a hr ha)
  have total := ((dΩ.add eΩ).add tr).sub ((dH.add eH).const_mul (P / (2 * Real.pi)))
  simp only [add_zero, sub_zero, mul_zero] at total
  refine total.congr (fun L => ?_)
  rw [st_identity Ω L n hΩ hn, st_identity H L n hH hn]
  have split : ∀ A : Set (ℝ × ℝ), ∑ a ∈ Finset.range (stQ L), stMom A L n (stRamp L a) =
      ∑ a ∈ (Finset.range (stQ L)).filter (fun a => stRet L a), stMom A L n (stRamp L a) +
      ∑ a ∈ (Finset.range (stQ L)).filter (fun a => ¬ stRet L a), stMom A L n (stRamp L a) :=
    fun A => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hΩs := split Ω
  have hHs := split H
  generalize ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a) = SΩ at hΩs ⊢
  generalize ∑ a ∈ Finset.range (stQ L), stMom H L n (stRamp L a) = SH at hHs ⊢
  rw [hΩs, hHs]
  ring


end SphereLib.Internal.Region.RegionMomentShellTransfer
