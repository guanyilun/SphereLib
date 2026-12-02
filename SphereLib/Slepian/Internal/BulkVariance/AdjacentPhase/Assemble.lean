import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs

/-! The proof of `BulkVariance.AdjacentPhase.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Assemble

theorem h3ap_sqrt_identity (k ν ρ : ℝ) (hk : 0 < k) (hν : 0 ≤ ν)
    (hνk : ν ≤ ρ * k) (hρ : ρ < 1) :
    Real.sqrt (k ^ 2 - ν ^ 2) = k * Real.sqrt (1 - (ν / k) ^ 2) := by
  have hνdiv : ν / k ≤ ρ := (div_le_iff₀ hk).2 hνk
  have hνdiv0 : 0 ≤ ν / k := div_nonneg hν hk.le
  have hrad : 0 ≤ 1 - (ν / k) ^ 2 := by nlinarith
  have heq : k ^ 2 - ν ^ 2 = k ^ 2 * (1 - (ν / k) ^ 2) := by
    field_simp
  rw [heq]
  calc
    Real.sqrt (k ^ 2 * (1 - (ν / k) ^ 2)) =
        Real.sqrt (k ^ 2) * Real.sqrt (1 - (ν / k) ^ 2) :=
      Real.sqrt_mul (sq_nonneg k) _
    _ = k * Real.sqrt (1 - (ν / k) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hk]

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio →
    SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apCoeff →
    SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apQGap →
    SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apPointwise →
    SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Defs.apPrimitive →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B) →
      ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3gapBulk Θ δ d B := by
  intro hcr hcoeff hqgap hpoint hprimitive Θ δ d hΘ hΘpi hδ hδ1 hgood hregEx
  let ρ : ℝ := (1 - δ) / (1 - δ / 2)
  have hden : 0 < 1 - δ / 2 := by linarith
  have hnum : 0 < 1 - δ := by linarith
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    apply (div_lt_one hden).2
    linarith
  obtain ⟨C₁, hC₁, hCoeff⟩ := hcoeff ρ hρ0 hρ1
  obtain ⟨C₂, hC₂, hQGap⟩ := hqgap ρ hρ0 hρ1
  obtain ⟨C₃, hC₃, hPoint⟩ := hpoint ρ hρ0 hρ1
  obtain ⟨Breg, hBreg, hreg⟩ := hregEx
  let B : ℝ := C₁ + C₂ + (Real.pi + 1) * C₃
  have hB : 0 < B := by
    dsimp [B]
    nlinarith [Real.pi_pos, hC₁, hC₂, hC₃]
  have hC₁B : C₁ ≤ B := by dsimp [B]; nlinarith [Real.pi_pos, hC₂, hC₃]
  have hC₂B : C₂ ≤ B := by dsimp [B]; nlinarith [Real.pi_pos, hC₁, hC₃]
  have hπC₃B : Real.pi * C₃ ≤ B := by
    dsimp [B]
    nlinarith [Real.pi_pos, hC₁, hC₂, hC₃]
  refine ⟨B, hB, ?_⟩
  intro L m hbulk
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
  have hk : 0 < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; positivity
  have hkhalf : 1 / 2 ≤ k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; linarith
  have hpiJ : Real.pi / 2 ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change Θ - d ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2 + d
    constructor <;> linarith [hΘpi, hgood.1]
  have hcrmid := hcr Θ δ d L m L (Real.pi / 2) hΘ hΘpi hδ hδ1 hgood hbulk (Or.inl rfl) hpiJ
  have hmkρ : (m : ℝ) ≤ ρ * k := by
    have hrat : (m : ℝ) / k ≤ ρ := by
      simpa [k, ρ, Real.sin_pi_div_two] using hcrmid.2.2.2
    exact (div_le_iff₀ hk).1 hrat
  have hcoef := hCoeff L m hmkρ
  have hkplus : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) = k + 1 := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    push_cast
    ring
  constructor
  · have hCbound : C₁ / k ≤ B / k := div_le_div_of_nonneg_right hC₁B hk.le
    simpa [k] using hcoef.trans hCbound
  · intro t ht
    have hcrAt (z : ℝ) (hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) :=
      hcr Θ δ d L m L z hΘ hΘpi hδ hδ1 hgood hbulk (Or.inl rfl) hzJ
    have hsinAt (z : ℝ) (hzJ : z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) :
        0 < Real.sin z := by
      have hsinΘ : 0 < Real.sin Θ :=
        Real.sin_pos_of_pos_of_lt_pi hΘ (lt_of_le_of_lt hΘpi (by nlinarith [Real.pi_pos]))
      have hfloor := (hcrAt z hzJ).1
      have hprod : 0 < (1 - δ / 2) * Real.sin Θ := mul_pos hden hsinΘ
      linarith
    have hq := hQGap L m t (hsinAt t ht) (hcrAt t ht).2.2.2
    have hC2bound : C₂ / k ≤ B / k := div_le_div_of_nonneg_right hC₂B hk.le
    constructor
    · simpa [k] using hq.trans hC2bound
    · have huJ (z : ℝ) (hz : z ∈ Set.uIcc (Real.pi / 2) t) :
          z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
        have hz' : z ∈ Set.Icc (min (Real.pi / 2) t) (max (Real.pi / 2) t) := by
          simpa [Set.uIcc] using hz
        change Θ - d ≤ z ∧ z ≤ Real.pi / 2 + d
        have hlo : Θ - d ≤ min (Real.pi / 2) t := le_min (by linarith [hΘpi, hgood.1]) ht.1
        have hhi : max (Real.pi / 2) t ≤ Real.pi / 2 + d := max_le (by linarith [hgood.1]) ht.2
        exact ⟨le_trans hlo hz'.1, le_trans hz'.2 hhi⟩
      let qL : ℝ → ℝ := fun z => SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z
      let qP : ℝ → ℝ := fun z => SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m z
      let A : ℝ → ℝ := fun z => (k + 1) * qP z - k * qL z
      let F : ℝ → ℝ := fun z => A z - 1 / qL z
      have hregL := hreg L m L hbulk (Or.inl rfl)
      have hregP := hreg L m (L + 1) hbulk (Or.inr rfl)
      have hqLcont : ContinuousOn qL (Set.uIcc (Real.pi / 2) t) := by
        intro z hz
        exact (hregL z (huJ z hz)).1.continuousAt.continuousWithinAt
      have hqPcont : ContinuousOn qP (Set.uIcc (Real.pi / 2) t) := by
        intro z hz
        exact (hregP z (huJ z hz)).1.continuousAt.continuousWithinAt
      have hqLpos (z : ℝ) (hz : z ∈ Set.uIcc (Real.pi / 2) t) : 0 < qL z := by
        have hlow : (1 : ℝ) / Breg ≤ qL z := (hregL z (huJ z hz)).2.1
        exact lt_of_lt_of_le (one_div_pos.mpr hBreg) hlow
      have hqInvCont : ContinuousOn (fun z => 1 / qL z) (Set.uIcc (Real.pi / 2) t) := by
        intro z hz
        have hcont : ContinuousAt (fun w => (1 : ℝ) / qL w) z :=
          continuousAt_const.div ((hregL z (huJ z hz)).1.continuousAt) (ne_of_gt (hqLpos z hz))
        exact hcont.continuousWithinAt
      have hAcont : ContinuousOn A (Set.uIcc (Real.pi / 2) t) := by
        dsimp [A]
        exact (continuousOn_const.mul hqPcont).sub (continuousOn_const.mul hqLcont)
      have hFcont : ContinuousOn F (Set.uIcc (Real.pi / 2) t) := by
        dsimp [F]
        exact hAcont.sub hqInvCont
      have hAint : IntervalIntegrable A MeasureTheory.volume (Real.pi / 2) t := hAcont.intervalIntegrable
      have hInvInt : IntervalIntegrable (fun z => 1 / qL z) MeasureTheory.volume (Real.pi / 2) t :=
        hqInvCont.intervalIntegrable
      have hFint : IntervalIntegrable F MeasureTheory.volume (Real.pi / 2) t := hFcont.intervalIntegrable
      have hmu : 0 ≤ (m : ℝ) / k := div_nonneg (by positivity) hk.le
      have hmuLt : (m : ℝ) / k < 1 := by
        have hlt : ((m : ℝ) / k) / Real.sin t < 1 := lt_of_le_of_lt (hcrAt t ht).2.2.2 hρ1
        have hmul := (div_lt_iff₀ (hsinAt t ht)).1 hlt
        have hsle : Real.sin t ≤ 1 := Real.sin_le_one t
        dsimp [k] at hmul ⊢
        nlinarith
      have hmuSin : ∀ z ∈ Set.uIcc (Real.pi / 2) t, (m : ℝ) / k < Real.sin z := by
        intro z hz
        have hzJ := huJ z hz
        have hlt : ((m : ℝ) / k) / Real.sin z < 1 := lt_of_le_of_lt (hcrAt z hzJ).2.2.2 hρ1
        have hmul := (div_lt_iff₀ (hsinAt z hzJ)).1 hlt
        nlinarith
      have hprimitiveEval := hprimitive ((m : ℝ) / k) t hmu hmuLt hmuSin
      have hqRep : ∀ z ∈ Set.uIcc (Real.pi / 2) t,
          1 / Real.sqrt (1 - (((m : ℝ) / k) / Real.sin z) ^ 2) = 1 / qL z := by
        intro z hz
        have hzJ := huJ z hz
        have hzsin := hsinAt z hzJ
        have hquot : (m : ℝ) / (k * Real.sin z) = ((m : ℝ) / k) / Real.sin z := by
          field_simp [ne_of_gt hk, ne_of_gt hzsin]
        have hqdef : qL z = Real.sqrt (1 - (((m : ℝ) / k) / Real.sin z) ^ 2) := by
          dsimp [qL, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q]
          dsimp [k]
          rw [← hquot]
        rw [hqdef]
      have hprimitive' : (∫ z in Real.pi / 2..t, 1 / qL z) =
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t - Real.pi / 2 := by
        calc
          _ = ∫ z in Real.pi / 2..t,
              1 / Real.sqrt (1 - (((m : ℝ) / k) / Real.sin z) ^ 2) := by
                apply intervalIntegral.integral_congr_ae
                filter_upwards [] with z hz
                exact (hqRep z (Set.uIoc_subset_uIcc hz)).symm
          _ = Real.arccos (Real.cos t / Real.sqrt (1 - (((m : ℝ) / k) ^ 2))) - Real.pi / 2 := hprimitiveEval
          _ = SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t - Real.pi / 2 := by
                simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap, k]
      have hsplit : (∫ z in Real.pi / 2..t, A z) =
          (k + 1) * (∫ z in Real.pi / 2..t, qP z) - k * (∫ z in Real.pi / 2..t, qL z) := by
        change (∫ z in Real.pi / 2..t, ((k + 1) * qP z - k * qL z)) = _
        have hP : IntervalIntegrable (fun z => (k + 1) * qP z)
            MeasureTheory.volume (Real.pi / 2) t :=
          (continuousOn_const.mul hqPcont).intervalIntegrable
        have hL : IntervalIntegrable (fun z => k * qL z)
            MeasureTheory.volume (Real.pi / 2) t :=
          (continuousOn_const.mul hqLcont).intervalIntegrable
        calc
          _ = (∫ z in Real.pi / 2..t, (k + 1) * qP z) -
                (∫ z in Real.pi / 2..t, k * qL z) := intervalIntegral.integral_sub hP hL
          _ = (k + 1) * (∫ z in Real.pi / 2..t, qP z) -
                k * (∫ z in Real.pi / 2..t, qL z) := by simp
      have hsplitConst : (∫ z in Real.pi / 2..t, A z) =
          (((L : ℝ) + 1 / 2 + 1) * (∫ z in Real.pi / 2..t, qP z) -
            ((L : ℝ) + 1 / 2) * (∫ z in Real.pi / 2..t, qL z)) := by
        simpa [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k] using hsplit
      have hphase :
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m t -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t =
            Real.pi / 2 + ∫ z in Real.pi / 2..t, A z := by
        calc
          _ = ((L : ℝ) + 1 - (m : ℝ)) * Real.pi / 2 +
                (((L : ℝ) + 1) + 1 / 2) * (∫ z in Real.pi / 2..t, qP z) -
              (((L : ℝ) - (m : ℝ)) * Real.pi / 2 +
                ((L : ℝ) + 1 / 2) * (∫ z in Real.pi / 2..t, qL z)) := by
                  simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase,
                    SphereLib.Slepian.Internal.BulkVariance.Defs.t3k, Nat.cast_add, qP, qL]
          _ = Real.pi / 2 +
                (((L : ℝ) + 1 / 2 + 1) * (∫ z in Real.pi / 2..t, qP z) -
                  ((L : ℝ) + 1 / 2) * (∫ z in Real.pi / 2..t, qL z)) := by ring
          _ = Real.pi / 2 + ∫ z in Real.pi / 2..t, A z :=
            congrArg (fun x : ℝ => Real.pi / 2 + x) hsplitConst.symm
      have hgap : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t =
          Real.pi / 2 + ∫ z in Real.pi / 2..t, 1 / qL z := by
        have := hprimitive'
        dsimp [qL] at this
        linarith
      have hsub : (∫ z in Real.pi / 2..t, A z) -
          (∫ z in Real.pi / 2..t, 1 / qL z) = ∫ z in Real.pi / 2..t, F z := by
        rw [← intervalIntegral.integral_sub hAint hInvInt]
      have hphaseErr :
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m t -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t = ∫ z in Real.pi / 2..t, F z := by
        rw [hphase, hgap]
        calc
          Real.pi / 2 + (∫ z in Real.pi / 2..t, A z) -
              (Real.pi / 2 + ∫ z in Real.pi / 2..t, 1 / qL z) =
            (∫ z in Real.pi / 2..t, A z) - (∫ z in Real.pi / 2..t, 1 / qL z) := by ring
          _ = ∫ z in Real.pi / 2..t, F z := hsub
      have hFbound : ∀ z ∈ Set.uIcc (Real.pi / 2) t, ‖F z‖ ≤ C₃ / k := by
        intro z hz
        have hzJ := huJ z hz
        have hzsin := hsinAt z hzJ
        let ν : ℝ := (m : ℝ) / Real.sin z
        have hν0 : 0 ≤ ν := by dsimp [ν]; positivity
        have hratio := (hcrAt z hzJ).2.2.2
        have hmul := mul_le_mul_of_nonneg_right hratio hk.le
        have hνbound : ν ≤ ρ * k := by
          have heq : (((m : ℝ) / k) / Real.sin z) * k = ν := by
            dsimp [ν]
            field_simp [ne_of_gt hk, ne_of_gt hzsin]
          calc
            ν = (((m : ℝ) / k) / Real.sin z) * k := heq.symm
            _ ≤ ρ * k := by simpa [mul_assoc] using hmul
        have hνplus : ν ≤ ρ * (k + 1) := by nlinarith [hρ0]
        have hrootL := h3ap_sqrt_identity k ν ρ hk hν0 hνbound hρ1
        have hkpluspos : 0 < k + 1 := by linarith
        have hrootP := h3ap_sqrt_identity (k + 1) ν ρ hkpluspos hν0 hνplus hρ1
        have hquotL : (m : ℝ) / (k * Real.sin z) = ν / k := by
          dsimp [ν]
          field_simp [ne_of_gt hk, ne_of_gt hzsin]
        have hqL' : qL z = Real.sqrt (1 - (ν / k)^2) := by
          dsimp [qL, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q]
          dsimp [k]
          rw [← hquotL]
        have hquotP : (m : ℝ) / ((k + 1) * Real.sin z) = ν / (k + 1) := by
          dsimp [ν]
          field_simp [ne_of_gt hkpluspos, ne_of_gt hzsin]
        have hqP' : qP z = Real.sqrt (1 - (ν / (k + 1))^2) := by
          dsimp [qP, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q]
          rw [hkplus]
          rw [← hquotP]
        have hrecip : k / Real.sqrt (k ^ 2 - ν ^ 2) = 1 / qL z := by
          rw [hrootL, hqL']
          field_simp [ne_of_gt hk]
        have hrecip' : k / Real.sqrt (k ^ 2 - ν ^ 2) =
            1 / Real.sqrt (1 - (ν / k)^2) := by
          calc
            k / Real.sqrt (k ^ 2 - ν ^ 2) = 1 / qL z := hrecip
            _ = 1 / Real.sqrt (1 - (ν / k)^2) := by rw [hqL']
        have hpoint' := hPoint k ν hkhalf hν0 hνbound
        have hFval : F z = (k + 1) * Real.sqrt (1 - (ν / (k + 1))^2) -
            k * Real.sqrt (1 - (ν / k)^2) - 1 / Real.sqrt (1 - (ν / k)^2) := by
          simp [F, A, hqP', hqL']
        have hpointval : Real.sqrt ((k + 1) ^ 2 - ν ^ 2) -
            Real.sqrt (k ^ 2 - ν ^ 2) - k / Real.sqrt (k ^ 2 - ν ^ 2) =
            (k + 1) * Real.sqrt (1 - (ν / (k + 1))^2) -
            k * Real.sqrt (1 - (ν / k)^2) - 1 / Real.sqrt (1 - (ν / k)^2) := by
          rw [hrootP, hrecip', hrootL]
        have hrewrite : F z = Real.sqrt ((k + 1) ^ 2 - ν ^ 2) -
            Real.sqrt (k ^ 2 - ν ^ 2) - k / Real.sqrt (k ^ 2 - ν ^ 2) :=
          hFval.trans hpointval.symm
        rw [Real.norm_eq_abs, hrewrite]
        exact hpoint'
      have hFboundIoc : ∀ z ∈ Set.uIoc (Real.pi / 2) t, ‖F z‖ ≤ C₃ / k := by
        intro z hz
        exact hFbound z (Set.uIoc_subset_uIcc hz)
      have hFintbound : |∫ z in Real.pi / 2..t, F z| ≤ (C₃ / k) * |t - Real.pi / 2| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := Real.pi / 2) (b := t) (C := C₃ / k) hFboundIoc
        simpa [Real.norm_eq_abs] using h
      have hlen : |t - Real.pi / 2| ≤ Real.pi := by
        have htlo : 0 ≤ t := le_trans hgood.2.1.le ht.1
        have hthi : t ≤ Real.pi := le_of_lt (lt_of_le_of_lt ht.2 hgood.2.2.1)
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos]
      have hphasebound :
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t| ≤ B / k := by
        rw [hphaseErr]
        have hmul : (C₃ / k) * |t - Real.pi / 2| ≤ (C₃ / k) * Real.pi :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        have hconst : (C₃ / k) * Real.pi ≤ B / k := by
          have hdiv := div_le_div_of_nonneg_right hπC₃B hk.le
          calc
            (C₃ / k) * Real.pi = (Real.pi * C₃) / k := by ring
            _ ≤ B / k := by simpa using hdiv
        exact hFintbound.trans (hmul.trans hconst)
      change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t| ≤ B / k
      exact hphasebound


end SphereLib.Slepian.Internal.BulkVariance.AdjacentPhase.Assemble
