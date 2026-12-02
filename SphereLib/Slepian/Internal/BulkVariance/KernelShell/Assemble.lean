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
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.Assemble

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksDenominator →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksNumBound →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksModelCompare →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B) →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3wkb Θ δ d B) →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3gapBulk Θ δ d B) →
      ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3shell Θ δ d B := by
  intro hRatio hDen hNum hModel hCD Θ δ d hΘ hΘpi hδ hδ1 hgood hregEx hwkbEx hgapEx
  obtain ⟨Br, hBrpos, hBr⟩ := hregEx
  obtain ⟨Bw, hBwpos, hBw⟩ := hwkbEx
  obtain ⟨Bg, hBgpos, hBg⟩ := hgapEx
  obtain ⟨Cn, hCnpos, hN⟩ :=
    hNum Θ δ d hΘ hΘpi hδ hδ1 hgood ⟨Br, hBrpos, hBr⟩ ⟨Bw, hBwpos, hBw⟩ ⟨Bg, hBgpos, hBg⟩
  let s₀ : ℝ := (1 - δ / 2) * Real.sin Θ
  have hDenTop : Θ + d < Real.pi := by
    have := hgood.2.2.1
    linarith [hΘpi]
  obtain ⟨c, hcpos, hDenPoint⟩ := hDen Θ d hgood.2.1 hDenTop
  let Areg : ℝ := max Br (max 1 (2 * d))
  have hAregpos : 0 < Areg := by
    dsimp [Areg]
    exact lt_of_lt_of_le hBrpos (le_max_left _ _)
  have hBrA : Br ≤ Areg := le_max_left _ _
  have hwidthA : 2 * d ≤ Areg := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Cm, hCmpos, hModelCm⟩ := hModel Areg hAregpos
  let Bout : ℝ := 2 * Cn / c + (1 / Real.pi) * (Cm + Br / c)
  have hBoutpos : 0 < Bout := by
    dsimp [Bout]
    positivity
  refine ⟨Bout, hBoutpos, ?_⟩
  intro L m hbulk t ht s hs hsep
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
  let Δ : ℝ := s - t
  let q : ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m
  let z : ℝ := ∫ x in t..s, q x
  let A : ℝ := Real.sqrt (q t / q s)
  let W : ℝ := Real.sqrt (q t * q s)
  let N : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m *
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)
  let M : ℝ := Real.sin t / Real.pi * A *
    Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m s - SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t)
  have hkpos : 0 < k := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hkhalf : 1 / 2 ≤ k := by
    have hLnonneg : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    linarith [hLnonneg]
  have hΔlow : 1 / k ≤ Δ := by
    simpa [k, Δ] using hsep
  have hΔpos : 0 < Δ := lt_of_lt_of_le (one_div_pos.mpr hkpos) hΔlow
  have hΔne : Δ ≠ 0 := ne_of_gt hΔpos
  have hts : t ≤ s := by dsimp [Δ] at hΔpos; linarith
  have hmlr : (m : ℝ) ≤ (L : ℝ) := by
    have hΘsin : 0 ≤ Real.sin Θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hΘ.le (by linarith [hΘpi, Real.pi_pos])
    have hcoef : (1 - δ) * Real.sin Θ ≤ 1 := by
      calc
        (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ :=
          mul_le_mul_of_nonneg_right (by linarith) hΘsin
        _ ≤ 1 := by simpa using Real.sin_le_one Θ
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk] at hbulk
    nlinarith [hbulk]
  have hml : m ≤ L := by exact_mod_cast hmlr
  have hReg := hBr L m L hbulk (Or.inl rfl)
  have htJ : t ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change t ∈ Set.Icc (Θ - d) (Real.pi / 2 + d)
    constructor
    · exact ht.1
    · linarith [ht.2, hΘpi, hgood.1]
  have hsJ : s ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change s ∈ Set.Icc (Θ - d) (Real.pi / 2 + d)
    constructor
    · linarith [hs.1, hgood.1]
    · linarith [hs.2, hΘpi]
  have hregAt : ∀ x ∈ Set.Icc t s,
      ContDiffAt ℝ 2 (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) x ∧
        1 / Br ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m x ∧
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m x ≤ Br ∧
        |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) x| ≤ Br ∧
        |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)) x| ≤ Br ∧
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3r x| ≤ Br := by
    intro x hx
    have hxJ : x ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d
      exact ⟨le_trans ht.1 hx.1,
        le_trans hx.2 (le_trans hs.2 (add_le_add_left hΘpi d))⟩
    exact hReg x hxJ
  have hqcont : ContinuousOn q (Set.Icc t s) := by
    intro x hx
    exact ((hregAt x hx).1.continuousAt).continuousWithinAt
  have hqlo : ∀ x ∈ Set.Icc t s, 1 / Br ≤ q x := by
    intro x hx
    exact (hregAt x hx).2.1
  have hqhi : ∀ x ∈ Set.Icc t s, q x ≤ Br := by
    intro x hx
    exact (hregAt x hx).2.2.1
  have hqderiv : ∀ x ∈ Set.Icc t s,
      HasDerivWithinAt q (deriv q x) (Set.Icc t s) x := by
    intro x hx
    exact ((hregAt x hx).1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
  have hqderivBound : ∀ x ∈ Set.Icc t s, ‖deriv q x‖ ≤ Br := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hregAt x hx).2.2.2.1
  have hqLip : ∀ x ∈ Set.Icc t s, ∀ y ∈ Set.Icc t s,
      |q x - q y| ≤ Br * |x - y| := by
    intro x hx y hy
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hqderiv hqderivBound (convex_Icc t s) hx hy
    simpa [Real.norm_eq_abs, abs_sub_comm] using hh
  have hΔA : Δ ≤ Areg := by
    have hΔd : Δ ≤ 2 * d := by dsimp [Δ]; linarith [ht.1, hs.2]
    exact le_trans hΔd hwidthA
  have hAinv : 1 / Areg ≤ 1 / Br := one_div_le_one_div_of_le hBrpos hBrA
  have hqboundsA : ∀ x ∈ Set.Icc t s, 1 / Areg ≤ q x ∧ q x ≤ Areg := by
    intro x hx
    exact ⟨le_trans hAinv (hqlo x hx), le_trans (hqhi x hx) hBrA⟩
  have hqLipA : ∀ x ∈ Set.Icc t s, ∀ y ∈ Set.Icc t s,
      |q x - q y| ≤ Areg * |x - y| := by
    intro x hx y hy
    exact le_trans (hqLip x hx y hy)
      (mul_le_mul_of_nonneg_right hBrA (abs_nonneg _))
  have hModelPoint := hModelCm q t s (by dsimp [Δ] at hΔpos; linarith)
    hΔA hqboundsA hqLipA
  have hProfile : |A / Δ - W / z| ≤ Cm := by
    simpa [A, W, q, z, Δ] using hModelPoint
  have hqposT : 0 < q t := lt_of_lt_of_le (div_pos one_pos hBrpos)
    (hqlo t ⟨le_rfl, hts⟩)
  have hqcontT : ContinuousOn q (Set.uIcc (Real.pi / 2) t) := by
    intro x hx
    have hx' : min (Real.pi / 2) t ≤ x ∧ x ≤ max (Real.pi / 2) t := by
      simpa [Set.uIcc] using hx
    have hd0 : 0 ≤ d := le_of_lt hgood.1
    have hpiD : Real.pi / 2 ≤ Real.pi / 2 + d := by
      simpa using add_le_add_left hd0 (Real.pi / 2)
    have hxJ : x ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d
      exact ⟨le_trans (le_min (le_trans (sub_le_self Θ hd0) hΘpi) ht.1) hx'.1,
        le_trans hx'.2 (max_le hpiD (le_trans (ht.2.trans hΘpi) hpiD))⟩
    exact ((hReg x hxJ).1.continuousAt).continuousWithinAt
  have hqcontS : ContinuousOn q (Set.uIcc (Real.pi / 2) s) := by
    intro x hx
    have hx' : min (Real.pi / 2) s ≤ x ∧ x ≤ max (Real.pi / 2) s := by
      simpa [Set.uIcc] using hx
    have hd0 : 0 ≤ d := le_of_lt hgood.1
    have hpiD : Real.pi / 2 ≤ Real.pi / 2 + d := by
      simpa using add_le_add_left hd0 (Real.pi / 2)
    have hThetaD : Θ + d ≤ Real.pi / 2 + d := add_le_add_left hΘpi d
    have hxJ : x ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ x ∧ x ≤ Real.pi / 2 + d
      exact ⟨le_trans (le_min (le_trans (sub_le_self Θ hd0) hΘpi)
        (le_trans (sub_le_self Θ hd0) hs.1)) hx'.1,
        le_trans hx'.2 (max_le hpiD (le_trans hs.2 hThetaD))⟩
    exact ((hReg x hxJ).1.continuousAt).continuousWithinAt
  have hqIntT : IntervalIntegrable (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) MeasureTheory.volume (Real.pi / 2) t := by
    simpa [q] using hqcontT.intervalIntegrable
  have hqIntS : IntervalIntegrable (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) MeasureTheory.volume (Real.pi / 2) s := by
    simpa [q] using hqcontS.intervalIntegrable
  have hPhase : SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m s -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t = k * z := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase]
    calc
      (((L : ℝ) - m) * Real.pi / 2 + SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L *
          (∫ z in Real.pi / 2..s, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z)) -
        (((L : ℝ) - m) * Real.pi / 2 + SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L *
          (∫ z in Real.pi / 2..t, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z)) =
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L *
            ((∫ z in Real.pi / 2..s, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z) -
              (∫ z in Real.pi / 2..t, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z)) := by ring
      _ = SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L *
            (∫ x in t..s, SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m x) := by
              rw [intervalIntegral.integral_interval_sub_left hqIntS hqIntT]
      _ = k * z := by rfl
  have htslt : t < s := by dsimp [Δ] at hΔpos; linarith
  have hzpos : 0 < z := by
    exact intervalIntegral.integral_pos htslt hqcont
      (fun x hx => (lt_of_lt_of_le (div_pos one_pos hBrpos)
        (hqlo x ⟨le_of_lt hx.1, hx.2⟩)).le)
      ⟨t, ⟨le_rfl, hts⟩, hqposT⟩
  have hzne : z ≠ 0 := ne_of_gt hzpos
  have hqtlo := hqlo t ⟨le_rfl, hts⟩
  have hqtup := hqhi t ⟨le_rfl, hts⟩
  have hqslo := hqlo s ⟨hts, le_rfl⟩
  have hqsuP := hqhi s ⟨hts, le_rfl⟩
  have hqspos : 0 < q s := lt_of_lt_of_le (div_pos one_pos hBrpos) hqslo
  have hRatioSq : q t / q s ≤ Br ^ 2 := by
    apply (div_le_iff₀ hqspos).2
    have hp : Br ^ 2 * (1 / Br) ≤ Br ^ 2 * q s :=
      mul_le_mul_of_nonneg_left hqslo (sq_nonneg Br)
    have heq : Br ^ 2 * (1 / Br) = Br := by
      field_simp [ne_of_gt hBrpos]
    rw [heq] at hp
    exact le_trans hqtup hp
  have hAupper : A ≤ Br :=
    Real.sqrt_le_iff.mpr ⟨le_of_lt hBrpos, hRatioSq⟩
  have hAnon : 0 ≤ A := by dsimp [A]; exact Real.sqrt_nonneg _
  have hAabs : |A| ≤ Br := by
    calc
      |A| = A := abs_of_nonneg hAnon
      _ ≤ Br := hAupper
  have hDenAt := hDenPoint t ht s hs
  have hDlo : c * Δ ≤ Real.cos t - Real.cos s := by simpa [Δ] using hDenAt.1
  have hTaylor : |(Real.cos t - Real.cos s) - Real.sin t * Δ| ≤ Δ ^ 2 := by
    simpa [Δ] using hDenAt.2
  have hDpos : 0 < Real.cos t - Real.cos s :=
    lt_of_lt_of_le (mul_pos hcpos hΔpos) hDlo
  have hDne : Real.cos t - Real.cos s ≠ 0 := ne_of_gt hDpos
  have hNumPoint := hN L m hbulk t ht s hs
  have hCDUse := hCD L m hml t (by
      change t ∈ Set.Icc (0 : ℝ) Real.pi
      constructor
      · have := hgood.2.1
        linarith [ht.1]
      · linarith [ht.2, hΘpi, Real.pi_pos]) s (by
      change s ∈ Set.Icc (0 : ℝ) Real.pi
      constructor
      · have := hgood.2.1
        linarith [hs.1]
      · linarith [hs.2, hΘpi, hgood.2.2.1])
  have hCDmul : (Real.cos t - Real.cos s) * SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s = N := by
    simpa [N] using hCDUse
  have hKrepr : SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s = N / (Real.cos t - Real.cos s) := by
    rw [eq_div_iff hDne]
    simpa [mul_comm] using hCDmul
  have hNumBound : |N - M| ≤ Cn * (1 / k + Δ) := by
    simpa [N, M, A, q, Δ, k] using hNumPoint
  have hRatioGap : (1 / k + Δ) / (Real.cos t - Real.cos s) ≤ 2 / c := by
    rw [div_le_div_iff₀ hDpos hcpos]
    have hsmall : 1 / k + Δ ≤ 2 * Δ := by
      calc
        1 / k + Δ ≤ Δ + Δ := add_le_add_left hΔlow Δ
        _ = 2 * Δ := by ring
    have hmul : c * (1 / k + Δ) ≤ 2 * (Real.cos t - Real.cos s) := by
      calc
        c * (1 / k + Δ) ≤ c * (2 * Δ) := mul_le_mul_of_nonneg_left hsmall (le_of_lt hcpos)
        _ = 2 * (c * Δ) := by ring
        _ ≤ 2 * (Real.cos t - Real.cos s) :=
          mul_le_mul_of_nonneg_left hDlo (by norm_num : 0 ≤ (2 : ℝ))
    simpa [mul_comm] using hmul
  have hKernelErr : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s - M / (Real.cos t - Real.cos s)| ≤ 2 * Cn / c := by
    rw [hKrepr]
    have hdiv : |N / (Real.cos t - Real.cos s) - M / (Real.cos t - Real.cos s)| = |N - M| / (Real.cos t - Real.cos s) := by
      rw [← sub_div, abs_div, abs_of_pos hDpos]
    rw [hdiv]
    calc
      |N - M| / (Real.cos t - Real.cos s) ≤ Cn * (1 / k + Δ) / (Real.cos t - Real.cos s) := by
        apply div_le_div_of_nonneg_right hNumBound (le_of_lt hDpos)
      _ = Cn * ((1 / k + Δ) / (Real.cos t - Real.cos s)) := by ring
      _ ≤ Cn * (2 / c) := mul_le_mul_of_nonneg_left hRatioGap (le_of_lt hCnpos)
      _ = 2 * Cn / c := by ring
  have hProfileErr : |A * Real.sin t / (Real.cos t - Real.cos s) - W / z| ≤ Cm + Br / c := by
    have hTaylor' : |Real.sin t * Δ - (Real.cos t - Real.cos s)| ≤ Δ ^ 2 := by
      simpa [abs_sub_comm] using hTaylor
    have hbound : |Real.sin t * Δ - (Real.cos t - Real.cos s)| * c ≤
        (Real.cos t - Real.cos s) * Δ := by
      calc
        |Real.sin t * Δ - (Real.cos t - Real.cos s)| * c ≤ Δ ^ 2 * c :=
          mul_le_mul_of_nonneg_right hTaylor' (le_of_lt hcpos)
        _ = (c * Δ) * Δ := by ring
        _ ≤ (Real.cos t - Real.cos s) * Δ :=
          mul_le_mul_of_nonneg_right hDlo (le_of_lt hΔpos)
    have hDivDiff : |Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ| ≤ 1 / c := by
      have hIdent : Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ =
          (Real.sin t * Δ - (Real.cos t - Real.cos s)) /
            ((Real.cos t - Real.cos s) * Δ) := by
        field_simp [hDne, hΔne] <;> ring
      rw [hIdent, abs_div, abs_of_pos (mul_pos hDpos hΔpos)]
      exact (div_le_div_iff₀ (mul_pos hDpos hΔpos) hcpos).2 (by simpa using hbound)
    have hIdent : A * Real.sin t / (Real.cos t - Real.cos s) - W / z =
        (A / Δ - W / z) + A * (Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ) := by
      field_simp [hDne, hΔne, hzne]
      ring
    rw [hIdent]
    calc
      |(A / Δ - W / z) + A * (Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ)|
          ≤ |A / Δ - W / z| + |A * (Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ)| := abs_add_le _ _
      _ ≤ Cm + Br / c := by
        have hsecond : |A * (Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ)| ≤ Br / c := by
          rw [abs_mul]
          calc
            |A| * |Real.sin t / (Real.cos t - Real.cos s) - 1 / Δ|
                ≤ Br * (1 / c) := mul_le_mul hAabs hDivDiff (abs_nonneg _) (by positivity)
            _ = Br / c := by ring
        exact add_le_add hProfile hsecond
  have hMrepr : M / (Real.cos t - Real.cos s) =
      (Real.sin (k * z) / Real.pi) * (A * Real.sin t / (Real.cos t - Real.cos s)) := by
    dsimp [M]
    rw [hPhase]
    field_simp [hDne, Real.pi_ne_zero] <;> ring
  have hModelrepr : SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s =
      (Real.sin (k * z) / Real.pi) * (W / z) := by
    change W * (k / Real.pi) * Real.sinc (k * z) =
      (Real.sin (k * z) / Real.pi) * (W / z)
    rw [Real.sinc_of_ne_zero (mul_ne_zero (ne_of_gt hkpos) hzne)]
    field_simp [hzne, hkpos.ne', Real.pi_ne_zero] <;> ring
  have hTrigFactor : |Real.sin (k * z) / Real.pi| ≤ 1 / Real.pi := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt Real.pi_pos)
  have hMiddleErr : |M / (Real.cos t - Real.cos s) -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| ≤ (1 / Real.pi) * (Cm + Br / c) := by
    rw [hMrepr, hModelrepr]
    have hnonneg : 0 ≤ Cm + Br / c := by positivity
    calc
      |(Real.sin (k * z) / Real.pi) * (A * Real.sin t / (Real.cos t - Real.cos s)) -
          (Real.sin (k * z) / Real.pi) * (W / z)|
          = |Real.sin (k * z) / Real.pi| * |A * Real.sin t / (Real.cos t - Real.cos s) - W / z| := by
            rw [← mul_sub] <;> rw [abs_mul]
      _ ≤ (1 / Real.pi) * (Cm + Br / c) :=
          mul_le_mul hTrigFactor hProfileErr (abs_nonneg _) (by positivity)
  have hFinal : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| ≤ Bout := by
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s|
          ≤ |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s - M / (Real.cos t - Real.cos s)| +
            |M / (Real.cos t - Real.cos s) - SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s| := abs_sub_le _ _ _
      _ ≤ 2 * Cn / c + (1 / Real.pi) * (Cm + Br / c) := add_le_add hKernelErr hMiddleErr
      _ = Bout := by rfl
  simpa [k, q, Bout] using hFinal


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.Assemble
