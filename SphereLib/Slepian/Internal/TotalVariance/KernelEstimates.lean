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
import SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.KernelEstimates`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.KernelEstimates

theorem t2Osc_abs_bound_helper (h : ℝ → ℝ) (M T : ℝ)
    (hb : ∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M) :
    |t2Osc h T| ≤ 2 * M := by
  have hpowint : IntervalIntegrable (fun v : ℝ => v ^ (- (1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
    exact intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (a := 0) (b := 1) (by norm_num)
  have hboundint : IntervalIntegrable (fun v : ℝ => M * v ^ (- (1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
    exact hpowint.const_mul M
  have hpt : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ‖Real.sin (T * (1 - v)) * h v / Real.sqrt v‖ ≤ M * v ^ (- (1 / 2 : ℝ)) := by
    intro v hv
    have hvpos : 0 < v := hv.1
    have hvicc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hvpos, hv.2⟩
    have hsqrt : Real.sqrt v = v ^ (1 / 2 : ℝ) := by
      simpa using Real.sqrt_eq_rpow v
    have hinv : (Real.sqrt v)⁻¹ = v ^ (-(1 / 2 : ℝ)) := by
      rw [hsqrt, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hvpos)]
      norm_num
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 hvpos),
      div_eq_mul_inv, hinv]
    have hsin : |Real.sin (T * (1 - v))| ≤ 1 := Real.abs_sin_le_one _
    have hh := hb v hvicc
    have hpowpos : 0 ≤ v ^ (-(1 / 2 : ℝ)) := by positivity
    calc
      |Real.sin (T * (1 - v))| * |h v| * v ^ (-(1 / 2 : ℝ))
          ≤ 1 * M * v ^ (-(1 / 2 : ℝ)) := by
            calc
              |Real.sin (T * (1 - v))| * |h v| * v ^ (-(1 / 2 : ℝ))
                  ≤ (1 * M) * v ^ (-(1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul hsin hh (abs_nonneg _) zero_le_one) hpowpos
              _ = 1 * M * v ^ (-(1 / 2 : ℝ)) := by ring
      _ = M * v ^ (-(1 / 2 : ℝ)) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) (Filter.Eventually.of_forall hpt) hboundint
  have hpowintval : (∫ v in (0 : ℝ)..1, v ^ (-(1 / 2 : ℝ))) = 2 := by
    calc
      (∫ v in (0 : ℝ)..1, v ^ (-(1 / 2 : ℝ))) =
          (1 ^ (-(1 / 2 : ℝ) + 1) - 0 ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) := by
            rw [integral_rpow (r := -(1 / 2 : ℝ)) (a := (0 : ℝ)) (b := 1) (Or.inl (by norm_num))]
      _ = 2 := by norm_num
  have hboundval : (∫ v in (0 : ℝ)..1, M * v ^ (-(1 / 2 : ℝ))) = 2 * M := by
    calc
      (∫ v in (0 : ℝ)..1, M * v ^ (-(1 / 2 : ℝ))) =
          M * (∫ v in (0 : ℝ)..1, v ^ (-(1 / 2 : ℝ))) := by rw [intervalIntegral.integral_const_mul]
      _ = M * 2 := by rw [hpowintval]
      _ = 2 * M := by ring
  rw [hboundval] at hnorm
  calc
    |t2Osc h T| ≤ 2 * M := by simpa [t2Osc, Real.norm_eq_abs] using hnorm

theorem t2Principal_coeff_helper (N r : ℝ) (hN : 0 < N) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 0 < Real.sin r) :
    (2 * Real.sqrt 2 / Real.pi) * N * r *
      (Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r))) *
      Real.sqrt (Real.pi / (N * r)) / (1 - Real.cos r) =
    Real.sqrt (2 / Real.pi) * Real.sqrt N /
      (Real.sin (r / 2) * Real.sqrt (Real.sin r)) := by
  have hhalf : 0 < Real.sin (r / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : r / 2 ≤ 1 / 2 := by nlinarith
      linarith [Real.pi_gt_three]
  have hden : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub (r / 2)]
    have hx : 2 * (r / 2) = r := by ring
    rw [hx]
    ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrtpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hsqrtr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hsqrtn : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  rw [hden, Real.sqrt_div hpi.le (N * r), Real.sqrt_mul hN.le r,
    Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ)) Real.pi]
  field_simp [ne_of_gt hpi, ne_of_gt hN, ne_of_gt hr, ne_of_gt hs,
    ne_of_gt hhalf, ne_of_gt (Real.sqrt_pos.2 hpi), ne_of_gt (Real.sqrt_pos.2 hN),
    ne_of_gt (Real.sqrt_pos.2 hr), ne_of_gt (Real.sqrt_pos.2 hs)] <;> ring_nf
  simp [hsqrtpi, hsqrtr, hsqrtn]
  ring

theorem t2Principal_phase_helper (L : ℕ) (r : ℝ) (hN : 0 < t2N L)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < Real.sin r)
    (hh0 : t2H r 0 = Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r))) :
    (2 * Real.sqrt 2 / Real.pi) * t2N L * r *
      (t2H r 0 * Real.sqrt (Real.pi / (t2N L * r)) *
        Real.sin (t2N L * r - Real.pi / 4)) / (1 - Real.cos r) =
      t2Amp L r * t2Phase L r := by
  have hpc := t2Principal_coeff_helper (t2N L) r hN hr hr1 hs
  rw [hh0]
  calc
    (2 * Real.sqrt 2 / Real.pi) * t2N L * r *
        ((Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r))) *
          Real.sqrt (Real.pi / (t2N L * r)) *
          Real.sin (t2N L * r - Real.pi / 4)) / (1 - Real.cos r) =
      ((2 * Real.sqrt 2 / Real.pi) * t2N L * r *
        (Real.sin (r / 2) / (Real.sqrt r * Real.sqrt (Real.sin r))) *
        Real.sqrt (Real.pi / (t2N L * r)) / (1 - Real.cos r)) *
          Real.sin (t2N L * r - Real.pi / 4) := by ring
    _ = (Real.sqrt (2 / Real.pi) * Real.sqrt (t2N L) /
          (Real.sin (r / 2) * Real.sqrt (Real.sin r))) *
            Real.sin (t2N L * r - Real.pi / 4) := by rw [hpc]
    _ = t2Amp L r * t2Phase L r := by simp [t2Amp, t2Phase]

theorem t2_kernel_first_core {a M N r den o k : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N) (hr : 0 < r)
    (hdenlow : r ^ 2 / 8 ≤ den) (hdenpos : 0 < den) (ho : |o| ≤ 2 * M)
    (hk : k = a * N * (r * o) / den) : |k| ≤ 100 * M * N / r := by
  have hlowpos : 0 < r ^ 2 / 8 := by positivity
  have hinvden : den⁻¹ ≤ 8 / r ^ 2 := by
    calc
      den⁻¹ ≤ (r ^ 2 / 8)⁻¹ := (inv_le_inv₀ hdenpos hlowpos).2 hdenlow
      _ = 8 / r ^ 2 := by field_simp [ne_of_gt hr]
  have habs : |k| = a * N * r * |o| / den := by
    rw [hk]
    simp [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hN,
      abs_of_pos hr, abs_of_pos hdenpos]
    ring
  have hpre : a * |o| ≤ 2 * M := by
    calc
      a * |o| ≤ 1 * (2 * M) := mul_le_mul ha1 ho (abs_nonneg o) zero_le_one
      _ = 2 * M := by ring
  have hnR : 0 ≤ N * r := mul_nonneg hN hr.le
  have hprod : a * N * r * |o| * den⁻¹ ≤ N * r * (2 * M) * den⁻¹ := by
    calc
      a * N * r * |o| * den⁻¹ = (N * r) * (a * |o|) * den⁻¹ := by ring
      _ ≤ (N * r) * (2 * M) * den⁻¹ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpre hnR) (inv_nonneg.2 hdenpos.le)
      _ = N * r * (2 * M) * den⁻¹ := by ring
  have hprod2 : N * r * (2 * M) * den⁻¹ ≤ N * r * (2 * M) * (8 / r ^ 2) :=
    mul_le_mul_of_nonneg_left hinvden (by positivity)
  have hnormal : N * r * (2 * M) * (8 / r ^ 2) = 16 * M * N / r := by
    field_simp [ne_of_gt hr]
    ring
  have hfac : 0 ≤ M * N / r := by positivity
  calc
    |k| = a * N * r * |o| / den := habs
    _ = a * N * r * |o| * den⁻¹ := by ring
    _ ≤ N * r * (2 * M) * den⁻¹ := hprod
    _ ≤ N * r * (2 * M) * (8 / r ^ 2) := hprod2
    _ = 16 * (M * N / r) := by rw [hnormal]; ring
    _ ≤ 100 * (M * N / r) := by nlinarith [hfac]
    _ = 100 * M * N / r := by ring

theorem t2_kernel_second_core {a M N r den o q amp phase k : ℝ}
    (ha1 : a ≤ 1) (haPos : 0 < a) (hM : 0 ≤ M)
    (hN : 0 < N) (hr : 0 < r) (hdenpos : 0 < den)
    (hinvden : den⁻¹ ≤ 8 / r ^ 2)
    (hk : k = a * N * (r * o) / den)
    (hmain : a * N * r * q / den = amp * phase)
    (herr : |o - q| ≤ 6 * M / (N * r)) :
    |k - amp * phase| ≤ 100 * M / r ^ 2 := by
  have hTpos : 0 < N * r := mul_pos hN hr
  have hpref : 0 < a * N * r / den := div_pos (mul_pos (mul_pos haPos hN) hr) hdenpos
  have hdiff : k - amp * phase = (a * N * r / den) * (o - q) := by
    rw [hk, ← hmain]
    ring
  have herrbound : |k - amp * phase| ≤ a * 6 * M * den⁻¹ := by
    calc
      |k - amp * phase| = |(a * N * r / den) * (o - q)| := by rw [hdiff]
      _ = (a * N * r / den) * |o - q| := by rw [abs_mul, abs_of_pos hpref]
      _ ≤ (a * N * r / den) * (6 * M / (N * r)) :=
        mul_le_mul_of_nonneg_left herr (le_of_lt hpref)
      _ = a * 6 * M * den⁻¹ := by field_simp [ne_of_gt hdenpos, ne_of_gt hTpos]
  have hprod : a * 6 * M * den⁻¹ ≤ 1 * (6 * M) * (8 / r ^ 2) := by
    calc
      a * 6 * M * den⁻¹ = a * (6 * M) * den⁻¹ := by ring
      _ ≤ a * (6 * M) * (8 / r ^ 2) := by
        exact mul_le_mul_of_nonneg_left hinvden (by positivity : 0 ≤ a * (6 * M))
      _ ≤ 1 * (6 * M) * (8 / r ^ 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha1 (by positivity)) (by positivity)
  have hnormal : 1 * (6 * M) * (8 / r ^ 2) = 48 * M / r ^ 2 := by
    field_simp [ne_of_gt hr]
    ring
  have hfac : 0 ≤ M / r ^ 2 := by positivity
  calc
    |k - amp * phase| ≤ a * 6 * M * den⁻¹ := herrbound
    _ ≤ 1 * (6 * M) * (8 / r ^ 2) := hprod
    _ = 48 * (M / r ^ 2) := by rw [hnormal]; ring
    _ ≤ 100 * (M / r ^ 2) := by nlinarith [hfac]
    _ = 100 * M / r ^ 2 := by ring

theorem main : (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 →
      (1 - Real.cos r) * t2Kernel L r =
        (2 * Real.sqrt 2 / Real.pi) * t2N L * t2I (t2N L) r) →
    (∃ M > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |t2H r v| ≤ M ∧
        ∃ d : ℝ, HasDerivAt (t2H r) d v ∧ |d| ≤ M) ∧
      t2H r 0 = Real.sin (r/2) / (Real.sqrt r * Real.sqrt (Real.sin r)) ∧
      ∀ n : ℝ, t2I n r = r * t2Osc (t2H r) (n * r)) →
    (∀ (h : ℝ → ℝ) (M T : ℝ), 0 ≤ M → 1 ≤ T →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) →
      |t2Osc h T - h 0 * Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 6 * M / T) →
    ∃ C > 0, ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 →
      |t2Kernel L r| ≤ C * t2N L / r ∧
      (1 / t2N L ≤ r → |t2Kernel L r - t2Amp L r * t2Phase L r| ≤ C / r ^ 2) := by
  intro hid hprofile hosc
  obtain ⟨M, hMpos, hprofile⟩ := hprofile
  refine ⟨100 * M, by positivity, ?_⟩
  intro L r hr
  have hrpos : 0 < r := hr.1
  have hrle : r ≤ 1 := hr.2
  have hN : 0 < t2N L := by
    dsimp [t2N]
    positivity
  let a : ℝ := 2 * Real.sqrt 2 / Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.sqrt_two_lt_three_halves, Real.pi_gt_three]
  have hpisq : Real.pi ^ 2 < 16 := by
    have hsq := (sq_lt_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4)).2 Real.pi_lt_four
    norm_num at hsq
    exact hsq
  have hcoef : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)]
    nlinarith [hpisq]
  have hAbsR : |r| ≤ Real.pi := by
    rw [abs_of_nonneg hrpos.le]
    linarith [Real.pi_gt_three]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hAbsR
  have hcoefR := mul_le_mul_of_nonneg_right hcoef (sq_nonneg r)
  have hdenlow : r ^ 2 / 8 ≤ 1 - Real.cos r := by nlinarith [hcos, hcoefR]
  have hlowpos : 0 < r ^ 2 / 8 := by positivity
  have hdenpos : 0 < 1 - Real.cos r := lt_of_lt_of_le hlowpos hdenlow
  have hinvden : (1 - Real.cos r)⁻¹ ≤ 8 / r ^ 2 := by
    calc
      (1 - Real.cos r)⁻¹ ≤ (r ^ 2 / 8)⁻¹ := (inv_le_inv₀ hdenpos hlowpos).2 hdenlow
      _ = 8 / r ^ 2 := by field_simp [ne_of_gt hrpos]
  rcases hprofile r hr with ⟨hbounds, hh0, hI⟩
  have hsinr : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi hrpos (by linarith [hrle, Real.pi_gt_three])
  have hEq := hid L r hr
  rw [hI (t2N L)] at hEq
  have hEqA : (1 - Real.cos r) * t2Kernel L r = a * t2N L *
      (r * t2Osc (t2H r) (t2N L * r)) := by simpa [a] using hEq
  have hKformula : t2Kernel L r = a * t2N L *
      (r * t2Osc (t2H r) (t2N L * r)) / (1 - Real.cos r) := by
    apply (eq_div_iff hdenpos.ne').2
    nlinarith [hEqA]
  have hOscBound : |t2Osc (t2H r) (t2N L * r)| ≤ 2 * M :=
    t2Osc_abs_bound_helper (t2H r) M (t2N L * r)
      (fun v hv => (hbounds v hv).1)
  have hfirst : |t2Kernel L r| ≤ 100 * M * t2N L / r :=
    t2_kernel_first_core (ha0 := le_of_lt ha) (ha1 := ha1) (hM := le_of_lt hMpos)
      (hN := hN.le) (hr := hrpos) (hdenlow := hdenlow) (hdenpos := hdenpos)
      (ho := hOscBound) (hk := hKformula)
  refine ⟨hfirst, ?_⟩
  intro hsmall
  have hTge : 1 ≤ t2N L * r := by
    rw [div_le_iff₀ hN] at hsmall
    nlinarith [hsmall]
  have herr := hosc (t2H r) M (t2N L * r) (le_of_lt hMpos) hTge
    (fun v hv => hbounds v hv)
  have hmainEq := t2Principal_phase_helper L r hN hrpos hrle hsinr hh0
  have hmainEq' : a * t2N L * r *
      (t2H r 0 * Real.sqrt (Real.pi / (t2N L * r)) *
        Real.sin (t2N L * r - Real.pi / 4)) / (1 - Real.cos r) =
      t2Amp L r * t2Phase L r := by simpa [a] using hmainEq
  exact t2_kernel_second_core (ha1 := ha1) (haPos := ha)
    (hM := le_of_lt hMpos) (hN := hN) (hr := hrpos)
    (hdenpos := hdenpos) (hinvden := hinvden)
    (hk := hKformula) (hmain := hmainEq') (herr := herr)


end SphereLib.Slepian.Internal.TotalVariance.KernelEstimates
