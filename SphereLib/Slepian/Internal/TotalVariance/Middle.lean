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

/-! The proof of `TotalVariance.Middle`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Middle

theorem main : ∀ (Θ a B : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 → 0 < B →
      (∀ r ∈ Set.Ioc (0 : ℝ) a,
        |t2Weight (Real.cos Θ) r| ≤ B * r ^ 2 ∧
        |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r/2)^2) - 2 * t2K Θ / r| ≤ B) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |t2Kernel L r - t2Amp L r * t2Phase L r| ≤ B / r ^ 2) →
      ∃ C > 0, ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |t2Power Θ L r - 2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| ≤
          C * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2) := by
  intro Θ a B ha hB hshape herr
  let C : ℝ := B + 4 * Real.pi ^ 2 * B ^ 2 + B ^ 3
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro L r hr hnr
    have hrpos : 0 < r := hr.1
    have hle_a : r ≤ a := hr.2
    have hle1 : r ≤ 1 := le_trans hle_a ha.2
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hhalfJordan := Real.mul_le_sin (show 0 ≤ r / 2 by positivity)
      (show r / 2 ≤ Real.pi / 2 by linarith)
    have hfullJordan := Real.mul_le_sin (show 0 ≤ r by positivity)
      (show r ≤ Real.pi / 2 by linarith)
    have hsinHalf : r / Real.pi ≤ Real.sin (r / 2) := by
      calc
        r / Real.pi = 2 / Real.pi * (r / 2) := by ring
        _ ≤ Real.sin (r / 2) := by simpa using hhalfJordan
    have hsmall : r / Real.pi ≤ 2 / Real.pi * r := by
      field_simp [ne_of_gt Real.pi_pos]
      nlinarith [hrpos]
    have hsinFull : r / Real.pi ≤ Real.sin r := hsmall.trans hfullJordan
    have hsinHalfPos : 0 < Real.sin (r / 2) := lt_of_lt_of_le (div_pos hrpos Real.pi_pos) hsinHalf
    have hsinPos : 0 < Real.sin r := lt_of_lt_of_le (div_pos hrpos Real.pi_pos) hsinFull
    have hn : 0 ≤ t2N L := by
      unfold t2N
      positivity
    have hnpos : 0 < t2N L := by
      unfold t2N
      positivity
    have hrootR : 0 < Real.sqrt r := Real.sqrt_pos.2 hrpos
    have hfrac : r / Real.pi ^ 2 ≤ r / Real.pi := by
      apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2
      field_simp [ne_of_gt Real.pi_pos]
      nlinarith [hrpos, Real.pi_gt_three]
    have hsqrt_frac : Real.sqrt r / Real.pi ≤ Real.sqrt (r / Real.pi) := by
      have hs1 : (Real.sqrt r / Real.pi) ^ 2 = r / Real.pi ^ 2 := by
        rw [div_pow, Real.sq_sqrt hrpos.le]
      have hs2 : (Real.sqrt (r / Real.pi)) ^ 2 = r / Real.pi :=
        Real.sq_sqrt (div_nonneg hrpos.le Real.pi_pos.le)
      have hp : 0 ≤ Real.sqrt r / Real.pi := by positivity
      have hq : 0 ≤ Real.sqrt (r / Real.pi) := by positivity
      nlinarith [hfrac, sq_nonneg (Real.sqrt (r / Real.pi) - Real.sqrt r / Real.pi)]
    have hsqrt_full : Real.sqrt (r / Real.pi) ≤ Real.sqrt (Real.sin r) :=
      Real.sqrt_le_sqrt hsinFull
    have hden : (r * Real.sqrt r) / Real.pi ^ 2 ≤
        Real.sin (r / 2) * Real.sqrt (Real.sin r) := by
      calc
        (r * Real.sqrt r) / Real.pi ^ 2 = (r / Real.pi) * (Real.sqrt r / Real.pi) := by ring
        _ ≤ Real.sin (r / 2) * Real.sqrt (r / Real.pi) :=
          mul_le_mul hsinHalf hsqrt_frac (by positivity) (by positivity)
        _ ≤ Real.sin (r / 2) * Real.sqrt (Real.sin r) :=
          mul_le_mul_of_nonneg_left hsqrt_full (le_of_lt hsinHalfPos)
    have hdenpos : 0 < Real.sin (r / 2) * Real.sqrt (Real.sin r) :=
      mul_pos hsinHalfPos (Real.sqrt_pos.2 hsinPos)
    have hAmpNonneg : 0 ≤ t2Amp L r := by
      unfold t2Amp
      positivity
    have hAmp : |t2Amp L r| ≤ 2 * Real.pi ^ 2 * Real.sqrt (t2N L) / (r * Real.sqrt r) := by
      rw [abs_of_nonneg hAmpNonneg]
      unfold t2Amp
      have hnum : Real.sqrt (2 / Real.pi) ≤ 2 := by
        have hh : 2 / Real.pi ≤ 2 := by
          apply (div_le_iff₀ Real.pi_pos).2
          nlinarith [Real.pi_gt_three]
        calc
          Real.sqrt (2 / Real.pi) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hh
          _ ≤ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
      apply (div_le_iff₀ hdenpos).2
      calc
        Real.sqrt (2 / Real.pi) * Real.sqrt (t2N L) ≤ 2 * Real.sqrt (t2N L) :=
          mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
        _ = (2 * Real.pi ^ 2 * Real.sqrt (t2N L) / (r * Real.sqrt r)) *
            ((r * Real.sqrt r) / Real.pi ^ 2) := by
          field_simp [ne_of_gt hrpos, ne_of_gt hrootR, ne_of_gt Real.pi_pos]
          <;> ring
        _ ≤ (2 * Real.pi ^ 2 * Real.sqrt (t2N L) / (r * Real.sqrt r)) *
            (Real.sin (r / 2) * Real.sqrt (Real.sin r)) := by
          apply mul_le_mul_of_nonneg_left hden
          positivity
    have hphase : |t2Phase L r| ≤ 1 := by
      unfold t2Phase
      exact Real.abs_sin_le_one _
    have hphase2 : t2Phase L r ^ 2 ≤ 1 := by
      unfold t2Phase
      exact Real.sin_sq_le_one _
    have hweight : |t2Weight (Real.cos Θ) r| ≤ B * r ^ 2 := (hshape r ⟨hrpos, hle_a⟩).1
    have harea : |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) -
        2 * t2K Θ / r| ≤ B := (hshape r ⟨hrpos, hle_a⟩).2
    have hkernel : |t2Kernel L r - t2Amp L r * t2Phase L r| ≤ B / r ^ 2 :=
      herr L r ⟨hrpos, hle_a⟩ hnr
    let e : ℝ := t2Kernel L r - t2Amp L r * t2Phase L r
    have he : |e| ≤ B / r ^ 2 := by exact hkernel
    have hcoeff : t2Weight (Real.cos Θ) r * t2Amp L r ^ 2 =
        (t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2)) * t2N L := by
      simp only [t2Weight, t2Amp]
      simp only [div_pow, mul_pow]
      simp only [Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.pi),
        Real.sq_sqrt hn, Real.sq_sqrt hsinPos.le]
      have hrootnz : Real.sqrt (Real.sin r) ≠ 0 := (Real.sqrt_pos.2 hsinPos).ne'
      field_simp [Real.pi_ne_zero, ne_of_gt hsinHalfPos, hrootnz]
      <;> ring
    have hlead : |t2Weight (Real.cos Θ) r * t2Amp L r ^ 2 * t2Phase L r ^ 2 -
        2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| ≤ B * t2N L := by
      rw [hcoeff]
      have heq : (t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) * t2N L) *
          t2Phase L r ^ 2 - 2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r =
          (t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) -
            2 * t2K Θ / r) * (t2N L * t2Phase L r ^ 2) := by ring
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
      calc
        |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r / 2) ^ 2) -
          2 * t2K Θ / r| * (t2N L * t2Phase L r ^ 2) ≤
            B * (t2N L * t2Phase L r ^ 2) :=
          mul_le_mul_of_nonneg_right harea (mul_nonneg hn (sq_nonneg _))
        _ ≤ B * t2N L := by
          apply mul_le_mul_of_nonneg_left _ hB.le
          exact mul_le_of_le_one_right hn hphase2
    have hde : t2Kernel L r = t2Amp L r * t2Phase L r + e := by
      dsimp [e]
      ring
    have hdecomp : t2Weight (Real.cos Θ) r * t2Kernel L r ^ 2 -
          2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r =
        (t2Weight (Real.cos Θ) r * t2Amp L r ^ 2 * t2Phase L r ^ 2 -
          2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r) +
          t2Weight (Real.cos Θ) r * (2 * t2Amp L r * t2Phase L r * e + e ^ 2) := by
      rw [hde]
      ring
    have hrem : |t2Weight (Real.cos Θ) r *
          (2 * t2Amp L r * t2Phase L r * e + e ^ 2)| ≤
        4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
          B ^ 3 * (1 / r ^ 2) := by
      calc
        |t2Weight (Real.cos Θ) r * (2 * t2Amp L r * t2Phase L r * e + e ^ 2)| =
            |t2Weight (Real.cos Θ) r| *
              |2 * t2Amp L r * t2Phase L r * e + e ^ 2| := abs_mul _ _
        _ ≤ |t2Weight (Real.cos Θ) r| *
              (|2 * t2Amp L r * t2Phase L r * e| + |e ^ 2|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ = |t2Weight (Real.cos Θ) r| *
              (2 * |t2Amp L r| * |t2Phase L r| * |e| + |e| ^ 2) := by
          simp [abs_mul, abs_pow]
        _ ≤ (B * r ^ 2) *
              (2 * (2 * Real.pi ^ 2 * Real.sqrt (t2N L) / (r * Real.sqrt r)) *
                1 * (B / r ^ 2) + (B / r ^ 2) ^ 2) := by
          gcongr
        _ = 4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
              B ^ 3 * (1 / r ^ 2) := by
          field_simp [ne_of_gt hrpos, ne_of_gt hrootR]
          <;> ring
    have htotal : |(t2Weight (Real.cos Θ) r * t2Kernel L r ^ 2) -
          2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| ≤
        B * t2N L + 4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
          B ^ 3 * (1 / r ^ 2) := by
      rw [hdecomp]
      calc
        |(t2Weight (Real.cos Θ) r * t2Amp L r ^ 2 * t2Phase L r ^ 2 -
          2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r) +
          t2Weight (Real.cos Θ) r * (2 * t2Amp L r * t2Phase L r * e + e ^ 2)| ≤
            |t2Weight (Real.cos Θ) r * t2Amp L r ^ 2 * t2Phase L r ^ 2 -
              2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| +
            |t2Weight (Real.cos Θ) r * (2 * t2Amp L r * t2Phase L r * e + e ^ 2)| := abs_add_le _ _
        _ ≤ B * t2N L + (4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
              B ^ 3 * (1 / r ^ 2)) := add_le_add hlead hrem
        _ = B * t2N L + 4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
              B ^ 3 * (1 / r ^ 2) := by ring
    have hu : 0 ≤ Real.sqrt (t2N L) / (r * Real.sqrt r) :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hrpos.le (Real.sqrt_nonneg _))
    have hv : 0 ≤ 1 / r ^ 2 := div_nonneg (by norm_num) (sq_nonneg r)
    have hcb : B ≤ C := by
      dsimp [C]
      have hc1 : 0 ≤ 4 * Real.pi ^ 2 * B ^ 2 := by positivity
      have hc2 : 0 ≤ B ^ 3 := by positivity
      linarith
    have hccross : 4 * Real.pi ^ 2 * B ^ 2 ≤ C := by
      dsimp [C]
      have hc1 : 0 ≤ B := hB.le
      have hc2 : 0 ≤ B ^ 3 := by positivity
      linarith
    have hcerr : B ^ 3 ≤ C := by
      dsimp [C]
      have hc1 : 0 ≤ B := hB.le
      have hc2 : 0 ≤ 4 * Real.pi ^ 2 * B ^ 2 := by positivity
      linarith
    calc
      |t2Power Θ L r - 2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| ≤
          B * t2N L + 4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
            B ^ 3 * (1 / r ^ 2) := by
        rw [t2Power]
        exact htotal
      _ ≤ C * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2) := by
        calc
          B * t2N L + 4 * Real.pi ^ 2 * B ^ 2 * (Real.sqrt (t2N L) / (r * Real.sqrt r)) +
              B ^ 3 * (1 / r ^ 2) ≤
              C * t2N L + C * (Real.sqrt (t2N L) / (r * Real.sqrt r)) + C * (1 / r ^ 2) := by
            exact add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right hcb hn)
              (mul_le_mul_of_nonneg_right hccross hu))
              (mul_le_mul_of_nonneg_right hcerr hv)
          _ = C * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2) := by ring


end SphereLib.Slepian.Internal.TotalVariance.Middle
