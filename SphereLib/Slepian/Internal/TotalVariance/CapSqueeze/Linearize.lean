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
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.Linearize`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Linearize

theorem main : csRhoLip → csDotCos → csLinear := by
  intro hLip hDot
  intro c hc
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  let a : ℝ := (1 - c) / 4
  let d : ℝ := (1 + c) / 2
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have haquarter : a ≤ 1 / 4 := by
    dsimp [a]
    linarith
  have haHalf : a ≤ 1 / 2 := by linarith
  have hdlt : d < 1 := by
    dsimp [d]
    linarith
  have hcd : c ≤ d := by
    dsimp [d]
    linarith
  have hda : c + 2 * a = d := by
    dsimp [a, d]
    ring
  obtain ⟨L, hL0, hL⟩ := hLip c d (by linarith) hdlt
  refine ⟨a, ⟨ha0, haHalf⟩, 2 + 2 * L, ?_, ?_⟩
  · linarith
  · intro r hr φ x hx
    have hr0 : 0 < r := hr.1
    have hra : r ≤ a := hr.2
    have hrquarter : r ≤ 1 / 4 := le_trans hra haquarter
    have hrle1 : r ≤ 1 := by linarith
    have hrpi : r ≤ Real.pi := by
      exact le_trans hrquarter (by linarith [Real.two_le_pi])
    have hxd : x ≤ d := by
      calc
        x ≤ c + 2 * r := hx.2
        _ ≤ c + 2 * a := by nlinarith
        _ = d := hda
    have hxI : x ∈ Set.Icc c d := ⟨hx.1, hxd⟩
    have hcI : c ∈ Set.Icc c d := ⟨le_rfl, hcd⟩
    have hLipxc : |t2Rho x - t2Rho c| ≤ L * |x - c| := hL x hxI c hcI
    have hxabs : |x - c| ≤ 2 * r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    have hLipdiff : |t2Rho x - t2Rho c| ≤ 2 * L * r := by
      calc
        |t2Rho x - t2Rho c| ≤ L * |x - c| := hLipxc
        _ ≤ L * (2 * r) := mul_le_mul_of_nonneg_left hxabs hL0
        _ = 2 * L * r := by ring
    have hrho0 : 0 ≤ t2Rho x := by
      dsimp [t2Rho]
      exact Real.sqrt_nonneg _
    have hrho1 : t2Rho x ≤ 1 := by
      change Real.sqrt (1 - x ^ 2) ≤ 1
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg x]
    have hcos : |Real.cos r - 1| ≤ r ^ 2 / 2 := by
      rw [abs_le]
      constructor
      · have h := Real.one_sub_sq_div_two_le_cos (x := r)
        linarith
      · nlinarith [Real.cos_le_one r, sq_nonneg r]
    have hsin : |Real.sin r - r| ≤ r ^ 3 / 6 := by
      calc
        |Real.sin r - r| = |r - Real.sin r| := abs_sub_comm _ _
        _ ≤ |r| ^ 3 / 6 := Real.abs_sub_sin_le r
        _ = r ^ 3 / 6 := by rw [abs_of_nonneg hr0.le]
    have hr3 : r ^ 3 ≤ r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hrle1 (sq_nonneg r)]
    let U : ℝ := (x - c) * (Real.cos r - 1)
    let V : ℝ := c * (Real.cos r - 1)
    let Q : ℝ := (t2Rho x - t2Rho c) * r + t2Rho x * (Real.sin r - r)
    let W : ℝ := Real.cos φ * Q
    have hEq : t2Dot x (Real.cos r) φ - c - ((x - c) + t2Rho c * r * Real.cos φ) = U + V + W := by
      dsimp [U, V, Q, W]
      rw [hDot x r φ hr0.le hrpi]
      ring
    have hU : |U| ≤ r ^ 2 := by
      dsimp [U]
      rw [abs_mul]
      calc
        |x - c| * |Real.cos r - 1| ≤ (2 * r) * (r ^ 2 / 2) :=
          mul_le_mul hxabs hcos (abs_nonneg _) (by positivity)
        _ = r ^ 3 := by ring
        _ ≤ r ^ 2 := hr3
    have hV : |V| ≤ r ^ 2 / 2 := by
      dsimp [V]
      rw [abs_mul, abs_of_nonneg hc0]
      calc
        c * |Real.cos r - 1| ≤ 1 * (r ^ 2 / 2) :=
          mul_le_mul hc1.le hcos (abs_nonneg _) (by norm_num)
        _ = r ^ 2 / 2 := by ring
    have hQ : |Q| ≤ 2 * L * r ^ 2 + r ^ 2 / 6 := by
      dsimp [Q]
      calc
        |(t2Rho x - t2Rho c) * r + t2Rho x * (Real.sin r - r)|
            ≤ |(t2Rho x - t2Rho c) * r| + |t2Rho x * (Real.sin r - r)| := abs_add_le _ _
        _ = |t2Rho x - t2Rho c| * r + t2Rho x * |Real.sin r - r| := by
          rw [abs_mul, abs_of_nonneg hr0.le, abs_mul, abs_of_nonneg hrho0]
        _ ≤ (2 * L * r) * r + 1 * (r ^ 3 / 6) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hLipdiff hr0.le
          · exact mul_le_mul hrho1 hsin (abs_nonneg _) (by norm_num)
        _ ≤ 2 * L * r ^ 2 + r ^ 2 / 6 := by nlinarith [hr3]
    have hW : |W| ≤ 2 * L * r ^ 2 + r ^ 2 / 6 := by
      dsimp [W]
      rw [abs_mul]
      calc
        |Real.cos φ| * |Q| ≤ 1 * (2 * L * r ^ 2 + r ^ 2 / 6) :=
          mul_le_mul (Real.abs_cos_le_one φ) hQ (abs_nonneg _) (by positivity)
        _ = 2 * L * r ^ 2 + r ^ 2 / 6 := by ring
    have hsum : |U + V + W| ≤ (2 + 2 * L) * r ^ 2 := by
      calc
        |U + V + W| ≤ |U| + |V| + |W| := by
          have h1 := abs_add_le (U + V) W
          have h2 := abs_add_le U V
          nlinarith
        _ ≤ r ^ 2 + r ^ 2 / 2 + (2 * L * r ^ 2 + r ^ 2 / 6) := by nlinarith [hU, hV, hW]
        _ ≤ (2 + 2 * L) * r ^ 2 := by nlinarith [sq_nonneg r]
    rw [hEq]
    exact hsum


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Linearize
