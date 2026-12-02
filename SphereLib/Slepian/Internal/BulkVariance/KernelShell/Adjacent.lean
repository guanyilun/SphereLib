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

/-! The proof of `BulkVariance.KernelShell.Adjacent`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.Adjacent

theorem main : ksAdjacent := by
  intro B hB
  let c : ℝ := Real.sqrt (2 / Real.pi)
  let C : ℝ := c * (B ^ 2 * Real.sqrt B + B * Real.sqrt B)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < c := by
    dsimp [c]
    apply Real.sqrt_pos.2
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro k q1 q0 φ1 φ0 γ hk hq0 hq1 hqdiff hφ
  have hkpos : 0 < k := by linarith
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  have hsbase : Real.sqrt (1 / B) = 1 / Real.sqrt B := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) B, Real.sqrt_one]
  have hq0pos : 0 < q0 := lt_of_lt_of_le (one_div_pos.mpr hB) hq0
  have hq1pos : 0 < q1 := lt_of_lt_of_le (one_div_pos.mpr hB) hq1
  let s0 : ℝ := Real.sqrt q0
  let s1 : ℝ := Real.sqrt q1
  have hs0 : 0 < s0 := by dsimp [s0]; exact Real.sqrt_pos.2 hq0pos
  have hs1 : 0 < s1 := by dsimp [s1]; exact Real.sqrt_pos.2 hq1pos
  have hroot0 : 1 / Real.sqrt B ≤ s0 := by
    have h := Real.sqrt_le_sqrt hq0
    rw [hsbase] at h
    exact h
  have hroot1 : 1 / Real.sqrt B ≤ s1 := by
    have h := Real.sqrt_le_sqrt hq1
    rw [hsbase] at h
    exact h
  have hinv0 : 1 / s0 ≤ Real.sqrt B := by
    calc
      1 / s0 ≤ 1 / (1 / Real.sqrt B) :=
        one_div_le_one_div_of_le (by positivity) hroot0
      _ = Real.sqrt B := by field_simp [ne_of_gt hsB]
  have hs0sq : s0 ^ 2 = q0 := by
    dsimp [s0]
    exact Real.sq_sqrt (le_of_lt hq0pos)
  have hs1sq : s1 ^ 2 = q1 := by
    dsimp [s1]
    exact Real.sq_sqrt (le_of_lt hq1pos)
  let D : ℝ := s1 * s0 * (s1 + s0)
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hprod : (1 / Real.sqrt B) * (1 / Real.sqrt B) ≤ s1 * s0 := by
    exact mul_le_mul hroot1 hroot0 (by positivity) (by positivity)
  have hsum : 2 / Real.sqrt B ≤ s1 + s0 := by
    calc
      2 / Real.sqrt B = 1 / Real.sqrt B + 1 / Real.sqrt B := by ring
      _ ≤ s1 + s0 := add_le_add hroot1 hroot0
  have hprod3 :
      (1 / Real.sqrt B) * (1 / Real.sqrt B) * (2 / Real.sqrt B) ≤
        (s1 * s0) * (s1 + s0) := by
    exact mul_le_mul hprod hsum (by positivity) (by positivity)
  have hdenfull : 2 / (B * Real.sqrt B) ≤ D := by
    calc
      2 / (B * Real.sqrt B) =
          (1 / Real.sqrt B) * (1 / Real.sqrt B) * (2 / Real.sqrt B) := by
        field_simp [ne_of_gt hB, ne_of_gt hsB] <;>
          nlinarith [Real.sq_sqrt (le_of_lt hB)]
      _ ≤ (s1 * s0) * (s1 + s0) := hprod3
      _ = D := by rfl
  have hdenlow : 1 / (B * Real.sqrt B) ≤ D := by
    have hpos : 0 < 1 / (B * Real.sqrt B) := by positivity
    calc
      1 / (B * Real.sqrt B) ≤ 1 / (B * Real.sqrt B) + 1 / (B * Real.sqrt B) :=
        le_add_of_nonneg_right (le_of_lt hpos)
      _ = 2 / (B * Real.sqrt B) := by ring
      _ ≤ D := hdenfull
  have hrecip : 1 / D ≤ B * Real.sqrt B := by
    calc
      1 / D ≤ 1 / (1 / (B * Real.sqrt B)) :=
        one_div_le_one_div_of_le (by positivity) hdenlow
      _ = B * Real.sqrt B := by field_simp [ne_of_gt hB, ne_of_gt hsB]
  have hrecipdiff :
      |1 / s1 - 1 / s0| ≤ B * Real.sqrt B * |q1 - q0| := by
    have heq : 1 / s1 - 1 / s0 = (q0 - q1) / D := by
      dsimp [D]
      calc
        1 / s1 - 1 / s0 = (s0 - s1) / (s1 * s0) := by
          field_simp [ne_of_gt hs1, ne_of_gt hs0] <;> ring
        _ = ((s0 - s1) * (s1 + s0)) / (s1 * s0 * (s1 + s0)) := by
          field_simp [ne_of_gt hs1, ne_of_gt hs0,
            ne_of_gt (add_pos hs1 hs0)] <;> ring
        _ = (q0 - q1) / (s1 * s0 * (s1 + s0)) := by
          rw [show (s0 - s1) * (s1 + s0) = q0 - q1 by nlinarith [hs0sq, hs1sq]]
    rw [heq, abs_div, abs_of_pos hDpos, abs_sub_comm q0 q1]
    calc
      |q1 - q0| / D = |q1 - q0| * (1 / D) := by ring
      _ ≤ |q1 - q0| * (B * Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hrecip (abs_nonneg _)
      _ = B * Real.sqrt B * |q1 - q0| := by ring
  let A1 : ℝ := c / s1
  let A0 : ℝ := c / s0
  have hAdiff : |A1 - A0| ≤ c * (B ^ 2 * Real.sqrt B / k) := by
    have heq : A1 - A0 = c * (1 / s1 - 1 / s0) := by
      dsimp [A1, A0]
      ring
    rw [heq, abs_mul, abs_of_pos hc]
    calc
      c * |1 / s1 - 1 / s0| ≤ c * (B * Real.sqrt B * |q1 - q0|) :=
        mul_le_mul_of_nonneg_left hrecipdiff (le_of_lt hc)
      _ ≤ c * (B * Real.sqrt B * (B / k)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hqdiff (by positivity)
        · exact le_of_lt hc
      _ = c * (B ^ 2 * Real.sqrt B / k) := by ring
  have hinvA0 : |A0| ≤ c * Real.sqrt B := by
    have hA0eq : A0 = c * (1 / s0) := by
      dsimp [A0]
      ring
    rw [hA0eq, abs_mul, abs_of_pos hc, abs_of_pos (one_div_pos.mpr hs0)]
    exact mul_le_mul_of_nonneg_left hinv0 (le_of_lt hc)
  have hcos : |Real.cos φ1 - Real.cos (φ0 + γ)| ≤ B / k := by
    calc
      |Real.cos φ1 - Real.cos (φ0 + γ)| ≤ |φ1 - (φ0 + γ)| :=
        Real.abs_cos_sub_cos_le φ1 (φ0 + γ)
      _ = |φ1 - φ0 - γ| := by congr 1 <;> ring
      _ ≤ B / k := hφ
  have hdecomp :
      |A1 * Real.cos φ1 - A0 * Real.cos (φ0 + γ)| ≤
        |A1 - A0| + |A0| * |Real.cos φ1 - Real.cos (φ0 + γ)| := by
    have heq :
        A1 * Real.cos φ1 - A0 * Real.cos (φ0 + γ) =
          (A1 - A0) * Real.cos φ1 + A0 * (Real.cos φ1 - Real.cos (φ0 + γ)) := by ring
    rw [heq]
    calc
      |(A1 - A0) * Real.cos φ1 + A0 * (Real.cos φ1 - Real.cos (φ0 + γ))| ≤
          |A1 - A0| * |Real.cos φ1| +
            |A0| * |Real.cos φ1 - Real.cos (φ0 + γ)| := by
        simpa only [abs_mul] using abs_add_le
          ((A1 - A0) * Real.cos φ1) (A0 * (Real.cos φ1 - Real.cos (φ0 + γ)))
      _ ≤ |A1 - A0| * 1 + |A0| * |Real.cos φ1 - Real.cos (φ0 + γ)| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ1) (abs_nonneg _)
          · rfl
      _ = |A1 - A0| + |A0| * |Real.cos φ1 - Real.cos (φ0 + γ)| := by ring
  calc
    |Real.sqrt (2 / Real.pi) / Real.sqrt q1 * Real.cos φ1 -
        Real.sqrt (2 / Real.pi) / Real.sqrt q0 * Real.cos (φ0 + γ)| =
        |A1 * Real.cos φ1 - A0 * Real.cos (φ0 + γ)| := by
          simp [A1, A0, c, s1, s0]
    _ ≤ |A1 - A0| + |A0| * |Real.cos φ1 - Real.cos (φ0 + γ)| := hdecomp
    _ ≤ c * (B ^ 2 * Real.sqrt B / k) +
        c * Real.sqrt B * (B / k) := by
          apply add_le_add hAdiff
          exact mul_le_mul hinvA0 hcos (abs_nonneg _) (by positivity)
    _ = C / k := by
      dsimp [C]
      ring


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.Adjacent
