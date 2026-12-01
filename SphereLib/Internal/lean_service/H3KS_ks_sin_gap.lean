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
import SphereLib.Internal.lean_service.T3Defs
import SphereLib.Internal.lean_service.H3CRDefs
import SphereLib.Internal.lean_service.H3KSDefs

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T3Defs
open SphereLib.Internal.lean_service.H3CRDefs
open SphereLib.Internal.lean_service.H3KSDefs

/-! leaf H3KS_ks_sin_gap of blueprint H3KS -/

namespace SphereLib.Internal.lean_service.H3KS_ks_sin_gap

theorem main : SphereLib.Internal.lean_service.H3KSDefs.ksSinGap := by
  intro L m t hsin hratio
  let k : ℝ := SphereLib.Internal.lean_service.T3Defs.t3k L
  let μ : ℝ := (m : ℝ) / k
  let s : ℝ := Real.sin t
  let A : ℝ := 1 - μ ^ 2
  let B : ℝ := s ^ 2 - μ ^ 2
  let σ : ℝ := Real.sqrt A
  let x : ℝ := Real.cos t / σ
  have hk : 0 < k := by
    dsimp [k, SphereLib.Internal.lean_service.T3Defs.t3k]
    positivity
  have hμ0 : 0 ≤ μ := by
    dsimp [μ]
    exact div_nonneg (Nat.cast_nonneg m) (le_of_lt hk)
  have hs : 0 < s := by
    simpa [s] using hsin
  have hμs : μ < s := by
    simpa [μ, s, k] using hratio
  have hμ1 : μ < 1 := lt_of_lt_of_le hμs (Real.sin_le_one t)
  have hA : 0 < A := by
    dsimp [A]
    nlinarith [mul_pos (sub_pos.mpr hμ1) (by positivity : 0 < 1 + μ)]
  have hB : 0 < B := by
    dsimp [B]
    nlinarith [mul_pos (sub_pos.mpr hμs) (by positivity : 0 < s + μ)]
  have hσ : 0 < σ := by
    dsimp [σ]
    exact Real.sqrt_pos.2 hA
  have hσ2 : σ ^ 2 = A := by
    dsimp [σ]
    exact Real.sq_sqrt (le_of_lt hA)
  have hnum : σ ^ 2 - Real.cos t ^ 2 = B := by
    rw [hσ2]
    dsimp [A, B, s]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hradid : 1 - x ^ 2 = B / A := by
    calc
      1 - x ^ 2 = (σ ^ 2 - Real.cos t ^ 2) / σ ^ 2 := by
        dsimp [x]
        field_simp [ne_of_gt hσ]
        <;> ring
      _ = B / A := by rw [hnum, hσ2]
  have hrad : 0 ≤ 1 - x ^ 2 := by
    rw [hradid]
    exact div_nonneg (le_of_lt hB) (le_of_lt hA)
  have hleft : σ * Real.sqrt (1 - x ^ 2) = Real.sqrt B := by
    calc
      σ * Real.sqrt (1 - x ^ 2) = Real.sqrt A * Real.sqrt (1 - x ^ 2) := by rfl
      _ = Real.sqrt (A * (1 - x ^ 2)) := by
        rw [← Real.sqrt_mul (le_of_lt hA) (1 - x ^ 2)]
      _ = Real.sqrt B := by
        rw [hradid]
        congr 1
        field_simp [ne_of_gt hA]
  have hqradid : 1 - (μ / s) ^ 2 = B / s ^ 2 := by
    dsimp [B]
    field_simp [ne_of_gt hs]
    <;> ring
  have hq : SphereLib.Internal.lean_service.T3Defs.t3q L m t = Real.sqrt (B / s ^ 2) := by
    unfold SphereLib.Internal.lean_service.T3Defs.t3q
    rw [show (m : ℝ) / (SphereLib.Internal.lean_service.T3Defs.t3k L * Real.sin t) = μ / s by
      dsimp [μ, s, k]
      field_simp [ne_of_gt hk, ne_of_gt hs]
      <;> ring]
    rw [hqradid]
  have hrhs : Real.sqrt (B / s ^ 2) * s = Real.sqrt B := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hradq : 0 ≤ B / s ^ 2 := div_nonneg (le_of_lt hB) (le_of_lt hs2)
    have hmul : (B / s ^ 2) * s ^ 2 = B := by
      field_simp [ne_of_gt hs]
    calc
      Real.sqrt (B / s ^ 2) * s = Real.sqrt (B / s ^ 2) * Real.sqrt (s ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos hs]
      _ = Real.sqrt ((B / s ^ 2) * s ^ 2) := by
        rw [← Real.sqrt_mul hradq (s ^ 2)]
      _ = Real.sqrt B := by rw [hmul]
  have hSigma : Real.sqrt (1 - ((m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k L) ^ 2) = σ := by
    rfl
  have hgap : SphereLib.Internal.lean_service.T3Defs.t3gap L m t =
      Real.arccos (Real.cos t / σ) := by
    rfl
  have hsinGap : Real.sin (SphereLib.Internal.lean_service.T3Defs.t3gap L m t) =
      Real.sqrt (1 - x ^ 2) := by
    rw [hgap, Real.sin_arccos]
  calc
    Real.sqrt (1 - ((m : ℝ) / SphereLib.Internal.lean_service.T3Defs.t3k L) ^ 2) *
        Real.sin (SphereLib.Internal.lean_service.T3Defs.t3gap L m t) =
        σ * Real.sin (SphereLib.Internal.lean_service.T3Defs.t3gap L m t) := by rw [hSigma]
    _ = σ * Real.sqrt (1 - x ^ 2) := by rw [hsinGap]
    _ = Real.sqrt B := hleft
    _ = Real.sqrt (B / s ^ 2) * s := hrhs.symm
    _ = SphereLib.Internal.lean_service.T3Defs.t3q L m t * Real.sin t := by
      rw [hq]


end SphereLib.Internal.lean_service.H3KS_ks_sin_gap
