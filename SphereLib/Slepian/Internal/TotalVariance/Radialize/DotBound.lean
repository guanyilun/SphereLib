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
import SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs

/-! The proof of `TotalVariance.Radialize.DotBound`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Radialize.DotBound

-- RADZ_radz_dot_bound : |t2Dot x y φ| ≤ 1 for x, y in [-1, 1]
-- Strategy: |x y + ρ(x) ρ(y) cos φ| ≤ |x| |y| + ρ(x) ρ(y) with ρ(z) = sqrt(1 - z^2),
-- and |x| |y| + ρ(x) ρ(y) ≤ 1 by Cauchy-Schwarz on (|x|, ρ(x)), (|y|, ρ(y)) of norm 1.

lemma radz_cauchy (a b r s : ℝ) (hr2 : r ^ 2 = 1 - a ^ 2) (hs2 : s ^ 2 = 1 - b ^ 2) :
    a * b + r * s ≤ 1 := by
  have h1 : a ^ 2 * s ^ 2 = a ^ 2 * (1 - b ^ 2) := by rw [hs2]
  have h2 : b ^ 2 * r ^ 2 = b ^ 2 * (1 - a ^ 2) := by rw [hr2]
  have h3 : r ^ 2 * s ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by rw [hr2, hs2]
  have h4 : (a * b + r * s) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (a * s - b * r), h1, h2, h3]
  have h5 : (a * b + r * s) ^ 2 ≤ 1 ^ 2 := by simpa using h4
  exact le_of_sq_le_sq h5 (by norm_num)

lemma radz_rho_sq (x : ℝ) (hx : |x| ≤ 1) :
    (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x) ^ 2 = 1 - x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  show Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2
  exact Real.sq_sqrt (by linarith)

lemma radz_rho_nonneg (x : ℝ) :
    0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x := by
  show 0 ≤ Real.sqrt (1 - x ^ 2)
  exact Real.sqrt_nonneg _

theorem main : SphereLib.Slepian.Internal.TotalVariance.Radialize.Defs.radzDotBound := by
  intro x y φ hx hy
  have hx1 : -1 ≤ x := hx.1
  have hx2 : x ≤ 1 := hx.2
  have hy1 : -1 ≤ y := hy.1
  have hy2 : y ≤ 1 := hy.2
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
  have hyabs : |y| ≤ 1 := abs_le.mpr ⟨hy1, hy2⟩
  have hxr : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x := radz_rho_nonneg x
  have hyr : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := radz_rho_nonneg y
  have hxsq : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x) ^ 2 = 1 - x ^ 2 :=
    radz_rho_sq x hxabs
  have hysq : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 = 1 - y ^ 2 :=
    radz_rho_sq y hyabs
  have hxsq' : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x) ^ 2 = 1 - |x| ^ 2 := by
    rw [sq_abs]
    exact hxsq
  have hysq' : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) ^ 2 = 1 - |y| ^ 2 := by
    rw [sq_abs]
    exact hysq
  have hbound : |x| * |y| + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ≤ 1 :=
    radz_cauchy |x| |y| (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x)
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y) hxsq' hysq'
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hcross : |SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y * Real.cos φ| ≤
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y := by
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg hxr, abs_of_nonneg hyr]
    refine le_trans (mul_le_mul_of_nonneg_left hcos (mul_nonneg hxr hyr)) ?_
    rw [mul_one]
  have htri : |x * y + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y * Real.cos φ| ≤
      |x * y| + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y :=
    le_trans (abs_add_le (x * y) (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y * Real.cos φ))
      (add_le_add le_rfl hcross)
  have hfin : |x * y + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y * Real.cos φ| ≤ 1 := by
    refine le_trans htri ?_
    rw [abs_mul]
    exact hbound
  show |x * y + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x *
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y * Real.cos φ| ≤ 1
  exact hfin


end SphereLib.Slepian.Internal.TotalVariance.Radialize.DotBound
