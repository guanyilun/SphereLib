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
import SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs

/-! The proof of `TotalVariance.CapSqueeze.Far`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Far

theorem main : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csDotCos → SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csFar := by
  intro _hcs
  have hdot : SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Defs.csDotCos :=
    SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.DotCos.main
  intro c hc r hr φ x hx
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 := hc.2.le
  have hr0 : 0 ≤ r := hr.1.le
  have hrhalf : r ≤ 1 / 2 := hr.2
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : x ≤ 1 := hx.2
  have hxrho0 : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    exact Real.sqrt_nonneg _
  have hxrho1 : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ≤ 1 := by
    unfold SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho
    apply (Real.sqrt_le_one).2
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - x)]
  have hcoslo : 1 - r ^ 2 / 2 ≤ Real.cos r := Real.one_sub_sq_div_two_le_cos
  have hcosup : Real.cos r ≤ 1 := Real.cos_le_one r
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hcos0 : 0 ≤ Real.cos r := by nlinarith
  have hsin0 : 0 ≤ Real.sin r :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [Real.two_le_pi])
  have hsinle : Real.sin r ≤ r := Real.sin_le hr0
  have hcosφ : -1 ≤ Real.cos φ := (abs_le.mp (Real.abs_cos_le_one φ)).1
  have hρsin0 : 0 ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r :=
    mul_nonneg hxrho0 hsin0
  have hρsinle : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r ≤ Real.sin r := by
    calc
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r ≤ 1 * Real.sin r :=
        mul_le_mul_of_nonneg_right hxrho1 hsin0
      _ = Real.sin r := one_mul _
  have hterm : -(Real.sin r) ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r * Real.cos φ := by
    calc
      -(Real.sin r) ≤ -(SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r) := by linarith
      _ ≤ SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r * Real.cos φ := by
        nlinarith [mul_le_mul_of_nonneg_left hcosφ hρsin0]
  have htworcos : 2 * r * (1 - r ^ 2 / 2) ≤ 2 * r * Real.cos r :=
    mul_le_mul_of_nonneg_left hcoslo (by positivity)
  have hcgap : c * (1 - Real.cos r) ≤ r ^ 2 / 2 := by
    have hgap0 : 0 ≤ 1 - Real.cos r := by linarith
    have hgaple : 1 - Real.cos r ≤ r ^ 2 / 2 := by linarith
    calc
      c * (1 - Real.cos r) ≤ 1 * (1 - Real.cos r) :=
        mul_le_mul_of_nonneg_right hc1 hgap0
      _ = 1 - Real.cos r := one_mul _
      _ ≤ r ^ 2 / 2 := hgaple
  have hmargin0 : 0 ≤ r * (1 - r / 2 - r ^ 2) := by
    apply mul_nonneg hr0
    nlinarith [hrhalf, hr2]
  have hbase : c ≤ (c + 2 * r) * Real.cos r - Real.sin r := by
    nlinarith [htworcos, hsinle, hcgap, hmargin0]
  have hxc : (c + 2 * r) * Real.cos r ≤ x * Real.cos r :=
    mul_le_mul_of_nonneg_right hx.1 hcos0
  have hdotval : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Dot x (Real.cos r) φ =
      x * Real.cos r + SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x * Real.sin r * Real.cos φ := by
    exact hdot x r φ hr0 (by linarith [Real.two_le_pi])
  rw [hdotval]
  linarith [hbase, hxc, hterm]


end SphereLib.Slepian.Internal.TotalVariance.CapSqueeze.Far
