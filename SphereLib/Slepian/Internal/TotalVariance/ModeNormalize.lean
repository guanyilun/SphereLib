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

/-! The proof of `TotalVariance.ModeNormalize`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ModeNormalize

theorem main (l m : ℕ) (x y : ℝ) (hml : m ≤ l)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (hD : (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval 1 =
      ((l + m).factorial : ℝ) /
        (2 ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ))) :
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m *
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho x ^ m *
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval x /
          (2 ^ m * (m.factorial : ℝ)) /
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval 1 *
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval y) =
      2 * (SphereLib.Slepian.assocLegendreN l m x *
        SphereLib.Slepian.assocLegendreN l m y) /
          (2 * (l : ℝ) + 1) := by
  have hbase (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - z ^ 2 := by
    rcases hz with ⟨hzlo, hzhi⟩
    nlinarith
  have hrho (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho z ^ m =
        (1 - z ^ 2) ^ ((m : ℝ) / 2) := by
    rw [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hbase z hz))]
    congr 1
    push_cast
    ring
  have hfm : 0 < ((m.factorial : ℝ)) := by positivity
  have hfl : 0 < ((l - m).factorial : ℝ) := by positivity
  have hfu : 0 < ((l + m).factorial : ℝ) := by positivity
  have hqpos : 0 < 2 ^ m * (m.factorial : ℝ) := by positivity
  have hscale :
      1 / (2 ^ m * (m.factorial : ℝ)) /
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2D l m).eval 1 =
        ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) := by
    rw [hD]
    field_simp [ne_of_gt hqpos, ne_of_gt hfl, ne_of_gt hfu]
    <;> ring
  have hscale' :
      1 / (2 ^ m * (m.factorial : ℝ)) /
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 1 =
        ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) := by
    simpa only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2D,
      SphereLib.Slepian.Internal.TotalVariance.Defs.t2P] using hscale
  let q : ℝ := ((2 * (l : ℝ) + 1) / 2 *
    ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ))
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hroot : Real.sqrt q * Real.sqrt q = q := by
    calc
      Real.sqrt q * Real.sqrt q = (Real.sqrt q) ^ 2 := by ring
      _ = q := Real.sq_sqrt hq
  have hcoef :
      2 * (Real.sqrt q * Real.sqrt q) / (2 * (l : ℝ) + 1) =
        ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ) := by
    rw [hroot]
    dsimp [q]
    have hn : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
    have hu : ((l + m).factorial : ℝ) ≠ 0 := ne_of_gt hfu
    field_simp [hn, hu]
    <;> ring
  simp only [SphereLib.Slepian.assocLegendreN,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2D,
    SphereLib.Slepian.Internal.TotalVariance.Defs.t2P]
  rw [hrho x hx, hrho y hy]
  change (1 - y ^ 2) ^ ((m : ℝ) / 2) *
      ((1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x /
          (2 ^ m * (m.factorial : ℝ)) /
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 1 *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y) =
    2 * ((Real.sqrt q * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x) *
      (Real.sqrt q * (1 - y ^ 2) ^ ((m : ℝ) / 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y)) /
      (2 * (l : ℝ) + 1)
  calc
    _ = ((1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (1 - y ^ 2) ^ ((m : ℝ) / 2) *
        ((Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y)) *
          (1 / (2 ^ m * (m.factorial : ℝ)) /
            (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval 1) := by ring
    _ = ((1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (1 - y ^ 2) ^ ((m : ℝ) / 2) *
        ((Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y)) *
          (((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)) := by
      rw [hscale']
    _ = ((1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (1 - y ^ 2) ^ ((m : ℝ) / 2) *
        ((Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x *
          (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y)) *
          (2 * (Real.sqrt q * Real.sqrt q) / (2 * (l : ℝ) + 1)) := by
      rw [← hcoef]
    _ = 2 * ((Real.sqrt q * (1 - x ^ 2) ^ ((m : ℝ) / 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval x) *
      (Real.sqrt q * (1 - y ^ 2) ^ ((m : ℝ) / 2) *
        (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval y)) /
      (2 * (l : ℝ) + 1) := by ring


end SphereLib.Slepian.Internal.TotalVariance.ModeNormalize
