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
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.Smooth`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Smooth

theorem main : poSmooth := by
  intro l x hx
  have hrho : ContDiffOn ℝ 2 t2Rho (Set.Ioo (-1 : ℝ) 1) := by
    apply (isOpen_Ioo : IsOpen (Set.Ioo (-1 : ℝ) 1)).contDiffOn_iff.mpr
    intro y hy
    unfold t2Rho
    have hyminus : 0 < 1 - y := by linarith [hy.2]
    have hyplus : 0 < 1 + y := by linarith [hy.1]
    have hargpos : 0 < 1 - y ^ 2 := by
      nlinarith [mul_pos hyminus hyplus]
    have harg : ContDiffAt ℝ 2 (fun z : ℝ => 1 - z ^ 2) y := by fun_prop
    exact (Real.contDiffAt_sqrt (ne_of_gt hargpos)).comp y harg
  have hrhoCoord : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => t2Rho z.1)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    exact hrho.comp contDiffOn_fst (by
      intro z hz
      exact hz.1)
  have hcosCoord : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => Real.cos z.2)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    exact Real.contDiff_cos.fun_comp_contDiffOn contDiffOn_snd
  have hdot : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => t2Dot x z.1 z.2)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    change ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => x * z.1 + t2Rho x * t2Rho z.1 * Real.cos z.2)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ)
    exact (contDiffOn_const.mul contDiffOn_fst).add
      ((contDiffOn_const.mul hrhoCoord).mul hcosCoord)
  have heval : ContDiff ℝ 2 (fun u : ℝ => (t2P l).eval u) := by
    change ContDiff ℝ 2 (fun u : ℝ => (t2P l).aeval u)
    exact Polynomial.contDiff_aeval (t2P l) 2
  have hresult : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => (t2P l).eval (t2Dot x z.1 z.2))
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
    simpa only [Function.comp_apply] using heval.fun_comp_contDiffOn hdot
  exact hresult

end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Smooth
