import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.SphericalLegendreODE.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.CapLaw.SphericalLegendreODE.Defs

/-! leaf PODE_po_smooth of blueprint PODE -/

namespace SphereLib.Internal.CapLaw.SphericalLegendreODE.ProjectedFunctionSmoothness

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

end SphereLib.Internal.CapLaw.SphericalLegendreODE.ProjectedFunctionSmoothness
