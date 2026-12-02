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
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Smooth
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PhiIbp
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.RhoPow
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PolyZero
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Project
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Substitute

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! `TotalVariance.ProjectOde`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde

theorem po_smooth : poSmooth := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Smooth.main

theorem po_deriv_under : poDerivUnder := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder.main

theorem po_phi_ibp : poPhiIbp := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PhiIbp.main

theorem po_rho_pow : poRhoPow := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.RhoPow.main

theorem po_poly_zero : poPolyZero := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.PolyZero.main

theorem po_project : poSmooth → poDerivUnder → poPhiIbp →
    ∀ (l m : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
          2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
          deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
          -t2Eig l 0 * (t2P l).eval (t2Dot x y φ)) →
      ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        (1 - y^2) * deriv (deriv (fun y => t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m)) y -
          2 * y * deriv (fun y => t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m) y -
          (m : ℝ) ^ 2 * t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m / (1 - y^2) =
          -t2Eig l 0 * t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Project.main

theorem po_substitute : poRhoPow →
    ∀ (l m : ℕ) (c : ℝ → ℝ) (q : Polynomial ℝ),
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, c y = t2Rho y ^ m * q.eval y) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        (1 - y^2) * deriv (deriv c) y - 2 * y * deriv c y - (m : ℝ) ^ 2 * c y / (1 - y^2) =
          -t2Eig l 0 * c y) →
      ∀ y ∈ Set.Ioo (-1 : ℝ) 1, (t2Op m q + Polynomial.C (t2Eig l m) * q).eval y = 0 := SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Substitute.main

theorem main : ∀ (l m : ℕ) (x : ℝ) (q : Polynomial ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
          2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
          deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
          -t2Eig l 0 * (t2P l).eval (t2Dot x y φ)) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m = t2Rho y ^ m * q.eval y) →
      t2Op m q + Polynomial.C (t2Eig l m) * q = 0 := by
  intro l m x q hx hpde hcoef
  exact po_poly_zero _ (po_substitute po_rho_pow l m
    (fun y => t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m) q hcoef
    (po_project po_smooth po_deriv_under po_phi_ibp l m x hx hpde))


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde
