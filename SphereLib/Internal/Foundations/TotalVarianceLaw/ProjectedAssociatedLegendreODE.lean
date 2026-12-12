import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.CapLaw.SphericalLegendreODE
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_project_ode of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.ProjectedAssociatedLegendreODE

theorem main : ∀ (l m : ℕ) (x : ℝ) (q : Polynomial ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
          2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
          deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
          -t2Eig l 0 * (t2P l).eval (t2Dot x y φ)) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m = t2Rho y ^ m * q.eval y) →
      t2Op m q + Polynomial.C (t2Eig l m) * q = 0 :=
  SphereLib.Internal.CapLaw.SphericalLegendreODE.main


end SphereLib.Internal.Foundations.TotalVarianceLaw.ProjectedAssociatedLegendreODE
