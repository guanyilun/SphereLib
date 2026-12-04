import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Internal.Service.lean_service.T2Defs
import SphereLib.Internal.Service.lean_service.PODEDefs
import SphereLib.Internal.Service.lean_service.PODE_po_smooth
import SphereLib.Internal.Service.lean_service.PODE_po_deriv_under
import SphereLib.Internal.Service.lean_service.PODE_po_phi_ibp
import SphereLib.Internal.Service.lean_service.PODE_po_rho_pow
import SphereLib.Internal.Service.lean_service.PODE_po_poly_zero
import SphereLib.Internal.Service.lean_service.PODE_po_project
import SphereLib.Internal.Service.lean_service.PODE_po_substitute
open SphereLib.Internal.Service.lean_service.T2Defs
open SphereLib.Internal.Service.lean_service.PODEDefs

/-! node PODE assembled -/

namespace SphereLib.Internal.Service.lean_service.PODE

theorem po_smooth : poSmooth := SphereLib.Internal.Service.lean_service.PODE_po_smooth.main

theorem po_deriv_under : poDerivUnder := SphereLib.Internal.Service.lean_service.PODE_po_deriv_under.main

theorem po_phi_ibp : poPhiIbp := SphereLib.Internal.Service.lean_service.PODE_po_phi_ibp.main

theorem po_rho_pow : poRhoPow := SphereLib.Internal.Service.lean_service.PODE_po_rho_pow.main

theorem po_poly_zero : poPolyZero := SphereLib.Internal.Service.lean_service.PODE_po_poly_zero.main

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
          -t2Eig l 0 * t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m := SphereLib.Internal.Service.lean_service.PODE_po_project.main

theorem po_substitute : poRhoPow →
    ∀ (l m : ℕ) (c : ℝ → ℝ) (q : Polynomial ℝ),
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, c y = t2Rho y ^ m * q.eval y) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        (1 - y^2) * deriv (deriv c) y - 2 * y * deriv c y - (m : ℝ) ^ 2 * c y / (1 - y^2) =
          -t2Eig l 0 * c y) →
      ∀ y ∈ Set.Ioo (-1 : ℝ) 1, (t2Op m q + Polynomial.C (t2Eig l m) * q).eval y = 0 := SphereLib.Internal.Service.lean_service.PODE_po_substitute.main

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


end SphereLib.Internal.Service.lean_service.PODE
