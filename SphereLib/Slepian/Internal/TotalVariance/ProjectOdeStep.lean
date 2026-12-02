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
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.ProjectOdeStep`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOdeStep

theorem main : ∀ (l m : ℕ) (x : ℝ) (q : Polynomial ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
          2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
          deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
          -t2Eig l 0 * (t2P l).eval (t2Dot x y φ)) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m = t2Rho y ^ m * q.eval y) →
      t2Op m q + Polynomial.C (t2Eig l m) * q = 0 :=
  SphereLib.Slepian.Internal.TotalVariance.ProjectOde.main


end SphereLib.Slepian.Internal.TotalVariance.ProjectOdeStep
