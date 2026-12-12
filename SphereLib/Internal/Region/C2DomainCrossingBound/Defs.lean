import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
open Matrix

/-! definitions of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-- The surface gradient length of `u` at a point `x` of the unit sphere: `√(|∇u|² − (∇u · x)²)`. -/
noncomputable def c2Sgrad (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i, (fderiv ℝ u x (Pi.single i 1)) ^ 2 - (fderiv ℝ u x x) ^ 2)

/-- `∫∫ g(d(x, y)) |h x − h y| dA dA` over pairs of points of the sphere, in coordinates. -/
noncomputable def c2Pair (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * |h (θ, φ) - h (θ', φ')| * Real.sin θ * Real.sin θ'

/-- The smoothed indicator `S(f/ε + 1/2)` of `{f ≥ 0}`. -/
noncomputable def c2Smooth (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (f x / ε + 1 / 2)

/-- The area integral `A(u) = ∫∫ c2Sgrad u (toSphere θ φ) sin θ dθ dφ` (the RHS factor of the
item statement, written as one term). -/
noncomputable def c2pA (u : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
    c2Sgrad u (SphereLib.Slepian.toSphere θ φ) *
      Real.sin θ

/-- `K(u, s)`: the `(x, a)`-average of `|grad u(gamma(s)) . gamma'(s)|` along great circles, in
the POLARANY polar coordinates about `x = toSphere θ φ` (tangent frame `e1, e2` of POLARANY). -/
noncomputable def c2pK (u : (Fin 3 → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
    |fderiv ℝ u
        (Real.cos s • SphereLib.Slepian.toSphere θ φ +
          Real.sin s • (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
                -Real.sin θ]
            + Real.sin a • ![-Real.sin φ, Real.cos φ, 0]))
        (-Real.sin s • SphereLib.Slepian.toSphere θ φ +
          Real.cos s • (Real.cos a • ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ,
                -Real.sin θ]
            + Real.sin a • ![-Real.sin φ, Real.cos φ, 0]))| * Real.sin θ

/-- The POLARANY tangent frame at `toSphere θ φ`: first vector. -/
noncomputable def c2pE1 (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- The POLARANY tangent frame at `toSphere θ φ`: second vector. -/
noncomputable def c2pE2 (_θ φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ, Real.cos φ, 0]

/-- The unit tangent vector at angle `a` in that frame. -/
noncomputable def c2pW (θ φ a : ℝ) : Fin 3 → ℝ :=
  Real.cos a • c2pE1 θ φ + Real.sin a • c2pE2 θ φ

/-- The flow kernel `H_s(y, z) = |∇u(cos s y + sin s z) · (−sin s y + cos s z)|`. -/
noncomputable def c2pH (u : (Fin 3 → ℝ) → ℝ) (s : ℝ) (y z : Fin 3 → ℝ) : ℝ :=
  |fderiv ℝ u (Real.cos s • y + Real.sin s • z) (-Real.sin s • y + Real.cos s • z)|

/-- The orthonormal frame with columns `c2pW θ φ a`, `c2pW θ φ (a + π/2)` and `toSphere θ φ`; in Euler angles it is
`R_z(φ) R_y(θ) R_z(a)`. -/
noncomputable def c2fR (θ φ a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (![c2pW θ φ a, c2pW θ φ (a + Real.pi / 2), SphereLib.Slepian.toSphere θ φ] j) i

/-- The integral of `F` over rotation matrices in Euler-angle coordinates, weight `sin θ`. -/
noncomputable def c2fI (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F (c2fR θ φ a) * Real.sin θ


end SphereLib.Internal.Region.C2DomainCrossingBound.Defs
