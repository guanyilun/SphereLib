import Mathlib
import SphereLib.Internal.Service.lean_service.SHELLLAW3
import SphereLib.Internal.Service.lean_service.SHELLTRANS3
import SphereLib.Internal.Service.lean_service.POLYLAW2
import SphereLib.Internal.Service.lean_service.SEPCAPSLAW
import SphereLib.Internal.Service.lean_service.CAPHOLESLAW
import SphereLib.Internal.Service.lean_service.PGLAW
import SphereLib.Internal.Service.lean_service.C2LAW2

/-!
# The plunge law for regions on the sphere

The spherical concentration matrix `regionGram Ω L` is the Gram matrix of the spherical
harmonics of degrees at most `L`, integrated over the region `Ω`. For a fixed
`0 < ε < 1/2`, the plunge count is the number of eigenvalues in the open interval
`(ε, 1-ε)`, counted with multiplicity. The law says that the count divided by `L log L`
tends to `(P/π³) log((1-ε)/ε)`, where `P` is the perimeter parameter.

Two geometric hypotheses enter the general law. The **crossing bound** controls the area
of ordered inside–outside pairs tested by a bounded nonnegative function of their spherical
distance. The **cell condition** says that at each sufficiently small scale `δ`, about `P/δ`
regular cells look, on both sides of the boundary, like rotated copies of a single equatorial
cell. Only a bounded number of small exceptional cells are allowed, and the weighted mass of
crossing pairs not kept together in a cell is controlled. The moment transfer theorem compares
the region with a hemisphere, scaling by the ratio `P/(2π)`; the plunge law then counts from
these moments.

The concrete laws below cover convex geodesic polygons with strictly turning vertices in an
open hemisphere, single caps, finite nonempty unions of positively separated caps, caps
with positively separated holes strictly inside, simple (possibly non-convex) geodesic
polygons, and regions `{f ≥ 0}` cut out by a `C²` function whose zero set is crossed
transversally. In the last case `P` is the length of the boundary curve, given as the limit
of the smoothed coarea integral of the tangential gradient of `f` over its zero set.
-/

open Matrix

namespace SphereLib.Slepian

/-- For a measurable region satisfying the crossing bound and the cell condition, the
plunge count divided by `L log L` tends to `(P/π³) log((1-ε)/ε)`. -/
theorem regionPlunge_law :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      crossingBound Ω P → cellCondition Ω P κ τ C →
      ∀ hH : ∀ L : ℕ, (regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.SHELLLAW3.main

/-- Under the same geometric hypotheses, each positive-order moment of `G - G²`
agrees with the hemisphere's moment times `P/(2π)`, up to an error of order `o(L log L)`. -/
theorem regionMoment_transfer :
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      crossingBound Ω P → cellCondition Ω P κ τ C → ∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto
        (fun L : ℕ => (regionMoment Ω L n -
          P / (2 * Real.pi) * regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n) / (L * Real.log L))
        Filter.atTop (nhds 0) :=
  SphereLib.Internal.Service.lean_service.SHELLTRANS3.main

/-- For a convex spherical polygon with distinct, strictly turning vertices in an open
hemisphere, the plunge law uses the sum of the geodesic edge lengths. -/
theorem convexPolygonPlunge_law :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
      let next := finRotate (n + 3)
      (∀ i j, 0 ≤ Matrix.det ![v i, v (next i), v j]) →
      (∀ i, 0 < Matrix.det ![v i, v (next i), v (next (next i))]) →
      (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
      let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (next i), toSphere p.1 p.2]}
      let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (next i))
      ∀ hH : ∀ L : ℕ, (regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.POLYLAW2.main

/-- For a nonempty finite union of caps with positive pairwise gaps, each cap contributes
its boundary length `2π sin Θ` to the perimeter in the plunge law. -/
theorem separatedCapsPlunge_law :
    ∀ (k : ℕ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ), 0 < k → (∀ i, c i ⬝ᵥ c i = 1) →
      (∀ i, 0 < Θ i ∧ Θ i < Real.pi) →
      (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
      let Ω : Set (ℝ × ℝ) := {p | ∃ i, Real.cos (Θ i) ≤ toSphere p.1 p.2 ⬝ᵥ c i}
      let P : ℝ := ∑ i, 2 * Real.pi * Real.sin (Θ i)
      ∀ hH : ∀ L : ℕ, (regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.SEPCAPSLAW.main

/-- For a cap with strictly interior, positively separated cap holes, the perimeter in
the plunge law is the outer circle length plus all the hole circle lengths. -/
theorem capWithHolesPlunge_law :
    ∀ (k : ℕ) (c₀ : Fin 3 → ℝ) (Θ₀ : ℝ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ),
      c₀ ⬝ᵥ c₀ = 1 → (∀ i, c i ⬝ᵥ c i = 1) →
      0 < Θ₀ → Θ₀ < Real.pi → (∀ i, 0 < Θ i) →
      (∀ i, Real.arccos (c₀ ⬝ᵥ c i) + Θ i < Θ₀) →
      (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
      let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ₀ ≤ toSphere p.1 p.2 ⬝ᵥ c₀ ∧
        ∀ i, toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)}
      let P : ℝ := 2 * Real.pi * Real.sin Θ₀ + ∑ i, 2 * Real.pi * Real.sin (Θ i)
      ∀ hH : ∀ L : ℕ, (regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.CAPHOLESLAW.main

/-- A single cap of angular radius `Θ` about any unit vector has the plunge law with
perimeter `2π sin Θ`. -/
theorem singleCapPlunge_law :
    ∀ (c : Fin 3 → ℝ) (Θ : ℝ), c ⬝ᵥ c = 1 → 0 < Θ → Θ < Real.pi →
      let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ ≤ toSphere p.1 p.2 ⬝ᵥ c}
      let P : ℝ := 2 * Real.pi * Real.sin Θ
      ∀ hH : ∀ L : ℕ, (regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro c Θ hc hΘ hΘπ
  simpa using separatedCapsPlunge_law 1 (fun _ => c) (fun _ => Θ) (by decide)
    (fun _ => hc) (fun _ => ⟨hΘ, hΘπ⟩) (fun i j hij => (hij (Subsingleton.elim i j)).elim)

/-- For a simple geodesic polygon, possibly non-convex, the plunge law uses the sum of the
geodesic edge lengths. The edges are the cones over consecutive vertices; non-adjacent
edges meet only at the origin and adjacent edges only along their shared vertex. The region
is the set of points whose great-circle path toward a marker `q` (off every edge's plane)
crosses an odd number of edges, so it is the polygon's inside or its outside; the two have
the same plunge count. -/
theorem simplePolygonPlunge_law :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ),
  let nx : Fin (n + 3) → Fin (n + 3) := finRotate (n + 3)
  let cone : Fin (n + 3) → Set (Fin 3 → ℝ) := fun i => {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v i + t • v (nx i)}
  (∀ i, v i ⬝ᵥ v i = 1) → (∀ i, -1 < v i ⬝ᵥ v (nx i) ∧ v i ⬝ᵥ v (nx i) < 1) →
  (∀ i j, i ≠ j → j ≠ nx i → i ≠ nx j → cone i ∩ cone j = {0}) →
  (∀ i, cone i ∩ cone (nx i) = {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • v (nx i)}) →
  (∀ i, Matrix.det ![q, v i, v (nx i)] ≠ 0) →
  let crosses : (Fin 3 → ℝ) → Fin (n + 3) → Prop := fun x i =>
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ x = a • (-q) + b • v i + c • v (nx i)
  let Ω : Set (ℝ × ℝ) := {p | Odd (Nat.card {i // crosses (SphereLib.Slepian.toSphere p.1 p.2) i})}
  let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (nx i))
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.PGLAW.main

/-- For a region `{f ≥ 0}` with `f` of class `C²`, first and second derivatives bounded on
the sphere and a tangential derivative at least `l > 0` on the zero set, the plunge law
uses the boundary length `P`, given as the limit of the smoothed coarea integral. -/
theorem c2DomainPlunge_law :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l → 0 < P →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
    |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 → ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
  let sg : (Fin 3 → ℝ) → ℝ := fun x =>
    Real.sqrt (∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2 - (fderiv ℝ f x x) ^ 2)
  Filter.Tendsto
    (fun ε : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      deriv Real.smoothTransition (f (SphereLib.Slepian.toSphere θ φ) / ε + 1 / 2) / ε *
        sg (SphereLib.Slepian.toSphere θ φ) * Real.sin θ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds P) →
  let Ω : Set (ℝ × ℝ) := {p | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}
  ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
      (L * Real.log L))
    Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) :=
  SphereLib.Internal.Service.lean_service.C2LAW2.main

end SphereLib.Slepian
