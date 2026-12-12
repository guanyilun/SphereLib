import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.ComplementCellCondition
open Matrix

/-! definitions of blueprint CAPCELLS -/

namespace SphereLib.Internal.Region.CapBoundaryCellCondition.Defs

/-! CAPCELLS_whole: a cap `Ω = {p | cos Θ ≤ cos p.1}` satisfies the cell hypothesis
`SphereLib.Slepian.cellCondition Ω (2π sin Θ) |cot Θ| τ C`.
Construction at scale `0 < δ < τ`: `m = ⌊2π sin Θ / δ⌋` slivers of arclength `δ`
along the boundary circle `θ = Θ`, namely CAPSLIVER's cells with centres
`phiOf i = (2i+1) w`, `w = δ / (2 sin Θ)`, plus one exceptional cell holding the
leftover arc `[2 w m, 2π]`.  Mask errors come from CAPSLIVER (constant 80);
the discarded-pair bound is the HEMICELLS seam-cover argument with seam grid
`cutOf i = 2 w i` and an extra seam at `2π` for the wrap of the circle. -/

/-- longitudinal half width of a sliver -/
noncomputable def wOf (Θ δ : ℝ) : ℝ := δ / (2 * Real.sin Θ)

/-- number of slivers -/
noncomputable def mOf (Θ δ : ℝ) : ℕ := Nat.floor (2 * Real.pi * Real.sin Θ / δ)

/-- centre of sliver i -/
noncomputable def phiOf (Θ δ : ℝ) (i : ℕ) : ℝ := (2 * (i : ℝ) + 1) * wOf Θ δ

/-- i-th seam (left edge of sliver i) -/
noncomputable def cutOf (Θ δ : ℝ) (i : ℕ) : ℝ := 2 * wOf Θ δ * (i : ℝ)

/-- all seams: the `m + 1` grid points plus the wrap point `2π` -/
noncomputable def seamOf (Θ δ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ mOf Θ δ then cutOf Θ δ j else 2 * Real.pi

/-- the i-th sliver: CAPSLIVER's cell with centre `phiOf` -/
noncomputable def cellOf (Θ δ : ℝ) (i : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1 - Θ| < δ ∧ ∃ k : ℤ, |p.2 - phiOf Θ δ i - 2 * Real.pi * k| < wOf Θ δ}

/-- the leftover arc, closed interval from cut point m to 2π -/
noncomputable def excOf (Θ δ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1 - Θ| < δ ∧ 2 * wOf Θ δ * (mOf Θ δ : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * Real.pi}

/-- the set of first points that can take part in a discarded crossing pair at distance `u` -/
noncomputable def coverOf (Θ δ u : ℝ) : Set (ℝ × ℝ) :=
  if δ ≤ u then Set.Icc (Θ - u) Θ ×ˢ Set.Icc 0 (2 * Real.pi)
  else ⋃ j : Fin (mOf Θ δ + 2),
    Set.Icc (Θ - u) Θ ×ˢ Set.Icc (seamOf Θ δ j.val - 16 * u / Real.sin Θ)
      (seamOf Θ δ j.val + 16 * u / Real.sin Θ)

/-- the discarded-pair integrand (the `ccInt` of COMPCELLS) -/
noncomputable def discOf (Θ δ : ℝ) (g : ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  SphereLib.Internal.Crossing.ComplementCellCondition.ccInt
    {p : ℝ × ℝ | Real.cos Θ ≤ Real.cos p.1}
    (fun i : Fin (mOf Θ δ) => cellOf Θ δ i.val) (fun _ : Fin 1 => excOf Θ δ) g p.1 p.2 q.1 q.2

/-- the truncated integrand used for the radial estimate -/
noncomputable def maskOf (Θ δ : ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  (coverOf Θ δ u).indicator (fun _ => g u) p

/-- spherical distance of two coordinate pairs -/
noncomputable abbrev distOf (p q : ℝ × ℝ) : ℝ :=
  SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2

/-- wrapped distance on the circle -/
noncomputable def circOf (x y : ℝ) : ℝ := min |x - y| (2 * Real.pi - |x - y|)



end SphereLib.Internal.Region.CapBoundaryCellCondition.Defs
