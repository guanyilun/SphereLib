import Mathlib
import SphereLib.Slepian.CapBlocks

/-!
# Zones: the band between two polar caps

The zone `Θ₁ ≤ θ ≤ Θ₂` is the cap of radius `Θ₂` minus the cap of radius `Θ₁`.  Its concentration operator splits by
azimuthal order like the cap's, and block `m` is the Gram matrix of the same orthonormal functions on
`[cos Θ₂, cos Θ₁]`, which is the difference of the two cap blocks.
-/

namespace SphereLib.Slepian

/-- Block `m` of the zone `Θ₁ ≤ θ ≤ Θ₂` with band limit `L`. -/
noncomputable def zoneBlock (Θ₁ Θ₂ : ℝ) (L m : ℕ) : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ :=
  capBlock Θ₂ L m - capBlock Θ₁ L m

theorem zoneBlock_isHermitian (Θ₁ Θ₂ : ℝ) (L m : ℕ) : (zoneBlock Θ₁ Θ₂ L m).IsHermitian :=
  (capBlock_isHermitian Θ₂ L m).sub (capBlock_isHermitian Θ₁ L m)

/-- Eigenvalues of zone block `m` in the plunge region `(ε, 1 - ε)`. -/
noncomputable def zoneBlockPlunge (Θ₁ Θ₂ : ℝ) (L m : ℕ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => ε < (zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i ∧
    (zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i < 1 - ε)).card

/-- The plunge count of the zone: blocks `m = -L..L` (the blocks for `m` and `-m` are equal). -/
noncomputable def zonePlungeCount (Θ₁ Θ₂ : ℝ) (L : ℕ) (ε : ℝ) : ℕ :=
  zoneBlockPlunge Θ₁ Θ₂ L 0 ε + 2 * ∑ m ∈ Finset.Icc 1 L, zoneBlockPlunge Θ₁ Θ₂ L m ε

end SphereLib.Slepian
