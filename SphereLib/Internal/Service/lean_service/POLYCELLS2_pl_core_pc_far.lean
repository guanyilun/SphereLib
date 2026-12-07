import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.POLYCELLS2Defs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_strict
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_arc
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.POLYCELLS2Defs

/-! node POLYCELLS2_pl_core_pc_far assembled -/

namespace SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far

theorem fa_strict :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j → 0 < pgNrm n v j ⬝ᵥ v m := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_strict.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_strict.main <;> assumption)

theorem fa_arc :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_arc.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_arc.main <;> assumption)

theorem fa_assemble :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j m : Fin (n + 3)), m ≠ j → m ≠ finRotate (n + 3) j → 0 < pgNrm n v j ⬝ᵥ v m) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) := by first | exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_assemble.main | (apply SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far_fa_assemble.main <;> assumption)

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v →
    ∃ τ > 0, ∀ δ, 0 < δ → δ < τ → ∀ (i j : Fin (n + 3)) (s h : ℝ),
      j ≠ i → j ≠ (finRotate (n + 3)).symm i → j ≠ finRotate (n + 3) i →
      0 ≤ s → s ≤ pgLen n v i → |h| < δ →
      pgNrm n v i ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) <
        pgNrm n v j ⬝ᵥ (Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) :=
  fa_assemble fa_strict fa_arc


end SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_core_pc_far
