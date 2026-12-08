import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perimDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_localDefs

/-! definitions of blueprint C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lz -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs

/-- `f` in colatitude–longitude coordinates. -/
noncomputable def lzF (f : (Fin 3 → ℝ) → ℝ) (θ φ : ℝ) : ℝ := f (SphereLib.Slepian.toSphere θ φ)

/-- A box around `(π/2, π)` (the point `(-1, 0, 0)`) in which `f` increases in `φ` at rate at least `l/2`, its zeros
form the graph `φ = g θ` with `g` differentiable (implicit derivative), and the `η`-ball of `(-1, 0, 0)` lies inside. -/
def lzBox (f : (Fin 3 → ℝ) → ℝ) (l c η : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < c ∧ c < 1 / 2 ∧ 0 < η ∧
  (∀ θ φ : ℝ, θ ∈ Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c) → φ ∈ Set.Icc (Real.pi - c) (Real.pi + c) →
    l / 2 ≤ deriv (fun ψ => lzF f θ ψ) φ) ∧
  (∀ θ ∈ Set.Icc (Real.pi / 2 - c) (Real.pi / 2 + c), g θ ∈ Set.Ioo (Real.pi - c) (Real.pi + c) ∧ lzF f θ (g θ) = 0 ∧
    HasDerivAt g (-(deriv (fun t => lzF f t (g θ)) θ) / deriv (fun ψ => lzF f θ ψ) (g θ)) θ) ∧
  (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → (x - ![-1, 0, 0]) ⬝ᵥ (x - ![-1, 0, 0]) < η ^ 2 →
    ∃ θ φ : ℝ, θ ∈ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ∧ φ ∈ Set.Ioo (Real.pi - c) (Real.pi + c) ∧
      x = SphereLib.Slepian.toSphere θ φ) ∧
  (∀ θ φ : ℝ, θ ∈ Set.Icc 0 Real.pi → φ ∈ Set.Icc 0 (2 * Real.pi) →
    (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - ![-1, 0, 0]) < η ^ 2 →
    θ ∈ Set.Ioo (Real.pi / 2 - c) (Real.pi / 2 + c) ∧ φ ∈ Set.Ioo (Real.pi - c) (Real.pi + c))


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_perim_pr_local_lzDefs
