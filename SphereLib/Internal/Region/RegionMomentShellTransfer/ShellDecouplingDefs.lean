import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! definitions of blueprint SHELLTRANS3_st_decouple -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs

/-! Shell-pair quantities for the n = 1 decoupling (taken from the second MiMo pass on sd_one). -/

/-- The share of shell `j` in block `a`: the difference of two consecutive ramps. -/
noncomputable def tOf (L a j : ℕ) : ℝ := stH L a j - stH L (a + 1) j

/-- The cross-block weight of the shell pair `(j, k)`: `1 − Σ_a t_a(j) t_a(k)`. -/
noncomputable def Ff (L j k : ℕ) : ℝ :=
  1 - ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k

/-- The degree multiplier of shell `j`. -/
noncomputable def dmW (L j : ℕ) :
    Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
  SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j)

/-- The crossing coupling of shells `j` and `k`: `tr(W_j G(Ωᶜ) W_k G(Ω))`. -/
noncomputable def kap (Ω : Set (ℝ × ℝ)) (L j k : ℕ) : ℝ :=
  (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
    SphereLib.Slepian.regionGram Ω L).trace.re

/-- The top shells, where `2^j > (L+1)/4` (at most two). -/
noncomputable def stTopSet (L : ℕ) : Finset ℕ :=
  (Finset.range (SphereLib.Slepian.shellCount L)).filter
    (fun j => ¬ (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4)


end SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
