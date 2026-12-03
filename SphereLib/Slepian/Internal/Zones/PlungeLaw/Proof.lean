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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.Zones.Spectrum.Proof
import SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof
import SphereLib.Slepian.Internal.Zones.TotalMoments.Proof

/-! Machine-found proof (Lean service goal ZLAWG_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.PlungeLaw.Proof

theorem main : ∀ Θ₁ Θ₂ ε : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → 0 < ε → ε < 1 / 2 →
  Filter.Tendsto
    (fun L : ℕ => (SphereLib.Slepian.zonePlungeCount Θ₁ Θ₂ L ε : ℝ) / (L * Real.log L))
    Filter.atTop
    (nhds (2 / Real.pi ^ 2 * (Real.sin Θ₁ + Real.sin Θ₂) * Real.log ((1 - ε) / ε))) := by
  intro Θ₁ Θ₂ ε h₁ h₁₂ h₂ hε hε'
  have hbound : ∀ (L m : ℕ) (i : Fin (L + 1 - m)),
      0 ≤ (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i ∧
        (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i ≤ 1 :=
    fun L m i => SphereLib.Slepian.Internal.Zones.Spectrum.Proof.main Θ₁ Θ₂
      (le_of_lt h₁) (le_of_lt h₁₂) (le_of_lt h₂) L m i
  have hcount := SphereLib.Analysis.Internal.FamilyMomentsToCount.Proof.main
    (fun (L m : ℕ) (i : Fin (L + 1 - m)) =>
      (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)
    (2 * (Real.sin Θ₁ + Real.sin Θ₂)) hbound
    (fun n hn => SphereLib.Slepian.Internal.Zones.TotalMoments.Proof.main Θ₁ Θ₂ h₁ h₁₂ h₂ n hn)
    ε hε hε'
  have hlim : (2 * (Real.sin Θ₁ + Real.sin Θ₂)) / Real.pi ^ 2 * Real.log ((1 - ε) / ε)
      = 2 / Real.pi ^ 2 * (Real.sin Θ₁ + Real.sin Θ₂) * Real.log ((1 - ε) / ε) := by
    field_simp [Real.pi_ne_zero]
  rw [← hlim]
  exact hcount


end SphereLib.Slepian.Internal.Zones.PlungeLaw.Proof
