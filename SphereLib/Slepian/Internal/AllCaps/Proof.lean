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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.Internal.Reflection.Proof

/-! The proof of `AllCaps`. -/

namespace SphereLib.Slepian.Internal.AllCaps.Proof

theorem main : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
  (∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε)))) →
  ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := by
  intro ε hε hεhalf hcap Θ hΘ hΘpi
  by_cases hsmall : Θ ≤ Real.pi / 2
  · exact hcap Θ hΘ hsmall
  · have hbig : Real.pi / 2 < Θ := lt_of_not_ge hsmall
    have hcomp0 : 0 < Real.pi - Θ := sub_pos.mpr hΘpi
    have hcomp_le : Real.pi - Θ ≤ Real.pi / 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      linarith
    have hcomp := hcap (Real.pi - Θ) hcomp0 hcomp_le
    have hcount : ∀ L : ℕ,
        SphereLib.Slepian.plungeCount Θ L ε =
          SphereLib.Slepian.plungeCount (Real.pi - Θ) L ε := by
      intro L
      change SphereLib.Slepian.blockPlunge Θ L 0 ε +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockPlunge Θ L m ε =
        SphereLib.Slepian.blockPlunge (Real.pi - Θ) L 0 ε +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε
      have hb : ∀ m : ℕ,
          SphereLib.Slepian.blockPlunge Θ L m ε =
            SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε := by
        intro m
        exact (SphereLib.Slepian.Internal.Reflection.Proof.main Θ L m ε).symm
      simp_rw [hb]
    simpa [hcount] using hcomp


end SphereLib.Slepian.Internal.AllCaps.Proof
