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

/-! The proof of `BulkMomentLaw`. -/

namespace SphereLib.Slepian.Internal.BulkMomentLaw.Proof

theorem main (Θ : ℝ) (hcap : SphereLib.Slepian.CapComparison Θ)
    (hmodel : SphereLib.Slepian.ModelLaw) :
    SphereLib.Slepian.BulkSymMomentLaw Θ := by
  intro n hn δ hδ η hη
  obtain ⟨A, hA, R₁, R₂, hRcomp, hcapEvent⟩ := hcap n hn δ hδ
  obtain ⟨R₀, hmodelBound⟩ := hmodel n hn A hA (η / 2) (by positivity)
  have hcapEventHalf := hcapEvent (η / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt R₀
  have hlargeEvent : ∀ᶠ L : ℕ in Filter.atTop,
      R₀ ≤ (L : ℝ) ∧ 0 < Real.log (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max N 2)] with L hL
    have hNL : N ≤ L := le_trans (Nat.le_max_left N 2) hL
    have h2L : 2 ≤ L := le_trans (Nat.le_max_right N 2) hL
    have hNcast : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNL
    have hR0L : R₀ ≤ (L : ℝ) := le_trans (le_of_lt hN) hNcast
    have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by
      have h1L : 1 < L := by omega
      exact_mod_cast h1L)
    exact And.intro hR0L hlog
  filter_upwards [hcapEventHalf, hlargeEvent] with L hcmp hlarge
  intro m hm
  rcases hlarge with ⟨hR0L, hlog⟩
  rcases hRcomp L m with ⟨hR1lo, hR1hi, hR2lo, hR2hi⟩
  have hcomp := hcmp m hm
  have hmod := hmodelBound (L : ℝ) hR0L (R₁ L m) (R₂ L m)
    hR1lo hR1hi hR2lo hR2hi
  have hcompDiv :
      |(SphereLib.Slepian.symMoment Θ L m n -
        SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m)) /
        Real.log (L : ℝ)| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hlog]
    exact (div_le_iff₀ hlog).2 hcomp
  have hdecomp :
      SphereLib.Slepian.symMoment Θ L m n / Real.log (L : ℝ) -
          SphereLib.Slepian.symMomentConstant n =
        (SphereLib.Slepian.symMoment Θ L m n -
          SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m)) /
          Real.log (L : ℝ) +
        (SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m) /
          Real.log (L : ℝ) - SphereLib.Slepian.symMomentConstant n) := by
    ring
  calc
    |SphereLib.Slepian.symMoment Θ L m n / Real.log (L : ℝ) -
        SphereLib.Slepian.symMomentConstant n| =
        |(SphereLib.Slepian.symMoment Θ L m n -
          SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m)) /
          Real.log (L : ℝ) +
        (SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m) /
          Real.log (L : ℝ) - SphereLib.Slepian.symMomentConstant n)| := by
      rw [← hdecomp]
    _ ≤ |(SphereLib.Slepian.symMoment Θ L m n -
          SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m)) /
          Real.log (L : ℝ)| +
        |SphereLib.Slepian.modelMoment n (R₁ L m) (R₂ L m) /
          Real.log (L : ℝ) - SphereLib.Slepian.symMomentConstant n| :=
      abs_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hcompDiv hmod
    _ = η := by ring


end SphereLib.Slepian.Internal.BulkMomentLaw.Proof
