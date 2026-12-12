import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Slepian.BulkCountInputs
open Matrix

/-! leaf SHELLLAW3_sl_spec of blueprint SHELLLAW3 -/

namespace SphereLib.Internal.Region.RegionShellPlungeLaw.RegionMomentEigenvalueIdentity

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (L n : ℕ)
    (hH : (SphereLib.Slepian.regionGram Ω L).IsHermitian),
    SphereLib.Slepian.regionMoment Ω L n
      = ∑ i, ((hH.eigenvalues i) * (1 - hH.eigenvalues i)) ^ n := by
  intro Ω L n hH
  have hkey : Matrix.trace
        ((SphereLib.Slepian.regionGram Ω L - SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ω L) ^ n)
      = ∑ i : SphereLib.Slepian.HarmonicIndex L,
          (((hH.eigenvalues i) * (1 - hH.eigenvalues i) : ℝ) : ℂ) ^ n :=
    SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_sub_pow
      (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.regionGram Ω L) hH n
  unfold SphereLib.Slepian.regionMoment
  rw [hkey]
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]


end SphereLib.Internal.Region.RegionShellPlungeLaw.RegionMomentEigenvalueIdentity
