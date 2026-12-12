import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs

/-! leaf SHELLTRANS3_st_identity of blueprint SHELLTRANS3 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity

-- SHELLTRANS3_st_identity: regionMoment Ω L n = stMom Ω L n (fun _ => 1).
-- With G = regionGram Ω L, G' = regionGram Ωᶜ L and F = degreeMultiplier L (fun _ => 1):
--   * staged RGRAM gives G + G' = 1, so G' = 1 - G;
--   * F = Matrix.diagonal (fun _ => 1) = 1 (Matrix.diagonal_one);
--   * hence F * G' * F * G = G' * G = (1 - G) * G = G - G * G (one_sub_mul),
-- so the n-th powers and their trace real parts agree.

theorem hF_one (L : ℕ) : SphereLib.Slepian.degreeMultiplier L (fun _ => 1) = 1 := by
  show Matrix.diagonal (fun _ => (1 : ℂ)) = 1
  exact Matrix.diagonal_one

theorem key_matrix (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    SphereLib.Slepian.regionGram Ω L -
        SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.regionGram Ω L =
      (SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ω L) := by
  have hG : SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 :=
    SphereLib.Internal.CapMoments.RegionGramProperties.gram_add_compl Ω L hΩ
  have hG' : SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L :=
    eq_sub_of_add_eq' hG
  rw [hF_one L, hG']
  simp only [one_mul, mul_one, one_sub_mul]

theorem main (Ω : Set (ℝ × ℝ)) (L n : ℕ) (hΩ : MeasurableSet Ω) (_hn : 1 ≤ n) :
    SphereLib.Slepian.regionMoment Ω L n =
      SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun _ => 1) := by
  have hlhs : SphereLib.Slepian.regionMoment Ω L n =
      ((SphereLib.Slepian.regionGram Ω L - SphereLib.Slepian.regionGram Ω L *
        SphereLib.Slepian.regionGram Ω L) ^ n).trace.re := rfl
  have hrhs : SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stMom Ω L n (fun _ => 1) =
      ((SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (fun _ => 1) * SphereLib.Slepian.regionGram Ω L) ^ n).trace.re := rfl
  rw [hlhs, hrhs, key_matrix Ω L hΩ]


end SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity
