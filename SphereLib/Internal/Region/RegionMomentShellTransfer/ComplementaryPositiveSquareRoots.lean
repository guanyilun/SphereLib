import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat_sm_roots of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryPositiveSquareRoots

theorem im_zero_aux {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (hA : Matrix.IsHermitian A)
    (x : ι → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).im = 0 :=
  Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)

theorem psd_of_form {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)
    (hA : Matrix.IsHermitian A) (h : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) :
    @Matrix.PosSemidef ι ℂ Complex.instRing Complex.partialOrder Complex.instStarRing A := by
  let := Complex.partialOrder
  let := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA ?_
  intro x
  exact Complex.nonneg_iff.mpr ⟨h x, (im_zero_aux A hA x).symm⟩

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hherm : Matrix.IsHermitian G)
    (hpos : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re)
    (hposc : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) :
    ∃ P Q : Matrix ι ι ℂ,
      star P = P ∧ star Q = Q ∧ P * P = G ∧ Q * Q = 1 - G ∧ P * Q = Q * P := by
  let := Complex.partialOrder
  let := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := ι) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := ι) (𝕜 := ℂ)
  have hhermc : Matrix.IsHermitian (1 - G) :=
    Matrix.IsHermitian.sub Matrix.isHermitian_one hherm
  have hg : @Matrix.PosSemidef ι ℂ Complex.instRing Complex.partialOrder Complex.instStarRing G :=
    psd_of_form G hherm hpos
  have hgc : @Matrix.PosSemidef ι ℂ Complex.instRing Complex.partialOrder
      Complex.instStarRing (1 - G) := psd_of_form (1 - G) hhermc hposc
  have hcomm : Commute G (1 - G) :=
    (Commute.one_right G).sub_right (Commute.refl G)
  have hP1 : Commute (CFC.sqrt G) (1 - G) :=
    Commute.cfcₙ_nnreal hcomm NNReal.sqrt
  have h1P : Commute (1 - G) (CFC.sqrt G) := hP1.symm
  have hQP : Commute (CFC.sqrt (1 - G)) (CFC.sqrt G) :=
    Commute.cfcₙ_nnreal h1P NNReal.sqrt
  have hPQ : Commute (CFC.sqrt G) (CFC.sqrt (1 - G)) := hQP.symm
  refine ⟨CFC.sqrt G, CFC.sqrt (1 - G), ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)).star_eq
  · exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (1 - G))).star_eq
  · exact CFC.sqrt_mul_sqrt_self G hg.nonneg
  · exact CFC.sqrt_mul_sqrt_self (1 - G) hgc.nonneg
  · exact hPQ.eq


end SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryPositiveSquareRoots
