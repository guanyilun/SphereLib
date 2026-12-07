import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2 -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots

theorem im_zero_aux {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 :=
  Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)

theorem main {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hpos : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) :
    ∃ U : Matrix ι ι ℂ, star U = U ∧ U * U = A := by
  let := Complex.partialOrder
  let := Matrix.instPartialOrder (n := ι) (𝕜 := ℂ)
  let := Matrix.instStarOrderedRing (n := ι) (𝕜 := ℂ)
  let := Matrix.instNonnegSpectrumClass (n := ι) (𝕜 := ℂ)
  have hpsd :
      @Matrix.PosSemidef ι ℂ Complex.instRing Complex.partialOrder Complex.instStarRing A := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA ?_
    intro x
    exact Complex.nonneg_iff.mpr ⟨hpos x, (im_zero_aux A hA x).symm⟩
  refine ⟨CFC.sqrt A, ?_, ?_⟩
  · exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  · exact CFC.sqrt_mul_sqrt_self A hpsd.nonneg


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_roots
