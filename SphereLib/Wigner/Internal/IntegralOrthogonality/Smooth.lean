import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! Internal: machine-found (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner
open SphereLib.Wigner.Internal.IntegralOrthogonality.Defs

/-! The proof of `IntegralOrthogonality.Smooth`. -/

namespace SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth

theorem cos_half_smooth : ContDiff ℝ 2 (fun β : ℝ => Real.cos (β / 2)) :=
  Real.contDiff_cos.comp ((contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ)).div_const 2)

theorem sin_half_smooth : ContDiff ℝ 2 (fun β : ℝ => Real.sin (β / 2)) :=
  Real.contDiff_sin.comp ((contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ)).div_const 2)

theorem main : ∀ (l : ℕ) (m' m : ℤ), ContDiff ℝ 2 (fun β : ℝ => SphereLib.Wigner.smallD l m' m β) := by
  intro l m' m
  show ContDiff ℝ 2 (fun β : ℝ => SphereLib.Wigner.smallD l m' m β)
  unfold SphereLib.Wigner.smallD
  exact ContDiff.mul contDiff_const (ContDiff.sum fun s _ => by
    apply ContDiff.mul
    · apply ContDiff.mul
      · apply ContDiff.mul
        · exact (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (-1 : ℝ) ^ (m' - m + s).natAbs))
        · exact (contDiff_const : ContDiff ℝ 2
            (fun _ : ℝ => ((SphereLib.Wigner.invFacZ (l + m - s) * SphereLib.Wigner.invFacZ s *
              SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ (l - m' - s) : ℚ) : ℝ)))
      · exact (cos_half_smooth.pow (2 * (l : ℤ) + m - m' - 2 * s).toNat)
    · exact (sin_half_smooth.pow (m' - m + 2 * s).toNat))


end SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth
