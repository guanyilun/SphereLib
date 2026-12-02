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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs

/-! The proof of `TotalVariance.Fresnel.LimitBound`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Fresnel.LimitBound

theorem main
    (hsplit : SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs.h2fGaussSplit)
    (htail : SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs.h2fTailBound)
    (hfinite : SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs.h2fFiniteLimit)
    (hroot : SphereLib.Slepian.Internal.TotalVariance.Fresnel.Defs.h2fRootLimit) :
    ∀ T : ℝ, 1 ≤ T →
      ‖(∫ u in (0:ℝ)..1, Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ) ^ 2)) -
        (Real.sqrt (Real.pi / T) : ℂ) *
          Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) / 2‖ ≤ 1 / T := by
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let G : ℝ → ℂ := fun ε =>
    ∫ u in (0:ℝ)..1, Complex.exp (-((ε:ℂ) + Complex.I * (T:ℂ)) * (u:ℂ)^2)
  let R : ℝ → ℂ := fun ε =>
    ((Real.pi : ℂ) / ((ε:ℂ) + Complex.I * (T:ℂ))) ^ (1 / 2 : ℂ)
  let F : ℝ → ℂ := fun ε => G ε - R ε / 2
  let G0 : ℂ := ∫ u in (0:ℝ)..1,
    Complex.exp (-(Complex.I * (T:ℂ)) * (u:ℂ)^2)
  let R0 : ℂ := (Real.sqrt (Real.pi / T) : ℂ) *
    Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
  have hG : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds G0) := by
    simpa [G, G0] using hfinite T
  have hR : Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds R0) := by
    simpa [R, R0] using hroot T hTpos
  have hF : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (G0 - R0 / 2)) := by
    simpa [F] using hG.sub (hR.div_const (2:ℂ))
  have hFn : Filter.Tendsto (fun ε => ‖F ε‖) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ‖G0 - R0 / 2‖) := hF.norm
  have hpos : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε
  have hpoint : ∀ ε : ℝ, 0 < ε → ‖F ε‖ ≤ 1 / T := by
    intro ε hε
    let b : ℂ := (ε:ℂ) + Complex.I * (T:ℂ)
    have hbRe : 0 < b.re := by simp [b, hε]
    have hbIm : b.im = T := by simp [b]
    have hnorm : T ≤ ‖b‖ := by
      calc
        T = |b.im| := by rw [hbIm, abs_of_pos hTpos]
        _ ≤ ‖b‖ := Complex.abs_im_le_norm b
    have hs := hsplit b hbRe
    have ht := htail b hbRe
    dsimp [F, G, R]
    rw [hs]
    have heq :
        (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) / 2 -
          (∫ u in Set.Ioi (1:ℝ), Complex.exp (-b * (u:ℂ)^2))) -
          ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) / 2 =
          -(∫ u in Set.Ioi (1:ℝ), Complex.exp (-b * (u:ℂ)^2)) := by ring
    rw [heq, norm_neg]
    exact (ht.trans (one_div_le_one_div_of_le hTpos hnorm))
  have hbound : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ‖F ε‖ ≤ 1 / T :=
    hpos.mono (fun ε hε => hpoint ε hε)
  have hlim : ‖G0 - R0 / 2‖ ≤ 1 / T := le_of_tendsto hFn hbound
  simpa [G0, R0, div_eq_mul_inv, mul_comm] using hlim


end SphereLib.Slepian.Internal.TotalVariance.Fresnel.LimitBound
