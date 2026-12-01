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
import SphereLib.Internal.lean_service.T2Defs
import SphereLib.Internal.lean_service.RADZDefs
import SphereLib.Internal.lean_service.RADZ_radz_dot_bound
import SphereLib.Internal.lean_service.RADZ_radz_cut_restrict
import SphereLib.Internal.lean_service.RADZ_radz_param_measurable
import SphereLib.Internal.lean_service.RADZ_radz_box_swap
import SphereLib.Internal.lean_service.RADZ_radz_cos_subst
import SphereLib.Internal.lean_service.RADZ_radz_slices
import SphereLib.Internal.lean_service.RADZ_radz_regroup

/-! Internal: found by the riemann project's formalization service (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Internal.lean_service.T2Defs
open SphereLib.Internal.lean_service.RADZDefs

/-! node RADZ assembled -/

namespace SphereLib.Internal.lean_service.RADZ

theorem radz_dot_bound : radzDotBound := SphereLib.Internal.lean_service.RADZ_radz_dot_bound.main

theorem radz_cut_restrict : radzCutRestrict := SphereLib.Internal.lean_service.RADZ_radz_cut_restrict.main

theorem radz_param_measurable : radzParamMeasurable := SphereLib.Internal.lean_service.RADZ_radz_param_measurable.main

theorem radz_box_swap : radzBoxSwap := SphereLib.Internal.lean_service.RADZ_radz_box_swap.main

theorem radz_cos_subst : radzCosSubst := SphereLib.Internal.lean_service.RADZ_radz_cos_subst.main

theorem radz_slices : radzSliceSwap → radzDotBound → radzCutRestrict →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (∫ x in c..1, ∫ y in (-1 : ℝ)..c, ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
        ∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2 := SphereLib.Internal.lean_service.RADZ_radz_slices.main

theorem radz_regroup : radzParamMeasurable → radzBoxSwap → radzCosSubst →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (∫ x in c..1, ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          t2Cut c (t2Dot x u φ) * p.eval u ^ 2) =
        ∫ r in (0 : ℝ)..Real.pi, t2Area c r * Real.sin r * p.eval (Real.cos r) ^ 2 := SphereLib.Internal.lean_service.RADZ_radz_regroup.main

theorem main :
    (∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u) →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (1 / (8 * Real.pi)) * (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
      ∫ r in (0 : ℝ)..Real.pi, t2Weight c r * p.eval (Real.cos r) ^ 2 := by
  intro hswap c p hc
  rw [radz_slices hswap radz_dot_bound radz_cut_restrict c p hc,
    radz_regroup radz_param_measurable radz_box_swap radz_cos_subst c p hc,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext r
  unfold t2Weight
  ring


end SphereLib.Internal.lean_service.RADZ
