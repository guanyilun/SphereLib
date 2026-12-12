import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_trace of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceToIntegral

-- SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_trace (the trace step):
-- with J = SphereLib.Slepian.shellCount L,
--   |kap Ω L j (J-2) + kap Ω L j (J-1)|
--     <= 4 * P * ∫ u in 0..π, |cqZ L (shellWeight L j) u * cqZ L (shellWeight L (J-2) + shellWeight L (J-1)) u| * u * sin u.
-- Ingredients (all library, checked here):
--   * kap Ω L j k = (cqT Ω L (shellWeight L j) (shellWeight L k)).re   (definitional)
--   * SUBMASS_whole.dm_add : degreeMultiplier L (f + g) = degreeMultiplier L f + degreeMultiplier L g
--   * SHELLDISJ_whole.main : j + 2 <= k -> shellWeight L j l * shellWeight L k l = 0
--   * COUPLE_whole.cq_trace_bound, COUPLE_whole.cq_weight_bounds.

theorem sr_kap_eq_cqT (Ω : Set (ℝ × ℝ)) (L j k : ℕ) :
    SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j k
      = (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k)).re := by
  rfl

theorem sr_cqT_add_right (Ω : Set (ℝ × ℝ)) (L : ℕ) (f g₁ g₂ : ℕ → ℝ) :
    (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L f (fun l => g₁ l + g₂ l)).re
      = (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L f g₁).re
        + (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L f g₂).re := by
  have hD : SphereLib.Slepian.degreeMultiplier L (fun l => g₁ l + g₂ l)
      = SphereLib.Slepian.degreeMultiplier L g₁ + SphereLib.Slepian.degreeMultiplier L g₂ :=
    SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_add L g₁ g₂
  simp only [SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT, hD, mul_add, add_mul,
    Matrix.trace_add, Complex.add_re]

theorem sr_abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := by
  have h : |(RCLike.re z)| ≤ ‖z‖ := RCLike.abs_re_le_norm z
  rw [RCLike.re_eq_complex_re] at h
  exact h

theorem main (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ)
    (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hJ : j + 4 ≤ SphereLib.Slepian.shellCount L) :
    |SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
        (SphereLib.Slepian.shellCount L - 2)
      + SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
          (SphereLib.Slepian.shellCount L - 1)| ≤
      4 * P * ∫ u in (0:ℝ)..Real.pi,
        |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u
          * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L
              (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
                + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u|
          * u * Real.sin u := by
  have hgap1 : j + 2 ≤ SphereLib.Slepian.shellCount L - 2 := by omega
  have hgap2 : j + 2 ≤ SphereLib.Slepian.shellCount L - 1 := by omega
  have hf : ∀ l, 0 ≤ SphereLib.Slepian.shellWeight L j l := fun l =>
    (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_weight_bounds L j l).1
  have hg : ∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
      + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l := fun l =>
    add_nonneg
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_weight_bounds L
        (SphereLib.Slepian.shellCount L - 2) l).1
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_weight_bounds L
        (SphereLib.Slepian.shellCount L - 1) l).1
  have hd : ∀ l, SphereLib.Slepian.shellWeight L j l
      * (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
          + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0 := by
    intro l
    show SphereLib.Slepian.shellWeight L j l
        * (SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
            + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) = 0
    rw [mul_add,
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j
        (SphereLib.Slepian.shellCount L - 2) l hgap1,
      SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j
        (SphereLib.Slepian.shellCount L - 1) l hgap2,
      add_zero]
  have key : SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
        (SphereLib.Slepian.shellCount L - 2)
        + SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
            (SphereLib.Slepian.shellCount L - 1)
        = (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
            (SphereLib.Slepian.shellWeight L j)
            (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
              + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)).re := by
    rw [sr_kap_eq_cqT Ω L j (SphereLib.Slepian.shellCount L - 2),
      sr_kap_eq_cqT Ω L j (SphereLib.Slepian.shellCount L - 1),
      sr_cqT_add_right Ω L (SphereLib.Slepian.shellWeight L j)
        (SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2))
        (SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1))]
  have htb : ‖SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
        (SphereLib.Slepian.shellWeight L j)
        (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
          + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)‖ ≤
      4 * P * ∫ u in (0:ℝ)..Real.pi,
        |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u
          * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L
              (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
                + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u|
          * u * Real.sin u :=
    SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_trace_bound Ω P L
      (SphereLib.Slepian.shellWeight L j)
      (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
        + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)
      hΩ hcb hf hg hd
  calc |SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
          (SphereLib.Slepian.shellCount L - 2)
        + SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j
            (SphereLib.Slepian.shellCount L - 1)|
      = |(SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (SphereLib.Slepian.shellWeight L j)
          (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
            + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)).re| := by
        rw [key]
    _ ≤ ‖SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (SphereLib.Slepian.shellWeight L j)
          (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
            + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)‖ :=
      sr_abs_re_le_norm _
    _ ≤ 4 * P * ∫ u in (0:ℝ)..Real.pi,
          |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L
              (SphereLib.Slepian.shellWeight L j) u
            * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L
                (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l
                  + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u|
            * u * Real.sin u := htb


end SphereLib.Internal.Region.RegionMomentShellTransfer.TopShellTraceToIntegral
