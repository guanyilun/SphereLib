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
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.DerivUnder`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder

theorem poDerivUnder_slice
    (G : ℝ × ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (U ×ˢ Set.univ))
    (x φ : ℝ) (hx : x ∈ U) :
    HasDerivAt (fun z : ℝ => G (z, φ))
      ((fderiv ℝ G (x, φ)) (1, 0)) x := by
  have hmem : (x, φ) ∈ U ×ˢ Set.univ := ⟨hx, Set.mem_univ φ⟩
  have hS : IsOpen (U ×ˢ Set.univ) :=
    hU.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))
  have hdwithin : DifferentiableWithinAt ℝ G (U ×ˢ Set.univ) (x, φ) :=
    hG.differentiableOn_one (x, φ) hmem
  have hd : DifferentiableAt ℝ G (x, φ) := hdwithin.differentiableAt (hS.mem_nhds hmem)
  have hline : HasDerivAt (fun z : ℝ => (z, φ)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x φ)
  simpa only [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt x hline

theorem poDerivUnder_first
    (G : ℝ × ℝ → ℝ) (U : Set ℝ) (a b : ℝ) (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (U ×ˢ Set.univ)) (y : ℝ) (hy : y ∈ U) :
    deriv (fun y => intervalIntegral (fun φ : ℝ => G (y, φ)) a b MeasureTheory.volume) y =
      intervalIntegral (fun φ : ℝ => (fderiv ℝ G (y, φ)) (1, 0)) a b MeasureTheory.volume := by
  let S : Set (ℝ × ℝ) := U ×ˢ Set.univ
  let H : ℝ × ℝ → ℝ := fun p => (fderiv ℝ G p) (1, 0)
  let F : ℝ → ℝ → ℝ := fun z φ => G (z, φ)
  let F' : ℝ → ℝ → ℝ := fun z φ => deriv (fun w : ℝ => G (w, φ)) z
  have hS : IsOpen S := by
    simpa [S] using hU.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))
  have hHcont : ContinuousOn H S := by
    dsimp [H, S]
    exact (hG.continuousOn_fderiv_of_isOpen
      (hU.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))) (by norm_num)).clm_apply
      continuousOn_const
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  have hεhalf : 0 < ε / 2 := by positivity
  let B : Set ℝ := Metric.ball y (ε / 2)
  let K : Set (ℝ × ℝ) := Metric.closedBall y (ε / 2) ×ˢ Set.uIcc a b
  have hB : B ∈ nhds y := Metric.ball_mem_nhds y hεhalf
  have hKsub : K ⊆ S := by
    intro p hp
    rcases hp with ⟨hp₁, hp₂⟩
    have hpball : p.1 ∈ Metric.ball y ε := by
      rw [Metric.mem_closedBall] at hp₁
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hp₁ (by linarith)
    exact ⟨hεU hpball, Set.mem_univ p.2⟩
  have hHcontK : ContinuousOn H K := hHcont.mono hKsub
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y (ε / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn hHcontK
  have hyK : (y, a) ∈ K := by
    change y ∈ Metric.closedBall y (ε / 2) ∧ a ∈ Set.uIcc a b
    constructor
    · rw [Metric.mem_closedBall, dist_self]
      exact le_of_lt hεhalf
    · exact Set.left_mem_uIcc
  have hCnonneg : 0 ≤ C := (norm_nonneg _).trans (hC (y, a) hyK)
  have hFmeas : ∀ᶠ z in nhds y, MeasureTheory.AEStronglyMeasurable (F z)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hsec : Continuous (fun φ : ℝ => G (z, φ)) := by
      apply continuousOn_univ.mp
      apply hG.continuousOn.comp
      · fun_prop
      · intro φ hφ
        exact ⟨hz, Set.mem_univ φ⟩
    exact hsec.aestronglyMeasurable
  have hFint : IntervalIntegrable (F y) MeasureTheory.volume a b := by
    have hsec : Continuous (fun φ : ℝ => G (y, φ)) := by
      apply continuousOn_univ.mp
      apply hG.continuousOn.comp
      · fun_prop
      · intro φ hφ
        exact ⟨hy, Set.mem_univ φ⟩
    exact hsec.intervalIntegrable a b
  have hF'meas : MeasureTheory.AEStronglyMeasurable (F' y)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have hsecH : Continuous (fun φ : ℝ => H (y, φ)) := by
      apply continuousOn_univ.mp
      apply hHcont.comp
      · fun_prop
      · intro φ hφ
        exact ⟨hy, Set.mem_univ φ⟩
    have heq : F' y = fun φ : ℝ => H (y, φ) := by
      funext φ
      exact (poDerivUnder_slice G U hU hG y φ hy).deriv
    rw [heq]
    exact hsecH.aestronglyMeasurable
  have hbound : ∀ᵐ φ ∂MeasureTheory.volume, φ ∈ Set.uIoc a b →
      ∀ z ∈ B, ‖F' z φ‖ ≤ C := by
    apply Filter.Eventually.of_forall
    intro φ hφ z hz
    have hzU : z ∈ U := hεU (by
      rw [Metric.mem_ball] at hz ⊢
      exact lt_trans hz (by linarith))
    have hzball : z ∈ Metric.closedBall y (ε / 2) := by
      rw [Metric.mem_ball] at hz
      exact Metric.mem_closedBall.mpr (le_of_lt hz)
    have hmemK : (z, φ) ∈ K := ⟨hzball, Set.uIoc_subset_uIcc hφ⟩
    have hrep : F' z φ = H (z, φ) := (poDerivUnder_slice G U hU hG z φ hzU).deriv
    calc
      ‖F' z φ‖ = ‖H (z, φ)‖ := by rw [hrep]
      _ ≤ C := hC (z, φ) hmemK
  have hbound' : ∀ᵐ φ ∂MeasureTheory.volume, φ ∈ Set.uIoc a b →
      ∀ z ∈ B, ‖F' z φ‖ ≤ (fun _ : ℝ => C) φ := by
    simpa using hbound
  have hboundInt : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume a b := by
    exact intervalIntegrable_const
  have hdiff : ∀ᵐ φ ∂MeasureTheory.volume, φ ∈ Set.uIoc a b →
      ∀ z ∈ B, HasDerivAt (F · φ) (F' z φ) z := by
    apply Filter.Eventually.of_forall
    intro φ hφ z hz
    have hzU : z ∈ U := hεU (by
      rw [Metric.mem_ball] at hz ⊢
      exact lt_trans hz (by linarith))
    have hd := (poDerivUnder_slice G U hU hG z φ hzU).differentiableAt.hasDerivAt
    simpa [F, F'] using hd
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := a) (b := b) (s := B) (bound := fun _ : ℝ => C)
    hB hFmeas hFint hF'meas hbound' hboundInt hdiff
  calc
    deriv (fun y => intervalIntegral (fun φ : ℝ => G (y, φ)) a b MeasureTheory.volume) y =
        intervalIntegral (fun φ : ℝ => F' y φ) a b MeasureTheory.volume := hderiv.2.deriv
    _ = intervalIntegral (fun φ : ℝ => (fderiv ℝ G (y, φ)) (1, 0)) a b MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro φ hφ
      exact (poDerivUnder_slice G U hU hG y φ hy).deriv

theorem main : SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poDerivUnder := by
  intro G U a b hU hG y hy
  let S : Set (ℝ × ℝ) := U ×ˢ Set.univ
  let H : ℝ × ℝ → ℝ := fun p => (fderiv ℝ G p) (1, 0)
  have hG1 : ContDiffOn ℝ 1 G S := by
    exact hG.of_le (by norm_num)
  have hH1 : ContDiffOn ℝ 1 H S := by
    dsimp [H, S]
    exact (hG.fderiv_of_isOpen
      (hU.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))) (by norm_num)).clm_apply
      (contDiffOn_const)
  have hfirst := poDerivUnder_first H U a b hU hH1 y hy
  have hlocal :
      (fun z => deriv (fun w => intervalIntegral (fun φ : ℝ => G (w, φ)) a b MeasureTheory.volume) z) =ᶠ[nhds y]
        (fun z => intervalIntegral (fun φ : ℝ => H (z, φ)) a b MeasureTheory.volume) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact poDerivUnder_first G U a b hU hG1 z hz
  have hFirstFormula :
      deriv (fun y => intervalIntegral (fun φ : ℝ => G (y, φ)) a b MeasureTheory.volume) y =
        intervalIntegral (fun φ : ℝ => deriv (fun z : ℝ => G (z, φ)) y) a b MeasureTheory.volume := by
    calc
      deriv (fun y => intervalIntegral (fun φ : ℝ => G (y, φ)) a b MeasureTheory.volume) y =
          intervalIntegral (fun φ : ℝ => (fderiv ℝ G (y, φ)) (1, 0)) a b MeasureTheory.volume :=
            poDerivUnder_first G U a b hU hG1 y hy
      _ = intervalIntegral (fun φ : ℝ => deriv (fun z : ℝ => G (z, φ)) y) a b MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        exact (poDerivUnder_slice G U hU hG1 y φ hy).deriv.symm
  have hSecondIntegrand :
      (fun φ : ℝ => (fderiv ℝ H (y, φ)) (1, 0)) =
        (fun φ : ℝ => deriv (deriv (fun z : ℝ => G (z, φ))) y) := by
    funext φ
    calc
      (fderiv ℝ H (y, φ)) (1, 0) = deriv (fun z : ℝ => H (z, φ)) y :=
        (poDerivUnder_slice H U hU hH1 y φ hy).deriv.symm
      _ = deriv (deriv (fun z : ℝ => G (z, φ))) y := by
        have hEq : (fun z : ℝ => H (z, φ)) =ᶠ[nhds y]
            (fun z : ℝ => deriv (fun w : ℝ => G (w, φ)) z) := by
          filter_upwards [hU.mem_nhds hy] with z hz
          exact (poDerivUnder_slice G U hU hG1 z φ hz).deriv.symm
        exact hEq.deriv_eq
  constructor
  · simpa [intervalIntegral] using hFirstFormula
  · rw [hlocal.deriv_eq]
    calc
      deriv (fun z => intervalIntegral (fun φ : ℝ => H (z, φ)) a b MeasureTheory.volume) y =
          intervalIntegral (fun φ : ℝ => (fderiv ℝ H (y, φ)) (1, 0)) a b MeasureTheory.volume := hfirst
      _ = intervalIntegral (fun φ : ℝ => deriv (deriv (fun z : ℝ => G (z, φ))) y) a b MeasureTheory.volume := by
        rw [hSecondIntegrand]


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.DerivUnder
