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
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.Orthogonality
import SphereLib.Slepian.Internal.BulkVariance.BlockCross
import SphereLib.Slepian.Internal.BulkVariance.ThreeTermStep
import SphereLib.Slepian.Internal.BulkVariance.CdTelescope
import SphereLib.Slepian.Internal.BulkVariance.PolynomialOde
import SphereLib.Slepian.Internal.BulkVariance.DifferentiateOde
import SphereLib.Slepian.Internal.BulkVariance.AngularEquation
import SphereLib.Slepian.Internal.BulkVariance.EquatorValuesStep
import SphereLib.Slepian.Internal.BulkVariance.BinomialRate
import SphereLib.Slepian.Internal.BulkVariance.EquatorStirlingStep
import SphereLib.Slepian.Internal.BulkVariance.ChooseCollar
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularityStep
import SphereLib.Slepian.Internal.BulkVariance.WkbResidualStep
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergyStep
import SphereLib.Slepian.Internal.BulkVariance.AdjacentPhaseStep
import SphereLib.Slepian.Internal.BulkVariance.KernelCore
import SphereLib.Slepian.Internal.BulkVariance.KernelShellStep
import SphereLib.Slepian.Internal.BulkVariance.KernelFar
import SphereLib.Slepian.Internal.BulkVariance.CollarErrorStep
import SphereLib.Slepian.Internal.BulkVariance.OpticalSubstitution
import SphereLib.Slepian.Internal.BulkVariance.SquareFormula
import SphereLib.Slepian.Internal.BulkVariance.SincLogStep

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! `BulkVariance`: the statement, from its proof. -/

namespace SphereLib.Slepian.Internal.BulkVariance

theorem t3_orthogonality : t3ortho := SphereLib.Slepian.Internal.BulkVariance.Orthogonality.main

theorem t3_block_cross : t3ortho → ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → ∀ L m : ℕ,
    SphereLib.Slepian.blockVariance Θ L m = t3mass (t3K L m) 0 Θ Θ Real.pi := SphereLib.Slepian.Internal.BulkVariance.BlockCross.main

theorem t3_three_term : t3ortho → t3rec := SphereLib.Slepian.Internal.BulkVariance.ThreeTermStep.main

theorem t3_cd_telescope : t3rec → t3cd := SphereLib.Slepian.Internal.BulkVariance.CdTelescope.main

theorem t3_polynomial_ode : ∀ l : ℕ, t3polyODE l 0 := SphereLib.Slepian.Internal.BulkVariance.PolynomialOde.main

theorem t3_differentiate_ode : (∀ l : ℕ, t3polyODE l 0) → ∀ l m : ℕ, t3polyODE l m := SphereLib.Slepian.Internal.BulkVariance.DifferentiateOde.main

theorem t3_angular_equation : (∀ l m : ℕ, t3polyODE l m) → t3angularODE := SphereLib.Slepian.Internal.BulkVariance.AngularEquation.main

theorem t3_equator_values : t3eqData := SphereLib.Slepian.Internal.BulkVariance.EquatorValuesStep.main

theorem t3_binomial_rate : t3binomRate := SphereLib.Slepian.Internal.BulkVariance.BinomialRate.main

theorem t3_equator_stirling : t3eqData → t3binomRate → ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ B > 0, t3init Θ δ B := SphereLib.Slepian.Internal.BulkVariance.EquatorStirlingStep.main

theorem t3_choose_collar : ∀ Θ δ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    ∃ d : ℝ, t3good Θ δ d := SphereLib.Slepian.Internal.BulkVariance.ChooseCollar.main

theorem t3_collar_regularity : ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → ∃ B > 0, t3regBulk Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.CollarRegularityStep.main

theorem t3_wkb_residual : ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3residual Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.WkbResidualStep.main

theorem t3_wkb_energy : t3angularODE → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3init Θ δ B) →
    (∃ B > 0, t3residual Θ δ d B) → ∃ B > 0, t3wkb Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.WkbEnergyStep.main

theorem t3_adjacent_phase : ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → ∃ B > 0, t3gapBulk Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.AdjacentPhaseStep.main

theorem t3_kernel_core : t3cd → t3Kcont → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    0 < δ → δ < 1 → t3good Θ δ d → (∃ B > 0, t3wkb Θ δ d B) →
    ∃ B > 0, t3core Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.KernelCore.main

theorem t3_kernel_shell : t3cd → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    t3good Θ δ d → (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3wkb Θ δ d B) →
    (∃ B > 0, t3gapBulk Θ δ d B) → ∃ B > 0, t3shell Θ δ d B := SphereLib.Slepian.Internal.BulkVariance.KernelShellStep.main

theorem t3_kernel_far : t3cd → t3ortho → t3Kcont → ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
    0 < δ → δ < 1 → t3good Θ δ d → ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) 0 Θ Θ Real.pi - t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d)| ≤ B := SphereLib.Slepian.Internal.BulkVariance.KernelFar.main

theorem t3_collar_error : t3Kcont → ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
    (∃ B > 0, t3regBulk Θ δ d B) → (∃ B > 0, t3core Θ δ d B) → (∃ B > 0, t3shell Θ δ d B) →
    ∃ B > 0, ∀ L m : ℕ, t3bulk Θ δ L m →
      |t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d) -
        t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)| ≤ B := SphereLib.Slepian.Internal.BulkVariance.CollarErrorStep.main

theorem t3_optical_substitution : ∀ Θ d k B : ℝ, 0 < d → 0 < B → ∀ q : ℝ → ℝ,
    ContinuousOn q (Set.Icc (Θ - d) (Θ + d)) →
    (∀ t ∈ Set.Icc (Θ - d) (Θ + d), 1 / B ≤ q t ∧ q t ≤ B) →
    ∃ a ∈ Set.Icc (d / B) (d * B), ∃ b ∈ Set.Icc (d / B) (d * B),
      t3mass (t3model k q) (Θ - d) Θ Θ (Θ + d) = t3mass (t3sinc k) 0 a 0 b := SphereLib.Slepian.Internal.BulkVariance.OpticalSubstitution.main

theorem t3_square_formula : t3squareFormula := SphereLib.Slepian.Internal.BulkVariance.SquareFormula.main

theorem t3_sinc_log : t3squareFormula → ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
    ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
      |t3mass (t3sinc (t3k L)) 0 a 0 b - t3c * Real.log (L : ℝ)| ≤ B := SphereLib.Slepian.Internal.BulkVariance.SincLogStep.main

theorem t3_kernel_continuous : t3Kcont := by
  intro L m
  have hf (l : ℕ) : Continuous (t3u l m) := by
    have hpow := (Real.continuous_rpow_const (q := (m : ℝ) / 2) (by positivity)).comp
      (show Continuous (fun x : ℝ => 1 - x ^ 2) by fun_prop)
    have hA : Continuous (SphereLib.Slepian.assocLegendreN l m) := by
      unfold SphereLib.Slepian.assocLegendreN
      exact (continuous_const.mul hpow).mul (Polynomial.continuous _)
    unfold t3u
    exact (Real.continuous_sqrt.comp Real.continuous_sin).mul (hA.comp Real.continuous_cos)
  change Continuous (fun z : ℝ × ℝ => ∑ i : Fin (L + 1 - m), t3u (m + i.val) m z.1 * t3u (m + i.val) m z.2)
  exact continuous_finsetSum _ (fun i _ => ((hf _).comp continuous_fst).mul ((hf _).comp continuous_snd))

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.BulkVarianceLaw Θ := by
  intro Θ hΘ hhalf δ hδ η hη
  let δ' : ℝ := min δ (1 / 2)
  have hδ'p : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'l : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsin : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [Real.pi_pos])
  obtain ⟨d, hd⟩ := t3_choose_collar Θ δ' hΘ hhalf hδ'p hδ'l
  have hreg := t3_collar_regularity Θ δ' d hΘ hhalf hδ'p hδ'l hd
  have hwkb := t3_wkb_energy (t3_angular_equation (t3_differentiate_ode t3_polynomial_ode)) Θ δ' d hΘ hhalf hδ'p hδ'l hd hreg
    (t3_equator_stirling t3_equator_values t3_binomial_rate Θ δ' hΘ hhalf hδ'p hδ'l)
    (t3_wkb_residual Θ δ' d hhalf hd.1 hreg)
  have hcd := t3_cd_telescope (t3_three_term t3_orthogonality)
  have hcore := t3_kernel_core hcd t3_kernel_continuous Θ δ' d hΘ hhalf hδ'p hδ'l hd hwkb
  have hshell := t3_kernel_shell hcd Θ δ' d hΘ hhalf hδ'p hδ'l hd hreg hwkb
    (t3_adjacent_phase Θ δ' d hΘ hhalf hδ'p hδ'l hd hreg)
  obtain ⟨F, hF, hfar⟩ := t3_kernel_far hcd t3_orthogonality t3_kernel_continuous
    Θ δ' d hΘ hhalf hδ'p hδ'l hd
  obtain ⟨E, hE, herr⟩ := t3_collar_error t3_kernel_continuous Θ δ' d hhalf hd.1 hreg hcore hshell
  obtain ⟨C, hC, hregC⟩ := hreg
  have ha₀ : 0 < d / C := div_pos hd.1 hC
  have hsub : Set.Icc (Θ - d) (Θ + d) ⊆ t3J Θ d := by
    intro t ht
    exact ⟨ht.1, ht.2.trans (add_le_add_left hhalf d)⟩
  have hbounds : d / C ≤ d * C := by
    have h00 : t3bulk Θ δ' 0 0 := by norm_num [t3bulk]
    have hmid : Θ ∈ t3J Θ d := hsub ⟨by linarith [hd.1], by linarith [hd.1]⟩
    have hh := hregC 0 0 0 h00 (Or.inl rfl) Θ hmid
    have h := mul_le_mul_of_nonneg_left (hh.2.1.trans hh.2.2.1) hd.1.le
    simpa only [mul_one_div] using h
  obtain ⟨S, hS, hsinc⟩ := t3_sinc_log t3_square_formula (d / C) (d * C) ha₀ hbounds
  have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    Filter.tendsto_atTop.1 hlog ((F + E + S) / η)] with L hL hlarge
  intro m hm
  have hm' : t3bulk Θ δ' L m := by
    unfold t3bulk
    refine hm.trans ?_
    have H : δ' ≤ δ := min_le_left _ _
    gcongr
  have hq := hregC L m L hm' (Or.inl rfl)
  obtain ⟨a, ha, b, hb, heq⟩ := t3_optical_substitution Θ d (t3k L) C hd.1 hC (t3q L m)
    (fun x hx => (hq x (hsub hx)).1.continuousAt.continuousWithinAt)
    (fun x hx => ⟨(hq x (hsub hx)).2.1, (hq x (hsub hx)).2.2.1⟩)
  have h1 := hfar L m hm'
  have h2 := herr L m hm'
  have h3 := hsinc L (by omega) a ha b hb
  rw [← heq] at h3
  have htot : |SphereLib.Slepian.blockVariance Θ L m - t3c * Real.log (L : ℝ)| ≤ F + E + S := by
    rw [t3_block_cross t3_orthogonality Θ hΘ hhalf L m]
    apply (abs_sub_le _ _ _).trans
    have hh := (abs_sub_le (t3mass (t3K L m) (Θ - d) Θ Θ (Θ + d))
      (t3mass (t3model (t3k L) (t3q L m)) (Θ - d) Θ Θ (Θ + d)) (t3c * Real.log (L : ℝ))).trans
      (add_le_add h2 h3)
    linarith
  have hpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlarge' : F + E + S ≤ η * Real.log (L : ℝ) := by
    simpa only [mul_comm η] using (div_le_iff₀ hη).mp hlarge
  change |SphereLib.Slepian.blockVariance Θ L m / Real.log (L : ℝ) - t3c| ≤ η
  have hquot := (div_le_iff₀ hpos).2 (htot.trans hlarge')
  have hh : (SphereLib.Slepian.blockVariance Θ L m - t3c * Real.log (L : ℝ)) /
      Real.log (L : ℝ) = SphereLib.Slepian.blockVariance Θ L m / Real.log (L : ℝ) - t3c := by
    rw [← div_sub_div_same, mul_div_cancel_right₀ _ hpos.ne']
  rw [← hh, abs_div, abs_of_pos hpos]
  exact hquot


end SphereLib.Slepian.Internal.BulkVariance
