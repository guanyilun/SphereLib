import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
import SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreOrthonormality
import SphereLib.Internal.Foundations.TotalVarianceLaw.CapBlockVarianceIntegral
import SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreEndpointValue
import SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreDifferentialEquation
import SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation
import SphereLib.Internal.Foundations.TotalVarianceLaw.ModePolynomialExpansion
import SphereLib.Internal.Foundations.TotalVarianceLaw.ProjectedAssociatedLegendreODE
import SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreODEUniqueness
import SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreModeNormalization
import SphereLib.Internal.Foundations.TotalVarianceLaw.CosinePolynomialParseval
import SphereLib.Internal.Foundations.TotalVarianceLaw.BandLimitedCoefficientIdentity
import SphereLib.Internal.Foundations.TotalVarianceLaw.CrossBlockVarianceSum
import SphereLib.Internal.Foundations.TotalVarianceLaw.CosinePushforwardDensity
import SphereLib.Internal.Foundations.TotalVarianceLaw.AngularSliceChangeOfVariables
import SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalRadialIntegralIdentity
import SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapBoundaryExpansion
import SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapWeightExpansion
import SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialRecurrence
import SphereLib.Internal.Foundations.TotalVarianceLaw.ChristoffelDarbouxKernelIdentity
import SphereLib.Internal.Foundations.TotalVarianceLaw.InitialKernelValues
import SphereLib.Internal.Foundations.TotalVarianceLaw.KernelThreeTermRecurrence
import SphereLib.Internal.Foundations.TotalVarianceLaw.AdjacentKernelDifference
import SphereLib.Internal.Foundations.TotalVarianceLaw.OscillatoryProfileBounds
import SphereLib.Internal.Foundations.TotalVarianceLaw.FresnelOscillationEstimate
import SphereLib.Internal.Foundations.TotalVarianceLaw.OscillatoryRemainderBound
import SphereLib.Internal.Foundations.TotalVarianceLaw.KernelOscillationEstimate
import SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialNorm
import SphereLib.Internal.Foundations.TotalVarianceLaw.FarFieldKernelBound
import SphereLib.Internal.Foundations.TotalVarianceLaw.MiddleRegionKernelBound
import SphereLib.Internal.Foundations.TotalVarianceLaw.CapKernelPowerIntegrability
import SphereLib.Internal.Foundations.TotalVarianceLaw.LogarithmicOscillationIntegral
import SphereLib.Internal.Foundations.TotalVarianceLaw.SingularIntegralBudget
import SphereLib.Internal.Foundations.TotalVarianceLaw.LogarithmicGrowthNormalization
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! node T2 assembled -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw

theorem t2_orthonormal :
    ∀ l k m : ℕ, m ≤ l → m ≤ k →
      (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN l m x *
        SphereLib.Slepian.assocLegendreN k m x) = if l = k then 1 else 0 := SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreOrthonormality.main

theorem t2_block_cross :
    ∀ Θ : ℝ, ∀ L m : ℕ,
      (∀ i j : Fin (L + 1 - m),
        (∫ x in (-1 : ℝ)..1, SphereLib.Slepian.assocLegendreN (m+i) m x *
          SphereLib.Slepian.assocLegendreN (m+j) m x) = if i = j then 1 else 0) →
      SphereLib.Slepian.blockVariance Θ L m =
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2 := SphereLib.Internal.Foundations.TotalVarianceLaw.CapBlockVarianceIntegral.main

theorem t2_legendre_endpoint :
    ∀ l m : ℕ, m ≤ l → (t2D l m).eval 1 =
      ((l + m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) := SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreEndpointValue.main

theorem t2_legendre_ode :
    ∀ l m : ℕ, t2Op m (t2D l m) + Polynomial.C (t2Eig l m) * t2D l m = 0 := SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreDifferentialEquation.main

theorem t2_zonal_ode :
    ∀ (l : ℕ) (x y φ : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      t2Op 0 (t2P l) + Polynomial.C (t2Eig l 0) * t2P l = 0 →
      (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
        2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
        deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
        -t2Eig l 0 * (t2P l).eval (t2Dot x y φ) := SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalLegendreDifferentialEquation.main

theorem t2_mode_polynomial :
    ∀ (p : Polynomial ℝ) (m : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      ∃ q : Polynomial ℝ,
        (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          t2Coef (fun φ => p.eval (t2Dot x y φ)) m = t2Rho y ^ m * q.eval y) ∧
        q.eval 1 = t2Rho x ^ m * (Polynomial.derivative^[m] p).eval x /
          (2 ^ m * (m.factorial : ℝ)) := SphereLib.Internal.Foundations.TotalVarianceLaw.ModePolynomialExpansion.main

theorem t2_project_ode :
    ∀ (l m : ℕ) (x : ℝ) (q : Polynomial ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        (1 - y^2) * deriv (deriv (fun z => (t2P l).eval (t2Dot x z φ))) y -
          2 * y * deriv (fun z => (t2P l).eval (t2Dot x z φ)) y +
          deriv (deriv (fun a => (t2P l).eval (t2Dot x y a))) φ / (1 - y^2) =
          -t2Eig l 0 * (t2P l).eval (t2Dot x y φ)) →
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m = t2Rho y ^ m * q.eval y) →
      t2Op m q + Polynomial.C (t2Eig l m) * q = 0 := SphereLib.Internal.Foundations.TotalVarianceLaw.ProjectedAssociatedLegendreODE.main

theorem t2_op_unique :
    ∀ (m : ℕ) (lam : ℝ) (p q : Polynomial ℝ),
      t2Op m p + Polynomial.C lam * p = 0 →
      t2Op m q + Polynomial.C lam * q = 0 → p.eval 1 = q.eval 1 → p = q := SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreODEUniqueness.main

theorem t2_mode_normalize :
    ∀ (l m : ℕ) (x y : ℝ), m ≤ l → x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      (t2D l m).eval 1 = ((l + m).factorial : ℝ) /
        (2 ^ m * (m.factorial : ℝ) * ((l - m).factorial : ℝ)) →
      t2Rho y ^ m * (t2Rho x ^ m * (t2D l m).eval x /
        (2 ^ m * (m.factorial : ℝ)) / (t2D l m).eval 1 * (t2D l m).eval y) =
        2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
          (2 * (l : ℝ) + 1) := SphereLib.Internal.Foundations.TotalVarianceLaw.AssociatedLegendreModeNormalization.main

theorem t2_cos_parseval :
    ∀ (p : Polynomial ℝ) (L : ℕ) (a b : ℝ), p.natDegree ≤ L →
      let g := fun φ => p.eval (a + b * Real.cos φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) / (2 * Real.pi) =
        t2Coef g 0 ^ 2 + 2 * ∑ m ∈ Finset.Icc 1 L, t2Coef g m ^ 2 := SphereLib.Internal.Foundations.TotalVarianceLaw.CosinePolynomialParseval.main

theorem t2_band_coefs :
    ∀ (L : ℕ) (x y : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
      (∀ l m : ℕ, m ≤ l →
        t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m =
          2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
            (2 * (l : ℝ) + 1)) →
      (t2Q L).natDegree ≤ L ∧ ∀ m ≤ L,
        t2Coef (fun φ => (t2Q L).eval (t2Dot x y φ)) m = 2 * t2Block L m x y := SphereLib.Internal.Foundations.TotalVarianceLaw.BandLimitedCoefficientIdentity.main

theorem t2_cross_sum :
    ∀ (Θ : ℝ) (L : ℕ),
      (∀ m ≤ L, SphereLib.Slepian.blockVariance Θ L m =
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ, t2Block L m x y ^ 2) →
      (∀ x y : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → y ∈ Set.Ioo (-1 : ℝ) 1 →
        (∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) / (2 * Real.pi) =
          (2 * t2Block L 0 x y) ^ 2 + 2 * ∑ m ∈ Finset.Icc 1 L, (2 * t2Block L m x y) ^ 2) →
      SphereLib.Slepian.totalVariance Θ L = (1 / (8 * Real.pi)) *
        ∫ x in Real.cos Θ..1, ∫ y in (-1 : ℝ)..Real.cos Θ,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2 := SphereLib.Internal.Foundations.TotalVarianceLaw.CrossBlockVarianceSum.main

theorem t2_arcsine :
    ∀ (a b : ℝ) (f : ℝ → ℝ), 0 < b → Measurable f → (∃ M, ∀ u, |f u| ≤ M) →
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (a + b * Real.cos φ)) =
        ∫ u, f u * t2Arc a b u := SphereLib.Internal.Foundations.TotalVarianceLaw.CosinePushforwardDensity.main

theorem t2_slice_swap :
    (∀ (a b : ℝ) (f : ℝ → ℝ), 0 < b → Measurable f → (∃ M, ∀ u, |f u| ≤ M) →
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (a + b * Real.cos φ)) = ∫ u, f u * t2Arc a b u) →
    ∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u := SphereLib.Internal.Foundations.TotalVarianceLaw.AngularSliceChangeOfVariables.main

theorem t2_radialize :
    (∀ (x : ℝ) (f g : ℝ → ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 → Measurable f → Measurable g →
      (∃ M, ∀ u, |f u| ≤ M ∧ |g u| ≤ M) →
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f y * g (t2Dot x y φ)) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f (t2Dot x u φ) * g u) →
    ∀ (c : ℝ) (p : Polynomial ℝ), c ∈ Set.Icc (-1 : ℝ) 1 →
      (1 / (8 * Real.pi)) * (∫ x in c..1, ∫ y in (-1 : ℝ)..c,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), p.eval (t2Dot x y φ) ^ 2) =
      ∫ r in (0 : ℝ)..Real.pi, t2Weight c r * p.eval (Real.cos r) ^ 2 := SphereLib.Internal.Foundations.TotalVarianceLaw.ZonalRadialIntegralIdentity.main

theorem t2_cap_squeeze :
    ∀ c ∈ Set.Ico (0 : ℝ) 1, ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in c..1, t2Cut c (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho c * r * Real.cos φ)| ≤ C * r ^ 2 := SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapBoundaryExpansion.main

theorem t2_weight_shape :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
      (∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ r ∈ Set.Ioc (0 : ℝ) a, ∀ φ : ℝ,
        |(∫ x in Real.cos Θ..1, t2Cut (Real.cos Θ) (t2Dot x (Real.cos r) φ)) -
          max 0 (-t2Rho (Real.cos Θ) * r * Real.cos φ)| ≤ C * r ^ 2) →
      ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ r ∈ Set.Ioc (0 : ℝ) a,
        |t2Weight (Real.cos Θ) r| ≤ C * r ^ 2 ∧
        |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r/2)^2) -
          2 * t2K Θ / r| ≤ C := SphereLib.Internal.Foundations.TotalVarianceLaw.SmallCapWeightExpansion.main

theorem t2_poly_recurrence :
    (∀ x : ℝ, (t2P 0).eval x = 1) ∧ (∀ x : ℝ, (t2P 1).eval x = x) ∧
      ∀ (l : ℕ) (x : ℝ),
        ((l : ℝ) + 2) * (t2P (l+2)).eval x =
          (2 * (l : ℝ) + 3) * x * (t2P (l+1)).eval x - ((l : ℝ) + 1) * (t2P l).eval x := SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialRecurrence.main

theorem t2_cd :
    (∀ x : ℝ, (t2P 0).eval x = 1) → (∀ x : ℝ, (t2P 1).eval x = x) →
    (∀ (l : ℕ) (x : ℝ), ((l : ℝ) + 2) * (t2P (l+2)).eval x =
      (2 * (l : ℝ) + 3) * x * (t2P (l+1)).eval x - ((l : ℝ) + 1) * (t2P l).eval x) →
    ∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x = t2N L * ((t2P L).eval x - (t2P (L+1)).eval x) := SphereLib.Internal.Foundations.TotalVarianceLaw.ChristoffelDarbouxKernelIdentity.main

theorem t2_j_initial :
    ∀ r ∈ Set.Ioo (0 : ℝ) Real.pi,
      t2J 0 r = Real.pi / Real.sqrt 2 ∧ t2J 1 r = Real.cos r * (Real.pi / Real.sqrt 2) := SphereLib.Internal.Foundations.TotalVarianceLaw.InitialKernelValues.main

theorem t2_j_recurrence :
    ∀ (l : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) Real.pi →
      ((l : ℝ) + 2) * t2J (l+2) r =
        (2 * (l : ℝ) + 3) * Real.cos r * t2J (l+1) r - ((l : ℝ) + 1) * t2J l r := SphereLib.Internal.Foundations.TotalVarianceLaw.KernelThreeTermRecurrence.main

theorem t2_j_difference :
    ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) Real.pi →
      t2J L r - t2J (L+1) r = 2 * t2I (t2N L) r := SphereLib.Internal.Foundations.TotalVarianceLaw.AdjacentKernelDifference.main

theorem t2_profile :
    ∃ M > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |t2H r v| ≤ M ∧
        ∃ d : ℝ, HasDerivAt (t2H r) d v ∧ |d| ≤ M) ∧
      t2H r 0 = Real.sin (r/2) / (Real.sqrt r * Real.sqrt (Real.sin r)) ∧
      ∀ n : ℝ, t2I n r = r * t2Osc (t2H r) (n * r) := SphereLib.Internal.Foundations.TotalVarianceLaw.OscillatoryProfileBounds.main

theorem t2_fresnel :
    ∀ T : ℝ, 1 ≤ T →
      |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T := SphereLib.Internal.Foundations.TotalVarianceLaw.FresnelOscillationEstimate.main

theorem t2_osc_error :
    ∀ (h : ℝ → ℝ) (M T : ℝ), 0 ≤ M → 1 ≤ T →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) →
      |t2Osc (fun _ => 1) T - Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 2 / T →
      |t2Osc h T - h 0 * Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 6 * M / T := SphereLib.Internal.Foundations.TotalVarianceLaw.OscillatoryRemainderBound.main

theorem t2_kernel_estimates :
    (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 →
      (1 - Real.cos r) * t2Kernel L r =
        (2 * Real.sqrt 2 / Real.pi) * t2N L * t2I (t2N L) r) →
    (∃ M > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |t2H r v| ≤ M ∧
        ∃ d : ℝ, HasDerivAt (t2H r) d v ∧ |d| ≤ M) ∧
      t2H r 0 = Real.sin (r/2) / (Real.sqrt r * Real.sqrt (Real.sin r)) ∧
      ∀ n : ℝ, t2I n r = r * t2Osc (t2H r) (n * r)) →
    (∀ (h : ℝ → ℝ) (M T : ℝ), 0 ≤ M → 1 ≤ T →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, |h v| ≤ M ∧ ∃ d : ℝ, HasDerivAt h d v ∧ |d| ≤ M) →
      |t2Osc h T - h 0 * Real.sqrt (Real.pi / T) * Real.sin (T - Real.pi / 4)| ≤ 6 * M / T) →
    ∃ C > 0, ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 →
      |t2Kernel L r| ≤ C * t2N L / r ∧
      (1 / t2N L ≤ r → |t2Kernel L r - t2Amp L r * t2Phase L r| ≤ C / r ^ 2) := SphereLib.Internal.Foundations.TotalVarianceLaw.KernelOscillationEstimate.main

theorem t2_legendre_norm :
    ∀ l : ℕ, (∫ x in (-1 : ℝ)..1, (t2P l).eval x ^ 2) = 2 / (2 * (l : ℝ) + 1) := SphereLib.Internal.Foundations.TotalVarianceLaw.LegendrePolynomialNorm.main

theorem t2_far :
    ∀ (Θ a : ℝ), Real.cos Θ ∈ Set.Icc (0 : ℝ) 1 → a ∈ Set.Ioc (0 : ℝ) 1 →
      (∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x =
        t2N L * ((t2P L).eval x - (t2P (L+1)).eval x)) →
      (∀ l : ℕ, (∫ x in (-1 : ℝ)..1, (t2P l).eval x ^ 2) = 2 / (2 * (l : ℝ) + 1)) →
      ∃ C > 0, ∀ L : ℕ, |∫ r in a..Real.pi, t2Power Θ L r| ≤ C * t2N L := SphereLib.Internal.Foundations.TotalVarianceLaw.FarFieldKernelBound.main

theorem t2_middle :
    ∀ (Θ a B : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 → 0 < B →
      (∀ r ∈ Set.Ioc (0 : ℝ) a,
        |t2Weight (Real.cos Θ) r| ≤ B * r ^ 2 ∧
        |t2Area (Real.cos Θ) r / (4 * Real.pi ^ 2 * Real.sin (r/2)^2) - 2 * t2K Θ / r| ≤ B) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |t2Kernel L r - t2Amp L r * t2Phase L r| ≤ B / r ^ 2) →
      ∃ C > 0, ∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |t2Power Θ L r - 2 * t2K Θ * t2N L * t2Phase L r ^ 2 / r| ≤
          C * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2) := SphereLib.Internal.Foundations.TotalVarianceLaw.MiddleRegionKernelBound.main

theorem t2_power_integrable :
    ∀ (Θ : ℝ) (L : ℕ), Real.cos Θ ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (t2Power Θ L) MeasureTheory.volume 0 Real.pi := SphereLib.Internal.Foundations.TotalVarianceLaw.CapKernelPowerIntegrability.main

theorem t2_log_osc :
    ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ L : ℕ, 1 / t2N L ≤ a →
      |(∫ r in (1 / t2N L)..a, t2Phase L r ^ 2 / r) - (1/2) * Real.log (t2N L)| ≤ C := SphereLib.Internal.Foundations.TotalVarianceLaw.LogarithmicOscillationIntegral.main

theorem t2_integrate_budget :
    ∀ (w : ℕ → ℝ → ℝ) (a B k : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 → 0 < B →
      (∀ L : ℕ, IntervalIntegrable (w L) MeasureTheory.volume 0 Real.pi) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a →
        r ≤ 1 / t2N L → |w L r| ≤ B * t2N L ^ 2) →
      (∀ L : ℕ, |∫ r in a..Real.pi, w L r| ≤ B * t2N L) →
      (∀ (L : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) a → 1 / t2N L ≤ r →
        |w L r - 2 * k * t2N L * t2Phase L r ^ 2 / r| ≤
          B * (t2N L + Real.sqrt (t2N L) / (r * Real.sqrt r) + 1 / r ^ 2)) →
      (∀ L : ℕ, 1 / t2N L ≤ a →
        |(∫ r in (1 / t2N L)..a, t2Phase L r ^ 2 / r) - (1/2) * Real.log (t2N L)| ≤ B) →
      ∃ C > 0, ∀ L : ℕ, 1 / t2N L ≤ a →
        |(∫ r in (0 : ℝ)..Real.pi, w L r) - k * t2N L * Real.log (t2N L)| ≤ C * t2N L := SphereLib.Internal.Foundations.TotalVarianceLaw.SingularIntegralBudget.main

theorem t2_normalize :
    ∀ (V : ℕ → ℝ) (a C k : ℝ), 0 < a → 0 < C →
      (∀ L : ℕ, 1 / t2N L ≤ a → |V L - k * t2N L * Real.log (t2N L)| ≤ C * t2N L) →
      Filter.Tendsto (fun L : ℕ => V L / ((L : ℝ) * Real.log L)) Filter.atTop (nhds k) := SphereLib.Internal.Foundations.TotalVarianceLaw.LogarithmicGrowthNormalization.main

theorem t2_degree_coef (l m : ℕ) (x y : ℝ) (hm : m ≤ l)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    t2Coef (fun φ => (t2P l).eval (t2Dot x y φ)) m =
      2 * (SphereLib.Slepian.assocLegendreN l m x * SphereLib.Slepian.assocLegendreN l m y) /
        (2 * (l : ℝ) + 1) := by
  obtain ⟨q, hq, hq1⟩ := t2_mode_polynomial (t2P l) m x hx
  have hqe := t2_project_ode l m x q hx
    (fun z hz φ => t2_zonal_ode l x z φ hx hz (t2_legendre_ode l 0)) hq
  have he := t2_legendre_endpoint l m hm
  have hn : (t2D l m).eval 1 ≠ 0 := by rw [he]; positivity
  let b := t2Rho x ^ m * (t2D l m).eval x / (2 ^ m * (m.factorial : ℝ)) / (t2D l m).eval 1
  have hb : t2Op m (Polynomial.C b * t2D l m) +
      Polynomial.C (t2Eig l m) * (Polynomial.C b * t2D l m) = 0 := by
    have h := t2_legendre_ode l m
    unfold t2Op at h ⊢
    simp only [Polynomial.derivative_C_mul]
    linear_combination Polynomial.C b * h
  have h1 : q.eval 1 = (Polynomial.C b * t2D l m).eval 1 := by
    change q.eval 1 = _
    change q.eval 1 = t2Rho x ^ m * (t2D l m).eval x / (2 ^ m * (m.factorial : ℝ)) at hq1
    rw [hq1, Polynomial.eval_mul, Polynomial.eval_C]
    exact (div_mul_cancel₀ _ hn).symm
  have heq := t2_op_unique m (t2Eig l m) q _ hqe hb h1
  rw [hq y hy, heq, Polynomial.eval_mul, Polynomial.eval_C]
  exact t2_mode_normalize l m x y hm hx hy he

theorem t2_exact (Θ : ℝ) (L : ℕ) (hc : Real.cos Θ ∈ Set.Icc (-1 : ℝ) 1) :
    SphereLib.Slepian.totalVariance Θ L = ∫ r in (0 : ℝ)..Real.pi, t2Power Θ L r := by
  rw [t2_cross_sum Θ L]
  · exact t2_radialize (t2_slice_swap t2_arcsine) _ _ hc
  · intro m hm
    apply t2_block_cross
    intro i j
    have hi : m ≤ m + (i : ℕ) := Nat.le_add_right _ _
    have hj : m ≤ m + (j : ℕ) := Nat.le_add_right _ _
    rw [t2_orthonormal _ _ _ hi hj]
    simp only [Nat.add_left_cancel_iff, Fin.val_inj]
  · intro x y hx hy
    obtain ⟨hd, hb⟩ := t2_band_coefs L x y hx hy
      (fun l m hm => t2_degree_coef l m x y hm hx hy)
    have hp := t2_cos_parseval (t2Q L) L (x * y) (t2Rho x * t2Rho y) hd
    change (∫ φ in (0 : ℝ)..(2 * Real.pi), (t2Q L).eval (t2Dot x y φ) ^ 2) /
      (2 * Real.pi) = _ at hp
    rw [hp]
    simp only [t2Dot] at hb
    rw [hb 0 (Nat.zero_le _)]
    congr 1
    congr 1
    exact Finset.sum_congr rfl (fun m hm => congrArg (fun z : ℝ => z ^ 2) (hb m (Finset.mem_Icc.mp hm).2))

theorem t2_mehler (L : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (t2P L).eval (Real.cos r) = (Real.sqrt 2 / Real.pi) * t2J L r := by
  have hz := t2_j_initial r hr
  have hs : (Real.sqrt 2 / Real.pi) * (Real.pi / Real.sqrt 2) = (1 : ℝ) := by
    field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  induction L using Nat.twoStepInduction with
  | zero => rw [t2_poly_recurrence.1, hz.1, hs]
  | one => rw [t2_poly_recurrence.2.1, hz.2, ← mul_left_comm, hs, mul_one]
  | more l ih₀ ih₁ =>
    have hp := t2_poly_recurrence.2.2 l (Real.cos r)
    have hj := t2_j_recurrence l r hr
    rw [ih₀, ih₁] at hp
    have he : ((l : ℝ) + 2) * ((t2P (l + 2)).eval (Real.cos r) -
        (Real.sqrt 2 / Real.pi) * t2J (l + 2) r) = 0 := by
      linear_combination hp - (Real.sqrt 2 / Real.pi) * hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

theorem t2_kernel_integral (L : ℕ) (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - Real.cos r) * t2Kernel L r =
      (2 * Real.sqrt 2 / Real.pi) * t2N L * t2I (t2N L) r := by
  have hr' : r ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hr.1, lt_of_le_of_lt hr.2 (by linarith [Real.pi_gt_three])⟩
  rw [t2Kernel, t2_cd t2_poly_recurrence.1 t2_poly_recurrence.2.1 t2_poly_recurrence.2.2,
    t2_mehler L r hr', t2_mehler (L+1) r hr', ← mul_sub, t2_j_difference L r hr']
  ring

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.TotalVarianceLaw Θ := by
  intro Θ hΘ hΘ'
  have hc₀ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Θ) hΘ'
  have hc₁ : Real.cos Θ < 1 := by
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show Θ ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hΘ.le, by linarith [Real.pi_pos]⟩) hΘ
    simpa using h
  have hc : Real.cos Θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₀, hc₁.le⟩
  have he := t2_exact Θ
    -- Endpoints contribute no mass to any of the slice integrals.
  obtain ⟨a, ha, W, hW, hw⟩ := t2_weight_shape Θ hΘ hΘ' (t2_cap_squeeze _ ⟨hc₀, hc₁⟩)
  obtain ⟨A, hA, hk⟩ := t2_kernel_estimates t2_kernel_integral t2_profile
    (fun h M T hM hT hh => t2_osc_error h M T hM hT hh (t2_fresnel T hT))
  obtain ⟨F, hF, hf⟩ := t2_far Θ a hc ha
    (t2_cd t2_poly_recurrence.1 t2_poly_recurrence.2.1 t2_poly_recurrence.2.2) t2_legendre_norm
  obtain ⟨E, hE, hm⟩ := t2_middle Θ a (W + A) ha (by positivity)
    (fun r hr => ⟨(hw r hr).1.trans (by gcongr; linarith), (hw r hr).2.trans (by linarith)⟩)
    (fun L r hr hrL => ((hk L r ⟨hr.1, hr.2.trans ha.2⟩).2 hrL).trans
      (by gcongr; linarith))
  obtain ⟨G, hG, hg⟩ := t2_log_osc a ha
  let B := W * A ^ 2 + F + E + G
  have hB : 0 < B := by dsimp [B]; positivity
  have hb₁ : W * A ^ 2 ≤ B := by dsimp [B]; linarith
  have hb₂ : F ≤ B := by dsimp [B]; linarith [show 0 ≤ W * A ^ 2 by positivity]
  have hb₃ : E ≤ B := by dsimp [B]; linarith [show 0 ≤ W * A ^ 2 by positivity]
  have hb₄ : G ≤ B := by dsimp [B]; linarith [show 0 ≤ W * A ^ 2 by positivity]
  have hsmall (L : ℕ) (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) a) (_ : r ≤ 1 / t2N L) :
      |t2Power Θ L r| ≤ B * t2N L ^ 2 := by
    have hn : 0 ≤ t2N L := by unfold t2N; positivity
    have hx := (hk L r ⟨hr.1, hr.2.trans ha.2⟩).1
    have hr' : 0 < r := hr.1
    have hs : t2Kernel L r ^ 2 ≤ (A * t2N L / r) ^ 2 := by
      rw [← sq_abs (t2Kernel L r)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc
      |t2Power Θ L r| = |t2Weight (Real.cos Θ) r| * t2Kernel L r ^ 2 := by
        rw [t2Power, abs_mul, abs_of_nonneg (sq_nonneg (t2Kernel L r))]
      _ ≤ (W * r ^ 2) * (A * t2N L / r) ^ 2 := by gcongr; exact (hw r hr).1
      _ = (W * A ^ 2) * t2N L ^ 2 := by field_simp <;> ring
      _ ≤ B * t2N L ^ 2 := mul_le_mul_of_nonneg_right hb₁ (sq_nonneg _)
  obtain ⟨C, hC, hbud⟩ := t2_integrate_budget (t2Power Θ) a B (t2K Θ) ha hB
    (fun L => t2_power_integrable Θ L hc) hsmall
    (fun L => (hf L).trans (mul_le_mul_of_nonneg_right hb₂ (by unfold t2N; positivity)))
    (fun L r hr hrL => by
      have hn : 0 ≤ t2N L := by unfold t2N; positivity
      have hr' : 0 < r := hr.1
      exact (hm L r hr hrL).trans (mul_le_mul_of_nonneg_right hb₃ (by positivity)))
    (fun L hL => (hg L hL).trans hb₄)
  exact t2_normalize (SphereLib.Slepian.totalVariance Θ) a C (t2K Θ) ha.1 hC
    (fun L hL => by rw [he L ⟨by linarith, hc₁.le⟩]; exact hbud L hL)


end SphereLib.Internal.Foundations.TotalVarianceLaw
