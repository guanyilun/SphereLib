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
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! The proof of `BulkVariance.SincLog.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog.Assemble

lemma sl_sinc_integrand_eq (x : ℝ) :
    Real.sin x ^ 2 / x = x * Real.sinc x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

lemma sl_small_integral_bound {X : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) :
    0 ≤ (∫ z in (0 : ℝ)..X, Real.sin z ^ 2 / z) ∧
      (∫ z in (0 : ℝ)..X, Real.sin z ^ 2 / z) ≤ X := by
  let f : ℝ → ℝ := fun z => z * Real.sinc z ^ 2
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hfint : IntervalIntegrable f MeasureTheory.volume 0 X :=
    hfcont.intervalIntegrable (μ := MeasureTheory.volume) 0 X
  have hge : ∀ z ∈ Set.Icc (0 : ℝ) X, 0 ≤ f z := by
    intro z hz
    dsimp [f]
    exact mul_nonneg hz.1 (sq_nonneg (Real.sinc z))
  have hle : ∀ z ∈ Set.Icc (0 : ℝ) X, f z ≤ 1 := by
    intro z hz
    dsimp [f]
    have hs : Real.sinc z ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one z)
    calc
      z * Real.sinc z ^ 2 ≤ z * 1 := mul_le_mul_of_nonneg_left hs hz.1
      _ ≤ 1 := by simpa using hz.2.trans hX1
  have hnonneg : 0 ≤ (∫ z in (0 : ℝ)..X, f z) :=
    intervalIntegral.integral_nonneg (le_of_lt hX0) hge
  have honeint : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 X :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hX0) hfint honeint hle
  have hconst : (∫ z in (0 : ℝ)..X, (1 : ℝ)) = X := by simp
  have heq : (∫ z in (0 : ℝ)..X, Real.sin z ^ 2 / z) = ∫ z in (0 : ℝ)..X, f z := by
    apply intervalIntegral.integral_congr
    intro z hz
    exact sl_sinc_integrand_eq z
  constructor
  · rw [heq]
    exact hnonneg
  · rw [heq]
    rw [hconst] at hmono
    exact hmono

lemma sl_square_log_bound
    (hsquare : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSquareApply)
    (hsin : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSin2Log)
    (hshift : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slLogShift)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) :
    ∃ D > 0, ∀ L : ℕ, 1 ≤ L → ∀ A ∈ Set.Icc a₀ a₁,
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ)| ≤ D := by
  obtain ⟨Csin, hsin_bound⟩ := hsin
  obtain ⟨Cshift, hshift_bound⟩ := hshift a₀ a₁ ha₀ ha₀₁
  let q : ℝ := 1 / Real.pi ^ 2
  let Dlarge : ℝ := q * (|Csin| + |Cshift| / 2 + 1)
  let Dsmall : ℝ := q * (2 + max 0 (Real.log (1 / a₀)) / 2)
  let D : ℝ := max Dlarge Dsmall
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hDlarge : 0 < Dlarge := by
    dsimp [Dlarge]
    positivity
  have hDsmall : 0 < Dsmall := by
    dsimp [Dsmall]
    positivity
  have hD : 0 < D := lt_of_lt_of_le hDlarge (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro L hL A hA
  have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hk : (L : ℝ) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  have hkpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    linarith
  have hApos : 0 < A := lt_of_lt_of_le ha₀ hA.1
  have hXpos : 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A := mul_pos hkpos hApos
  obtain ⟨R, hR0, hRq, hformula⟩ := hsquare
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) A hkpos hApos
  have hmassdiff :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ) =
        q * ((∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
              Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2) + R := by
    rw [hformula]
    dsimp [q, SphereLib.Slepian.Internal.BulkVariance.Defs.t3c]
    ring
  by_cases hXlarge : 1 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A
  · have hI := hsin_bound _ hXlarge
    have hshift := hshift_bound L hL A hA
    have hI' :
        |(∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
            Real.sin z ^ 2 / z) -
          Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) / 2| ≤ |Csin| :=
      hI.trans (le_abs_self _)
    have hshift' :
        |Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) - Real.log (L : ℝ)| ≤
          |Cshift| := hshift.trans (le_abs_self _)
    have hIlog :
        |(∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
            Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2| ≤ |Csin| + |Cshift| / 2 := by
      calc
        _ = |((∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                Real.sin z ^ 2 / z) -
              Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) / 2) +
              (Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) -
                Real.log (L : ℝ)) / 2| := by congr 1 <;> ring
        _ ≤ |(∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                Real.sin z ^ 2 / z) -
              Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) / 2| +
              |(Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) -
                Real.log (L : ℝ)) / 2| := by
          exact abs_add_le _ _
        _ ≤ |Csin| + |Cshift| / 2 := by
          have ht :
              |(Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) -
                Real.log (L : ℝ)) / 2| ≤ |Cshift| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right hshift' (by norm_num)
          exact add_le_add hI' ht
    have hRabs : |R| ≤ q := by rw [abs_of_nonneg hR0]; exact hRq
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ)|
          = |q * ((∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                    Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2) + R| := by rw [hmassdiff]
      _ ≤ |q| * |(∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                    Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2| + |R| := by
          calc
            |q * ((∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                    Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2) + R|
                ≤ |q * ((∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                    Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2)| + |R| :=
                  abs_add_le _ _
            _ = |q| * |(∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                    Real.sin z ^ 2 / z) - Real.log (L : ℝ) / 2| + |R| := by rw [abs_mul]
      _ ≤ q * (|Csin| + |Cshift| / 2) + q := by
          rw [abs_of_pos hq]
          exact add_le_add (mul_le_mul_of_nonneg_left hIlog (le_of_lt hq)) hRabs
      _ = Dlarge := by dsimp [Dlarge]; ring
      _ ≤ D := le_max_left _ _
  · have hXsmall : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A < 1 := lt_of_not_ge hXlarge
    have hI := sl_small_integral_bound hXpos (le_of_lt hXsmall)
    have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hLreal
    have hLpos : 0 < (L : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hLreal
    have hlogLk : Real.log (L : ℝ) ≤ Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) :=
      Real.log_le_log hLpos hk
    have hlogA : Real.log a₀ ≤ Real.log A := Real.log_le_log ha₀ hA.1
    have hlogprod : Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) + Real.log A < 0 := by
      have htmp : Real.log (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A) < 0 := by
        have htmp' := Real.log_lt_log hXpos hXsmall
        simpa using htmp'
      rw [Real.log_mul hkpos.ne' hApos.ne'] at htmp
      exact htmp
    have hloginv : Real.log (1 / a₀) = -Real.log a₀ := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) ha₀.ne']
      simp
    have hlogLupper : Real.log (L : ℝ) ≤ max 0 (Real.log (1 / a₀)) := by
      calc
        Real.log (L : ℝ) ≤ -Real.log a₀ := by linarith [hlogLk, hlogA, hlogprod]
        _ = Real.log (1 / a₀) := hloginv.symm
        _ ≤ max 0 (Real.log (1 / a₀)) := le_max_right _ _
    have hRabs : |R| ≤ q := by rw [abs_of_nonneg hR0]; exact hRq
    have hmass0 :
        0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A := by
      rw [hformula]
      exact add_nonneg (mul_nonneg (by positivity) hI.1) hR0
    have hmassupper :
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A ≤ 2 * q := by
      rw [hformula]
      calc
        (1 / Real.pi ^ 2) * (∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
            Real.sin z ^ 2 / z) + R ≤ (1 / Real.pi ^ 2) * 1 + q := by
              have hIle : (∫ z in (0 : ℝ)..(SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L * A),
                  Real.sin z ^ 2 / z) ≤ 1 := hI.2.trans (le_of_lt hXsmall)
              exact add_le_add
                (mul_le_mul_of_nonneg_left hIle (by positivity)) hRq
        _ = 2 * q := by dsimp [q] <;> ring
    have htarget0 : 0 ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ) := by
      dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3c] <;> positivity
    have hloghalf : Real.log (L : ℝ) / 2 ≤ max 0 (Real.log (1 / a₀)) / 2 := by
      linarith [hlogLupper]
    have htargetle :
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ) ≤
          q * (max 0 (Real.log (1 / a₀)) / 2) := by
      calc
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ) =
            q * (Real.log (L : ℝ) / 2) := by
              dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3c, q] <;> ring
        _ ≤ q * (max 0 (Real.log (1 / a₀)) / 2) :=
          mul_le_mul_of_nonneg_left hloghalf (le_of_lt hq)
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ)|
          ≤ |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
                  (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A| +
              |SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ)| := abs_sub _ _
      _ = SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
                (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 A 0 A +
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ) := by
          rw [abs_of_nonneg hmass0, abs_of_nonneg htarget0]
      _ ≤ 2 * q + q * (max 0 (Real.log (1 / a₀)) / 2) := add_le_add hmassupper htargetle
      _ = Dsmall := by dsimp [Dsmall]; ring
      _ ≤ D := le_max_right _ _

theorem main
    (hSandwich : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSandwich)
    (hSquare : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSquareApply)
    (hSin : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSin2Log)
    (hShift : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slLogShift) :
    ∀ a₀ a₁ : ℝ, 0 < a₀ → a₀ ≤ a₁ →
      ∃ B > 0, ∀ L : ℕ, 1 ≤ L → ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc a₀ a₁,
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) 0 a 0 b -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3c * Real.log (L : ℝ)| ≤ B := by
  intro a₀ a₁ ha₀ ha₀₁
  obtain ⟨D, hD, hbound⟩ := sl_square_log_bound hSquare hSin hShift ha₀ ha₀₁
  refine ⟨D, hD, ?_⟩
  intro L hL a ha b hb
  have hKcont :
      Continuous (Function.uncurry
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L))) := by
    fun_prop [SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc]
  have hsand := hSandwich
    (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)) a₀ a₁ a b
    (le_of_lt ha₀) ha.1 ha.2 hb.1 hb.2 hKcont
  have hleft := hbound L hL a₀ (Set.left_mem_Icc.mpr ha₀₁)
  have hright := hbound L hL a₁ (Set.right_mem_Icc.mpr ha₀₁)
  have hleft_bounds := (abs_le.mp hleft)
  have hright_bounds := (abs_le.mp hright)
  apply abs_le.mpr
  constructor
  · linarith [hsand.1, hleft_bounds.1]
  · linarith [hsand.2, hright_bounds.2]


end SphereLib.Slepian.Internal.BulkVariance.SincLog.Assemble
