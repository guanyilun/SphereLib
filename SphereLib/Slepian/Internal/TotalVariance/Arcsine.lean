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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.Arcsine`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Arcsine

theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), 0 < b → Measurable f → (∃ M, ∀ u, |f u| ≤ M) →
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (a + b * Real.cos φ)) =
        ∫ u, f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u := by
  intro a b f hb hf hbounded
  rcases hbounded with ⟨M, hM⟩
  let h : ℝ → ℝ := fun φ => f (a + b * Real.cos φ)
  let S : Set ℝ := Set.Ioo (a - b) (a + b)
  let F : ℝ → ℝ := fun u => Real.arccos ((u - a) / b)
  have hcont : Continuous (fun φ : ℝ => a + b * Real.cos φ) :=
    continuous_const.add (continuous_const.mul Real.continuous_cos)
  have hmeas : Measurable h := hf.comp hcont.measurable
  have hnorm : ∀ φ, ‖h φ‖ ≤ M := by
    intro φ
    simpa [h, Real.norm_eq_abs] using hM (a + b * Real.cos φ)
  have hIoc (c d : ℝ) : MeasureTheory.IntegrableOn h (Set.Ioc c d) := by
    apply MeasureTheory.Measure.integrableOn_of_bounded (μ := MeasureTheory.volume) (s := Set.Ioc c d)
    · exact measure_Ioc_lt_top.ne
    · exact hmeas.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => hnorm x)
  have hI (c d : ℝ) (hcd : c ≤ d) : IntervalIntegrable h MeasureTheory.volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact hIoc c d
  have hreflectPt (φ : ℝ) : h (2 * Real.pi - φ) = h φ := by
    simp [h, Real.cos_two_pi_sub]
  have hreflect : (∫ φ in Real.pi..(2 * Real.pi), h φ) = ∫ φ in (0 : ℝ)..Real.pi, h φ := by
    calc
      (∫ φ in Real.pi..(2 * Real.pi), h φ) =
          ∫ φ in Real.pi..(2 * Real.pi), h (2 * Real.pi - φ) := by
        apply intervalIntegral.integral_congr
        intro φ _
        exact (hreflectPt φ).symm
      _ = ∫ φ in (0 : ℝ)..Real.pi, h φ := by
        simpa only [show 2 * Real.pi - 2 * Real.pi = 0 by ring,
          show 2 * Real.pi - Real.pi = Real.pi by ring] using
          (intervalIntegral.integral_comp_sub_left (f := h) (a := Real.pi) (b := 2 * Real.pi)
            (d := 2 * Real.pi))
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi), h φ) =
      2 * (∫ φ in (0 : ℝ)..Real.pi, h φ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI 0 Real.pi (le_of_lt Real.pi_pos))
      (hI Real.pi (2 * Real.pi) (by nlinarith [Real.pi_pos]))]
    rw [hreflect]
    ring
  have hsupport (u : ℝ) : (u - a) ^ 2 < b ^ 2 ↔ u ∈ S := by
    change (u - a) ^ 2 < b ^ 2 ↔ a - b < u ∧ u < a + b
    constructor
    · intro hs
      have habs : |u - a| < b := by
        apply (sq_lt_sq₀ (abs_nonneg (u - a)) hb.le).mp
        simpa [sq_abs] using hs
      have habs' := abs_lt.mp habs
      constructor <;> linarith
    · rintro ⟨hu₁, hu₂⟩
      have habs : |u - a| < b := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hs : |u - a| ^ 2 < b ^ 2 :=
        (sq_lt_sq₀ (abs_nonneg (u - a)) hb.le).mpr habs
      simpa [sq_abs] using hs
  have hargBounds (u : ℝ) (hu : u ∈ S) :
      -1 < (u - a) / b ∧ (u - a) / b < 1 := by
    have hu' : a - b < u ∧ u < a + b := hu
    constructor
    · apply (lt_div_iff₀ hb).2
      nlinarith
    · apply (div_lt_iff₀ hb).2
      nlinarith
  have hImage : F '' S = Set.Ioo (0 : ℝ) Real.pi := by
    ext φ
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hx := hargBounds u hu
      exact ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
    · intro hφ
      have hcoslo : -1 < Real.cos φ := by
        have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hφ.1) le_rfl hφ.2
        simpa using hh
      have hcoshi : Real.cos φ < 1 := by
        have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (le_of_lt hφ.2) hφ.1
        simpa using hh
      refine ⟨a + b * Real.cos φ, ?_, ?_⟩
      · change a - b < a + b * Real.cos φ ∧ a + b * Real.cos φ < a + b
        constructor <;> nlinarith [mul_pos hb (show 0 < Real.cos φ + 1 by linarith),
          mul_pos hb (show 0 < 1 - Real.cos φ by linarith)]
      · dsimp [F]
        have hquot : (a + b * Real.cos φ - a) / b = Real.cos φ := by
          field_simp [hb.ne'] <;> ring
        rw [hquot, Real.arccos_cos (le_of_lt hφ.1) (le_of_lt hφ.2)]
  have hInject : Set.InjOn F S := by
    intro u hu v hv huv
    have huB := hargBounds u hu
    have hvB := hargBounds v hv
    have heq : (u - a) / b = (v - a) / b :=
      (Real.arccos_inj (le_of_lt huB.1) (le_of_lt huB.2)
        (le_of_lt hvB.1) (le_of_lt hvB.2)).mp huv
    field_simp [hb.ne'] at heq
    linarith
  have hargDeriv (u : ℝ) :
      HasDerivAt (fun x : ℝ => (x - a) / b) (1 / b) u := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const a).div_const b
  have hDeriv (u : ℝ) (hu : u ∈ S) :
      HasDerivWithinAt F (-(1 / Real.sqrt (1 - ((u - a) / b) ^ 2) * (1 / b))) S u := by
    have hx := hargBounds u hu
    have hx1 : (u - a) / b ≠ -1 := ne_of_gt (by linarith [hx.1])
    have hx2 : (u - a) / b ≠ 1 := ne_of_lt hx.2
    have hh := (Real.hasDerivAt_arccos hx1 hx2).comp u (hargDeriv u)
    simpa [F, Function.comp_def, mul_assoc] using hh.hasDerivWithinAt
  have hDerivAbs (u : ℝ) (hu : u ∈ S) :
      |-(1 / Real.sqrt (1 - ((u - a) / b) ^ 2) * (1 / b))| =
        1 / Real.sqrt (b ^ 2 - (u - a) ^ 2) := by
    have hx := hargBounds u hu
    have hq : 0 < 1 - ((u - a) / b) ^ 2 := by nlinarith
    have hsq : b ^ 2 - (u - a) ^ 2 = b ^ 2 * (1 - ((u - a) / b) ^ 2) := by
      field_simp [hb.ne'] <;> ring
    have hsqrt : Real.sqrt (b ^ 2 - (u - a) ^ 2) =
        b * Real.sqrt (1 - ((u - a) / b) ^ 2) := by
      rw [hsq, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs, abs_of_pos hb]
    calc
      |-(1 / Real.sqrt (1 - ((u - a) / b) ^ 2) * (1 / b))| =
          (1 / Real.sqrt (1 - ((u - a) / b) ^ 2)) * (1 / b) := by
            rw [abs_neg, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ = 1 / (b * Real.sqrt (1 - ((u - a) / b) ^ 2)) := by
        field_simp [hb.ne'] <;> ring
      _ = 1 / Real.sqrt (b ^ 2 - (u - a) ^ 2) := by rw [← hsqrt]
  have hJac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := F) (f' := fun u => -(1 / Real.sqrt (1 - ((u - a) / b) ^ 2) * (1 / b)))
    (s := S) (g := h) measurableSet_Ioo
    (fun u hu => hDeriv u hu) hInject
  rw [hImage] at hJac
  have hinterval : (∫ φ in (0 : ℝ)..Real.pi, h φ) = ∫ φ in Set.Ioo (0 : ℝ) Real.pi, h φ := by
    rw [intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
    exact MeasureTheory.integral_Ioc_eq_integral_Ioo
  have hJac' : (∫ φ in Set.Ioo (0 : ℝ) Real.pi, h φ) =
      ∫ u in S, f u / Real.sqrt (b ^ 2 - (u - a) ^ 2) := by
    rw [hJac]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hx := hargBounds u hu
    have hcos : Real.cos (Real.arccos ((u - a) / b)) = (u - a) / b :=
      Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
    have hlin : a + b * ((u - a) / b) = u := by
      field_simp [hb.ne'] <;> ring
    change |-(1 / Real.sqrt (1 - ((u - a) / b) ^ 2) * (1 / b))| •
        f (a + b * Real.cos (Real.arccos ((u - a) / b))) =
      f u / Real.sqrt (b ^ 2 - (u - a) ^ 2)
    rw [hDerivAbs u hu, hcos, hlin]
    simp only [smul_eq_mul]
    ring
  have hsmall : (∫ φ in (0 : ℝ)..Real.pi, h φ) =
      ∫ u in S, f u / Real.sqrt (b ^ 2 - (u - a) ^ 2) := by
    rw [hinterval, hJac']
  have hIndicator : (fun u => f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u) =
      Set.indicator S (fun u => f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2))) := by
    funext u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu (fun u => f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2)))]
      simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc, (hsupport u).2 hu]
    · have hnot : ¬ (u - a) ^ 2 < b ^ 2 := fun hh => hu ((hsupport u).1 hh)
      rw [Set.indicator_of_notMem hu (fun u => f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2)))]
      simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc, hnot]
  have hglobal : (∫ u, f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u) =
      ∫ u in S, f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2)) := by
    rw [show (fun u => f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u) =
      Set.indicator S (fun u => f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2))) from hIndicator]
    rw [MeasureTheory.integral_indicator measurableSet_Ioo]
  calc
    (∫ φ in (0 : ℝ)..(2 * Real.pi), f (a + b * Real.cos φ)) =
        2 * (∫ φ in (0 : ℝ)..Real.pi, h φ) := by simpa [h] using hsplit
    _ = ∫ u in S, f u * (2 / Real.sqrt (b ^ 2 - (u - a) ^ 2)) := by
      rw [hsmall]
      rw [← MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict S) 2
        (fun u => f u / Real.sqrt (b ^ 2 - (u - a) ^ 2))]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      ring
    _ = ∫ u, f u * SphereLib.Slepian.Internal.TotalVariance.Defs.t2Arc a b u := hglobal.symm


end SphereLib.Slepian.Internal.TotalVariance.Arcsine
