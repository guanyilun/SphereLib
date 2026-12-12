import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
import SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
open Matrix

/-! leaf COMPCROSS_whole of blueprint COMPCROSS -/

namespace SphereLib.Internal.Crossing.ComplementCrossingBound

-- COMPCROSS_whole: crossingBound Ω P → crossingBound Ωᶜ P (GT §3, complement symmetry)

noncomputable def cboxM : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)).prod
    (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))

-- |a| * |b| * |c| * |d| * |e| <= M when four factors are <= 1 and one is <= M
theorem comp_abs5 {a b c d e M : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ M)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (hM : 0 ≤ M) : |a * b * c * d * e| ≤ M := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 : |a| * |b| ≤ 1 := by
    have h := mul_le_mul ha hb (abs_nonneg b) (by linarith [abs_nonneg a])
    simpa using h
  have h2 : |d| * |e| ≤ 1 := by
    have h := mul_le_mul hd he (abs_nonneg e) (by linarith [abs_nonneg d])
    simpa using h
  have h3 : |c| * (|d| * |e|) ≤ M := by
    have h := mul_le_mul hc h2 (by positivity : 0 ≤ |d| * |e|) (by linarith [abs_nonneg c])
    simpa using h
  have h4 : |a| * |b| * (|c| * (|d| * |e|)) ≤ M := by
    have h := mul_le_mul h1 h3 (by positivity) (by linarith [abs_nonneg a, abs_nonneg b])
    simpa using h
  have h5 : |a| * |b| * |c| * |d| * |e| = |a| * |b| * (|c| * (|d| * |e|)) := by ring
  rw [h5]; exact h4

-- the indicator of a set and its complement sum to one
theorem comp_chi_compl (Ω : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    (Ωᶜ).indicator (fun _ => (1 : ℝ)) x = 1 - Ω.indicator (fun _ => (1 : ℝ)) x :=
  SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_chi_compl Ω x

-- the indicator is 0 or 1, so it and 1 minus it have absolute value <= 1
theorem comp_ind_bound (Ω : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    |Ω.indicator (fun _ => (1 : ℝ)) x| ≤ 1 ∧ |1 - Ω.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx (fun _ => (1 : ℝ))]
    constructor <;> norm_num
  · rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ))]
    constructor <;> norm_num

-- sphereDist is symmetric in its two arguments
theorem comp_dist_swap (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ' = SphereLib.Slepian.sphereDist θ' φ' θ φ := by
  show Real.arccos _ = Real.arccos _
  congr 1
  have h : Real.cos (φ' - φ) = Real.cos (φ - φ') := by
    rw [show (φ' - φ) = -(φ - φ') from (neg_sub φ φ').symm, Real.cos_neg]
  rw [h]
  ring

-- the crossing integrand of the complement is the crossing integrand of the set with swapped points
theorem comp_ptwise (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) :
    (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' =
    Ω.indicator (fun _ => (1 : ℝ)) (θ', φ') * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)) *
      g (SphereLib.Slepian.sphereDist θ' φ' θ φ) * Real.sin θ' * Real.sin θ := by
  rw [comp_chi_compl Ω (θ, φ), comp_chi_compl Ω (θ', φ'), comp_dist_swap]
  have h1 : (1 : ℝ) - (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) = Ω.indicator (fun _ => (1 : ℝ)) (θ', φ') :=
    sub_sub_cancel _ _
  rw [h1]
  ring

-- measurability of the 4-variable geodesic distance map
theorem comp_dist_meas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hc : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.arccos (Real.cos w.1.1 * Real.cos w.2.1 +
        Real.sin w.1.1 * Real.sin w.2.1 * Real.cos (w.1.2 - w.2.2))) := by
    fun_prop
  have h : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.arccos (Real.cos w.1.1 * Real.cos w.2.1 +
          Real.sin w.1.1 * Real.sin w.2.1 * Real.cos (w.1.2 - w.2.2))) := by
    funext w
    show Real.arccos _ = Real.arccos _
    rfl
  rw [h]
  exact hc.measurable

-- measurability of the 4-variable crossing integrand of the set Ω
theorem comp_full_meas (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ) (hg : Measurable g) (hΩ : MeasurableSet Ω) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2) *
      (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2)) *
      g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.1.1 * Real.sin w.2.1) := by
  have hchi : Measurable (Ω.indicator (fun _ => (1 : ℝ))) :=
    Measurable.indicator (f := fun _ : ℝ × ℝ => (1 : ℝ)) (s := Ω) measurable_const hΩ
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Ω.indicator (fun _ => (1 : ℝ)) (w.1.1, w.1.2)) :=
    hchi.comp measurable_fst
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (1 - Ω.indicator (fun _ => (1 : ℝ)) (w.2.1, w.2.2))) :=
    measurable_const.sub (hchi.comp measurable_snd)
  have h3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) :=
    hg.comp comp_dist_meas
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have h5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  exact (((h1.mul h2).mul h3).mul h4).mul h5

-- box integrability for a 2-variable function
theorem comp_box2 (H : ℝ → ℝ → ℝ) (hM : Measurable (Function.uncurry H)) (M : ℝ)
    (hB : ∀ x y, |H x y| ≤ M) : MeasureTheory.Integrable (Function.uncurry H) cboxM := by
  have hI : MeasureTheory.IntegrableOn (Function.uncurry H)
      (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) (MeasureTheory.volume.prod MeasureTheory.volume) :=
    SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.integrableOn_bdd
      (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)
      (hM.aestronglyMeasurable)
      (by
        rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (M := M) (fun z _h => by
        show |H z.1 z.2| ≤ M
        exact hB z.1 z.2)
  have hI' : MeasureTheory.Integrable (Function.uncurry H)
      ((MeasureTheory.volume.prod MeasureTheory.volume).restrict
        (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))) := hI
  rw [← MeasureTheory.Measure.prod_restrict (Set.Ioc 0 Real.pi) (Set.Ioc 0 (2 * Real.pi))] at hI'
  exact hI'

-- box integrability for the 4-variable function on the doubled box
theorem comp_box4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)) (M : ℝ)
    (hB : ∀ θ φ θ' φ', |F θ φ θ' φ'| ≤ M) :
    MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod cboxM cboxM) := by
  have hI : MeasureTheory.IntegrableOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      ((Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)))
      ((MeasureTheory.volume.prod MeasureTheory.volume).prod
        (MeasureTheory.volume.prod MeasureTheory.volume)) :=
    SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.integrableOn_bdd
      (MeasurableSet.prod (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)
        (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc))
      (hM.aestronglyMeasurable)
      (by
        rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioc,
          Real.volume_Ioc]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
      (M := M) (fun z _h => by
        show |F z.1.1 z.1.2 z.2.1 z.2.2| ≤ M
        exact hB z.1.1 z.1.2 z.2.1 z.2.2)
  have hI' : MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      (((MeasureTheory.volume.prod MeasureTheory.volume).prod
        (MeasureTheory.volume.prod MeasureTheory.volume)).restrict
        ((Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
          (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)))) := hI
  rw [← MeasureTheory.Measure.prod_restrict
        (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))
        (Set.Ioc 0 Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))] at hI'
  rw [← MeasureTheory.Measure.prod_restrict (Set.Ioc 0 Real.pi) (Set.Ioc 0 (2 * Real.pi))] at hI'
  show MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
    (MeasureTheory.Measure.prod
      ((MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))))
      ((MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
  exact hI'

-- inner pair: product integral = double interval integral
theorem comp_inner2 (H : ℝ → ℝ → ℝ) (hH : MeasureTheory.Integrable (Function.uncurry H) cboxM) :
    (∫ y : ℝ × ℝ, H y.1 y.2 ∂cboxM) =
      (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), H θ' φ') := by
  have hconv : (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), H θ' φ')
      = (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), H θ' φ') := by
    apply intervalIntegral.integral_congr
    intro θ' _h
    exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
  have hconv2 : (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), H θ' φ')
      = (∫ θ' in Set.Ioc 0 Real.pi, ∫ φ' in Set.Ioc 0 (2 * Real.pi), H θ' φ') :=
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi)
  calc (∫ y : ℝ × ℝ, H y.1 y.2 ∂cboxM)
      = (∫ θ' : ℝ, ∫ φ' : ℝ, H θ' φ' ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))) :=
        (MeasureTheory.integral_integral (f := H) hH).symm
    _ = (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), H θ' φ') :=
        (hconv.trans hconv2).symm

-- outer pair: product integral = double interval integral
theorem comp_outer2 (K : ℝ × ℝ → ℝ) (hK : MeasureTheory.Integrable K cboxM) :
    (∫ x : ℝ × ℝ, K x ∂cboxM) =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K (θ, φ)) := by
  have hconv : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K (θ, φ))
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), K (θ, φ)) := by
    apply intervalIntegral.integral_congr
    intro θ _h
    exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
  have hconv2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), K (θ, φ))
      = (∫ θ in Set.Ioc 0 Real.pi, ∫ φ in Set.Ioc 0 (2 * Real.pi), K (θ, φ)) :=
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi)
  calc (∫ x : ℝ × ℝ, K x ∂cboxM)
      = (∫ θ : ℝ, ∫ φ : ℝ, K (θ, φ) ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))
          ∂(MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))) :=
        (MeasureTheory.integral_integral (f := fun θ φ => K (θ, φ)) hK).symm
    _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), K (θ, φ)) :=
        (hconv.trans hconv2).symm

-- the 4-fold iterated interval integral = iterated product integral
theorem comp_iter4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)) (M : ℝ)
    (hB : ∀ θ φ θ' φ', |F θ φ θ' φ'| ≤ M) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') =
      (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM ∂cboxM) := by
  have hSF : MeasureTheory.SFinite cboxM := by unfold cboxM; infer_instance
  have hG : MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod cboxM cboxM) := comp_box4 F hM M hB
  have hK : MeasureTheory.Integrable (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM) cboxM :=
    MeasureTheory.Integrable.integral_prod_left hG
  have hinner : ∀ x : ℝ × ℝ,
      (∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM) =
        (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F x.1 x.2 θ' φ') := by
    intro x
    exact comp_inner2 (fun θ' φ' => F x.1 x.2 θ' φ')
      (comp_box2 (fun θ' φ' => F x.1 x.2 θ' φ')
        (by
          show Measurable (fun z : ℝ × ℝ => F x.1 x.2 z.1 z.2)
          have hz : Measurable (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by fun_prop
          have hcomp : (fun z : ℝ × ℝ => F x.1 x.2 z.1 z.2)
              = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2) ∘ (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by
            funext z; rfl
          rw [hcomp]; exact hM.comp hz)
        M (fun a b => hB x.1 x.2 a b))
  have hK' : MeasureTheory.Integrable
      (fun x : ℝ × ℝ => ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F x.1 x.2 θ' φ') cboxM := by
    have hcomp : (fun x : ℝ × ℝ => ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F x.1 x.2 θ' φ')
        = (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM) := by
      funext x; exact (hinner x).symm
    rw [hcomp]; exact hK
  calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
      = (∫ x : ℝ × ℝ, (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F x.1 x.2 θ' φ') ∂cboxM) :=
        (comp_outer2 (fun x : ℝ × ℝ => ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F x.1 x.2 θ' φ') hK').symm
    _ = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM ∂cboxM) := by
      refine MeasureTheory.integral_congr_ae ?_
      exact MeasureTheory.ae_of_all _ (fun x => (hinner x).symm)

-- Fubini swap of the two (theta, phi) blocks in the 4-fold crossing integral
theorem comp_swap4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)) (M : ℝ)
    (hB : ∀ θ φ θ' φ', |F θ φ θ' φ'| ≤ M) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ' φ' θ φ) := by
  have hSF : MeasureTheory.SFinite cboxM := by unfold cboxM; infer_instance
  have hMs : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.2.1 w.2.2 w.1.1 w.1.2) := by
    have hcomp : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.2.1 w.2.2 w.1.1 w.1.2)
        = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2) ∘ Prod.swap := by
      funext w; rfl
    rw [hcomp]; exact hM.comp measurable_swap
  have h1 := comp_iter4 F hM M hB
  have h2 := comp_iter4 (fun θ φ θ' φ' => F θ' φ' θ φ) hMs M (fun θ φ θ' φ' => hB θ' φ' θ φ)
  have hG : MeasureTheory.Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod cboxM cboxM) := comp_box4 F hM M hB
  have hsw := MeasureTheory.integral_integral_swap
    (f := fun (x y : ℝ × ℝ) => F x.1 x.2 y.1 y.2) (μ := cboxM) (ν := cboxM) hG
  have halpha : (∫ y : ℝ × ℝ, ∫ x : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM ∂cboxM) =
      (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F y.1 y.2 x.1 x.2 ∂cboxM ∂cboxM) := rfl
  calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
      = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM ∂cboxM) := h1
    _ = (∫ y : ℝ × ℝ, ∫ x : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂cboxM ∂cboxM) := hsw
    _ = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F y.1 y.2 x.1 x.2 ∂cboxM ∂cboxM) := halpha
    _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ' φ' θ φ) := h2.symm

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ), MeasurableSet Ω →
    SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.crossingBound Ωᶜ P := by
  intro Ω P hΩ hcb
  intro g hgM hg0 hgB
  obtain ⟨B, hBg⟩ := hgB
  have hBpos : 0 ≤ B := le_trans (hg0 0) (hBg 0)
  set F : ℝ → ℝ → ℝ → ℝ → ℝ := (fun θ φ θ' φ' =>
    Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') with hF
  have hM4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2) := by
    rw [hF]
    exact comp_full_meas Ω g hgM hΩ
  have hB4 : ∀ θ φ θ' φ', |F θ φ θ' φ'| ≤ B := by
    intro θ φ θ' φ'
    rw [hF]
    have ia : |Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)| ≤ 1 := (comp_ind_bound Ω (θ, φ)).1
    have ib : |1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')| ≤ 1 := (comp_ind_bound Ω (θ', φ')).2
    have ic : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| ≤ B := by
      rw [abs_of_nonneg (hg0 _)]
      exact hBg _
    have idd : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have ie : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
    exact comp_abs5 ia ib ic idd ie hBpos
  have key := hcb g hgM hg0 ⟨B, hBg⟩
  have hpt : ∀ θ φ θ' φ', F θ' φ' θ φ =
      (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' := by
    intro θ φ θ' φ'
    rw [hF]
    exact (comp_ptwise Ω g θ φ θ' φ').symm
  have heq1 := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr hpt
  have hsw := comp_swap4 F hM4 B hB4
  calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - (Ωᶜ).indicator (fun _ => (1 : ℝ)) (θ', φ')) *
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ' φ' θ φ) := heq1.symm
    _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') := hsw.symm
    _ ≤ 4 * P * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
      rw [hF]
      exact key


end SphereLib.Internal.Crossing.ComplementCrossingBound
