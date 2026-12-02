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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.OpticalSubstitution`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.OpticalSubstitution

theorem main : ∀ Θ d k B : ℝ, 0 < d → 0 < B → ∀ q : ℝ → ℝ,
    ContinuousOn q (Set.Icc (Θ - d) (Θ + d)) →
    (∀ t ∈ Set.Icc (Θ - d) (Θ + d), 1 / B ≤ q t ∧ q t ≤ B) →
    ∃ a ∈ Set.Icc (d / B) (d * B), ∃ b ∈ Set.Icc (d / B) (d * B),
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q)
          (Θ - d) Θ Θ (Θ + d) =
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc k) 0 a 0 b := by
  intro Θ d k B hd hB q hq hbounds
  let α : ℝ := Θ - d
  let β : ℝ := Θ + d
  have hαΘ : α ≤ Θ := by dsimp [α]; linarith
  have hΘβ : Θ ≤ β := by dsimp [β]; linarith
  have hαβ : α ≤ β := le_trans hαΘ hΘβ
  let clamp : ℝ → ℝ := fun x => min β (max α x)
  have hclamp_mem (x : ℝ) : clamp x ∈ Set.Icc α β := by
    dsimp [clamp]
    constructor
    · exact le_min hαβ (le_max_left α x)
    · exact min_le_left _ _
  have hclamp_eq {x : ℝ} (hx : x ∈ Set.Icc α β) : clamp x = x := by
    dsimp [clamp]
    rw [max_eq_right hx.1, min_eq_right hx.2]
  let Q : ℝ → ℝ := fun x => q (clamp x)
  have hQcont : Continuous Q := by
    apply hq.comp_continuous
    · dsimp [clamp]
      exact continuous_const.min (continuous_const.max continuous_id)
    · exact hclamp_mem
  have hQeq {x : ℝ} (hx : x ∈ Set.Icc α β) : Q x = q x := by
    dsimp [Q]
    rw [hclamp_eq hx]
  have hQlo (x : ℝ) (hx : x ∈ Set.Icc α β) : 1 / B ≤ Q x := by
    rw [hQeq hx]
    exact (hbounds x (by simpa [α, β] using hx)).1
  have hQhi (x : ℝ) (hx : x ∈ Set.Icc α β) : Q x ≤ B := by
    rw [hQeq hx]
    exact (hbounds x (by simpa [α, β] using hx)).2
  let F : ℝ → ℝ := fun t => ∫ w in t..Θ, Q w
  let G : ℝ → ℝ := fun s => ∫ w in Θ..s, Q w
  let a : ℝ := ∫ t in α..Θ, Q t
  let b : ℝ := ∫ s in Θ..β, Q s
  have hFderiv (t : ℝ) : HasDerivAt F (-Q t) t := by
    dsimp [F]
    exact intervalIntegral.integral_hasDerivAt_left
      (hQcont.intervalIntegrable t Θ)
      (hQcont.aestronglyMeasurable.stronglyMeasurableAtFilter (l := nhds t) (μ := MeasureTheory.volume))
      hQcont.continuousAt
  have hGderiv (s : ℝ) : HasDerivAt G (Q s) s := by
    dsimp [G]
    exact intervalIntegral.integral_hasDerivAt_right
      (hQcont.intervalIntegrable Θ s)
      (hQcont.aestronglyMeasurable.stronglyMeasurableAtFilter (l := nhds s) (μ := MeasureTheory.volume))
      hQcont.continuousAt
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hFderiv t).continuousAt
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hGderiv s).continuousAt
  have hFΘ : F Θ = 0 := by simp [F]
  have hGΘ : G Θ = 0 := by simp [G]
  have hsplit (t s : ℝ) : (∫ w in t..s, Q w) = F t + G s := by
    have h1 : IntervalIntegrable Q MeasureTheory.volume t Θ := hQcont.intervalIntegrable t Θ
    have h2 : IntervalIntegrable Q MeasureTheory.volume Θ s := hQcont.intervalIntegrable Θ s
    dsimp [F, G]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  let H : ℝ → ℝ := fun z => Real.sinc (k * z) ^ 2
  let c : ℝ := k / Real.pi
  let A : ℝ → ℝ → ℝ := fun t s => c ^ 2 * Q t * Q s * H (F t + G s)
  let D : ℝ → ℝ → ℝ := fun x s => c ^ 2 * Q s * H (x + G s)
  let E : ℝ → ℝ → ℝ := fun x y => c ^ 2 * H (x + y)
  have hHcont : Continuous H := by dsimp [H]; fun_prop
  have hDcont (s : ℝ) : Continuous (fun x => D x s) := by dsimp [D]; fun_prop
  have hEcont (x : ℝ) : Continuous (fun y => E x y) := by dsimp [E]; fun_prop
  have hAcont : Continuous (Function.uncurry A) := by
    dsimp [Function.uncurry, A]
    fun_prop
  have hDuncurry : Continuous (Function.uncurry D) := by
    dsimp [Function.uncurry, D]
    fun_prop
  have ha0 : 0 ≤ a := by
    dsimp [a]
    apply intervalIntegral.integral_nonneg hαΘ
    intro t ht
    have hmem : t ∈ Set.Icc α β := ⟨ht.1, le_trans ht.2 hΘβ⟩
    exact le_trans (by positivity : 0 ≤ 1 / B) (hQlo t hmem)
  have hcompactA : MeasureTheory.IntegrableOn (Function.uncurry A)
      (Set.Icc α Θ ×ˢ Set.Icc Θ β) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      hAcont.continuousOn
  have hcompactD : MeasureTheory.IntegrableOn (Function.uncurry D)
      (Set.Icc 0 a ×ˢ Set.Icc Θ β) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      hDuncurry.continuousOn
  have hrectA : MeasureTheory.IntegrableOn (Function.uncurry A)
      (Set.uIoc α Θ ×ˢ Set.uIoc Θ β) :=
    hcompactA.mono_set (by
      rw [Set.uIoc_of_le hαΘ, Set.uIoc_of_le hΘβ]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hrectD : MeasureTheory.IntegrableOn (Function.uncurry D)
      (Set.uIoc 0 a ×ˢ Set.uIoc Θ β) :=
    hcompactD.mono_set (by
      rw [Set.uIoc_of_le ha0, Set.uIoc_of_le hΘβ]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hAtoD (s : ℝ) :
      (∫ t in α..Θ, A t s) = ∫ x in 0..a, D x s := by
    have hraw := intervalIntegral.integral_comp_mul_deriv
      (a := α) (b := Θ) (f := F) (f' := fun t => -Q t) (g := fun x => D x s)
      (fun t ht => hFderiv t)
      (hQcont.neg.continuousOn)
      (hDcont s)
    change (∫ t in α..Θ, D (F t) s * (-Q t)) = _ at hraw
    have hpoint (t : ℝ) : D (F t) s * (-Q t) = -(A t s) := by
      dsimp [D, A]
      ring
    simp_rw [hpoint] at hraw
    rw [show F α = a from rfl, hFΘ] at hraw
    calc
      (∫ t in α..Θ, A t s) = - (∫ t in α..Θ, -(A t s)) := by simp
      _ = - (∫ x in a..0, D x s) := by rw [hraw]
      _ = ∫ x in 0..a, D x s := by rw [intervalIntegral.integral_symm a 0]
  have hBtoE (x : ℝ) :
      (∫ s in Θ..β, D x s) = ∫ y in 0..b, E x y := by
    have hraw := intervalIntegral.integral_comp_mul_deriv
      (a := Θ) (b := β) (f := G) (f' := Q) (g := fun y => E x y)
      (fun s hs => hGderiv s)
      (hQcont.continuousOn)
      (hEcont x)
    change (∫ s in Θ..β, E x (G s) * Q s) = _ at hraw
    have hpoint (s : ℝ) : E x (G s) * Q s = D x s := by
      dsimp [E, D]
      ring
    calc
      (∫ s in Θ..β, D x s) = ∫ s in Θ..β, E x (G s) * Q s := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact (hpoint s).symm
      _ = ∫ y in G Θ..G β, E x y := hraw
      _ = ∫ y in 0..b, E x y := by rw [hGΘ, show G β = b from rfl]
  have hswapA :
      (∫ t in α..Θ, ∫ s in Θ..β, A t s) =
        ∫ s in Θ..β, ∫ t in α..Θ, A t s :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hrectA
  have hswapD :
      (∫ x in 0..a, ∫ s in Θ..β, D x s) =
        ∫ s in Θ..β, ∫ x in 0..a, D x s :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hrectD
  have hcore :
      (∫ t in α..Θ, ∫ s in Θ..β, A t s) =
        ∫ x in 0..a, ∫ y in 0..b, E x y := by
    calc
      (∫ t in α..Θ, ∫ s in Θ..β, A t s) =
          ∫ s in Θ..β, ∫ t in α..Θ, A t s := hswapA
      _ = ∫ s in Θ..β, ∫ x in 0..a, D x s := by
        congr 1
        funext s
        exact hAtoD s
      _ = ∫ x in 0..a, ∫ s in Θ..β, D x s := hswapD.symm
      _ = ∫ x in 0..a, ∫ y in 0..b, E x y := by
        congr 1
        funext x
        exact hBtoE x
  have hboundsA : d / B ≤ a ∧ a ≤ d * B := by
    have hlow : (∫ t in α..Θ, (fun _ : ℝ => 1 / B) t) ≤ ∫ t in α..Θ, Q t :=
      intervalIntegral.integral_mono_on hαΘ
        intervalIntegrable_const
        (hQcont.intervalIntegrable α Θ)
        (fun x hx => hQlo x (Set.Icc_subset_Icc le_rfl hΘβ hx))
    have hhigh : (∫ t in α..Θ, Q t) ≤ ∫ t in α..Θ, (fun _ : ℝ => B) t :=
      intervalIntegral.integral_mono_on hαΘ
        (hQcont.intervalIntegrable α Θ)
        intervalIntegrable_const
        (fun x hx => hQhi x (Set.Icc_subset_Icc le_rfl hΘβ hx))
    constructor <;> dsimp [a] at *
    · simpa [α, intervalIntegral.integral_const, div_eq_mul_inv] using hlow
    · simpa [α, intervalIntegral.integral_const] using hhigh
  have hboundsB : d / B ≤ b ∧ b ≤ d * B := by
    have hlow : (∫ s in Θ..β, (fun _ : ℝ => 1 / B) s) ≤ ∫ s in Θ..β, Q s :=
      intervalIntegral.integral_mono_on hΘβ
        intervalIntegrable_const
        (hQcont.intervalIntegrable Θ β)
        (fun x hx => hQlo x (Set.Icc_subset_Icc hαΘ le_rfl hx))
    have hhigh : (∫ s in Θ..β, Q s) ≤ ∫ s in Θ..β, (fun _ : ℝ => B) s :=
      intervalIntegral.integral_mono_on hΘβ
        (hQcont.intervalIntegrable Θ β)
        intervalIntegrable_const
        (fun x hx => hQhi x (Set.Icc_subset_Icc hαΘ le_rfl hx))
    constructor <;> dsimp [b] at *
    · simpa [β, intervalIntegral.integral_const, div_eq_mul_inv] using hlow
    · simpa [β, intervalIntegral.integral_const] using hhigh
  have hmodel (t s : ℝ) (ht : t ∈ Set.Icc α Θ) (hs : s ∈ Set.Icc Θ β) :
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s) ^ 2 = A t s := by
    have hqt : 0 < q t := by
      have hpos : 0 < 1 / B := one_div_pos.mpr hB
      exact lt_of_lt_of_le hpos ((hbounds t (Set.Icc_subset_Icc le_rfl hΘβ ht)).1)
    have hqs : 0 < q s := by
      have hpos : 0 < 1 / B := one_div_pos.mpr hB
      exact lt_of_lt_of_le hpos ((hbounds s (Set.Icc_subset_Icc hαΘ le_rfl hs)).1)
    have harg : (∫ w in t..s, q w) = F t + G s := by
      rw [intervalIntegral.integral_congr (fun w hw => ?_)]
      · exact hsplit t s
      · have hw' : w ∈ Set.Icc α β := by
          rw [Set.uIcc_of_le (le_trans ht.2 hs.1)] at hw
          exact ⟨le_trans ht.1 hw.1, le_trans hw.2 hs.2⟩
        exact (hQeq hw').symm
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3model, A]
    rw [harg, hQeq (Set.Icc_subset_Icc le_rfl hΘβ ht), hQeq (Set.Icc_subset_Icc hαΘ le_rfl hs)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hqt) (le_of_lt hqs))]
    dsimp [H, c]
    ring
  have hmassL :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q) α Θ Θ β =
        ∫ t in α..Θ, ∫ s in Θ..β, A t s := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc α Θ := by simpa [Set.uIcc_of_le hαΘ] using ht
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc Θ β := by simpa [Set.uIcc_of_le hΘβ] using hs
    exact hmodel t s ht' hs'
  have hmassR :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc k) 0 a 0 b =
        ∫ x in 0..a, ∫ y in 0..b, E x y := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass]
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc, E, H, c]
    ring
  refine ⟨a, ?_, b, ?_, ?_⟩
  · exact hboundsA
  · exact hboundsB
  · calc
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q) α Θ Θ β =
            ∫ t in α..Θ, ∫ s in Θ..β, A t s := hmassL
      _ = ∫ x in 0..a, ∫ y in 0..b, E x y := hcore
      _ = SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3sinc k) 0 a 0 b := hmassR.symm


end SphereLib.Slepian.Internal.BulkVariance.OpticalSubstitution
