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
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! The proof of `BulkVariance.CollarError.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble

lemma ce_q_clamp_continuous {a b : ℝ} (hab : a ≤ b) (q : ℝ → ℝ)
    (hq : ContinuousOn q (Set.Icc a b)) :
    Continuous (fun x : ℝ => q (max a (min b x))) := by
  have hcl : Continuous (fun x : ℝ => max a (min b x)) := by fun_prop
  exact hq.comp_continuous hcl (by
    intro x
    simp only [Set.mem_Icc]
    constructor
    · exact le_max_left _ _
    · exact (max_le_iff).2 ⟨hab, min_le_left _ _⟩)

lemma ce_model_continuous_extension {a b k : ℝ} {q : ℝ → ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Set.Icc a b)) :
    ∃ M : ℝ → ℝ → ℝ, Continuous (Function.uncurry M) ∧
      ∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b → t ≤ s →
        M t s = SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k q t s := by
  let qe : ℝ → ℝ := fun x => q (max a (min b x))
  have hqe : Continuous qe := by
    dsimp [qe]
    exact ce_q_clamp_continuous hab q hq
  let F : ℝ → ℝ := fun x => ∫ w in a..x, qe w
  have hF : Continuous F := by
    dsimp [F]
    apply intervalIntegral.continuous_primitive
    intro x y
    exact hqe.intervalIntegrable (μ := MeasureTheory.volume) x y
  let M : ℝ → ℝ → ℝ := fun t s =>
    Real.sqrt (qe t * qe s) * (k / Real.pi) *
      Real.sinc (k * (F s - F t))
  have hM : Continuous (Function.uncurry M) := by
    dsimp [M]
    fun_prop
  refine ⟨M, hM, ?_⟩
  intro t s ht hs hts
  have hqeq (x : ℝ) (hx : x ∈ Set.Icc a b) : qe x = q x := by
    dsimp [qe]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hqint : (∫ w in t..s, q w) = ∫ w in t..s, qe w := by
    apply intervalIntegral.integral_congr
    intro w hw
    have hw' : w ∈ Set.Icc t s := by
      simpa [Set.uIcc_of_le hts] using hw
    have hwab : w ∈ Set.Icc a b :=
      ⟨le_trans ht.1 hw'.1, le_trans hw'.2 hs.2⟩
    exact (hqeq w hwab).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hqe.intervalIntegrable (μ := MeasureTheory.volume) a t)
    (hqe.intervalIntegrable (μ := MeasureTheory.volume) t s)
  have hprimitive : (∫ w in t..s, qe w) = F s - F t := by
    dsimp [F] at hsplit ⊢
    linarith
  dsimp [M, SphereLib.Slepian.Internal.BulkVariance.Defs.t3model]
  rw [hqeq t ht, hqeq s hs, hqint, hprimitive]

lemma ce_phi_measurable (k t : ℝ) :
    Measurable (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) := by
  dsimp [SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi]
  exact Measurable.ite
    (measurableSet_lt (measurable_id.sub_const t) measurable_const)
    measurable_const (measurable_const.div (measurable_id.sub_const t))

lemma ce_phi_abs_bound {k t s : ℝ} (hk : 0 < k) :
    |SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s| ≤ k ^ 2 + k := by
  by_cases h : s - t < 1 / k
  · rw [SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi, if_pos h]
    rw [abs_of_nonneg (sq_nonneg k)]
    nlinarith [hk]
  · have hrec : 0 < 1 / k := one_div_pos.mpr hk
    have hgap : 0 < s - t := lt_of_lt_of_le hrec (le_of_not_gt h)
    have hinv : 1 / (s - t) ≤ k := by
      calc
        1 / (s - t) ≤ 1 / (1 / k) :=
          one_div_le_one_div_of_le hrec (le_of_not_gt h)
        _ = k := by field_simp
    rw [SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi, if_neg h,
      abs_of_nonneg (one_div_nonneg.mpr (le_of_lt hgap))]
    nlinarith [hinv, sq_nonneg k]

lemma ce_phi_interval_integrable {k t a b : ℝ} (hab : a ≤ b) (hk : 0 < k) :
    IntervalIntegrable (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      MeasureTheory.volume a b := by
  have hm : Measurable (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) :=
    ce_phi_measurable k t
  have hOn : MeasureTheory.IntegrableOn
      (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc a b) MeasureTheory.volume := by
    apply MeasureTheory.Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable
    filter_upwards with s
    simpa only [Real.norm_eq_abs] using ce_phi_abs_bound hk
  change MeasureTheory.IntegrableOn
      (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc a b) MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
      (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc b a) MeasureTheory.volume
  constructor
  · exact hOn
  · have hempty : Set.Ioc b a = ∅ := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hbx, hxa⟩
        exact False.elim (not_lt_of_ge (le_trans hxa hab) hbx)
      · intro h
        cases h
    rw [hempty]
    simp

lemma ce_phi_inner_stronglyMeasurable {k c d : ℝ} (hcd : c ≤ d) :
    MeasureTheory.StronglyMeasurable
      (fun t : ℝ => ∫ s in c..d,
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) := by
  let f : ℝ → ℝ → ℝ := fun t s =>
    SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s
  have hprod : Measurable (Function.uncurry f) := by
    dsimp [Function.uncurry, f, SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi]
    exact Measurable.ite
      (measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const)
      measurable_const (measurable_const.div (measurable_snd.sub measurable_fst))
  have hsm : MeasureTheory.StronglyMeasurable
      (fun t : ℝ => ∫ s, f t s ∂(MeasureTheory.volume.restrict (Set.Ioc c d))) :=
    hprod.stronglyMeasurable.integral_prod_right
  convert hsm using 1
  ext t
  dsimp [f]
  rw [intervalIntegral.integral_of_le hcd]

lemma ce_phi_inner_interval_integrable {k a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hk : 0 < k) :
    IntervalIntegrable
      (fun t : ℝ => ∫ s in c..d,
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      MeasureTheory.volume a b := by
  have hsm := ce_phi_inner_stronglyMeasurable (k := k) hcd
  have hbound : ∀ t : ℝ,
      ‖∫ s in c..d, SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s‖ ≤
        (k ^ 2 + k) * |d - c| := by
    intro t
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s hs => by
        simpa only [Real.norm_eq_abs] using ce_phi_abs_bound hk)
  have hOn : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∫ s in c..d,
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc a b) MeasureTheory.volume := by
    apply MeasureTheory.Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hsm.aestronglyMeasurable
    filter_upwards with t
    exact hbound t
  change MeasureTheory.IntegrableOn
      (fun t : ℝ => ∫ s in c..d,
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc a b) MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ∫ s in c..d,
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      (Set.Ioc b a) MeasureTheory.volume
  constructor
  · exact hOn
  · have hempty : Set.Ioc b a = ∅ := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hbx, hxa⟩
        exact False.elim (not_lt_of_ge (le_trans hxa hab) hbx)
      · intro h
        cases h
    rw [hempty]
    simp

theorem main
    (hModel : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.ceModelBounds)
    (hDom : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.ceDominating)
    (hPoint : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePointwise)
    (hKcont : SphereLib.Slepian.Internal.BulkVariance.Defs.t3Kcont) :
    ∀ Θ δ d : ℝ, Θ ≤ Real.pi / 2 → 0 < d →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B) →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3core Θ δ d B) →
      (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3shell Θ δ d B) →
      ∃ B > 0, ∀ L m : ℕ, SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk Θ δ L m →
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) (Θ - d) Θ Θ (Θ + d) -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m))
            (Θ - d) Θ Θ (Θ + d)| ≤ B := by
  intro Θ δ d hΘ hd hregEx hcoreEx hshellEx
  obtain ⟨Breg, hBreg, hreg⟩ := hregEx
  obtain ⟨Bcore, hBcore, hcore⟩ := hcoreEx
  obtain ⟨Bshell, hBshell, hshell⟩ := hshellEx
  obtain ⟨Cmod, hCmod, hModelBounds⟩ := hModel Breg hBreg
  obtain ⟨Cdom, hCdom, hDomBound⟩ := hDom Θ d hd
  let B : ℝ := max Bcore (max Bshell Cmod)
  let D : ℝ := 3 * B ^ 2 * (d ^ 2 + Cdom)
  let α : ℝ := Θ - d
  let β : ℝ := Θ + d
  have hBpos : 0 < B := by
    dsimp [B]
    exact lt_of_lt_of_le hBcore (le_max_left _ _)
  have hBcoreB : Bcore ≤ B := by
    dsimp [B]
    exact le_max_left _ _
  have hBshellB : Bshell ≤ B := by
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCmodB : Cmod ≤ B := by
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hαΘ : α ≤ Θ := by
    dsimp [α]
    linarith
  have hΘβ : Θ ≤ β := by
    dsimp [β]
    linarith
  have hαβ : α ≤ β := le_trans hαΘ hΘβ
  have hβJ : β ≤ Real.pi / 2 + d := by
    dsimp [β]
    linarith
  have hβgap : β - Θ = d := by dsimp [β]; ring
  have hαgap : Θ - α = d := by dsimp [α]; ring
  have hkhalf (L : ℕ) :
      (1 / 2 : ℝ) ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L := by
    simp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
  refine ⟨D, hDpos, ?_⟩
  intro L m hbulk
  change |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) α Θ Θ β -
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L)
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)) α Θ Θ β| ≤ D
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
  have hkpos : 0 < k := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    positivity
  have hkh := hkhalf L
  have hJ (z : ℝ) (hz : z ∈ Set.Icc α β) :
      z ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    change z ∈ Set.Icc (Θ - d) (Real.pi / 2 + d)
    exact ⟨hz.1, le_trans hz.2 hβJ⟩
  have hregL : SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3r
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) Breg :=
    hreg L m L hbulk (Or.inl rfl)
  have hqcont : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
      (Set.Icc α β) := by
    intro z hz
    exact (hregL z (hJ z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨M, hMcont, hModelEq⟩ :=
    ce_model_continuous_extension hαβ hqcont
      (k := k) (q := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
  have hkcont : Continuous (Function.uncurry (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m)) :=
    hKcont L m
  have hKpow : Continuous (Function.uncurry
      (fun t s : ℝ => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2)) := by
    change Continuous (fun p : ℝ × ℝ =>
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m p.1 p.2 ^ 2)
    exact hkcont.pow 2
  have hMpow : Continuous (Function.uncurry (fun t s : ℝ => M t s ^ 2)) := by
    change Continuous (fun p : ℝ × ℝ => M p.1 p.2 ^ 2)
    exact hMcont.pow 2
  let F : ℝ → ℝ → ℝ := fun t s =>
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2 - M t s ^ 2
  have hFcont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ =>
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m p.1 p.2 ^ 2 - M p.1 p.2 ^ 2)
    exact hKpow.sub hMpow
  have hInnerK : Continuous (fun t : ℝ =>
      ∫ s in Θ..β, SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s : ℝ => SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2)
      hKpow Θ β
  have hInnerM : Continuous (fun t : ℝ => ∫ s in Θ..β, M t s ^ 2) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s : ℝ => M t s ^ 2) hMpow Θ β
  have hInnerF : Continuous (fun t : ℝ => ∫ s in Θ..β, F t s) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s : ℝ => F t s) hFcont Θ β
  have hModelMass :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)) α Θ Θ β =
        ∫ t in α..Θ, ∫ s in Θ..β, M t s ^ 2 := by
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc α Θ := by
      simpa [Set.uIcc_of_le hαΘ] using ht
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc Θ β := by
      simpa [Set.uIcc_of_le hΘβ] using hs
    have htAB : t ∈ Set.Icc α β := ⟨ht'.1, le_trans ht'.2 hΘβ⟩
    have hsAB : s ∈ Set.Icc α β := ⟨le_trans hαΘ hs'.1, hs'.2⟩
    change (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s) ^ 2 = (M t s) ^ 2
    rw [← hModelEq t s htAB hsAB (le_trans ht'.2 hs'.1)]
  have hMassDiff :
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) α Θ Θ β -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)) α Θ Θ β =
        ∫ t in α..Θ, ∫ s in Θ..β, F t s := by
    rw [hModelMass]
    dsimp [SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass]
    rw [← intervalIntegral.integral_sub
      (hInnerK.intervalIntegrable (μ := MeasureTheory.volume) α Θ)
      (hInnerM.intervalIntegrable (μ := MeasureTheory.volume) α Θ)]
    apply intervalIntegral.integral_congr
    intro t ht
    change (∫ s in Θ..β,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2) -
      (∫ s in Θ..β, M t s ^ 2) = ∫ s in Θ..β, F t s
    rw [← intervalIntegral.integral_sub
      (by
        have hsec : Continuous (fun s : ℝ =>
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s ^ 2) := by
          have hpair : Continuous (fun s : ℝ => (t, s)) :=
            continuous_const.prodMk continuous_id
          simpa [Function.uncurry, Function.comp_def] using hKpow.comp hpair
        exact hsec.intervalIntegrable (μ := MeasureTheory.volume) Θ β)
      (by
        have hsec : Continuous (fun s : ℝ => M t s ^ 2) := by
          have hpair : Continuous (fun s : ℝ => (t, s)) :=
            continuous_const.prodMk continuous_id
          simpa [Function.uncurry, Function.comp_def] using hMpow.comp hpair
        exact hsec.intervalIntegrable (μ := MeasureTheory.volume) Θ β)]
  have hFbound : ∀ t ∈ Set.Icc α Θ, ∀ s ∈ Set.Icc Θ β,
      |F t s| ≤ 3 * B ^ 2 *
        (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) := by
    intro t ht s hs
    have htAB : t ∈ Set.Icc α β := ⟨ht.1, le_trans ht.2 hΘβ⟩
    have hsAB : s ∈ Set.Icc α β := ⟨le_trans hαΘ hs.1, hs.2⟩
    have hqBounds : ∀ z ∈ Set.Icc t s,
        1 / Breg ≤ SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z ∧
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m z ≤ Breg := by
      intro z hz
      have hzAB : z ∈ Set.Icc α β :=
        ⟨le_trans htAB.1 hz.1, le_trans hz.2 hsAB.2⟩
      have hzreg := hregL z (hJ z hzAB)
      exact ⟨hzreg.2.1, hzreg.2.2.1⟩
    have hqcontTS : ContinuousOn (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)
        (Set.Icc t s) := hqcont.mono (by
          intro z hz
          exact ⟨le_trans htAB.1 hz.1, le_trans hz.2 hsAB.2⟩)
    have hts : t ≤ s := le_trans ht.2 hs.1
    have hMbounds := hModelBounds k
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s hkpos hts hqBounds hqcontTS
    have hKbound : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s| ≤ B * k := by
      calc
        _ ≤ Bcore * k := hcore L m hbulk t ht s hs
        _ ≤ B * k := mul_le_mul_of_nonneg_right hBcoreB (le_of_lt hkpos)
    have hMbound :
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s| ≤ B * k := by
      calc
        _ ≤ Cmod * k := hMbounds.1
        _ ≤ B * k := mul_le_mul_of_nonneg_right hCmodB (le_of_lt hkpos)
    have hMoff : t < s →
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s| ≤ B / (s - t) := by
      intro htslt
      calc
        _ ≤ Cmod / (s - t) := hMbounds.2 htslt
        _ ≤ B / (s - t) := div_le_div_of_nonneg_right hCmodB
            (le_of_lt (sub_pos.mpr htslt))
    have hShell : 1 / k ≤ s - t →
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s| ≤ B := by
      intro hgap
      calc
        _ ≤ Bshell := hshell L m hbulk t ht s hs hgap
        _ ≤ B := hBshellB
    have hp := hPoint B hBpos k
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s)
      (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) t s)
      t s hkh hts hKbound hMbound hMoff hShell
    rw [← hModelEq t s htAB hsAB hts] at hp
    simpa [F] using hp
  let gphi : ℝ → ℝ := fun t => ∫ s in Θ..β,
    SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s
  have hgphiSM : MeasureTheory.StronglyMeasurable gphi := by
    simpa [gphi] using ce_phi_inner_stronglyMeasurable
      (k := k) (c := Θ) (d := β) hΘβ
  have hgphiInt : IntervalIntegrable gphi MeasureTheory.volume α Θ :=
    ce_phi_inner_interval_integrable hαΘ hΘβ hkpos
  let H : ℝ → ℝ := fun t => 3 * B ^ 2 * ((β - Θ) + gphi t)
  have hHInt : IntervalIntegrable H MeasureTheory.volume α Θ := by
    change IntervalIntegrable (fun t : ℝ => 3 * B ^ 2 * ((β - Θ) + gphi t))
      MeasureTheory.volume α Θ
    have hconst : IntervalIntegrable (fun _ : ℝ => (β - Θ : ℝ))
        MeasureTheory.volume α Θ := intervalIntegrable_const
    have hsum : IntervalIntegrable (fun t : ℝ => (β - Θ) + gphi t)
        MeasureTheory.volume α Θ := hconst.add hgphiInt
    exact hsum.const_mul (3 * B ^ 2)
  have hHdecomp (t : ℝ) :
      (∫ s in Θ..β, 3 * B ^ 2 *
        (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)) = H t := by
    have hp := ce_phi_interval_integrable (k := k) (t := t) (a := Θ) (b := β) hΘβ hkpos
    calc
      _ = 3 * B ^ 2 * (∫ s in Θ..β,
          (1 : ℝ) + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) := by
        rw [intervalIntegral.integral_const_mul]
      _ = 3 * B ^ 2 * ((β - Θ) + gphi t) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hp]
        have hc : (∫ s in Θ..β, (1 : ℝ)) = β - Θ := by simp
        rw [hc]
      _ = H t := rfl
  have houterPoint : ∀ t ∈ Set.Icc α Θ, |∫ s in Θ..β, F t s| ≤ H t := by
    intro t ht
    calc
      |∫ s in Θ..β, F t s| ≤ ∫ s in Θ..β, |F t s| :=
        intervalIntegral.abs_integral_le_integral_abs hΘβ
      _ ≤ ∫ s in Θ..β, 3 * B ^ 2 *
          (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) := by
        have hsec : Continuous (fun s : ℝ => F t s) := by
          have hpair : Continuous (fun s : ℝ => (t, s)) :=
            continuous_const.prodMk continuous_id
          simpa [Function.uncurry, Function.comp_def] using hFcont.comp hpair
        have hleftInt := hsec.abs.intervalIntegrable (μ := MeasureTheory.volume) Θ β
        have hp := ce_phi_interval_integrable (k := k) (t := t)
          (a := Θ) (b := β) hΘβ hkpos
        have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
            MeasureTheory.volume Θ β := intervalIntegrable_const
        have hsum : IntervalIntegrable (fun s : ℝ =>
            1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
            MeasureTheory.volume Θ β := hconst.add hp
        have hrightInt : IntervalIntegrable (fun s : ℝ => 3 * B ^ 2 *
            (1 + SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s))
            MeasureTheory.volume Θ β := hsum.const_mul (3 * B ^ 2)
        exact intervalIntegral.integral_mono_on hΘβ hleftInt hrightInt
          (fun s hs => hFbound t ht s hs)
      _ = H t := hHdecomp t
  have hOuterF : IntervalIntegrable
      (fun t : ℝ => |∫ s in Θ..β, F t s|) MeasureTheory.volume α Θ :=
    hInnerF.abs.intervalIntegrable (μ := MeasureTheory.volume) α Θ
  have hOuterMono := intervalIntegral.integral_mono_on hαΘ hOuterF hHInt houterPoint
  have hHbound : (∫ t in α..Θ, H t) ≤ 3 * B ^ 2 * (d ^ 2 + Cdom) := by
    have hHformula :
        (∫ t in α..Θ, H t) =
          3 * B ^ 2 * ((Θ - α) * (β - Θ) +
            (∫ t in α..Θ, gphi t)) := by
      dsimp [H]
      rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add intervalIntegrable_const hgphiInt]
      have hc : (∫ t in α..Θ, (β - Θ : ℝ)) = (Θ - α) * (β - Θ) := by
        simp
        ring
      rw [hc]
    rw [hHformula]
    have hdom := hDomBound k hkh
    have hdom' : (∫ t in α..Θ, gphi t) ≤ Cdom := by
      simpa [gphi, α, β] using hdom
    rw [hαgap, hβgap]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hdom']) (by positivity)
  calc
    |SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m) α Θ Θ β -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3mass
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3model k
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m)) α Θ Θ β|
        = |∫ t in α..Θ, ∫ s in Θ..β, F t s| := by rw [hMassDiff]
    _ ≤ ∫ t in α..Θ, |∫ s in Θ..β, F t s| :=
      intervalIntegral.abs_integral_le_integral_abs hαΘ
    _ ≤ ∫ t in α..Θ, H t := hOuterMono
    _ ≤ 3 * B ^ 2 * (d ^ 2 + Cdom) := hHbound
    _ = D := rfl


end SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble
