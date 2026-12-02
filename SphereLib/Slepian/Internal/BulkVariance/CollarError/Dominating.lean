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
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs

/-! The proof of `BulkVariance.CollarError.Dominating`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CollarError.Dominating

noncomputable def ceMajA (k x : ℝ) : ℝ := k / (1 + k*x)^2
noncomputable def ceMajB (k x : ℝ) : ℝ := 1 / Real.sqrt (x + 1/k)

lemma ceMajA_integral (k d : ℝ) (hk : 0 < k) (hd : 0 ≤ d) :
    (∫ x in (0 : ℝ)..d, ceMajA k x) ≤ 1 := by
  change (∫ x in (0 : ℝ)..d, k / (1 + k*x)^2) ≤ 1
  let F : ℝ → ℝ := fun x => - (1 + k*x)⁻¹
  have hbase : ContinuousOn (fun x : ℝ => 1 + k*x) (Set.Icc 0 d) := by
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hcont : ContinuousOn F (Set.Icc 0 d) := by
    dsimp [F]
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ hbase
    intro x hx
    have : 0 < 1 + k*x := by nlinarith [mul_nonneg hk.le hx.1]
    positivity
  have hder : ∀ x ∈ Set.Ioo (0:ℝ) d,
      HasDerivWithinAt F (k / (1 + k*x)^2) (Set.Ioi x) x := by
    intro x hx
    dsimp [F]
    have hlin : HasDerivAt (fun x : ℝ => 1 + k*x) k x := by
      convert (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).const_mul k) using 1
      · ext y
        simp [mul_comm]
      · ring
    have hpos : 0 < 1 + k*x := by nlinarith [mul_nonneg hk.le hx.1.le]
    have h := (hlin.inv (ne_of_gt hpos)).neg
    convert h.hasDerivWithinAt using 1 <;> field_simp [ne_of_gt hpos] <;> ring
  have hdencont : ContinuousOn (fun x : ℝ => (1 + k*x)^2) (Set.Icc 0 d) := hbase.pow 2
  have hcontA : ContinuousOn (fun x : ℝ => k / (1 + k*x)^2) (Set.uIcc 0 d) := by
    rw [Set.uIcc_of_le hd]
    exact continuousOn_const.div hdencont (by
      intro x hx
      have : 0 < 1 + k*x := by nlinarith [mul_nonneg hk.le hx.1]
      positivity)
  have hint : IntervalIntegrable (fun x : ℝ => k / (1 + k*x)^2) MeasureTheory.volume 0 d :=
    hcontA.intervalIntegrable
  have hval := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hd hcont hder hint
  rw [hval]
  dsimp [F, ceMajA]
  simp only [mul_zero, add_zero, inv_one]
  have hden : 0 < 1 + k*d := by nlinarith [mul_nonneg hk.le hd]
  have hinv : 0 < (1 + k*d)⁻¹ := inv_pos.mpr hden
  linarith

lemma ceMajB_integral (a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    (∫ x in (0 : ℝ)..d, 1 / Real.sqrt (a + x)) ≤ 2 * Real.sqrt d := by
  let F : ℝ → ℝ := fun x => Real.sqrt (a + x) * 2
  have hbase : ContinuousOn (fun x : ℝ => a + x) (Set.Icc 0 d) := by
    exact continuousOn_const.add continuousOn_id
  have hcont : ContinuousOn F (Set.Icc 0 d) := by
    dsimp [F]
    exact (Real.continuous_sqrt.continuousOn.comp hbase (Set.mapsTo_univ _ _)).mul_const 2
  have hcontH : ContinuousOn (fun x : ℝ => 1 / Real.sqrt (a + x)) (Set.uIcc 0 d) := by
    rw [Set.uIcc_of_le hd]
    apply ContinuousOn.div continuousOn_const (Real.continuous_sqrt.continuousOn.comp hbase (Set.mapsTo_univ _ _))
    intro x hx
    have hxpos : 0 < a + x := by nlinarith [hx.1, ha]
    exact ne_of_gt (Real.sqrt_pos.2 hxpos)
  have hder : ∀ x ∈ Set.Ioo (0:ℝ) d,
      HasDerivWithinAt F (1 / Real.sqrt (a+x)) (Set.Ioi x) x := by
    intro x hx
    dsimp [F]
    have hlin : HasDerivAt (fun x : ℝ => a+x) 1 x := by
      exact (hasDerivAt_id x).const_add a
    have hxpos : 0 < a+x := by nlinarith [hx.1, ha]
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hxpos)).comp x hlin |>.mul_const 2
    convert h.hasDerivWithinAt using 1
    · ext y
      simp [Function.comp_def]
    · field_simp [ne_of_gt (Real.sqrt_pos.2 hxpos)] <;> ring
  have hint : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt (a+x)) MeasureTheory.volume 0 d :=
    hcontH.intervalIntegrable
  have hval := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hd hcont hder hint
  rw [hval]
  dsimp [F]
  simp only [add_zero]
  have ha0 : 0 ≤ a := le_of_lt ha
  have hsqrt : Real.sqrt (a+d) ≤ Real.sqrt d + Real.sqrt a := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        a + d ≤ (Real.sqrt d + Real.sqrt a)^2 := by
          rw [add_sq, Real.sq_sqrt hd, Real.sq_sqrt ha0]
          nlinarith [mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg a)]
        _ = (Real.sqrt d + Real.sqrt a)^2 := rfl
  nlinarith [Real.sqrt_nonneg a]


lemma profile_bound (k x y : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if x+y < 1/k then k^2 else 1/(x+y)) ≤
      16 * ceMajA k x * ceMajA k y + 2 * ceMajB k x * ceMajB k y := by
  by_cases hnear : x+y < 1/k
  · rw [if_pos hnear]
    have hxk : x < 1/k := by linarith
    have hyk : y < 1/k := by linarith
    have hxk' : k*x < 1 := by simpa [mul_comm] using (lt_div_iff₀ hk).1 hxk
    have hyk' : k*y < 1 := by simpa [mul_comm] using (lt_div_iff₀ hk).1 hyk
    have hdx : 0 < 1+k*x := by nlinarith [mul_nonneg hk.le hx]
    have hdy : 0 < 1+k*y := by nlinarith [mul_nonneg hk.le hy]
    have hdx2 : (1+k*x)^2 ≤ 4 := by nlinarith [sq_nonneg (1+k*x), sq_nonneg (2-(1+k*x))]
    have hdy2 : (1+k*y)^2 ≤ 4 := by nlinarith [sq_nonneg (1+k*y), sq_nonneg (2-(1+k*y))]
    have hpx : k/4 ≤ ceMajA k x := by
      unfold ceMajA
      apply (le_div_iff₀ (by positivity : 0 < (1+k*x)^2)).2
      nlinarith [mul_le_mul_of_nonneg_left hdx2 (by positivity : 0 ≤ k/4)]
    have hpy : k/4 ≤ ceMajA k y := by
      unfold ceMajA
      apply (le_div_iff₀ (by positivity : 0 < (1+k*y)^2)).2
      nlinarith [mul_le_mul_of_nonneg_left hdy2 (by positivity : 0 ≤ k/4)]
    have hprod : (k/4)*(k/4) ≤ ceMajA k x * ceMajA k y :=
      mul_le_mul hpx hpy (by positivity) (by unfold ceMajA; positivity)
    have hB : 0 ≤ ceMajB k x * ceMajB k y := by unfold ceMajB; positivity
    nlinarith [hprod]
  · rw [if_neg hnear]
    have hu : 1/k ≤ x+y := le_of_not_gt hnear
    have hkInv : 0 < 1/k := by positivity
    have hu0 : 0 < x+y := lt_of_lt_of_le hkInv hu
    have hxa : x + 1/k ≤ 2*(x+y) := by nlinarith [hu, hy]
    have hya : y + 1/k ≤ 2*(x+y) := by nlinarith [hu, hx]
    have hsx : Real.sqrt (x+1/k) ≤ Real.sqrt (2*(x+y)) := Real.sqrt_le_sqrt hxa
    have hsy : Real.sqrt (y+1/k) ≤ Real.sqrt (2*(x+y)) := Real.sqrt_le_sqrt hya
    have hxplus : 0 < x+1/k := add_pos_of_nonneg_of_pos hx hkInv
    have hyplus : 0 < y+1/k := add_pos_of_nonneg_of_pos hy hkInv
    have hrootposx : 0 < Real.sqrt (x+1/k) := Real.sqrt_pos.2 hxplus
    have hrootposy : 0 < Real.sqrt (y+1/k) := Real.sqrt_pos.2 hyplus
    have hQpos : 0 < Real.sqrt (x+1/k) * Real.sqrt (y+1/k) := mul_pos hrootposx hrootposy
    have hroot : Real.sqrt (x+1/k) * Real.sqrt (y+1/k) ≤ 2*(x+y) := by
      calc
        Real.sqrt (x+1/k) * Real.sqrt (y+1/k) ≤ Real.sqrt (2*(x+y)) * Real.sqrt (2*(x+y)) :=
          mul_le_mul hsx hsy (Real.sqrt_nonneg (y+1/k)) (Real.sqrt_nonneg (2*(x+y)))
        _ = 2*(x+y) := by rw [← pow_two, Real.sq_sqrt (by positivity)]
    have hratio : (Real.sqrt (x+1/k) * Real.sqrt (y+1/k)) / (x+y) ≤ 2 :=
      (div_le_iff₀ hu0).2 (by nlinarith [hroot])
    have hfar : 1/(x+y) ≤ 2/(Real.sqrt (x+1/k) * Real.sqrt (y+1/k)) := by
      apply (le_div_iff₀ hQpos).2
      calc
        1/(x+y) * (Real.sqrt (x+1/k) * Real.sqrt (y+1/k)) =
            (Real.sqrt (x+1/k) * Real.sqrt (y+1/k))/(x+y) := by field_simp [ne_of_gt hu0]
        _ ≤ 2 := hratio
    have hqeq : 2 * ceMajB k x * ceMajB k y =
        2/(Real.sqrt (x+1/k) * Real.sqrt (y+1/k)) := by
      unfold ceMajB
      field_simp [ne_of_gt hrootposx, ne_of_gt hrootposy]
    have hA : 0 ≤ ceMajA k x * ceMajA k y := by unfold ceMajA; positivity
    calc
      1/(x+y) ≤ 2/(Real.sqrt (x+1/k) * Real.sqrt (y+1/k)) := hfar
      _ = 2 * ceMajB k x * ceMajB k y := hqeq.symm
      _ ≤ 16 * ceMajA k x * ceMajA k y + 2 * ceMajB k x * ceMajB k y := by linarith

theorem main : SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.ceDominating := by
  intro Θ d hd
  refine ⟨16 + 8*d, by positivity, ?_⟩
  intro k hk
  have hkpos : 0 < k := by linarith
  have hd0 : 0 ≤ d := le_of_lt hd
  have hΘhi : Θ ≤ Θ+d := by linarith
  have hΘlo : Θ-d ≤ Θ := by linarith
  let IA : ℝ := ∫ s in Θ..(Θ+d), ceMajA k (s-Θ)
  let IB : ℝ := ∫ s in Θ..(Θ+d), ceMajB k (s-Θ)
  let JA : ℝ := ∫ t in (Θ-d)..Θ, ceMajA k (Θ-t)
  let JB : ℝ := ∫ t in (Θ-d)..Θ, ceMajB k (Θ-t)
  have hIAeq : IA = ∫ y in (0:ℝ)..d, ceMajA k y := by
    dsimp [IA]
    calc
      (∫ s in Θ..(Θ+d), ceMajA k (s-Θ)) =
          ∫ y in Θ-Θ..(Θ+d)-Θ, ceMajA k y := intervalIntegral.integral_comp_sub_right (fun y => ceMajA k y) Θ
      _ = ∫ y in (0:ℝ)..d, ceMajA k y := by
        rw [sub_self]
        congr 2 <;> ring
  have hIBeq : IB = ∫ y in (0:ℝ)..d, ceMajB k y := by
    dsimp [IB]
    calc
      (∫ s in Θ..(Θ+d), ceMajB k (s-Θ)) =
          ∫ y in Θ-Θ..(Θ+d)-Θ, ceMajB k y := intervalIntegral.integral_comp_sub_right (fun y => ceMajB k y) Θ
      _ = ∫ y in (0:ℝ)..d, ceMajB k y := by
        rw [sub_self]
        congr 2 <;> ring
  have hJAeq : JA = ∫ x in (0:ℝ)..d, ceMajA k x := by
    dsimp [JA]
    calc
      (∫ t in (Θ-d)..Θ, ceMajA k (Θ-t)) =
          ∫ x in Θ-Θ..Θ-(Θ-d), ceMajA k x := intervalIntegral.integral_comp_sub_left (fun x => ceMajA k x) Θ
      _ = ∫ x in (0:ℝ)..d, ceMajA k x := by
        rw [sub_self]
        congr 2 <;> ring
  have hJBeq : JB = ∫ x in (0:ℝ)..d, ceMajB k x := by
    dsimp [JB]
    calc
      (∫ t in (Θ-d)..Θ, ceMajB k (Θ-t)) =
          ∫ x in Θ-Θ..Θ-(Θ-d), ceMajB k x := intervalIntegral.integral_comp_sub_left (fun x => ceMajB k x) Θ
      _ = ∫ x in (0:ℝ)..d, ceMajB k x := by
        rw [sub_self]
        congr 2 <;> ring
  have hIAle : IA ≤ 1 := by
    rw [hIAeq]
    exact ceMajA_integral k d hkpos hd0
  have hIBle : IB ≤ 2*Real.sqrt d := by
    rw [hIBeq]
    simpa [ceMajB, add_comm] using ceMajB_integral (1/k) d (by positivity) hd0
  have hJAle : JA ≤ 1 := by
    rw [hJAeq]
    exact ceMajA_integral k d hkpos hd0
  have hJBle : JB ≤ 2*Real.sqrt d := by
    rw [hJBeq]
    simpa [ceMajB, add_comm] using ceMajB_integral (1/k) d (by positivity) hd0
  have hIA0 : 0 ≤ IA := by
    rw [hIAeq]
    apply intervalIntegral.integral_nonneg hd0
    intro y hy
    unfold ceMajA
    positivity
  have hIB0 : 0 ≤ IB := by
    rw [hIBeq]
    apply intervalIntegral.integral_nonneg hd0
    intro y hy
    unfold ceMajB
    positivity
  have hJA0 : 0 ≤ JA := by
    rw [hJAeq]
    apply intervalIntegral.integral_nonneg hd0
    intro x hx
    unfold ceMajA
    positivity
  have hJB0 : 0 ≤ JB := by
    rw [hJBeq]
    apply intervalIntegral.integral_nonneg hd0
    intro x hx
    unfold ceMajB
    positivity
  let X : ℝ → ℝ := fun t => Θ-t
  let Y : ℝ → ℝ := fun s => s-Θ
  have hAcont : ContinuousOn (ceMajA k) (Set.Ici (0:ℝ)) := by
    unfold ceMajA
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2
    · intro x hx
      have hp : 0 < 1+k*x := by nlinarith [mul_nonneg hkpos.le hx]
      positivity
  have hBcont : ContinuousOn (ceMajB k) (Set.Ici (0:ℝ)) := by
    unfold ceMajB
    have hlin : ContinuousOn (fun x : ℝ => x+1/k) (Set.Ici 0) := continuousOn_id.add_const _
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuous_sqrt.continuousOn.comp hlin (Set.mapsTo_univ _ _))
    · intro x hx
      have hkInv : 0 < 1/k := one_div_pos.mpr hkpos
      have hx0 : 0 ≤ x := hx
      have hp : 0 < x+1/k := add_pos_of_nonneg_of_pos hx0 hkInv
      exact ne_of_gt (Real.sqrt_pos.2 hp)
  have hXcont : ContinuousOn X (Set.Icc (Θ-d) Θ) := by
    dsimp [X]
    fun_prop
  have hYcont : ContinuousOn Y (Set.Icc Θ (Θ+d)) := by
    dsimp [Y]
    fun_prop
  have hXmap : Set.MapsTo X (Set.Icc (Θ-d) Θ) (Set.Ici 0) := by
    intro t ht
    dsimp [X]
    exact sub_nonneg.mpr ht.2
  have hYmap : Set.MapsTo Y (Set.Icc Θ (Θ+d)) (Set.Ici 0) := by
    intro s hs
    dsimp [Y]
    exact sub_nonneg.mpr hs.1
  have hAcontT : ContinuousOn (fun s => ceMajA k (s-Θ)) (Set.Icc Θ (Θ+d)) := by
    dsimp [Y] at hYcont hYmap
    exact (hAcont.comp hYcont hYmap)
  have hBcontT : ContinuousOn (fun s => ceMajB k (s-Θ)) (Set.Icc Θ (Θ+d)) := by
    dsimp [Y] at hYcont hYmap
    exact (hBcont.comp hYcont hYmap)
  have hAcontT' : ContinuousOn (fun s => ceMajA k (s-Θ)) (Set.uIcc Θ (Θ+d)) := by
    rw [Set.uIcc_of_le hΘhi]
    exact hAcontT
  have hBcontT' : ContinuousOn (fun s => ceMajB k (s-Θ)) (Set.uIcc Θ (Θ+d)) := by
    rw [Set.uIcc_of_le hΘhi]
    exact hBcontT
  have hAintT : IntervalIntegrable (fun s => ceMajA k (s-Θ)) MeasureTheory.volume Θ (Θ+d) := hAcontT'.intervalIntegrable
  have hBintT : IntervalIntegrable (fun s => ceMajB k (s-Θ)) MeasureTheory.volume Θ (Θ+d) := hBcontT'.intervalIntegrable
  have hAcontX : ContinuousOn (fun t => ceMajA k (Θ-t)) (Set.Icc (Θ-d) Θ) := by
    dsimp [X] at hXcont hXmap
    exact hAcont.comp hXcont hXmap
  have hBcontX : ContinuousOn (fun t => ceMajB k (Θ-t)) (Set.Icc (Θ-d) Θ) := by
    dsimp [X] at hXcont hXmap
    exact hBcont.comp hXcont hXmap
  have hAcontX' : ContinuousOn (fun t => ceMajA k (Θ-t)) (Set.uIcc (Θ-d) Θ) := by
    rw [Set.uIcc_of_le hΘlo]
    exact hAcontX
  have hBcontX' : ContinuousOn (fun t => ceMajB k (Θ-t)) (Set.uIcc (Θ-d) Θ) := by
    rw [Set.uIcc_of_le hΘlo]
    exact hBcontX
  have hAintX : IntervalIntegrable (fun t => ceMajA k (Θ-t)) MeasureTheory.volume (Θ-d) Θ := hAcontX'.intervalIntegrable
  have hBintX : IntervalIntegrable (fun t => ceMajB k (Θ-t)) MeasureTheory.volume (Θ-d) Θ := hBcontX'.intervalIntegrable
  have hphiOuter : IntervalIntegrable
      (fun t : ℝ => ∫ s in Θ..(Θ+d), SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
      MeasureTheory.volume (Θ-d) Θ :=
    SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble.ce_phi_inner_interval_integrable hΘlo hΘhi hkpos
  have hinner_bound : ∀ t ∈ Set.Icc (Θ-d) Θ,
      (∫ s in Θ..(Θ+d), SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) ≤
      16 * ceMajA k (Θ-t) + 4 * Real.sqrt d * ceMajB k (Θ-t) := by
    intro t ht
    have hx0 : 0 ≤ Θ-t := sub_nonneg.mpr ht.2
    have hxle : Θ-t ≤ d := by linarith [ht.1]
    have hAx : 0 ≤ ceMajA k (Θ-t) := by unfold ceMajA; positivity
    have hBx : 0 ≤ ceMajB k (Θ-t) := by unfold ceMajB; positivity
    let G : ℝ → ℝ := fun s =>
      (16 * ceMajA k (Θ-t)) * ceMajA k (s-Θ) +
      (2 * ceMajB k (Θ-t)) * ceMajB k (s-Θ)
    have hGcont : ContinuousOn G (Set.Icc Θ (Θ+d)) := by
      dsimp [G]
      exact (continuousOn_const.mul hAcontT).add (continuousOn_const.mul hBcontT)
    have hGcont' : ContinuousOn G (Set.uIcc Θ (Θ+d)) := by
      rw [Set.uIcc_of_le hΘhi]
      exact hGcont
    have hGint : IntervalIntegrable G MeasureTheory.volume Θ (Θ+d) := hGcont'.intervalIntegrable
    have hPhiInt : IntervalIntegrable
        (fun s : ℝ => SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s)
        MeasureTheory.volume Θ (Θ+d) :=
      SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble.ce_phi_interval_integrable hΘhi hkpos
    have hpoint : ∀ s ∈ Set.Icc Θ (Θ+d),
        SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s ≤ G s := by
      intro s hs
      have hy0 : 0 ≤ s-Θ := sub_nonneg.mpr hs.1
      have hgap : s-t = (Θ-t)+(s-Θ) := by ring
      have hprof := profile_bound k (Θ-t) (s-Θ) hkpos hx0 hy0
      change (if s-t < 1/k then k^2 else 1/(s-t)) ≤
        (16 * ceMajA k (Θ-t)) * ceMajA k (s-Θ) +
        (2 * ceMajB k (Θ-t)) * ceMajB k (s-Θ)
      rw [hgap]
      exact hprof
    have hmono := intervalIntegral.integral_mono_on hΘhi hPhiInt hGint hpoint
    have hAtermTcont : ContinuousOn
        (fun s => (16 * ceMajA k (Θ-t)) * ceMajA k (s-Θ)) (Set.uIcc Θ (Θ+d)) :=
      continuousOn_const.mul hAcontT'
    have hBtermTcont : ContinuousOn
        (fun s => (2 * ceMajB k (Θ-t)) * ceMajB k (s-Θ)) (Set.uIcc Θ (Θ+d)) :=
      continuousOn_const.mul hBcontT'
    have hAtermTint : IntervalIntegrable
        (fun s => (16 * ceMajA k (Θ-t)) * ceMajA k (s-Θ)) MeasureTheory.volume Θ (Θ+d) :=
      hAtermTcont.intervalIntegrable
    have hBtermTint : IntervalIntegrable
        (fun s => (2 * ceMajB k (Θ-t)) * ceMajB k (s-Θ)) MeasureTheory.volume Θ (Θ+d) :=
      hBtermTcont.intervalIntegrable
    have hGval : (∫ s in Θ..(Θ+d), G s) =
        (16 * ceMajA k (Θ-t)) * IA + (2 * ceMajB k (Θ-t)) * IB := by
      dsimp [G, IA, IB]
      rw [intervalIntegral.integral_add hAtermTint hBtermTint]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hIAterm : (16 * ceMajA k (Θ-t)) * IA ≤ 16 * ceMajA k (Θ-t) := by
      calc
        (16 * ceMajA k (Θ-t)) * IA ≤ (16 * ceMajA k (Θ-t)) * 1 :=
          mul_le_mul_of_nonneg_left hIAle (by positivity)
        _ = 16 * ceMajA k (Θ-t) := by ring
    have hIBterm : (2 * ceMajB k (Θ-t)) * IB ≤ 4 * Real.sqrt d * ceMajB k (Θ-t) := by
      calc
        (2 * ceMajB k (Θ-t)) * IB ≤ (2 * ceMajB k (Θ-t)) * (2 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hIBle (by positivity)
        _ = 4 * Real.sqrt d * ceMajB k (Θ-t) := by ring
    calc
      (∫ s in Θ..(Θ+d), SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) ≤
          ∫ s in Θ..(Θ+d), G s := hmono
      _ = (16 * ceMajA k (Θ-t)) * IA + (2 * ceMajB k (Θ-t)) * IB := hGval
      _ ≤ 16 * ceMajA k (Θ-t) + 4 * Real.sqrt d * ceMajB k (Θ-t) := add_le_add hIAterm hIBterm
  let H : ℝ → ℝ := fun t => 16 * ceMajA k (Θ-t) + 4 * Real.sqrt d * ceMajB k (Θ-t)
  have hHcont : ContinuousOn H (Set.Icc (Θ-d) Θ) := by
    dsimp [H]
    exact (continuousOn_const.mul hAcontX).add (continuousOn_const.mul hBcontX)
  have hHcont' : ContinuousOn H (Set.uIcc (Θ-d) Θ) := by
    rw [Set.uIcc_of_le hΘlo]
    exact hHcont
  have hHint : IntervalIntegrable H MeasureTheory.volume (Θ-d) Θ := hHcont'.intervalIntegrable
  have hOuter := intervalIntegral.integral_mono_on hΘlo hphiOuter hHint hinner_bound
  have hAtermXcont : ContinuousOn
      (fun t => 16 * ceMajA k (Θ-t)) (Set.uIcc (Θ-d) Θ) :=
    continuousOn_const.mul hAcontX'
  have hBtermXcont : ContinuousOn
      (fun t => 4 * Real.sqrt d * ceMajB k (Θ-t)) (Set.uIcc (Θ-d) Θ) :=
    continuousOn_const.mul hBcontX'
  have hAtermXint : IntervalIntegrable
      (fun t => 16 * ceMajA k (Θ-t)) MeasureTheory.volume (Θ-d) Θ :=
    hAtermXcont.intervalIntegrable
  have hBtermXint : IntervalIntegrable
      (fun t => 4 * Real.sqrt d * ceMajB k (Θ-t)) MeasureTheory.volume (Θ-d) Θ :=
    hBtermXcont.intervalIntegrable
  have hHeq : (∫ t in (Θ-d)..Θ, H t) = 16 * JA + 4 * Real.sqrt d * JB := by
    dsimp [H, JA, JB]
    rw [intervalIntegral.integral_add hAtermXint hBtermXint]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hAfinal : 16 * JA ≤ 16 := by
    calc
      16 * JA ≤ 16 * 1 := mul_le_mul_of_nonneg_left hJAle (by norm_num)
      _ = 16 := by ring
  have hBfinal : 4 * Real.sqrt d * JB ≤ 8*d := by
    calc
      4 * Real.sqrt d * JB ≤ 4 * Real.sqrt d * (2 * Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hJBle (by positivity)
      _ = 8*d := by
        calc
          4 * Real.sqrt d * (2 * Real.sqrt d) = 8 * (Real.sqrt d)^2 := by ring
          _ = 8*d := by rw [Real.sq_sqrt hd0]
  calc
    (∫ t in (Θ-d)..Θ, ∫ s in Θ..(Θ+d), SphereLib.Slepian.Internal.BulkVariance.CollarError.Defs.cePhi k t s) ≤
        ∫ t in (Θ-d)..Θ, H t := hOuter
    _ = 16 * JA + 4 * Real.sqrt d * JB := hHeq
    _ ≤ 16 + 8*d := add_le_add hAfinal hBfinal


end SphereLib.Slepian.Internal.BulkVariance.CollarError.Dominating
