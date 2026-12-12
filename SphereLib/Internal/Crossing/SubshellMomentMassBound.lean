import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.CapMoments.RegionPatchGramMatrix
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
import SphereLib.Internal.Crossing.ShellMomentMassBound
open Matrix

/-! leaf SUBMASS_whole of blueprint SUBMASS -/

namespace SphereLib.Internal.Crossing.SubshellMomentMassBound

-- The mixed crossing trace is at most the mean of the two diagonal traces.
theorem submass_box_ae :
    ∀ᵐ z ∂SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqB4,
      z ∈ (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
          (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
  have hbox : SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqB4 = MeasureTheory.volume.restrict
      ((Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)) ×ˢ
       (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi))) := by
    rw [SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqB4,
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox4,
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgBox,
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgM,
      SphereLib.Internal.CapMoments.RegionPatchGramMatrix.pgN,
      MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
  rw [hbox]
  exact MeasureTheory.ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc))

theorem submass_integrable_prod (Ω : Set (ℝ × ℝ)) (L : ℕ)
    (f g : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    MeasureTheory.Integrable
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqF Ω (fun u =>
        SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L f u *
        SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L g u))
      SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqB4 := by
  obtain ⟨A, hA⟩ := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_bound L f
  obtain ⟨B, hB⟩ := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_bound L g
  exact (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_F_int hΩ
    ((SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_cont L f).mul
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_cont L g)).measurable
    (M := A * B) (fun u => by
      simp only [Pi.mul_apply]
      rw [abs_mul]
      exact mul_le_mul (hA u) (hB u) (abs_nonneg _) ((abs_nonneg _).trans (hA u)))).1

theorem submass_mixed (Ω : Set (ℝ × ℝ)) (L : ℕ) (f g : ℕ → ℝ)
    (hΩ : MeasurableSet Ω) :
    2 * (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L f g).re ≤
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L f f).re +
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L g g).re := by
  rw [SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_mix Ω L f g hΩ,
      SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_mix Ω L f f hΩ,
      SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_mix Ω L g g hΩ,
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (submass_integrable_prod Ω L f f hΩ)
        (submass_integrable_prod Ω L g g hΩ)]
  apply MeasureTheory.integral_mono_ae ((submass_integrable_prod Ω L f g hΩ).const_mul 2)
    ((submass_integrable_prod Ω L f f hΩ).add (submass_integrable_prod Ω L g g hΩ))
  filter_upwards [submass_box_ae] with z hz
  have ha : 0 ≤ SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqχ Ω z.1.1 z.1.2 := by
    classical
    change 0 ≤ if z.1 ∈ Ω then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have hb : 0 ≤ 1 - SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqχ Ω z.2.1 z.2.2 := by
    classical
    change 0 ≤ 1 - (if z.2 ∈ Ω then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hc := Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1.1.le hz.1.1.2
  have hd := Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1.1.le hz.2.1.2
  let u := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqDist z.1.1 z.1.2 z.2.1 z.2.2
  let x := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L f u
  let y := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L g u
  let a := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqχ Ω z.1.1 z.1.2
  let b := 1 - SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqχ Ω z.2.1 z.2.2
  let c := Real.sin z.1.1
  let d := Real.sin z.2.1
  change 2 * (a * b * (x * y) * c * d) ≤ a * b * (x * x) * c * d + a * b * (y * y) * c * d
  have hxy : 2 * (x * y) ≤ x * x + y * y := by nlinarith only [sq_nonneg (x - y)]
  calc
    _ = (a * b * c * d) * (2 * (x * y)) := by ring
    _ ≤ (a * b * c * d) * (x * x + y * y) :=
      mul_le_mul_of_nonneg_left hxy (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd)
    _ = _ := by ring

-- Finite-sum, sign, and counting helpers retained from stage 2.
theorem re_sum {ι : Type} (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, z i).re = ∑ i ∈ s, (z i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

theorem dm_add (L : ℕ) (f g : ℕ → ℝ) :
    SphereLib.Slepian.degreeMultiplier L (fun l => f l + g l)
      = SphereLib.Slepian.degreeMultiplier L f + SphereLib.Slepian.degreeMultiplier L g := by
  have h1 : (fun a : SphereLib.Slepian.HarmonicIndex L =>
        ((((fun l => f l + g l) (a.1 : ℕ)) : ℝ) : ℂ))
      = (fun a : SphereLib.Slepian.HarmonicIndex L => ((((f (a.1 : ℕ)) : ℝ)) : ℂ))
        + (fun a : SphereLib.Slepian.HarmonicIndex L => ((((g (a.1 : ℕ)) : ℝ)) : ℂ)) := by
    funext a
    simp only [Pi.add_apply]
    rw [Complex.ofReal_add]
  change Matrix.diagonal _ = Matrix.diagonal _ + Matrix.diagonal _
  rw [h1, Matrix.diagonal_add]
  rfl

theorem dm_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    SphereLib.Slepian.degreeMultiplier L (fun l => c * f l)
      = ((c : ℝ) : ℂ) • SphereLib.Slepian.degreeMultiplier L f := by
  have h1 : (fun a : SphereLib.Slepian.HarmonicIndex L =>
        ((((fun l => c * f l) (a.1 : ℕ)) : ℝ) : ℂ))
      = ((c : ℝ) : ℂ) • (fun a : SphereLib.Slepian.HarmonicIndex L => ((((f (a.1 : ℕ)) : ℝ)) : ℂ)) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_mul]
  change Matrix.diagonal _ = _ • Matrix.diagonal _
  rw [h1, Matrix.diagonal_smul]

theorem dm_sum (L : ℕ) (S : Finset ℕ) (u : ℕ → ℕ → ℝ) :
    SphereLib.Slepian.degreeMultiplier L (fun l => ∑ j ∈ S, u j l)
      = ∑ j ∈ S, SphereLib.Slepian.degreeMultiplier L (u j) := by
  classical
  induction S using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      change Matrix.diagonal _ = 0
      exact Matrix.diagonal_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rw [show (fun l => ∑ j ∈ insert a s, u j l) = fun l => u a l + ∑ j ∈ s, u j l from by
        funext l; rw [Finset.sum_insert ha]]
      rw [dm_add, ih]

theorem tval_scale (L : ℕ) (c d : ℝ) (f g : ℕ → ℝ) (Ω : Set (ℝ × ℝ)) :
    (SphereLib.Slepian.degreeMultiplier L (fun l => c * f l) * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (fun l => d * g l) *
          SphereLib.Slepian.regionGram Ω L).trace.re
      = c * d * (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L g * SphereLib.Slepian.regionGram Ω L).trace.re := by
  rw [dm_scale, dm_scale]
  have h1 : (((c : ℝ) : ℂ) • SphereLib.Slepian.degreeMultiplier L f *
        SphereLib.Slepian.regionGram Ωᶜ L *
        (((d : ℝ) : ℂ) • SphereLib.Slepian.degreeMultiplier L g) *
          SphereLib.Slepian.regionGram Ω L)
      = (((c : ℝ) : ℂ) * ((d : ℝ) : ℂ)) •
        (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
          SphereLib.Slepian.degreeMultiplier L g * SphereLib.Slepian.regionGram Ω L) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun r : ℂ => r • (SphereLib.Slepian.degreeMultiplier L f *
      SphereLib.Slepian.regionGram Ωᶜ L * SphereLib.Slepian.degreeMultiplier L g *
      SphereLib.Slepian.regionGram Ω L)) (mul_comm _ _)
  rw [h1, Matrix.trace_smul]
  simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem tval_nonpos_of_disj (L : ℕ) (j k : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (hd : ∀ l : ℕ, SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0) :
    (SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L k) *
        SphereLib.Slepian.regionGram Ω L).trace.re ≤ 0 := by
  have h0 : ∀ l : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L j l := by
    intro l
    by_cases h : l ≤ L
    · exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L l j h).1
    · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l (by omega)]
  have h1 : ∀ l : ℕ, 0 ≤ SphereLib.Slepian.shellWeight L k l := by
    intro l
    by_cases h : l ≤ L
    · exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.shellsum_bounds L l k h).1
    · rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L k l (by omega)]
  have hsc := SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.main Ω L
    (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) hΩ h0 h1 hd
  rw [hsc]
  simp only [Complex.neg_re, Complex.ofReal_re]
  rw [neg_nonpos]
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))

theorem card_adj_le (S : Finset ℕ) (j : ℕ) :
    ((S.filter (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j)).card : ℝ) ≤ 3 := by
  have hsub : S.filter (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j) ⊆ {j - 1, j, j + 1} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    omega
  have hc : ({j - 1, j, j + 1} : Finset ℕ).card ≤ 3 := by
    calc ({j - 1, j, j + 1} : Finset ℕ).card
        ≤ ({j, j + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({j + 1} : Finset ℕ).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le (j : ℕ) {j + 1}) 1
      _ = 3 := by norm_num
  calc ((S.filter (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j)).card : ℝ)
      ≤ (({j - 1, j, j + 1} : Finset ℕ).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ 3 := Nat.cast_le.mpr hc

theorem main :
    ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (S : Finset ℕ) (t : ℕ → ℝ),
      MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
      let f : ℕ → ℝ := fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l
      (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
          SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re ≤
        C * P * ((L : ℝ) + 1) * S.card := by
  obtain ⟨C₀, hC₀⟩ := SphereLib.Internal.Crossing.ShellMomentMassBound.main
  refine ⟨3 * |C₀|, ?_⟩
  intro Ω P L S t hΩ hP hcb ht
  let W := SphereLib.Slepian.shellWeight L
  let G := SphereLib.Slepian.regionGram Ω L
  let H := SphereLib.Slepian.regionGram Ωᶜ L
  let M := fun j => SphereLib.Slepian.degreeMultiplier L (fun l => t j * W j l)
  let B := |C₀| * P * ((L : ℝ) + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let T := fun j k => (M j * H * M k * G).trace.re
  let U := fun j k => (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L (W j) (W k)).re
  have hscale (j k : ℕ) : T j k = t j * t k * U j k :=
    tval_scale L (t j) (t k) (W j) (W k) Ω
  have hdiag (j : ℕ) : U j j ≤ B := (hC₀ Ω P L j hΩ hP hcb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) hP) (by positivity))
  have hnear (j k : ℕ) (hj : j ∈ S) (hk : k ∈ S) : T j k ≤ B := by
    have hm : 2 * U j k ≤ U j j + U k k := submass_mixed Ω L (W j) (W k) hΩ
    have hu : U j k ≤ B := by linarith only [hm, hdiag j, hdiag k]
    have ht0 : 0 ≤ t j * t k := mul_nonneg (ht j hj).1 (ht k hk).1
    have ht1 : t j * t k ≤ 1 := mul_le_one₀ (ht j hj).2 (ht k hk).1 (ht k hk).2
    rw [hscale]
    exact (mul_le_mul_of_nonneg_left hu ht0).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hB)
  have hrow (j : ℕ) (hj : j ∈ S) : (∑ k ∈ S, T j k) ≤ 3 * B := by
    let A := fun k => j = k ∨ j + 1 = k ∨ k + 1 = j
    have hterm (k : ℕ) (hk : k ∈ S) : T j k ≤ if A k then B else 0 := by
      by_cases h : A k
      · rw [if_pos h]; exact hnear j k hj hk
      · rw [if_neg h, hscale]
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ht j hj).1 (ht k hk).1) ?_
        apply tval_nonpos_of_disj L j k Ω hΩ
        dsimp [A] at h
        have hfar : j + 2 ≤ k ∨ k + 2 ≤ j := by omega
        intro l
        rcases hfar with hfar | hfar
        · exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j k l hfar
        · rw [mul_comm]; exact SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L k j l hfar
    calc
      _ ≤ ∑ k ∈ S, if A k then B else 0 := Finset.sum_le_sum hterm
      _ = ∑ _k ∈ S.filter A, B := (Finset.sum_filter _ _).symm
      _ = ((S.filter A).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * B := mul_le_mul_of_nonneg_right (card_adj_le S j) hB
  change (_ * H * _ * G).trace.re ≤ 3 * |C₀| * P * ((L : ℝ) + 1) * S.card
  rw [dm_sum L S (fun j l => t j * W j l)]
  change ((∑ j ∈ S, M j) * H * (∑ k ∈ S, M k) * G).trace.re ≤ _
  have hexpand : (∑ j ∈ S, M j) * H * (∑ k ∈ S, M k) * G =
      ∑ j ∈ S, ∑ k ∈ S, M j * H * M k * G := by
    simp only [Matrix.mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hexpand]
  simp only [Matrix.trace_sum, re_sum]
  change (∑ j ∈ S, ∑ k ∈ S, T j k) ≤ _
  calc
    _ ≤ ∑ _j ∈ S, 3 * B := Finset.sum_le_sum hrow
    _ = (S.card : ℝ) * (3 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by dsimp [B]; ring


end SphereLib.Internal.Crossing.SubshellMomentMassBound
