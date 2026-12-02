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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Analysis.Internal.CyclicTelescoping.Proof
import SphereLib.Analysis.Internal.KernelTransport.Proof
import SphereLib.Slepian.Internal.CapFormBound.Proof
import SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble
import SphereLib.Slepian.Internal.OpticalIdentity.Proof
import SphereLib.Slepian.Internal.SincFormBound.Proof
import SphereLib.Slepian.Internal.HilbertSchmidtSplit.Proof
import SphereLib.Slepian.Internal.KernelForm.Proof

/-! The proof of `CapComparison`. -/

namespace SphereLib.Slepian.Internal.CapComparison.Proof


noncomputable abbrev cyM := SphereLib.Analysis.cycMoment
noncomputable abbrev hsN := SphereLib.Analysis.hsNormSq
abbrev FB := SphereLib.Analysis.FormBound
abbrev IHS := SphereLib.Analysis.IsHS
noncomputable abbrev t3K := SphereLib.Slepian.Internal.BulkVariance.Defs.t3K
noncomputable abbrev t3q := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q
noncomputable abbrev t3k := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k
noncomputable abbrev t3model := SphereLib.Slepian.Internal.BulkVariance.Defs.t3model
noncomputable abbrev t3bulk := SphereLib.Slepian.Internal.BulkVariance.Defs.t3bulk
noncomputable abbrev capK := SphereLib.Slepian.capKernel
noncomputable abbrev sincK := SphereLib.Slepian.sincKernel

/-- The collar model: t3model on the open collar (Theta-d, Theta) x (Theta, Theta+d), 0 elsewhere. -/
noncomputable def capcmpModel (Θ d : ℝ) (L m : ℕ) : ℝ → ℝ → ℝ :=
  fun t s => if t ∈ Set.Ioo (Θ - d) Θ ∧ s ∈ Set.Ioo Θ (Θ + d)
    then t3model (t3k L) (t3q L m) t s else 0

/-- The model radii: optical radii in the bulk, L off the bulk. -/
noncomputable def capcmpR1 (Θ δ d : ℝ) (L m : ℕ) : ℝ :=
  if (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) ∧ 1 ≤ L
    then t3k L * ∫ t in (Θ - d)..Θ, t3q L m t
    else (L : ℝ)

noncomputable def capcmpR2 (Θ δ d : ℝ) (L m : ℕ) : ℝ :=
  if (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) ∧ 1 ≤ L
    then t3k L * ∫ s in Θ..(Θ + d), t3q L m s
    else (L : ℝ)

theorem capcmp_cyc_one (s t : Set ℝ) (X : ℝ → ℝ → ℝ) :
    cyM 1 s t X = hsN s t X := by
  have hconst := (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed_const 1 s t X).symm
  refine hconst.trans ?_
  have hg := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyGrouped (n := 1) s t
    (fun _ : Fin 1 => X) (fun _ => X)
  rw [hg]
  have mp := (MeasureTheory.measurePreserving_piUnique
    (fun _ : Fin 1 => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t)).symm
  change ∫ w : Fin 1 → ℝ × ℝ,
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord (fun _ : Fin 1 => X) (fun _ => X) w
        ∂(MeasureTheory.Measure.pi fun _ : Fin 1 =>
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t) = _
  rw [← mp.integral_comp' (g := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord
    (fun _ : Fin 1 => X) (fun _ => X))]
  have hpt : ∀ p : ℝ × ℝ, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord
      (fun _ : Fin 1 => X) (fun _ => X)
      ((MeasurableEquiv.piUnique fun _ : Fin 1 => ℝ × ℝ).symm p) = X p.1 p.2 ^ 2 := by
    intro p
    unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord
    rw [Fin.prod_univ_one]
    show X p.1 p.2 * X p.1 p.2 = _
    ring
  have hcongr : (∫ x : ℝ × ℝ,
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord (fun _ : Fin 1 => X) (fun _ => X)
        ((MeasurableEquiv.piUnique fun _ : Fin 1 => ℝ × ℝ).symm x)
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t)) =
      ∫ x : ℝ × ℝ, X x.1 x.2 ^ 2
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hcongr]
  have hp : (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t) =
      MeasureTheory.volume.restrict (s ×ˢ t) := by
    show (MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict t) = _
    rw [MeasureTheory.Measure.prod_restrict]; rfl
  rw [hp]
  change (∫ p : ℝ × ℝ, X p.1 p.2 ^ 2 ∂(MeasureTheory.volume.restrict (s ×ˢ t))) =
    (∫ p : ℝ × ℝ, X p.1 p.2 ^ 2 ∂(MeasureTheory.volume.restrict (s ×ˢ t)))
  rfl

theorem capcmp_t3K_eq (L m : ℕ) (t s : ℝ) (ht : t ∈ Set.Icc 0 Real.pi)
    (hs : s ∈ Set.Icc 0 Real.pi) :
    t3K L m t s = Real.sqrt (Real.sin t * Real.sin s) * capK L m (Real.cos t) (Real.cos s) := by
  have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
  have hss : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc hs
  show (∑ i : Fin (L + 1 - m),
      Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos t) *
      (Real.sqrt (Real.sin s) * SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos s))) =
    Real.sqrt (Real.sin t * Real.sin s) *
      (∑ i : Fin (L + 1 - m),
        SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos t) *
        SphereLib.Slepian.assocLegendreN (m + i.val) m (Real.cos s))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul hst]
  ring

theorem capcmp_sym_one (Θ : ℝ) (L m : ℕ) :
    SphereLib.Slepian.symMoment Θ L m 1 = SphereLib.Slepian.blockVariance Θ L m := by
  have h := SphereLib.Slepian.re_trace_sub_mul_self_eq_sum (Fin (L + 1 - m))
    (SphereLib.Slepian.capBlock Θ L m) (SphereLib.Slepian.capBlock_isHermitian Θ L m)
  unfold SphereLib.Slepian.symMoment
  have hsum : (∑ i : Fin (L + 1 - m),
        ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) ^ (1 : ℕ)) =
      (∑ i : Fin (L + 1 - m),
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_one]
  rw [hsum]
  unfold SphereLib.Slepian.blockVariance
  exact h.symm

theorem capcmp_q_continuousOn (L m : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (t3q L m) (Set.Icc a b) := by
  intro t ht
  rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
  have ht0 : 0 < t := lt_of_lt_of_le ha ht1
  have htpi : t < Real.pi := lt_of_le_of_lt ht2 hb
  have hsin : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)
  have hkne : t3k L * Real.sin t ≠ 0 := by
    have hkn : t3k L ≠ 0 := by
      show (L : ℝ) + 1 / 2 ≠ 0
      positivity
    exact mul_ne_zero hkn hsin
  have h1 : ContinuousAt (fun t : ℝ => (m : ℝ) / (t3k L * Real.sin t)) t :=
    ContinuousAt.div continuousAt_const (continuousAt_const.mul (Real.continuous_sin.continuousAt)) hkne
  have h2 : ContinuousAt (fun t : ℝ => 1 - ((m : ℝ) / (t3k L * Real.sin t)) ^ 2) t :=
    continuousAt_const.sub (h1.pow 2)
  have h3 : ContinuousAt
      (fun t : ℝ => Real.sqrt (1 - ((m : ℝ) / (t3k L * Real.sin t)) ^ 2)) t :=
    Real.continuous_sqrt.continuousAt.comp h2
  exact h3.continuousWithinAt

theorem capcmp_q_int_bounds (q : ℝ → ℝ) (a b B : ℝ) (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b))
    (hqB : ∀ t ∈ Set.Icc a b, 1 / B ≤ q t ∧ q t ≤ B) (hB : 0 < B) :
    (b - a) / B ≤ ∫ t in a..b, q t ∧ ∫ t in a..b, q t ≤ (b - a) * B := by
  have hqint : IntervalIntegrable q MeasureTheory.volume a b := by
    have hq' : ContinuousOn q (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hq
    exact hq'.intervalIntegrable
  have hlo : IntervalIntegrable (fun _ : ℝ => 1 / B) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hhi : IntervalIntegrable (fun _ : ℝ => B) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hle1 : ∀ t ∈ Set.Icc a b, (1 / B : ℝ) ≤ q t := fun t ht => (hqB t ht).1
  have hle2 : ∀ t ∈ Set.Icc a b, q t ≤ (B : ℝ) := fun t ht => (hqB t ht).2
  have i1 : (∫ t in a..b, (1 / B : ℝ)) ≤ ∫ t in a..b, q t :=
    intervalIntegral.integral_mono_on hab hlo hqint hle1
  have i2 : (∫ t in a..b, q t) ≤ ∫ t in a..b, (B : ℝ) :=
    intervalIntegral.integral_mono_on hab hqint hhi hle2
  have c1 : (∫ t in a..b, (1 / B : ℝ)) = (b - a) / B := by
    rw [intervalIntegral.integral_const]
    ring
  have c2 : (∫ t in a..b, (B : ℝ)) = (b - a) * B := by
    rw [intervalIntegral.integral_const]
    ring
  rw [c1] at i1
  rw [c2] at i2
  exact ⟨i1, i2⟩

theorem capcmp_hs_split (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ)
    (hX : IHS s t X) (hY : IHS s t Y) :
    hsN s t Y ≤ 2 * hsN s t X + 2 * hsN s t (fun x y => X x y - Y x y) := by
  have hmemX : MeasureTheory.MemLp (fun p : ℝ × ℝ => X p.1 p.2) 2
      (MeasureTheory.volume.restrict (s ×ˢ t)) := hX
  have hmemY : MeasureTheory.MemLp (fun p : ℝ × ℝ => Y p.1 p.2) 2
      (MeasureTheory.volume.restrict (s ×ˢ t)) := hY
  have hmemD : MeasureTheory.MemLp (fun p : ℝ × ℝ => X p.1 p.2 - Y p.1 p.2) 2
      (MeasureTheory.volume.restrict (s ×ˢ t)) := hmemX.sub hmemY
  set μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.restrict (s ×ˢ t)
  have iX : MeasureTheory.Integrable (fun p : ℝ × ℝ => X p.1 p.2 ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmemX.aestronglyMeasurable).mp hmemX
  have iD : MeasureTheory.Integrable (fun p : ℝ × ℝ => (X p.1 p.2 - Y p.1 p.2) ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmemD.aestronglyMeasurable).mp hmemD
  have iY : MeasureTheory.Integrable (fun p : ℝ × ℝ => Y p.1 p.2 ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmemY.aestronglyMeasurable).mp hmemY
  have hpt : ∀ p : ℝ × ℝ,
      Y p.1 p.2 ^ 2 ≤ 2 * (X p.1 p.2 ^ 2) + 2 * ((X p.1 p.2 - Y p.1 p.2) ^ 2) := by
    intro p
    have h : Y p.1 p.2 = X p.1 p.2 - (X p.1 p.2 - Y p.1 p.2) := by ring
    rw [h]
    nlinarith [sq_nonneg (X p.1 p.2 - (X p.1 p.2 - Y p.1 p.2)),
      mul_self_nonneg (X p.1 p.2 + (X p.1 p.2 - Y p.1 p.2))]
  have hmono : (∫ p : ℝ × ℝ, Y p.1 p.2 ^ 2 ∂μ) ≤
      ∫ p : ℝ × ℝ, 2 * (X p.1 p.2 ^ 2) + 2 * ((X p.1 p.2 - Y p.1 p.2) ^ 2) ∂μ :=
    MeasureTheory.integral_mono_ae iY ((iX.const_mul 2).add (iD.const_mul 2)) (Filter.Eventually.of_forall hpt)
  have hadd : (∫ p : ℝ × ℝ, 2 * (X p.1 p.2 ^ 2) + 2 * ((X p.1 p.2 - Y p.1 p.2) ^ 2) ∂μ) =
      2 * ∫ p : ℝ × ℝ, X p.1 p.2 ^ 2 ∂μ + 2 * ∫ p : ℝ × ℝ, (X p.1 p.2 - Y p.1 p.2) ^ 2 ∂μ := by
    rw [MeasureTheory.integral_add (iX.const_mul 2) (iD.const_mul 2)]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hfinal : (2 : ℝ) * ∫ p : ℝ × ℝ, X p.1 p.2 ^ 2 ∂μ +
      2 * ∫ p : ℝ × ℝ, (X p.1 p.2 - Y p.1 p.2) ^ 2 ∂μ =
      2 * hsN s t X + 2 * hsN s t (fun x y => X x y - Y x y) := by
    rfl
  rw [hadd, hfinal] at hmono
  exact hmono

theorem capcmp_o_log (η a b e : ℝ) (hη : 0 < η) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 2 ≤ L →
      a * Real.sqrt (b * Real.log L + e) ≤ η * Real.log L := by
  have hsqrt : ∀ u : ℝ, 0 ≤ u → Real.sqrt (b * u + e) ≤ Real.sqrt b * Real.sqrt u + Real.sqrt e := by
    intro u hu
    have hsq : Real.sqrt b * Real.sqrt u = Real.sqrt (b * u) := (Real.sqrt_mul hb u).symm
    have h1 : b * u + e ≤ (Real.sqrt (b * u) + Real.sqrt e) ^ 2 := by
      nlinarith [Real.sq_sqrt (mul_nonneg hb hu), Real.sq_sqrt he,
        mul_nonneg (Real.sqrt_nonneg (b * u)) (Real.sqrt_nonneg e)]
    have h2 : Real.sqrt (b * u + e) ≤ Real.sqrt ((Real.sqrt (b * u) + Real.sqrt e) ^ 2) :=
      Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt ((Real.sqrt (b * u) + Real.sqrt e) ^ 2) = Real.sqrt (b * u) + Real.sqrt e :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (b * u)) (Real.sqrt_nonneg e))
    nlinarith [hsq]
  have hsplit : ∀ u : ℝ, 0 ≤ u →
      a * Real.sqrt (b * u + e) ≤ a * Real.sqrt b * Real.sqrt u + a * Real.sqrt e := by
    intro u hu
    have h1 := hsqrt u hu
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    rw [mul_add] at h2
    nlinarith [h2]
  set u₀ : ℝ := max 1 (max (((2 * a * Real.sqrt b) / η) ^ 2) ((2 * a * Real.sqrt e) / η))
  have hL₀ : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 2 ≤ L → u₀ ≤ Real.log L := by
    refine ⟨Nat.ceil (Real.exp u₀), ?_⟩
    intro L hL hL2
    have hL2r : (2:ℝ) ≤ L := by exact_mod_cast hL2
    have hLpos : 0 < (L : ℝ) := by linarith
    have hcast : (Nat.ceil (Real.exp u₀) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have heq : Real.exp u₀ ≤ (L : ℝ) := le_trans (Nat.le_ceil (Real.exp u₀)) hcast
    exact (Real.le_log_iff_exp_le hLpos).mpr heq
  obtain ⟨L₀, hL₀⟩ := hL₀
  refine ⟨L₀, ?_⟩
  intro L hL hL2
  have hlog : u₀ ≤ Real.log L := hL₀ L hL hL2
  have hL2r : (2:ℝ) ≤ L := by exact_mod_cast hL2
  have hlogpos : 0 < Real.log L := Real.log_pos (by linarith : (1:ℝ) < (L:ℝ))
  have hsqrtu : Real.sqrt u₀ ≤ Real.sqrt (Real.log L) := Real.sqrt_le_sqrt hlog
  have hA : 2 * a * Real.sqrt b / η ≤ Real.sqrt u₀ := by
    have hh : ((2 * a * Real.sqrt b) / η) ^ 2 ≤ u₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : 0 ≤ (2 * a * Real.sqrt b) / η := by positivity
    have h3 : Real.sqrt (((2 * a * Real.sqrt b) / η) ^ 2) = (2 * a * Real.sqrt b) / η :=
      Real.sqrt_sq h2
    have h4 := Real.sqrt_le_sqrt hh
    rw [← h3]
    exact h4
  have hB : 2 * a * Real.sqrt e / η ≤ u₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hterm1 : a * Real.sqrt b * Real.sqrt (Real.log L) ≤ η / 2 * Real.log L := by
    have k1 : (η / 2) * (2 * a * Real.sqrt b / η) ≤ (η / 2) * Real.sqrt (Real.log L) :=
      mul_le_mul_of_nonneg_left (le_trans hA hsqrtu) (le_of_lt (by positivity : 0 < η / 2))
    have hηn : η ≠ 0 := ne_of_gt hη
    have key : (η / 2) * (2 * a * Real.sqrt b / η) = a * Real.sqrt b := by
      field_simp [hηn]
    rw [key] at k1
    nlinarith [Real.sqrt_nonneg (Real.log L), Real.sq_sqrt (le_of_lt hlogpos)]
  have hterm2 : a * Real.sqrt e ≤ η / 2 * Real.log L := by
    have k1 : (η / 2) * (2 * a * Real.sqrt e / η) ≤ (η / 2) * u₀ :=
      mul_le_mul_of_nonneg_left hB (le_of_lt (by positivity : 0 < η / 2))
    have hηn : η ≠ 0 := ne_of_gt hη
    have key : (η / 2) * (2 * a * Real.sqrt e / η) = a * Real.sqrt e := by
      field_simp [hηn]
    rw [key] at k1
    nlinarith [mul_le_mul_of_nonneg_left hlog (le_of_lt (by positivity : 0 < η / 2))]
  have h3 := hsplit (Real.log L) (le_of_lt hlogpos)
  nlinarith [hterm1, hterm2]

theorem capcmp_cyM_congr (n : ℕ) (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ)
    (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (h : ∀ x ∈ s, ∀ y ∈ t, X x y = Y x y) : cyM n s t X = cyM n s t Y := by
  unfold cyM SphereLib.Analysis.cycMoment
  refine MeasureTheory.setIntegral_congr_fun ?_ ?_
  · exact MeasurableSet.prod
      (MeasurableSet.pi Set.countable_univ (fun i _ => hsm))
      (MeasurableSet.pi Set.countable_univ (fun i _ => htm))
  · intro w hw
    have hx : ∀ i : Fin n, w.1 i ∈ s := by
      intro i
      exact Set.mem_pi.mp (Set.mem_prod.mp hw).1 i (Set.mem_univ i)
    have hy : ∀ j : Fin n, w.2 j ∈ t := by
      intro j
      exact Set.mem_pi.mp (Set.mem_prod.mp hw).2 j (Set.mem_univ j)
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [h (w.1 i) (hx i) (w.2 i) (hy i), h (w.1 i) (hx i) (w.2 (finRotate n i)) (hy (finRotate n i))]

theorem capcmp_hsN_congr (s t : Set ℝ) (X Y : ℝ → ℝ → ℝ)
    (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (h : ∀ x ∈ s, ∀ y ∈ t, X x y = Y x y) : hsN s t X = hsN s t Y := by
  unfold hsN SphereLib.Analysis.hsNormSq
  refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.prod hsm htm) ?_
  intro p hp
  have hx : p.1 ∈ s := (Set.mem_prod.mp hp).1
  have hy : p.2 ∈ t := (Set.mem_prod.mp hp).2
  show X p.1 p.2 ^ 2 = Y p.1 p.2 ^ 2
  rw [h p.1 hx p.2 hy]

theorem capcmp_hs_form_congr {s t : Set ℝ} {X Y : ℝ → ℝ → ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x ∈ s, ∀ y ∈ t, X x y = Y x y)
    (hX : IHS s t X ∧ FB s t X 1) : IHS s t Y ∧ FB s t Y 1 := by
  refine ⟨?_, ?_⟩
  · exact (MeasureTheory.memLp_congr_ae (MeasureTheory.ae_restrict_of_forall_mem (hs.prod ht)
      (fun p hp => h p.1 hp.1 p.2 hp.2))).mp hX.1
  · intro f g hf hg
    have he : (∫ p in s ×ˢ t, f p.1 * X p.1 p.2 * g p.2) =
        ∫ p in s ×ˢ t, f p.1 * Y p.1 p.2 * g p.2 := by
      apply MeasureTheory.setIntegral_congr_fun (hs.prod ht)
      intro p hp
      dsimp only
      rw [h p.1 hp.1 p.2 hp.2]
    rw [← he]
    exact hX.2 f g hf hg

theorem capcmp_cutoff_forms {s t u v : Set ℝ} (K : ℝ → ℝ → ℝ)
    (hu : MeasurableSet u) (hv : MeasurableSet v) (hus : u ⊆ s) (hvt : v ⊆ t)
    (hK : IHS u v K ∧ FB u v K 1) :
    IHS s t (fun x y => (u ×ˢ v).indicator (fun p : ℝ × ℝ => K p.1 p.2) (x, y)) ∧
      FB s t (fun x y => (u ×ˢ v).indicator (fun p : ℝ × ℝ => K p.1 p.2) (x, y)) 1 := by
  classical
  -- The cutoff is a single indicator on the product for the Hilbert–Schmidt condition.
  let D := u ×ˢ v
  have hD : MeasurableSet D := hu.prod hv
  have hsub : D ⊆ s ×ˢ t := fun _ hp => ⟨hus hp.1, hvt hp.2⟩
  refine ⟨?_, ?_⟩
  · change MeasureTheory.MemLp (D.indicator (fun p : ℝ × ℝ => K p.1 p.2)) 2
      (MeasureTheory.volume.restrict (s ×ˢ t))
    rw [MeasureTheory.memLp_indicator_iff_restrict hD.nullMeasurableSet,
      MeasureTheory.Measure.restrict_restrict hD, Set.inter_eq_left.mpr hsub]
    exact hK.1
  · intro f g hf hg
    have hpt : (fun p : ℝ × ℝ => f p.1 * (D.indicator (fun w : ℝ × ℝ => K w.1 w.2) p) * g p.2) =
        D.indicator (fun p => f p.1 * K p.1 p.2 * g p.2) := by
      funext p
      by_cases hp : p ∈ D
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, zero_mul]
    rw [hpt, MeasureTheory.setIntegral_indicator hD, Set.inter_eq_right.mpr hsub]
    have hfu := hf.mono_measure (MeasureTheory.Measure.restrict_mono hus le_rfl)
    have hgv := hg.mono_measure (MeasureTheory.Measure.restrict_mono hvt le_rfl)
    refine (hK.2 f g hfu hgv).trans ?_
    have h1 := MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono hus le_rfl)
      (Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg (f x))) hf.integrable_sq
    have h2 := MeasureTheory.integral_mono_measure
      (MeasureTheory.Measure.restrict_mono hvt le_rfl)
      (Filter.Eventually.of_forall (fun x : ℝ => sq_nonneg (g x))) hg.integrable_sq
    simp only [one_mul]
    exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem capcmp_tr_cos (Θ : ℝ) (L m n : ℕ) (hn : 1 ≤ n) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) :
    cyM n (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (capK L m) =
      cyM n (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) ∧
    hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) =
      hsN (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (capK L m) ∧
    IHS (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) ∧
    FB (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) 1 := by
  have hs : MeasurableSet (Set.Ioo 0 Θ) := measurableSet_Ioo
  have ht : MeasurableSet (Set.Ioo Θ Real.pi) := measurableSet_Ioo
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) Θ,
      HasDerivWithinAt Real.cos ((fun x => -Real.sin x) x) (Set.Ioo 0 Θ) x := by
    intro x _
    exact (Real.hasDerivAt_cos x).hasDerivWithinAt
  have hd2 : ∀ y ∈ Set.Ioo Θ Real.pi,
      HasDerivWithinAt Real.cos ((fun y => -Real.sin y) y) (Set.Ioo Θ Real.pi) y := by
    intro y _
    exact (Real.hasDerivAt_cos y).hasDerivWithinAt
  have hinj1 : Set.InjOn Real.cos (Set.Ioo 0 Θ) :=
    ((Real.strictAntiOn_cos.mono (Set.Icc_subset_Icc_right hΘpi)).injOn).mono
      Set.Ioo_subset_Icc_self
  have hinj2 : Set.InjOn Real.cos (Set.Ioo Θ Real.pi) :=
    ((Real.strictAntiOn_cos.mono (Set.Icc_subset_Icc_left hΘ0)).injOn).mono
      Set.Ioo_subset_Icc_self
  have hne1 : ∀ x ∈ Set.Ioo (0 : ℝ) Θ, (fun x => -Real.sin x) x ≠ 0 := by
    intro x hx
    have h1 : 0 < x := Set.mem_Ioo.mp hx |>.1
    have h2 : x < Real.pi := lt_of_lt_of_le (Set.mem_Ioo.mp hx).2 hΘpi
    have h3 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h1 h2
    exact neg_ne_zero.mpr (ne_of_gt h3)
  have hne2 : ∀ y ∈ Set.Ioo Θ Real.pi, (fun y => -Real.sin y) y ≠ 0 := by
    intro y hy
    have h1 : 0 < y := by
      rcases Set.mem_Ioo.mp hy with ⟨hy1, _⟩
      linarith
    have h2 : y < Real.pi := Set.mem_Ioo.mp hy |>.2
    have h3 : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h1 h2
    exact neg_ne_zero.mpr (ne_of_gt h3)
  have himg1 : Real.cos '' Set.Ioo 0 Θ = Set.Ioo (Real.cos Θ) 1 := by
    have h1 : Real.cos '' Set.Ioo 0 Θ = Set.Ioo (Real.cos Θ) (Real.cos 0) :=
      ContinuousOn.image_Ioo_of_strictAntiOn (a := 0) (b := Θ) hΘ0
        Real.continuous_cos.continuousOn
        (Real.strictAntiOn_cos.mono (Set.Icc_subset_Icc_right hΘpi))
    rw [Real.cos_zero] at h1
    exact h1
  have himg2 : Real.cos '' Set.Ioo Θ Real.pi = Set.Ioo (-1) (Real.cos Θ) := by
    have h1 : Real.cos '' Set.Ioo Θ Real.pi = Set.Ioo (Real.cos Real.pi) (Real.cos Θ) :=
      ContinuousOn.image_Ioo_of_strictAntiOn (a := Θ) (b := Real.pi) (by linarith)
        Real.continuous_cos.continuousOn
        (Real.strictAntiOn_cos.mono (Set.Icc_subset_Icc_left hΘ0))
    rw [Real.cos_pi] at h1
    exact h1
  have htr := SphereLib.Analysis.Internal.KernelTransport.Proof.main n
    (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Real.cos Real.cos
    (fun x => -Real.sin x) (fun y => -Real.sin y) (capK L m) hn hs ht hd hd2 hinj1 hinj2 hne1 hne2
  have hW : ∀ x ∈ Set.Ioo (0 : ℝ) Θ, ∀ y ∈ Set.Ioo Θ Real.pi,
      (fun x y => Real.sqrt |(fun x => -Real.sin x) x| * Real.sqrt |(fun y => -Real.sin y) y| *
        capK L m (Real.cos x) (Real.cos y)) x y = t3K L m x y := by
    intro x hx y hy
    have h1 : 0 < x := Set.mem_Ioo.mp hx |>.1
    have h2 : x < Real.pi := lt_of_lt_of_le (Set.mem_Ioo.mp hx).2 hΘpi
    have h3 : 0 ≤ Real.sin x := le_of_lt (Real.sin_pos_of_pos_of_lt_pi h1 h2)
    have h4 : 0 < y := by
      rcases Set.mem_Ioo.mp hy with ⟨hy1, _⟩
      linarith
    have h5 : y < Real.pi := Set.mem_Ioo.mp hy |>.2
    have h6 : 0 ≤ Real.sin y := le_of_lt (Real.sin_pos_of_pos_of_lt_pi h4 h5)
    show Real.sqrt |(-Real.sin x : ℝ)| * Real.sqrt |(-Real.sin y : ℝ)| *
        capK L m (Real.cos x) (Real.cos y) = t3K L m x y
    rw [abs_neg, abs_neg, abs_of_nonneg h3, abs_of_nonneg h6, ← Real.sqrt_mul h3]
    exact (capcmp_t3K_eq L m x y ⟨le_of_lt h1, le_of_lt h2⟩ ⟨le_of_lt h4, le_of_lt h5⟩).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg1, ← himg2]
    exact htr.1.trans
      (capcmp_cyM_congr n (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) _ _
        measurableSet_Ioo measurableSet_Ioo hW)
  · rw [← himg1, ← himg2]
    exact (htr.2.1.trans
      (capcmp_hsN_congr (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) _ _
        measurableSet_Ioo measurableSet_Ioo hW)).symm

  · dsimp only at htr
    rw [himg1, himg2] at htr
    have hcap := SphereLib.Slepian.Internal.CapFormBound.Proof.main Θ L m
    exact capcmp_hs_form_congr hs ht hW ⟨htr.2.2.1.mp hcap.1, (htr.2.2.2 1).mp hcap.2⟩

theorem capcmp_tr_opt (Θ d k B : ℝ) (q : ℝ → ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hd : 0 < d) (hk : 0 < k) (hB : 0 < B)
    (hq : ContinuousOn q (Set.Icc (Θ - d) (Θ + d)))
    (hqb : ∀ t ∈ Set.Icc (Θ - d) (Θ + d), 1 / B ≤ q t ∧ q t ≤ B) :
    let R₁ := k * ∫ t in (Θ - d)..Θ, q t
    let R₂ := k * ∫ s in Θ..(Θ + d), q s
    cyM n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) sincK =
      cyM n (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model k q) ∧
    IHS (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model k q) ∧
    FB (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model k q) 1 := by
  intro R₁ R₂
  let a := Θ - d
  let b := Θ + d
  have ha : a < Θ := by dsimp [a]; linarith
  have hb : Θ < b := by dsimp [b]; linarith
  let qe : ℝ → ℝ := fun x => q (max a (min b x))
  have hqeC : Continuous qe :=
    SphereLib.Slepian.Internal.BulkVariance.CollarError.Assemble.ce_q_clamp_continuous (ha.trans hb).le q hq
  have hqeq (x : ℝ) (hx : x ∈ Set.Icc a b) : qe x = q x := by
    change q (max a (min b x)) = q x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hqpos (x : ℝ) : 0 < qe x := by
    have hm : max a (min b x) ∈ Set.Icc a b :=
      ⟨le_max_left _ _, max_le (ha.trans hb).le (min_le_left _ _)⟩
    exact (show 0 < 1 / B by positivity).trans_le (hqb _ hm).1
  have hint {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      (∫ w in x..y, qe w) = ∫ w in x..y, q w := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [Set.uIcc_of_le hxy] at hw
    exact hqeq w ⟨hx.trans hw.1, hw.2.trans hy⟩
  let ψ : ℝ → ℝ := fun x => k * ∫ w in Θ..x, qe w
  let φ : ℝ → ℝ := -ψ
  have hψd (x : ℝ) : HasDerivAt ψ (k * qe x) x :=
    (hqeC.integral_hasStrictDerivAt Θ x).hasDerivAt.const_mul k
  have hψC : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hψd x).continuousAt)
  have hpos (x : ℝ) : 0 < k * qe x := mul_pos hk (hqpos x)
  have hψmono : StrictMono ψ := strictMono_of_hasDerivAt_pos hψd hpos
  have hφanti : StrictAnti φ := fun _ _ hxy => neg_lt_neg (hψmono hxy)
  have hφval (x : ℝ) : φ x = k * ∫ w in x..Θ, qe w := by
    change -(k * ∫ w in Θ..x, qe w) = _
    simp only [intervalIntegral.integral_symm Θ x, mul_neg]
  have hψΘ : ψ Θ = 0 := by simp [ψ]
  have hφΘ : φ Θ = 0 := by change -ψ Θ = 0; rw [hψΘ, neg_zero]
  have hφa : φ a = R₁ := by rw [hφval, hint le_rfl ha.le hb.le]
  have hψb : ψ b = R₂ := by
    change k * (∫ w in Θ..b, qe w) = R₂
    rw [hint ha.le hb.le le_rfl]
  have hR₁ : 0 < R₁ := by rw [← hφa, ← hφΘ]; exact hφanti ha
  have hR₂ : 0 < R₂ := by rw [← hψb, ← hψΘ]; exact hψmono hb
  have himgφ : φ '' Set.Ioo a Θ = Set.Ioo 0 R₁ := by
    have hφC : Continuous φ := hψC.neg
    rw [ContinuousOn.image_Ioo_of_strictAntiOn ha.le hφC.continuousOn (hφanti.strictAntiOn _),
      hφΘ, hφa]
  have himgψ : ψ '' Set.Ioo Θ b = Set.Ioo 0 R₂ := by
    rw [ContinuousOn.image_Ioo_of_strictMonoOn hb.le hψC.continuousOn (hψmono.strictMonoOn _),
      hψΘ, hψb]
  let W : ℝ → ℝ → ℝ := fun x y =>
    Real.sqrt |-(k * qe x)| * Real.sqrt |k * qe y| * sincK (φ x) (ψ y)
  have htr := SphereLib.Analysis.Internal.KernelTransport.Proof.main n
    (Set.Ioo a Θ) (Set.Ioo Θ b) φ ψ (fun x => -(k * qe x)) (fun y => k * qe y) sincK
    hn measurableSet_Ioo measurableSet_Ioo
    (fun x _ => (hψd x).neg.hasDerivWithinAt) (fun y _ => (hψd y).hasDerivWithinAt)
    hφanti.injective.injOn hψmono.injective.injOn
    (fun x _ => neg_ne_zero.mpr (hpos x).ne') (fun y _ => (hpos y).ne')
  dsimp only at htr
  rw [himgφ, himgψ] at htr
  have hW : ∀ x ∈ Set.Ioo a Θ, ∀ y ∈ Set.Ioo Θ b, W x y = t3model k q x y := by
    intro x hx y hy
    have hx' : x ∈ Set.Icc a b := ⟨hx.1.le, (hx.2.trans hb).le⟩
    have hy' : y ∈ Set.Icc a b := ⟨(ha.trans hy.1).le, hy.2.le⟩
    dsimp only [W]
    rw [abs_neg, abs_of_pos (hpos x), abs_of_pos (hpos y), hφval]
    change Real.sqrt (k * qe x) * Real.sqrt (k * qe y) *
      sincK (k * ∫ w in x..Θ, qe w) (k * ∫ w in Θ..y, qe w) = t3model k q x y
    rw [SphereLib.Slepian.Internal.OpticalIdentity.Proof.main k Θ qe hk hqeC (fun z => (hqpos z).le)]
    simp only [t3model, SphereLib.Slepian.Internal.BulkVariance.Defs.t3model]
    rw [hqeq x hx', hqeq y hy', hint hx'.1 (hx.2.trans hy.1).le hy'.2]
  have hS := SphereLib.Slepian.Internal.SincFormBound.Proof.main R₁ R₂ hR₁ hR₂
  refine ⟨htr.1.trans (capcmp_cyM_congr n _ _ W _ measurableSet_Ioo measurableSet_Ioo hW), ?_⟩
  exact capcmp_hs_form_congr measurableSet_Ioo measurableSet_Ioo hW
    ⟨htr.2.2.1.mp hS.1, (htr.2.2.2 1).mp hS.2⟩

theorem capcmp_model_rect (Θ d : ℝ) (L m n : ℕ) (hd0 : 0 < d) (hdΘ : d ≤ Θ) (hdpi : Θ + d ≤ Real.pi) :
    cyM n (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (capcmpModel Θ d L m) =
      cyM n (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model (t3k L) (t3q L m)) := by
  unfold cyM SphereLib.Analysis.cycMoment
  set B1 : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) Θ)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo Θ Real.pi))
  set B2 : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (Θ - d) Θ)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin n => Set.Ioo Θ (Θ + d)))
  have hB1 : MeasurableSet B1 :=
    MeasurableSet.prod (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))
      (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))
  have hB2 : MeasurableSet B2 :=
    MeasurableSet.prod (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))
      (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo))
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun w =>
    ∏ i : Fin n, capcmpModel Θ d L m (w.1 i) (w.2 i) *
      capcmpModel Θ d L m (w.1 i) (w.2 (finRotate n i))
  set G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun w =>
    ∏ i : Fin n, t3model (t3k L) (t3q L m) (w.1 i) (w.2 i) *
      t3model (t3k L) (t3q L m) (w.1 i) (w.2 (finRotate n i))
  have hpt : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), B1.indicator F w = B2.indicator G w := by
    intro w
    by_cases h2 : w ∈ B2
    · have h1 : w ∈ B1 := by
        rcases Set.mem_prod.mp h2 with ⟨h2a, h2b⟩
        simp only [Set.mem_pi, Set.mem_univ, forall_const] at h2a h2b
        refine Set.mem_prod.mpr ⟨?_, ?_⟩
        · simp only [Set.mem_pi, Set.mem_univ, forall_const]
          intro i
          rcases Set.mem_Ioo.mp (h2a i) with ⟨ha, hb⟩
          exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
        · simp only [Set.mem_pi, Set.mem_univ, forall_const]
          intro i
          rcases Set.mem_Ioo.mp (h2b i) with ⟨ha, hb⟩
          exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem h1 F, Set.indicator_of_mem h2 G]
      rcases Set.mem_prod.mp h2 with ⟨h2a, h2b⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_const] at h2a h2b
      refine Finset.prod_congr rfl (fun i _ => ?_)
      unfold capcmpModel
      rw [if_pos ⟨h2a i, h2b i⟩, if_pos ⟨h2a i, h2b (finRotate n i)⟩]
    · rw [Set.indicator_of_notMem h2 G]
      by_cases h1 : w ∈ B1
      · rw [Set.indicator_of_mem h1 F]
        rcases Set.mem_prod.mp h1 with ⟨h1a, h1b⟩
        simp only [Set.mem_pi, Set.mem_univ, forall_const] at h1a h1b
        by_contra! hne
        have hkey : ∀ i : Fin n, w.1 i ∈ Set.Ioo (Θ - d) Θ ∧ w.2 i ∈ Set.Ioo Θ (Θ + d) := by
          intro i
          by_contra hc
          rw [not_and_or] at hc
          apply hne
          rcases hc with hc1 | hc2
          · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            have hz : capcmpModel Θ d L m (w.1 i) (w.2 i) = 0 := by
              unfold capcmpModel
              have : ¬ (w.1 i ∈ Set.Ioo (Θ - d) Θ ∧ w.2 i ∈ Set.Ioo Θ (Θ + d)) :=
                fun hh => hc1 hh.1
              rw [if_neg this]
            rw [hz, zero_mul]
          · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            have hz : capcmpModel Θ d L m (w.1 i) (w.2 i) = 0 := by
              unfold capcmpModel
              have : ¬ (w.1 i ∈ Set.Ioo (Θ - d) Θ ∧ w.2 i ∈ Set.Ioo Θ (Θ + d)) :=
                fun hh => hc2 hh.2
              rw [if_neg this]
            rw [hz, zero_mul]
        apply h2
        refine Set.mem_prod.mpr ⟨?_, ?_⟩
        · simp only [Set.mem_pi, Set.mem_univ, forall_const]
          intro i
          exact (hkey i).1
        · simp only [Set.mem_pi, Set.mem_univ, forall_const]
          intro i
          exact (hkey i).2
      · rw [Set.indicator_of_notMem h1 F]
  have hrew : (∫ w in B1, F w) = (∫ w in B2, G w) := by
    rw [← MeasureTheory.integral_indicator hB1, ← MeasureTheory.integral_indicator hB2]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  exact hrew

theorem capcmp_hsplit_eq (Θ d : ℝ) (L m : ℕ) (hd0 : 0 < d) (hdΘ : d < Θ) :
    hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (fun t s => t3K L m t s - capcmpModel Θ d L m t s)
      = hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
        (fun t s => t3K L m t s -
          (if t ∈ Set.Icc (Θ - d) Θ ∧ s ∈ Set.Icc Θ (Θ + d)
            then t3model (t3k L) (t3q L m) t s else 0)) := by
  unfold hsN SphereLib.Analysis.hsNormSq
  set D : Set (ℝ × ℝ) := Set.Ioo 0 Θ ×ˢ Set.Ioo Θ Real.pi
  have hD : MeasurableSet D := MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo
  set N : Set (ℝ × ℝ) := (({Θ - d} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
    ((Set.univ : Set ℝ) ×ˢ {Θ + d})
  have hN : MeasureTheory.volume N = 0 := by
    unfold N
    refine MeasureTheory.measure_union_null ?_ ?_
    · show MeasureTheory.volume (({Θ - d} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0
      show (MeasureTheory.volume.prod MeasureTheory.volume) (({Θ - d} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0
      rw [MeasureTheory.Measure.prod_prod]
      simp
    · show MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ ({Θ + d} : Set ℝ)) = 0
      show (MeasureTheory.volume.prod MeasureTheory.volume) ((Set.univ : Set ℝ) ×ˢ ({Θ + d} : Set ℝ)) = 0
      rw [MeasureTheory.Measure.prod_prod]
      simp
  have hkey : ∀ p : ℝ × ℝ, p ∈ D → p ∉ N →
      (t3K L m p.1 p.2 - capcmpModel Θ d L m p.1 p.2) ^ 2 =
        (t3K L m p.1 p.2 -
          (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
            then t3model (t3k L) (t3q L m) p.1 p.2 else 0)) ^ 2 := by
    intro p hp hpN
    have hd1 : p.1 < Θ := (Set.mem_Ioo.mp (Set.mem_prod.mp hp).1).2
    have hd2 : Θ < p.2 := (Set.mem_Ioo.mp (Set.mem_prod.mp hp).2).1
    have hne1 : p.1 ≠ Θ - d := by
      intro h
      apply hpN
      exact Or.inl ⟨by simp [h], Set.mem_univ _⟩
    have hne2 : p.2 ≠ Θ + d := by
      intro h
      apply hpN
      exact Or.inr ⟨Set.mem_univ _, by simp [h]⟩
    have hIcc : (p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)) ↔
        (p.1 ∈ Set.Ioo (Θ - d) Θ ∧ p.2 ∈ Set.Ioo Θ (Θ + d)) := by
      constructor
      · intro h
        exact ⟨Set.mem_Ioo.mpr ⟨lt_of_le_of_ne (Set.mem_Icc.mp h.1).1 (Ne.symm hne1), hd1⟩,
          Set.mem_Ioo.mpr ⟨hd2, lt_of_le_of_ne (Set.mem_Icc.mp h.2).2 hne2⟩⟩
      · intro h
        exact ⟨Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_Ioo.mp h.1).1, le_of_lt (Set.mem_Ioo.mp h.1).2⟩,
          Set.mem_Icc.mpr ⟨le_of_lt (Set.mem_Ioo.mp h.2).1, le_of_lt (Set.mem_Ioo.mp h.2).2⟩⟩
    have hif : (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
          then t3model (t3k L) (t3q L m) p.1 p.2 else 0)
        = (if p.1 ∈ Set.Ioo (Θ - d) Θ ∧ p.2 ∈ Set.Ioo Θ (Θ + d)
          then t3model (t3k L) (t3q L m) p.1 p.2 else 0) := by
      by_cases hc : p.1 ∈ Set.Ioo (Θ - d) Θ ∧ p.2 ∈ Set.Ioo Θ (Θ + d)
      · rw [if_pos hc, if_pos (hIcc.mpr hc)]
      · rw [if_neg hc, if_neg (fun hh => hc (hIcc.mp hh))]
    show (t3K L m p.1 p.2 - capcmpModel Θ d L m p.1 p.2) ^ 2 =
        (t3K L m p.1 p.2 -
          (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
            then t3model (t3k L) (t3q L m) p.1 p.2 else 0)) ^ 2
    unfold capcmpModel
    rw [hif]
  have hcongr : (fun p : ℝ × ℝ => (t3K L m p.1 p.2 - capcmpModel Θ d L m p.1 p.2) ^ 2)
      =ᵐ[MeasureTheory.volume.restrict D]
      (fun p : ℝ × ℝ => (t3K L m p.1 p.2 -
          (if p.1 ∈ Set.Icc (Θ - d) Θ ∧ p.2 ∈ Set.Icc Θ (Θ + d)
            then t3model (t3k L) (t3q L m) p.1 p.2 else 0)) ^ 2) := by
    refine (MeasureTheory.ae_restrict_iff' hD).mpr ?_
    have hNae : ∀ᵐ p ∂MeasureTheory.volume, p ∉ N :=
      MeasureTheory.ae_iff.mpr (by
        show MeasureTheory.volume {a : ℝ × ℝ | ¬ a ∉ N} = 0
        have hseteq : ({a : ℝ × ℝ | ¬ a ∉ N} : Set (ℝ × ℝ)) = N := by
          refine Set.eq_of_subset_of_subset ?_ ?_
          · intro a ha
            exact not_not.mp ha
          · intro a ha
            exact fun hn => hn ha
        rw [hseteq]
        exact hN)
    filter_upwards [hNae] with p hpN
    intro hpD
    exact hkey p hpD hpN
  exact MeasureTheory.integral_congr_ae hcongr


theorem capcmp_model_forms (Θ d : ℝ) (L m : ℕ) (hdΘ : d ≤ Θ) (hdpi : Θ + d ≤ Real.pi)
    (hK : IHS (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model (t3k L) (t3q L m)) ∧
      FB (Set.Ioo (Θ - d) Θ) (Set.Ioo Θ (Θ + d)) (t3model (t3k L) (t3q L m)) 1) :
    IHS (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (capcmpModel Θ d L m) ∧
      FB (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (capcmpModel Θ d L m) 1 := by
  let u := Set.Ioo (Θ - d) Θ
  let v := Set.Ioo Θ (Θ + d)
  have hu : MeasurableSet u := measurableSet_Ioo
  have hv : MeasurableSet v := measurableSet_Ioo
  have hus : u ⊆ Set.Ioo 0 Θ := Set.Ioo_subset_Ioo (sub_nonneg.mpr hdΘ) le_rfl
  have hvt : v ⊆ Set.Ioo Θ Real.pi := Set.Ioo_subset_Ioo le_rfl hdpi
  have hcut := capcmp_cutoff_forms _ hu hv hus hvt hK
  refine capcmp_hs_form_congr measurableSet_Ioo measurableSet_Ioo ?_ hcut
  intro x _ y _
  by_cases h : x ∈ u ∧ y ∈ v
  · have hp : (x, y) ∈ u ×ˢ v := h
    change (u ×ˢ v).indicator _ (x, y) = _
    rw [Set.indicator_of_mem hp]
    exact (ite_eq_left h).symm
  · have hp : (x, y) ∉ u ×ˢ v := h
    change (u ×ˢ v).indicator _ (x, y) = _
    rw [Set.indicator_of_notMem hp]
    exact (ite_eq_right h).symm

/-! ### main -/

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → SphereLib.Slepian.CapComparison Θ := by
  intro Θ hΘ hΘpi
  intro n hn δ hδ
  have hsinΘ : 0 < Real.sin Θ :=
    Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [Real.pi_pos])
  have hΘ0 : 0 ≤ Θ := le_of_lt hΘ
  have hΘpi' : Θ ≤ Real.pi := by linarith [Real.pi_pos]
  set δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := lt_of_le_of_lt (min_le_right δ (1 / 2)) (by norm_num)
  have hδδ' : δ' ≤ δ := min_le_left δ (1 / 2)
  obtain ⟨d, hdpos, hdlΘ, hdpi, B, hB1, C, hqbound, hhs⟩ :=
    SphereLib.Slepian.Internal.HilbertSchmidtSplit.Proof.main Θ δ' hΘ hΘpi hδ'0 hδ'1
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) hB1
  set Cp : ℝ := max C 0
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hCp : C ≤ Cp := le_max_left _ _
  set c : ℝ := 1 / (2 * Real.pi ^ 2) + 1
  have hcpos : 0 < c := by
    have : 0 < 1 / (2 * Real.pi ^ 2) := by positivity
    linarith
  -- hs bound for the kernel
  have hhsbound : ∃ L₁ : ℕ, ∀ L m : ℕ, L₁ ≤ L → t3bulk Θ δ' L m →
      hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) ≤ c * Real.log L := by
    have hvar := SphereLib.Slepian.bulkVarianceLaw Θ hΘ hΘpi δ' hδ'0 1 (by norm_num)
    have h1 : ∀ᶠ L : ℕ in Filter.atTop, 2 ≤ L := Filter.eventually_ge_atTop 2
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (h1.and hvar)
    refine ⟨L₁, ?_⟩
    intro L m hL hm
    rcases hL₁ L hL with ⟨hL2, hLvar⟩
    have hm' := hLvar m hm
    have hL2r : (2:ℝ) ≤ L := by exact_mod_cast hL2
    have h1L : (1:ℝ) < (L : ℝ) := by linarith
    have hlogpos : 0 < Real.log L := Real.log_pos h1L
    have hcos := (capcmp_tr_cos Θ L m 1 (by norm_num) hΘ0 hΘpi').2.1
    have hsym : SphereLib.Slepian.symMoment Θ L m 1 =
        cyM 1 (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (capK L m) :=
      SphereLib.Slepian.Internal.KernelForm.Proof.main Θ L m 1 (by norm_num)
    have hcyone := capcmp_cyc_one (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (capK L m)
    have hsum : hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (t3K L m) =
        SphereLib.Slepian.blockVariance Θ L m := by
      rw [hcos, ← hcyone, ← hsym]
      exact capcmp_sym_one Θ L m
    rw [hsum]
    have habs := hm'
    rw [abs_le] at habs
    have hle : SphereLib.Slepian.blockVariance Θ L m / Real.log L ≤ 1 / (2 * Real.pi ^ 2) + 1 := by
      linarith
    have hmul := (div_le_iff₀ hlogpos).mp hle
    have h : (1 / (2 * Real.pi ^ 2) + 1) * Real.log L = c * Real.log L := by
      simp only [c]
    rw [← h]
    exact hmul
  obtain ⟨L₁, hL₁⟩ := hhsbound
  -- the A for the size bounds
  set A : ℝ := max 1 (max (B / d) (3 / 2 * d * B))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA2 : B / d ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA3 : 3 / 2 * d * B ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨A, hA1, capcmpR1 Θ δ' d, capcmpR2 Θ δ' d, ?_, ?_⟩
  -- size bounds
  · intro L m
    by_cases hb : (m : ℝ) ≤ (1 - δ') * Real.sin Θ * (L : ℝ) ∧ 1 ≤ L
    · have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hb.2
      have hkL : (L : ℝ) ≤ t3k L ∧ t3k L ≤ 3 / 2 * (L : ℝ) := by
        show (L : ℝ) ≤ (L : ℝ) + 1 / 2 ∧ (L : ℝ) + 1 / 2 ≤ 3 / 2 * (L : ℝ)
        constructor <;> linarith
      have hqB : ∀ t ∈ Set.Icc (Θ - d) (Θ + d), 1 / B ≤ t3q L m t ∧ t3q L m t ≤ B :=
        hqbound L m hb.1
      have hqC : ContinuousOn (t3q L m) (Set.Icc (Θ - d) (Θ + d)) :=
        capcmp_q_continuousOn L m (Θ - d) (Θ + d) (by linarith) (by linarith)
      have hqB1 : ∀ t ∈ Set.Icc (Θ - d) Θ, 1 / B ≤ t3q L m t ∧ t3q L m t ≤ B := by
        intro t ht
        exact hqB t ⟨ht.1, le_trans ht.2 (by linarith)⟩
      have hqB2 : ∀ t ∈ Set.Icc Θ (Θ + d), 1 / B ≤ t3q L m t ∧ t3q L m t ≤ B := by
        intro t ht
        exact hqB t ⟨le_trans (by linarith) ht.1, ht.2⟩
      have hqint1 := capcmp_q_int_bounds (t3q L m) (Θ - d) Θ B
        (by linarith) (ContinuousOn.mono hqC (by
          intro t ht; rcases Set.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Set.mem_Icc.mpr ⟨h1, le_trans h2 (by linarith)⟩)) hqB1 hB0
      have hqint2 := capcmp_q_int_bounds (t3q L m) Θ (Θ + d) B
        (by linarith) (ContinuousOn.mono hqC (by
          intro t ht; rcases Set.mem_Icc.mp ht with ⟨h1, h2⟩
          exact Set.mem_Icc.mpr ⟨le_trans (by linarith) h1, h2⟩)) hqB2 hB0
      have hR1 : capcmpR1 Θ δ' d L m = t3k L * ∫ t in (Θ - d)..Θ, t3q L m t := by
        simp only [capcmpR1, if_pos hb]
      have hR2 : capcmpR2 Θ δ' d L m = t3k L * ∫ s in Θ..(Θ + d), t3q L m s := by
        simp only [capcmpR2, if_pos hb]
      have hconv1 : (Θ - (Θ - d)) / B = d / B := by ring
      have hconv1b : (Θ - (Θ - d)) * B = d * B := by ring
      have hconv2 : (Θ + d - Θ) / B = d / B := by ring
      have hconv2b : (Θ + d - Θ) * B = d * B := by ring
      have hi1 : (d : ℝ) / B ≤ ∫ t in (Θ - d)..Θ, t3q L m t := by
        rw [← hconv1]; exact hqint1.1
      have hi1b : ∫ t in (Θ - d)..Θ, t3q L m t ≤ d * B := by
        rw [← hconv1b]; exact hqint1.2
      have hi2 : (d : ℝ) / B ≤ ∫ s in Θ..(Θ + d), t3q L m s := by
        rw [← hconv2]; exact hqint2.1
      have hi2b : ∫ s in Θ..(Θ + d), t3q L m s ≤ d * B := by
        rw [← hconv2b]; exact hqint2.2
      have hq1 : 0 ≤ ∫ t in (Θ - d)..Θ, t3q L m t :=
        le_trans (by positivity : (0:ℝ) ≤ d / B) hi1
      have hq2 : 0 ≤ ∫ s in Θ..(Θ + d), t3q L m s :=
        le_trans (by positivity : (0:ℝ) ≤ d / B) hi2
      rw [hR1, hR2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hdiv : (L : ℝ) / A ≤ (L : ℝ) * (d / B) := by
          have h1 : (L : ℝ) / A ≤ (L : ℝ) / (B / d) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity : 0 < B / d) hA2
          have h2 : (L : ℝ) / (B / d) = (L : ℝ) * (d / B) := by
            rw [div_div_eq_mul_div, mul_div_assoc]
          rw [h2] at h1
          exact h1
        have hprod : (L : ℝ) * (d / B) ≤ t3k L * ∫ t in (Θ - d)..Θ, t3q L m t :=
          calc (L : ℝ) * (d / B)
              ≤ t3k L * (d / B) := mul_le_mul_of_nonneg_right hkL.1 (by positivity)
            _ ≤ t3k L * ∫ t in (Θ - d)..Θ, t3q L m t :=
                  mul_le_mul_of_nonneg_left hi1 (by show (0:ℝ) ≤ t3k L; show (0:ℝ) ≤ (L : ℝ) + 1 / 2; positivity)
        exact le_trans hdiv hprod
      · have h1 : t3k L * ∫ t in (Θ - d)..Θ, t3q L m t ≤ (3 / 2 * d * B) * (L : ℝ) := by
          have h2 : t3k L * ∫ t in (Θ - d)..Θ, t3q L m t ≤ (3 / 2 * (L : ℝ)) * (d * B) :=
            calc t3k L * ∫ t in (Θ - d)..Θ, t3q L m t
                ≤ (3 / 2 * (L : ℝ)) * ∫ t in (Θ - d)..Θ, t3q L m t :=
                  mul_le_mul_of_nonneg_right hkL.2 hq1
              _ ≤ (3 / 2 * (L : ℝ)) * (d * B) :=
                  mul_le_mul_of_nonneg_left hi1b (by positivity)
          have h3 : (3 / 2 * (L : ℝ)) * (d * B) = (3 / 2 * d * B) * (L : ℝ) := by ring
          rw [h3] at h2
          exact h2
        have h2 : (3 / 2 * d * B) * (L : ℝ) ≤ A * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hA3 (Nat.cast_nonneg L)
        exact le_trans h1 h2
      · have hdiv : (L : ℝ) / A ≤ (L : ℝ) * (d / B) := by
          have h1 : (L : ℝ) / A ≤ (L : ℝ) / (B / d) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity : 0 < B / d) hA2
          have h2 : (L : ℝ) / (B / d) = (L : ℝ) * (d / B) := by
            rw [div_div_eq_mul_div, mul_div_assoc]
          rw [h2] at h1
          exact h1
        have hprod : (L : ℝ) * (d / B) ≤ t3k L * ∫ s in Θ..(Θ + d), t3q L m s :=
          calc (L : ℝ) * (d / B)
              ≤ t3k L * (d / B) := mul_le_mul_of_nonneg_right hkL.1 (by positivity)
            _ ≤ t3k L * ∫ s in Θ..(Θ + d), t3q L m s :=
                  mul_le_mul_of_nonneg_left hi2 (by show (0:ℝ) ≤ t3k L; show (0:ℝ) ≤ (L : ℝ) + 1 / 2; positivity)
        exact le_trans hdiv hprod
      · have h1 : t3k L * ∫ s in Θ..(Θ + d), t3q L m s ≤ (3 / 2 * d * B) * (L : ℝ) := by
          have h2 : t3k L * ∫ s in Θ..(Θ + d), t3q L m s ≤ (3 / 2 * (L : ℝ)) * (d * B) :=
            calc t3k L * ∫ s in Θ..(Θ + d), t3q L m s
                ≤ (3 / 2 * (L : ℝ)) * ∫ s in Θ..(Θ + d), t3q L m s :=
                  mul_le_mul_of_nonneg_right hkL.2 hq2
              _ ≤ (3 / 2 * (L : ℝ)) * (d * B) :=
                  mul_le_mul_of_nonneg_left hi2b (by positivity)
          have h3 : (3 / 2 * (L : ℝ)) * (d * B) = (3 / 2 * d * B) * (L : ℝ) := by ring
          rw [h3] at h2
          exact h2
        have h2 : (3 / 2 * d * B) * (L : ℝ) ≤ A * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hA3 (Nat.cast_nonneg L)
        exact le_trans h1 h2
    · simp only [capcmpR1, if_neg hb, capcmpR2, if_neg hb]
      have hdiv : (L : ℝ) / A ≤ (L : ℝ) := div_le_self (Nat.cast_nonneg L) hA1
      have hmul : (L : ℝ) ≤ A * (L : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg L) hA1
      exact ⟨hdiv, hmul, hdiv, hmul⟩
  -- the moment estimate
  · intro η hη
    have hpt : ∀ L m : ℕ, max L₁ 2 ≤ L → (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) →
        |SphereLib.Slepian.symMoment Θ L m n -
            SphereLib.Slepian.modelMoment n (capcmpR1 Θ δ' d L m) (capcmpR2 Θ δ' d L m)| ≤
          2 * (n : ℝ) * Real.sqrt Cp * Real.sqrt (2 * c * Real.log L + 2 * Cp) := by
      intro L m hL hmb
      have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
      have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
      have hL1r : 1 ≤ L := by omega
      have hL2r : ((2:ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hL2
      have h1L : (1:ℝ) < ((L : ℕ) : ℝ) := by
        have h2lt : (1:ℝ) < ((2:ℕ):ℝ) := by norm_num
        exact lt_of_lt_of_le h2lt hL2r
      have hlogpos : 0 < Real.log ((L : ℕ) : ℝ) := Real.log_pos h1L
      have hmb' : t3bulk Θ δ' L m := by
        have hcmp : (1 - δ : ℝ) ≤ 1 - δ' := by linarith [hδδ']
        have hstep : (1 - δ) * Real.sin Θ * (L : ℝ) ≤ (1 - δ') * Real.sin Θ * (L : ℝ) := by
          have h1 : (1 - δ) * Real.sin Θ ≤ (1 - δ') * Real.sin Θ :=
            mul_le_mul_of_nonneg_right hcmp (le_of_lt hsinΘ)
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L)
        exact le_trans hmb hstep
      set X : ℝ → ℝ → ℝ := t3K L m
      set Y : ℝ → ℝ → ℝ := capcmpModel Θ d L m
      have hsym : SphereLib.Slepian.symMoment Θ L m n =
          cyM n (Set.Ioo (Real.cos Θ) 1) (Set.Ioo (-1) (Real.cos Θ)) (capK L m) :=
        SphereLib.Slepian.Internal.KernelForm.Proof.main Θ L m n hn
      have hcos := capcmp_tr_cos Θ L m n hn hΘ0 hΘpi'
      have hcond : (m : ℝ) ≤ (1 - δ') * Real.sin Θ * (L : ℝ) ∧ 1 ≤ L := ⟨hmb', hL1r⟩
      have hR1 : capcmpR1 Θ δ' d L m = t3k L * ∫ t in (Θ - d)..Θ, t3q L m t := by
        simp only [capcmpR1, if_pos hcond]
      have hR2 : capcmpR2 Θ δ' d L m = t3k L * ∫ s in Θ..(Θ + d), t3q L m s := by
        simp only [capcmpR2, if_pos hcond]
      have hmod : SphereLib.Slepian.modelMoment n (capcmpR1 Θ δ' d L m) (capcmpR2 Θ δ' d L m) =
          cyM n (Set.Ioo 0 (capcmpR1 Θ δ' d L m)) (Set.Ioo 0 (capcmpR2 Θ δ' d L m)) sincK :=
        SphereLib.Slepian.modelMoment_eq_cycMoment n _ _
      have hqC : ContinuousOn (t3q L m) (Set.Icc (Θ - d) (Θ + d)) :=
        capcmp_q_continuousOn L m (Θ - d) (Θ + d) (by linarith) (by linarith)
      have hqB : ∀ t ∈ Set.Icc (Θ - d) (Θ + d), 1 / B ≤ t3q L m t ∧ t3q L m t ≤ B :=
        hqbound L m hmb'
      have htropt := capcmp_tr_opt Θ d (t3k L) B (t3q L m) n hn hdpos
        (by show 0 < (L : ℝ) + 1 / 2; positivity) hB0 hqC hqB
      have hrect := capcmp_model_rect Θ d L m n hdpos (le_of_lt hdlΘ) (le_of_lt hdpi)
      have hchain : |SphereLib.Slepian.symMoment Θ L m n -
            SphereLib.Slepian.modelMoment n (capcmpR1 Θ δ' d L m) (capcmpR2 Θ δ' d L m)| =
          |cyM n (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X -
            cyM n (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y| := by
        rw [hsym, hcos.1, hmod, hR1, hR2, htropt.1, hrect]
      rw [hchain]
      have hY := capcmp_model_forms Θ d L m (le_of_lt hdlΘ) (le_of_lt hdpi) htropt.2
      have hcy := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.main n
        (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X Y hn measurableSet_Ioo measurableSet_Ioo
        hcos.2.2.1 hY.1 hcos.2.2.2 hY.2
      have hhsX : hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X ≤ c * Real.log L :=
        hL₁ L m hL1 hmb'
      have hhsD : hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (fun x y => X x y - Y x y) ≤ Cp := by
        show hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi)
            (fun t s => t3K L m t s - capcmpModel Θ d L m t s) ≤ Cp
        rw [capcmp_hsplit_eq Θ d L m hdpos hdlΘ]
        exact le_trans (hhs L m hmb') hCp
      have hhsY : hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y ≤
          2 * hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X +
            2 * hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (fun x y => X x y - Y x y) :=
        capcmp_hs_split (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X Y hcos.2.2.1 hY.1
      have hmax : max (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X))
          (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y)) ≤
          Real.sqrt (2 * c * Real.log L + 2 * Cp) := by
        apply max_le
        · apply Real.sqrt_le_sqrt
          nlinarith [hhsX, hCp0, hlogpos, hcpos]
        · apply Real.sqrt_le_sqrt
          nlinarith [hhsX, hhsD, hlogpos, hcpos]
      have hndle : Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (fun x y => X x y - Y x y))
          ≤ Real.sqrt Cp := Real.sqrt_le_sqrt hhsD
      have h3 : (2 * (n : ℝ) *
            Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) (fun x y => X x y - Y x y))) *
            max (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X))
              (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y)) ≤
          (2 * (n : ℝ) * Real.sqrt Cp) *
            max (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X))
              (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y)) := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left hndle
          have hnn : (0:ℝ) ≤ 2 * (n : ℝ) := by positivity
          exact hnn
        · have hnn : (0:ℝ) ≤ max (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X))
              (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y)) :=
            le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
          exact hnn
      have h4 : (2 * (n : ℝ) * Real.sqrt Cp) *
            max (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) X))
              (Real.sqrt (hsN (Set.Ioo 0 Θ) (Set.Ioo Θ Real.pi) Y)) ≤
          2 * (n : ℝ) * Real.sqrt Cp * Real.sqrt (2 * c * Real.log L + 2 * Cp) := by
        apply mul_le_mul_of_nonneg_left hmax
        have hnn : (0:ℝ) ≤ 2 * (n : ℝ) * Real.sqrt Cp := by positivity
        exact hnn
      exact le_trans hcy (le_trans h3 h4)
    obtain ⟨L₀, hL₀⟩ := capcmp_o_log η (2 * (n : ℝ) * Real.sqrt Cp) (2 * c) (2 * Cp) hη
      (by positivity) (by positivity) (by positivity)
    have hlt : ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
        (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) →
        |SphereLib.Slepian.symMoment Θ L m n -
            SphereLib.Slepian.modelMoment n (capcmpR1 Θ δ' d L m) (capcmpR2 Θ δ' d L m)| ≤
          η * Real.log L := by
      have h1 : ∀ᶠ L : ℕ in Filter.atTop, max L₀ (max L₁ 2) ≤ L :=
        Filter.eventually_ge_atTop _
      filter_upwards [h1] with L hL m hm
      have hL₀' : L₀ ≤ L := le_trans (le_max_left _ _) hL
      have hLp : max L₁ 2 ≤ L := le_trans (le_max_right _ _) hL
      have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hLp
      exact le_trans (hpt L m hLp hm) (hL₀ L hL₀' hL2)
    exact hlt


end SphereLib.Slepian.Internal.CapComparison.Proof
