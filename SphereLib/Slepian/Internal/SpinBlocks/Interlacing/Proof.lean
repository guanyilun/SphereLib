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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.ZonePlungeLaw
import SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof

/-! Machine-found proof (Lean service goal SPININTER_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.Interlacing.Proof

theorem trig_mono {θ Θ : ℝ} (hθ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hΘ : 0 ≤ Θ) (hΘπ : Θ ≤ Real.pi)
    (h : θ ≤ Θ) : Real.sin (θ / 2) ^ 2 * Real.cos (Θ / 2) ^ 2 ≤
      Real.sin (Θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by
  have hsθ : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hcθ : 0 ≤ Real.cos (θ / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith
  have hsΘ : 0 ≤ Real.sin (Θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hcΘ : 0 ≤ Real.cos (Θ / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith
  have hcross : Real.sin (θ / 2) * Real.cos (Θ / 2) ≤ Real.sin (Θ / 2) * Real.cos (θ / 2) := by
    have hsub := Real.sin_sub (θ / 2) (Θ / 2)
    have hneg : Real.sin (θ / 2 - Θ / 2) ≤ 0 := by
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
      · linarith
      · linarith [Real.pi_pos]
    linarith
  have hsq : (Real.sin (θ / 2) * Real.cos (Θ / 2)) * (Real.sin (θ / 2) * Real.cos (Θ / 2)) ≤
      (Real.sin (Θ / 2) * Real.cos (θ / 2)) * (Real.sin (Θ / 2) * Real.cos (θ / 2)) :=
    mul_self_le_mul_self (mul_nonneg hsθ hcΘ) hcross
  nlinarith [mul_nonneg hsθ hcΘ, mul_nonneg hsΘ hcθ]

theorem wq_cross (P Q : ℕ) (θ Θ : ℝ) :
    SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW (P + 1) Q θ ^ 2 * Real.cos (Θ / 2) ^ 2 =
      SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW P (Q + 1) θ ^ 2 * Real.sin (Θ / 2) ^ 2 +
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW P Q θ ^ 2 *
          (Real.sin (θ / 2) ^ 2 * Real.cos (Θ / 2) ^ 2 -
            Real.cos (θ / 2) ^ 2 * Real.sin (Θ / 2) ^ 2) := by
  simp only [SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW, mul_pow, pow_succ]
  ring

theorem scSignCompare {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (x : ℝ)
    (eA : E →ₗ[ℂ] EuclideanSpace ℂ ι) (eB : E →ₗ[ℂ] EuclideanSpace ℂ κ)
    (hiA : Function.Injective eA) (hiB : Function.Injective eB)
    (h : ∀ v, 0 < SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ B x (eB v) →
      0 < SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ A x (eA v)) :
    (Finset.univ.filter (fun i => x < hB.eigenvalues i)).card + Module.finrank ℂ E ≤
      (Finset.univ.filter (fun i => x < hA.eigenvalues i)).card + Fintype.card κ := by
  let S : Finset κ := Finset.univ.filter (fun i => x < hB.eigenvalues i)
  let W := SphereLib.Spectral.Vs hB.eigenvectorBasis S
  let U := W.comap eB
  let fB := eB.domRestrict U
  let fA := eA.domRestrict U
  have hrB : LinearMap.range fB = eB.range ⊓ W := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq]
  have hfB : Function.Injective fB := fun _ _ h => Subtype.ext (hiB h)
  have hfA : Function.Injective fA := fun _ _ h => Subtype.ext (hiA h)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq eB.range W
  have hsup := Submodule.finrank_le (eB.range ⊔ W)
  rw [finrank_euclideanSpace] at hsup
  rw [← hrB, LinearMap.finrank_range_of_inj hfB, LinearMap.finrank_range_of_inj hiB,
    SphereLib.Spectral.finrank_vs] at hdim
  have hpos : ∀ v ∈ LinearMap.range fA, v ≠ 0 →
      x * ‖v‖ ^ 2 < RCLike.re (inner ℂ v (Matrix.toEuclideanLin A v)) := by
    rintro v ⟨w, rfl⟩ hv
    have hw : eB w.val ≠ 0 := by
      intro hz
      have he : w.val = 0 := hiB (by simpa using hz)
      exact hv (by change eA w.val = 0; simp [he])
    have hp := SphereLib.Spectral.re_inner_gt_of_mem_vs hB x
      (S := S) (fun i hi => (Finset.mem_filter.mp hi).2) w.property hw
    have hc := h w.val (by
      change 0 < SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ B x (eB w.val)
      unfold SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
      linarith)
    change _ < RCLike.re (inner ℂ (eA w.val) (Matrix.toEuclideanLin A (eA w.val)))
    unfold SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ at hc
    change x * ‖eA w.val‖ ^ 2 < _
    linarith
  have hn := SphereLib.Spectral.finrank_le_card_of_pos hA x (LinearMap.range fA) hpos
  rw [LinearMap.finrank_range_of_inj hfA] at hn
  have hn' : Module.finrank ℂ U ≤ (Finset.univ.filter (fun i => x < hA.eigenvalues i)).card := by
    exact_mod_cast hn
  dsimp [S] at hdim
  omega

theorem scQ_split_gen (s L : ℕ) (m : ℤ) (Θ x : ℝ) (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi)
    (v : EuclideanSpace ℂ (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scI s L m)) :
    SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
        (SphereLib.Slepian.spinBlock s Θ L m) x v =
      (1 - x) * (∫ θ in (0 : ℝ)..Θ,
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ) -
        x * (∫ θ in Θ..Real.pi,
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ) := by
  have hc := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity_cont s L m v
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 Θ)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) Θ Real.pi)
  rw [SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ,
    SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQuad s L m _ hΘ0 hΘ1,
    SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scNorm]
  change (∫ θ in (0 : ℝ)..Θ,
      SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ) -
    x * (∫ θ in (0 : ℝ)..Real.pi,
      SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ) = _
  rw [← hs]
  ring

theorem unit_bounds (s L : ℕ) (m : ℤ) (Θ : ℝ) (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi)
    (i : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scI s L m) :
    let lam := (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i
    0 ≤ lam ∧ lam ≤ 1 := by
  dsimp only
  let h := SphereLib.Slepian.spinBlock_isHermitian s Θ L m
  let v := h.eigenvectorBasis i
  have hn : ‖v‖ = 1 := h.eigenvectorBasis.norm_eq_one i
  have hQ (x : ℝ) : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
      (SphereLib.Slepian.spinBlock s Θ L m) x v = h.eigenvalues i - x := by
    have hv : Matrix.toEuclideanLin (SphereLib.Slepian.spinBlock s Θ L m) v =
        (h.eigenvalues i : ℂ) • v :=
      SphereLib.Spectral.toEuclideanLin_eigenvectorBasis h i
    rw [SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ, hv, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hn, pow_two]
    simp
  constructor
  · have hle : 0 ≤ ∫ θ in (0 : ℝ)..Θ,
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ :=
      intervalIntegral.integral_nonneg hΘ0 (fun θ hθ =>
        mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hΘ1)))
    have hq := scQ_split_gen s L m Θ 0 hΘ0 hΘ1 v
    rw [hQ] at hq
    change 0 ≤ h.eigenvalues i
    simp only [sub_zero, one_mul, zero_mul] at hq
    linarith
  · have hle : 0 ≤ ∫ θ in Θ..Real.pi,
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity s L m v θ :=
      intervalIntegral.integral_nonneg hΘ1 (fun θ hθ =>
        mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (hΘ0.trans hθ.1) hθ.2))
    have hq := scQ_split_gen s L m Θ 1 hΘ0 hΘ1 v
    rw [hQ] at hq
    change h.eigenvalues i ≤ 1
    simp only [sub_self, zero_mul, one_mul, zero_sub] at hq
    linarith

noncomputable def ncount (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
    x < (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card

theorem scCompare_gen (sA sB L : ℕ) (m : ℤ) (n aA bA aB bB : ℕ)
    (hdA : n + aA + bA ≤ L + 1 - SphereLib.Slepian.spinStart sA m)
    (hdB : n + aB + bB ≤ L + 1 - SphereLib.Slepian.spinStart sB m)
    (hp : (m + (sB : ℤ)).natAbs + 2 * aB = (m + (sA : ℤ)).natAbs + 2 * aA + 1)
    (hq : (m - (sA : ℤ)).natAbs + 2 * bA = (m - (sB : ℤ)).natAbs + 2 * bB + 1)
    (Θ x : ℝ) (hΘ0 : 0 < Θ) (hΘ1 : Θ < Real.pi) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ncount sB Θ L m x + n ≤ ncount sA Θ L m x + (L + 1 - SphereLib.Slepian.spinStart sB m) := by
  let eA := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scEmb sA L m n aA bA hdA
  let eB := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scEmb sB L m n aB bB hdB
  have h := scSignCompare
    (SphereLib.Slepian.spinBlock_isHermitian sA Θ L m)
    (SphereLib.Slepian.spinBlock_isHermitian sB Θ L m) x eA eB
    (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scEmb_inj _ _ _ _ _ _ _)
    (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scEmb_inj _ _ _ _ _ _ _) (by
      intro v hBpos
      have hF (θ : ℝ) : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ =
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sA : ℤ)).natAbs + 2 * aA)
              ((m - (sA : ℤ)).natAbs + 2 * bA) θ ^ 2 *
            (‖v.val.eval (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scT θ : ℂ)‖ ^ 2 *
              Real.sin θ) :=
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensityFactor sA L m n aA bA hdA v θ
      have hG (θ : ℝ) : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ =
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sB : ℤ)).natAbs + 2 * aB)
              ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 *
            (‖v.val.eval (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scT θ : ℂ)‖ ^ 2 *
              Real.sin θ) :=
        SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensityFactor sB L m n aB bB hdB v θ
      have hK (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
          0 ≤ ‖v.val.eval (SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scT θ : ℂ)‖ ^ 2 *
            Real.sin θ :=
        mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hws (θ : ℝ) : 0 ≤
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sA : ℤ)).natAbs + 2 * aA)
            ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 := sq_nonneg _
      have hbase : ∀ θ : ℝ,
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sB : ℤ)).natAbs + 2 * aB)
                ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 * Real.cos (Θ / 2) ^ 2 =
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sA : ℤ)).natAbs + 2 * aA)
                  ((m - (sA : ℤ)).natAbs + 2 * bA) θ ^ 2 * Real.sin (Θ / 2) ^ 2 +
              SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW ((m + (sA : ℤ)).natAbs + 2 * aA)
                  ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 *
                (Real.sin (θ / 2) ^ 2 * Real.cos (Θ / 2) ^ 2 -
                  Real.cos (θ / 2) ^ 2 * Real.sin (Θ / 2) ^ 2) := by
        intro θ
        rw [hp, hq]
        exact wq_cross ((m + (sA : ℤ)).natAbs + 2 * aA) ((m - (sB : ℤ)).natAbs + 2 * bB) θ Θ
      have hlo (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Θ) :
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ *
              Real.cos (Θ / 2) ^ 2 ≤
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ *
              Real.sin (Θ / 2) ^ 2 := by
        have htr : Real.sin (θ / 2) ^ 2 * Real.cos (Θ / 2) ^ 2 -
            Real.cos (θ / 2) ^ 2 * Real.sin (Θ / 2) ^ 2 ≤ 0 := by
          nlinarith [trig_mono hθ.1 (hθ.2.trans hΘ1.le) hΘ0.le hΘ1.le hθ.2]
        have hbs : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW
              ((m + (sB : ℤ)).natAbs + 2 * aB) ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 *
              Real.cos (Θ / 2) ^ 2 ≤
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW
              ((m + (sA : ℤ)).natAbs + 2 * aA) ((m - (sA : ℤ)).natAbs + 2 * bA) θ ^ 2 *
              Real.sin (Θ / 2) ^ 2 := by
          rw [hbase]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (hws θ) htr]
        rw [hG θ, hF θ]
        nlinarith [mul_le_mul_of_nonneg_right hbs (hK θ ⟨hθ.1, hθ.2.trans hΘ1.le⟩)]
      have hhi (θ : ℝ) (hθ : θ ∈ Set.Icc Θ Real.pi) :
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ *
              Real.sin (Θ / 2) ^ 2 ≤
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ *
              Real.cos (Θ / 2) ^ 2 := by
        have htr : 0 ≤ Real.sin (θ / 2) ^ 2 * Real.cos (Θ / 2) ^ 2 -
            Real.cos (θ / 2) ^ 2 * Real.sin (Θ / 2) ^ 2 := by
          nlinarith [trig_mono hΘ0.le hΘ1.le (hΘ0.le.trans hθ.1) hθ.2 hθ.1]
        have hbs : SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW
              ((m + (sA : ℤ)).natAbs + 2 * aA) ((m - (sA : ℤ)).natAbs + 2 * bA) θ ^ 2 *
              Real.sin (Θ / 2) ^ 2 ≤
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scW
              ((m + (sB : ℤ)).natAbs + 2 * aB) ((m - (sB : ℤ)).natAbs + 2 * bB) θ ^ 2 *
              Real.cos (Θ / 2) ^ 2 := by
          rw [hbase]
          nlinarith [mul_nonneg (hws θ) htr]
        rw [hF θ, hG θ]
        nlinarith [mul_le_mul_of_nonneg_right hbs (hK θ ⟨hΘ0.le.trans hθ.1, hθ.2⟩)]
      have hspos : 0 < Real.sin (Θ / 2) ^ 2 := by
        apply sq_pos_of_ne_zero
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have hcpos : 0 < Real.cos (Θ / 2) ^ 2 := by
        apply sq_pos_of_ne_zero
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
      have hmono1 : (∫ θ in (0 : ℝ)..Θ,
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ) *
            Real.cos (Θ / 2) ^ 2 ≤
          (∫ θ in (0 : ℝ)..Θ,
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ) *
            Real.sin (Θ / 2) ^ 2 := by
        have hm : (∫ θ in (0 : ℝ)..Θ,
              SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ *
                Real.cos (Θ / 2) ^ 2) ≤
            (∫ θ in (0 : ℝ)..Θ,
              SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ *
                Real.sin (Θ / 2) ^ 2) := by
          apply intervalIntegral.integral_mono_on hΘ0.le
          · exact ((SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity_cont sB L m
              (eB v)).mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) _ _
          · exact ((SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity_cont sA L m
              (eA v)).mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) _ _
          · intro θ hθ
            exact hlo θ ⟨hθ.1, hθ.2⟩
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_mul_const] at hm
        exact hm
      have hmono2 : (∫ θ in Θ..Real.pi,
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ) *
            Real.sin (Θ / 2) ^ 2 ≤
          (∫ θ in Θ..Real.pi,
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ) *
            Real.cos (Θ / 2) ^ 2 := by
        have hm : (∫ θ in Θ..Real.pi,
              SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sA L m (eA v) θ *
                Real.sin (Θ / 2) ^ 2) ≤
            (∫ θ in Θ..Real.pi,
              SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity sB L m (eB v) θ *
                Real.cos (Θ / 2) ^ 2) := by
          apply intervalIntegral.integral_mono_on hΘ1.le
          · exact ((SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity_cont sA L m
              (eA v)).mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) _ _
          · exact ((SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scDensity_cont sB L m
              (eB v)).mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) _ _
          · intro θ hθ
            exact hhi θ ⟨hθ.1, hθ.2⟩
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_mul_const] at hm
        exact hm
      have hqA := scQ_split_gen sA L m Θ x hΘ0.le hΘ1.le (eA v)
      have hqB := scQ_split_gen sB L m Θ x hΘ0.le hΘ1.le (eB v)
      have hle : Real.cos (Θ / 2) ^ 2 *
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
              (SphereLib.Slepian.spinBlock sB Θ L m) x (eB v) ≤
          Real.sin (Θ / 2) ^ 2 *
            SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
              (SphereLib.Slepian.spinBlock sA Θ L m) x (eA v) := by
        rw [hqA, hqB]
        nlinarith [mul_le_mul_of_nonneg_left hmono1 (by linarith : 0 ≤ 1 - x),
          mul_le_mul_of_nonneg_left hmono2 hx0]
      have hpos : 0 < Real.cos (Θ / 2) ^ 2 *
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
            (SphereLib.Slepian.spinBlock sB Θ L m) x (eB v) := mul_pos hcpos hBpos
      have hpos2 : 0 < Real.sin (Θ / 2) ^ 2 *
          SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scQ
            (SphereLib.Slepian.spinBlock sA Θ L m) x (eA v) := lt_of_lt_of_le hpos hle
      exact pos_of_mul_pos_right hpos2 hspos.le)
  simpa [ncount, SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scPolyRank,
    SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scI] using h

theorem ncount_le (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (x : ℝ) :
    ncount s Θ L m x ≤ L + 1 - SphereLib.Slepian.spinStart s m := by
  unfold ncount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem ncount_full (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (x : ℝ) (hx : x < 0)
    (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi) :
    ncount s Θ L m x = L + 1 - SphereLib.Slepian.spinStart s m := by
  unfold ncount
  rw [Finset.filter_true_of_mem
    (fun i _ => lt_of_lt_of_le hx (unit_bounds s L m Θ hΘ0 hΘ1 i).1)]
  simp

theorem ncount_empty (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (x : ℝ) (hx : 1 < x)
    (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi) : ncount s Θ L m x = 0 := by
  unfold ncount
  rw [Finset.filter_false_of_mem
    (fun i _ => not_lt_of_ge ((unit_bounds s L m Θ hΘ0 hΘ1 i).2.trans hx.le))]
  rfl

theorem spin_interlace (k : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (x : ℝ) (hk : 1 ≤ k)
    (hΘ0 : 0 < Θ) (hΘ1 : Θ < Real.pi) :
    |(ncount k Θ L m x : ℤ) - (ncount (k - 1) Θ L m x : ℤ)| ≤ 1 := by
  have hsp : SphereLib.Slepian.spinStart k m = max m.natAbs k := rfl
  have hsp1 : SphereLib.Slepian.spinStart (k - 1) m = max m.natAbs (k - 1) := rfl
  have hdim : L + 1 - SphereLib.Slepian.spinStart k m ≤
      L + 1 - SphereLib.Slepian.spinStart (k - 1) m ∧
      L + 1 - SphereLib.Slepian.spinStart (k - 1) m ≤
      L + 1 - SphereLib.Slepian.spinStart k m + 1 := by omega
  suffices h : ncount k Θ L m x ≤ ncount (k - 1) Θ L m x + 1 ∧
      ncount (k - 1) Θ L m x ≤ ncount k Θ L m x + 1 by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> omega
  have hd : ncount (k - 1) Θ L m x ≤ L + 1 - SphereLib.Slepian.spinStart (k - 1) m :=
    ncount_le (k - 1) Θ L m x
  have he : ncount k Θ L m x ≤ L + 1 - SphereLib.Slepian.spinStart k m :=
    ncount_le k Θ L m x
  by_cases hsmall : L + 1 - SphereLib.Slepian.spinStart (k - 1) m ≤ 1
  · omega
  by_cases hx0 : x < 0
  · rw [ncount_full k Θ L m x hx0 hΘ0.le hΘ1.le,
      ncount_full (k - 1) Θ L m x hx0 hΘ0.le hΘ1.le]
    omega
  by_cases hx1 : 1 < x
  · rw [ncount_empty k Θ L m x hx1 hΘ0.le hΘ1.le,
      ncount_empty (k - 1) Θ L m x hx1 hΘ0.le hΘ1.le]
    omega
  have hx0' : 0 ≤ x := le_of_not_gt hx0
  have hx1' : x ≤ 1 := le_of_not_gt hx1
  by_cases hm : (k : ℤ) ≤ m
  · have hdim1 : L + 1 - SphereLib.Slepian.spinStart (k - 1) m =
        L + 1 - SphereLib.Slepian.spinStart k m := by omega
    have hpa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos (m + (k : ℤ)) (by omega)
    have hpb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos
      (m + ((k - 1 : ℕ) : ℤ)) (by omega)
    have hqa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos (m - (k : ℤ)) (by omega)
    have hqb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos
      (m - ((k - 1 : ℕ) : ℤ)) (by omega)
    have hforward := scCompare_gen (k - 1) k L m
      (L + 1 - SphereLib.Slepian.spinStart k m) 0 0 0 0
      (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
    have hback := scCompare_gen k (k - 1) L m
      (L + 1 - SphereLib.Slepian.spinStart k m - 1) 0 1 1 0
      (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
    omega
  · by_cases hm' : m ≤ -((k : ℤ))
    · have hdim1 : L + 1 - SphereLib.Slepian.spinStart (k - 1) m =
          L + 1 - SphereLib.Slepian.spinStart k m := by omega
      have hpa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg (m + (k : ℤ)) (by omega)
      have hpb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg
        (m + ((k - 1 : ℕ) : ℤ)) (by omega)
      have hqa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg (m - (k : ℤ)) (by omega)
      have hqb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg
        (m - ((k - 1 : ℕ) : ℤ)) (by omega)
      have hforward := scCompare_gen k (k - 1) L m
        (L + 1 - SphereLib.Slepian.spinStart k m) 0 0 0 0
        (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
      have hback := scCompare_gen (k - 1) k L m
        (L + 1 - SphereLib.Slepian.spinStart k m - 1) 0 1 1 0
        (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
      omega
    · have hdim1 : L + 1 - SphereLib.Slepian.spinStart (k - 1) m =
          L + 1 - SphereLib.Slepian.spinStart k m + 1 := by omega
      have hpa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos (m + (k : ℤ)) (by omega)
      have hpb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsPos
        (m + ((k - 1 : ℕ) : ℤ)) (by omega)
      have hqa := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg (m - (k : ℤ)) (by omega)
      have hqb := SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof.scAbsNeg
        (m - ((k - 1 : ℕ) : ℤ)) (by omega)
      have hforward := scCompare_gen (k - 1) k L m
        (L + 1 - SphereLib.Slepian.spinStart k m) 0 1 0 0
        (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
      have hback := scCompare_gen k (k - 1) L m
        (L + 1 - SphereLib.Slepian.spinStart k m) 0 0 1 0
        (by omega) (by omega) (by omega) (by omega) Θ x hΘ0 hΘ1 hx0' hx1'
      omega

theorem card_split {n : ℕ} (f : Fin n → ℝ) (a b : ℝ) (hab : a < b) :
    (Finset.univ.filter (fun i => a < f i ∧ f i < b)).card =
      (Finset.univ.filter (fun i => a < f i)).card -
        (Finset.univ.filter (fun i => b ≤ f i)).card := by
  have hsub : Finset.univ.filter (fun i => b ≤ f i) ⊆
      Finset.univ.filter (fun i => a < f i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hab hi
  have hsd : Finset.univ.filter (fun i => a < f i) \ Finset.univ.filter (fun i => b ≤ f i) =
      Finset.univ.filter (fun i => a < f i ∧ f i < b) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨h.1, lt_of_not_ge h.2⟩
    · intro h
      exact ⟨h.1, not_le_of_gt h.2⟩
  rw [← hsd, Finset.card_sdiff]
  have hi : Finset.univ.filter (fun i => b ≤ f i) ∩ Finset.univ.filter (fun i => a < f i) =
      Finset.univ.filter (fun i => b ≤ f i) := Finset.inter_eq_left.mpr hsub
  rw [hi]

theorem exists_threshold {ι : Type} [Fintype ι] (f : ι → ℝ) (t : ℝ) :
    ∃ x : ℝ, x < t ∧ ∀ i : ι, (x < f i ↔ t ≤ f i) := by
  by_cases h : ∃ i : ι, f i < t
  · obtain ⟨i₀, hi₀⟩ := h
    set u : Finset ℝ := (Finset.univ.filter (fun i => f i < t)).image f
    have hu : u.Nonempty :=
      ⟨f i₀, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)⟩
    have hlt : ∀ y ∈ u, y < t := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hi).2
    refine ⟨(u.max' hu + t) / 2, ?_, ?_⟩
    · nlinarith [hlt _ (Finset.max'_mem u hu)]
    · intro i
      constructor
      · intro hh
        by_contra hnt
        have hmi : f i ≤ u.max' hu := by
          apply Finset.le_max'
          exact Finset.mem_image_of_mem f
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hnt⟩)
        nlinarith [hlt _ (Finset.max'_mem u hu)]
      · intro hh
        nlinarith [hlt _ (Finset.max'_mem u hu)]
  · have h' : ∀ i : ι, t ≤ f i := fun i => le_of_not_gt (fun hh => h ⟨i, hh⟩)
    refine ⟨t - 1, by linarith, ?_⟩
    intro i
    constructor
    · intro hh
      exact h' i
    · intro hh
      have := h' i
      linarith

theorem exists_threshold2 {nA nB : ℕ} (fA : Fin nA → ℝ) (fB : Fin nB → ℝ) (t : ℝ) :
    ∃ x : ℝ, x < t ∧ (∀ i : Fin nA, x < fA i ↔ t ≤ fA i) ∧
      (∀ j : Fin nB, x < fB j ↔ t ≤ fB j) := by
  obtain ⟨x, hx, h⟩ := exists_threshold (Sum.elim fA fB) t
  exact ⟨x, hx, fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩

theorem plunge_split (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (ε : ℝ) (h : 2 * ε < 1) :
    SphereLib.Slepian.spinBlockPlunge s Θ L m ε =
      (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
        ε < (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card -
      (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
        (1 - ε : ℝ) ≤ (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card := by
  show (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
      ε < (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i ∧
      (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i < 1 - ε)).card = _
  exact card_split (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
    (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i) ε (1 - ε) (by linarith)

theorem plunge_split_int (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (ε : ℝ) (h : 2 * ε < 1) :
    ((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℤ) =
      (ncount s Θ L m ε : ℤ) -
        ((Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
          (1 - ε : ℝ) ≤ (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card : ℤ) := by
  have h1 := plunge_split s Θ L m ε h
  rw [h1]
  have hle : (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
      (1 - ε : ℝ) ≤ (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card ≤
      (Finset.univ.filter (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart s m) =>
      ε < (SphereLib.Slepian.spinBlock_isHermitian s Θ L m).eigenvalues i)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith
  rw [Nat.cast_sub hle]
  rfl

theorem main : ∀ (k : ℕ) (Θ ε : ℝ) (L : ℕ) (m : ℤ), 1 ≤ k → 0 < Θ → Θ < Real.pi →
    0 < ε → ε < 1 / 2 →
  |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) -
    ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2 := by
  intro k Θ ε L m hk hΘ0 hΘ1 hε0 hε1
  have h2e : 2 * ε < 1 := by linarith
  have hAinter : |(ncount k Θ L m ε : ℤ) - (ncount (k - 1) Θ L m ε : ℤ)| ≤ 1 :=
    spin_interlace k Θ L m ε hk hΘ0 hΘ1
  obtain ⟨x, hxt, hxA, hxB⟩ := exists_threshold2
    (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart k m) =>
      (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)
    (fun j : Fin (L + 1 - SphereLib.Slepian.spinStart (k - 1) m) =>
      (SphereLib.Slepian.spinBlock_isHermitian (k - 1) Θ L m).eigenvalues j) (1 - ε)
  have hXinter : |(ncount k Θ L m x : ℤ) - (ncount (k - 1) Θ L m x : ℤ)| ≤ 1 :=
    spin_interlace k Θ L m x hk hΘ0 hΘ1
  have hgA : (Finset.univ.filter
        (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart k m) =>
          (1 - ε : ℝ) ≤ (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card =
      ncount k Θ L m x := by
    unfold ncount
    exact congrArg Finset.card (Finset.filter_congr (fun i _ => (hxA i).symm))
  have hgB : (Finset.univ.filter
        (fun i : Fin (L + 1 - SphereLib.Slepian.spinStart (k - 1) m) =>
          (1 - ε : ℝ) ≤ (SphereLib.Slepian.spinBlock_isHermitian (k - 1) Θ L m).eigenvalues i)).card =
      ncount (k - 1) Θ L m x := by
    unfold ncount
    exact congrArg Finset.card (Finset.filter_congr (fun i _ => (hxB i).symm))
  have hcastA : ((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ) =
      (ncount k Θ L m ε : ℤ) - (ncount k Θ L m x : ℤ) := by
    rw [plunge_split_int k Θ L m ε h2e, hgA]
  have hcastB : ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ) =
      (ncount (k - 1) Θ L m ε : ℤ) - (ncount (k - 1) Θ L m x : ℤ) := by
    rw [plunge_split_int (k - 1) Θ L m ε h2e, hgB]
  rw [hcastA, hcastB]
  rw [abs_le] at hAinter hXinter
  refine abs_le.mpr ⟨?_, ?_⟩ <;> omega


end SphereLib.Slepian.Internal.SpinBlocks.Interlacing.Proof
