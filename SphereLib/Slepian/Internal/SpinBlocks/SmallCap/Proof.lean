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

/-! Machine-found proof (Lean service goal SMALLCAP_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof

noncomputable def scT (θ : ℝ) : ℝ := Real.sin (θ / 2) ^ 2

noncomputable def scW (p q : ℕ) (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) ^ q * Real.sin (θ / 2) ^ p

theorem scExp (l : ℕ) (a b : ℤ) (j : ℕ)
    (hj : 0 ≤ (l : ℤ) + b - j ∧ 0 ≤ (j : ℤ) ∧ 0 ≤ a - b + j ∧ 0 ≤ (l : ℤ) - a - j) :
    let u := ((l : ℤ) + b - j - max 0 (a + b)).toNat
    let v := ((j : ℤ) + min 0 (a - b)).toNat
    (2 * (l : ℤ) + b - a - 2 * j).toNat = (a + b).natAbs + 2 * u ∧
    (a - b + 2 * j).toNat = (a - b).natAbs + 2 * v ∧
    u + v = l - max a.natAbs b.natAbs := by
  dsimp only
  have ha := SphereLib.Wigner.Internal.IntegralOrthogonality.BaseForm.natAbs_sum_diff a b
  have h1 := Int.natCast_natAbs (a + b)
  have h2 := Int.natCast_natAbs (a - b)
  rcases le_total 0 (a + b) with h | h <;> rcases le_total 0 (a - b) with h' | h' <;>
    first | rw [max_eq_right h, abs_of_nonneg h] at * | rw [max_eq_left h, abs_of_nonpos h] at *
  all_goals
    first | rw [min_eq_left h'] at * | rw [min_eq_right h'] at *
    first | rw [abs_of_nonneg h'] at h2 | rw [abs_of_nonpos h'] at h2
    omega

theorem scBern (u v : ℕ) (z : ℂ) :
    (Polynomial.C z * (1 - Polynomial.X) ^ u * Polynomial.X ^ v).natDegree ≤ u + v := by
  have h : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
    simpa using (Polynomial.natDegree_sub_le (1 : Polynomial ℂ) Polynomial.X)
  have h₁ : ((1 - Polynomial.X : Polynomial ℂ) ^ u).natDegree ≤ u :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left u h)
  exact (Polynomial.natDegree_mul_le).trans (by
    simpa using add_le_add (Polynomial.natDegree_mul_le.trans (by simpa using h₁))
      (le_of_eq (Polynomial.natDegree_X_pow (R := ℂ) (n := v))))

theorem scPolynomial (s : ℕ) (m : ℤ) (l : ℕ) :
    ∃ P : Polynomial.degreeLT ℂ (l - SphereLib.Slepian.spinStart s m + 1),
      ∀ θ : ℝ, (SphereLib.Slepian.spinFun s m l θ : ℂ) =
        (scW (m + (s : ℤ)).natAbs (m - (s : ℤ)).natAbs θ : ℂ) *
          (P : Polynomial ℂ).eval (scT θ : ℂ) := by
  classical
  let b : ℤ := -(s : ℤ)
  let good (j : ℕ) := 0 ≤ (l : ℤ) + b - j ∧ 0 ≤ (j : ℤ) ∧ 0 ≤ m - b + j ∧ 0 ≤ (l : ℤ) - m - j
  let u (j : ℕ) := ((l : ℤ) + b - j - max 0 (m + b)).toNat
  let v (j : ℕ) := ((j : ℤ) + min 0 (m - b)).toNat
  let K := Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_C l b m
  let term (j : ℕ) : Polynomial ℂ := if good j then
    Polynomial.C ((K * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b m j : ℝ) : ℂ) *
      (1 - Polynomial.X) ^ u j * Polynomial.X ^ v j else 0
  have hd (j : ℕ) : term j ∈ Polynomial.degreeLT ℂ (l - SphereLib.Slepian.spinStart s m + 1) := by
    by_cases h : good j
    · have he := (scExp l m b j h).2.2
      have hn : b.natAbs = s := by simp [b]
      change u j + v j = l - max m.natAbs b.natAbs at he
      rw [hn, ← SphereLib.Slepian.spinStart] at he
      simp only [term, ite_eq_left h, Polynomial.mem_degreeLT]
      apply lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (scBern _ _ _))
      rw [he]
      exact_mod_cast Nat.lt_succ_self (l - SphereLib.Slepian.spinStart s m)
    · simp [term, h]
  refine ⟨⟨∑ j ∈ Finset.range (2 * l + 1), term j, Submodule.sum_mem _ (fun j _ => hd j)⟩, ?_⟩
  intro θ
  have hcb : (1 : ℝ) - scT θ = Real.cos (θ / 2) ^ 2 := by
    unfold scT
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  simp only [SphereLib.Slepian.spinFun,
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_smallD_eq,
    ← mul_assoc, Finset.mul_sum, Complex.ofReal_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change ((K * SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b m j *
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape
      (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l b m j)
      (SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l b m j) θ : ℝ) : ℂ) =
        (scW (m + (s : ℤ)).natAbs (m - (s : ℤ)).natAbs θ : ℂ) * (term j).eval (scT θ : ℂ)
  by_cases h : good j
  · obtain ⟨ha, hb, _⟩ := scExp l m b j h
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_aa l b m j = _ at ha
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_bb l b m j = _ at hb
    rw [ha, hb]
    have hc : (1 : ℂ) - (scT θ : ℂ) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hcb
    have e₁ : (m + b).natAbs = (m - (s : ℤ)).natAbs := rfl
    have e₂ : (m - b).natAbs = (m + (s : ℤ)).natAbs := by simp [b]
    simp only [term, ite_eq_left h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape, scW, scT, e₁, e₂]
    change ((K * _ * (Real.cos (θ / 2) ^ ((m - (s : ℤ)).natAbs + 2 * u j) *
      Real.sin (θ / 2) ^ ((m + (s : ℤ)).natAbs + 2 * v j)) : ℝ) : ℂ) = _
    push_cast only [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [pow_add, pow_add, pow_mul _ 2 (u j), pow_mul _ 2 (v j)]
    simp only [scT, Complex.ofReal_pow] at hc
    rw [hc]
    ring
  · have hz := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kkz_zero_of_notgood l b m j h
    change SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_kk l b m j = 0 at hz
    simp [term, h, hz]

abbrev scI (s L : ℕ) (m : ℤ) := Fin (L + 1 - SphereLib.Slepian.spinStart s m)

noncomputable def scF (s L : ℕ) (m : ℤ) (i : scI s L m) : ℝ → ℝ :=
  SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val)

theorem scF_cont (s L : ℕ) (m : ℤ) (i : scI s L m) : Continuous (scF s L m i) := by
  unfold scF SphereLib.Slepian.spinFun
  exact continuous_const.mul
    (SphereLib.Wigner.Internal.IntegralOrthogonality.NormStep.wons_smallD_cont _ _ _)

theorem scFull (s L : ℕ) (m : ℤ) : SphereLib.Slepian.spinBlock s Real.pi L m = 1 := by
  classical
  ext i j
  let a := SphereLib.Slepian.spinStart s m + i.val
  let b := SphereLib.Slepian.spinStart s m + j.val
  have ha : m.natAbs ≤ a ∧ s ≤ a := by
    dsimp [a, SphereLib.Slepian.spinStart]; omega
  have hb : m.natAbs ≤ b ∧ s ≤ b := by
    dsimp [b, SphereLib.Slepian.spinStart]; omega
  have hi : a = b ↔ i = j := by simp [a, b, Fin.ext_iff]
  have ho := SphereLib.Wigner.smallD_integral_orthogonal a b m (-(s : ℤ))
    (by rw [← Int.natCast_natAbs]; exact_mod_cast ha.1) (by simpa using (Int.ofNat_le.mpr ha.2))
    (by rw [← Int.natCast_natAbs]; exact_mod_cast hb.1) (by simpa using (Int.ofNat_le.mpr hb.2))
  change ((∫ θ in (0 : ℝ)..Real.pi,
    SphereLib.Slepian.spinFun s m a θ * SphereLib.Slepian.spinFun s m b θ * Real.sin θ : ℝ) : ℂ) = _
  unfold SphereLib.Slepian.spinFun
  have he : (∫ θ in (0 : ℝ)..Real.pi,
      Real.sqrt ((2 * (a : ℝ) + 1) / 2) * SphereLib.Wigner.smallD a m (-(s : ℤ)) θ *
      (Real.sqrt ((2 * (b : ℝ) + 1) / 2) * SphereLib.Wigner.smallD b m (-(s : ℤ)) θ) *
        Real.sin θ) =
      (Real.sqrt ((2 * (a : ℝ) + 1) / 2) * Real.sqrt ((2 * (b : ℝ) + 1) / 2)) *
      (∫ θ in (0 : ℝ)..Real.pi,
        SphereLib.Wigner.smallD a m (-(s : ℤ)) θ *
        SphereLib.Wigner.smallD b m (-(s : ℤ)) θ * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [he, ho]
  by_cases h : i = j
  · have hab := hi.mpr h
    subst j
    rw [ite_eq_left hab, Matrix.one_apply_eq, ← sq, Real.sq_sqrt (by positivity)]
    norm_cast
    field_simp
  · rw [ite_eq_right (fun e => h (hi.mp e)), mul_zero, Complex.ofReal_zero, Matrix.one_apply_ne h]

noncomputable def scFunSum (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) (θ : ℝ) : ℂ :=
  ∑ i, v.ofLp i * (scF s L m i θ : ℂ)

theorem scFunSum_cont (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) :
    Continuous (scFunSum s L m v) := by
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul
    (Complex.continuous_ofReal.comp (scF_cont s L m i)))

theorem scQuad (s L : ℕ) (m : ℤ) (Θ : ℝ) (hΘ : 0 ≤ Θ) (hΘ' : Θ ≤ Real.pi)
    (v : EuclideanSpace ℂ (scI s L m)) :
    RCLike.re (inner ℂ v (Matrix.toEuclideanLin (SphereLib.Slepian.spinBlock s Θ L m) v)) =
      ∫ θ in (0 : ℝ)..Θ, ‖scFunSum s L m v θ‖ ^ 2 * Real.sin θ := by
  let F (i : scI s L m) (θ : ℝ) := scF s L m i θ * Real.sqrt (Real.sin θ)
  have hc (i : scI s L m) : Continuous (F i) :=
    (scF_cont s L m i).mul (Real.continuous_sqrt.comp Real.continuous_sin)
  have hm : SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram F 0 Θ =
      SphereLib.Slepian.spinBlock s Θ L m := by
    ext i j
    apply congrArg Complex.ofReal
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le hΘ] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hΘ')
    change (scF s L m i θ * Real.sqrt (Real.sin θ)) *
      (scF s L m j θ * Real.sqrt (Real.sin θ)) = _
    rw [show scF s L m i θ * Real.sqrt (Real.sin θ) *
      (scF s L m j θ * Real.sqrt (Real.sin θ)) =
      scF s L m i θ * scF s L m j θ * Real.sqrt (Real.sin θ) ^ 2 by ring,
      Real.sq_sqrt hs]
    rfl
  have hq := SphereLib.Slepian.Internal.SpectrumInUnit.h0_gram_quad F hc 0 Θ v.ofLp
  rw [hm] at hq
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change RCLike.re (dotProduct (star v.ofLp)
    ((SphereLib.Slepian.spinBlock s Θ L m).mulVec v.ofLp)) = _
  rw [hq]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [Set.uIcc_of_le hΘ] at hθ
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hΘ')
  have he : (∑ i, v.ofLp i * (F i θ : ℂ)) =
      scFunSum s L m v θ * (Real.sqrt (Real.sin θ) : ℂ) := by
    unfold scFunSum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by simp [F, mul_assoc])
  dsimp only
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]

theorem scNorm (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) :
    ‖v‖ ^ 2 = ∫ θ in (0 : ℝ)..Real.pi, ‖scFunSum s L m v θ‖ ^ 2 * Real.sin θ := by
  rw [← scQuad s L m Real.pi Real.pi_pos.le le_rfl, scFull]
  have h : Matrix.toEuclideanLin (1 : Matrix (scI s L m) (scI s L m) ℂ) v = v := by
    apply WithLp.ofLp_injective
    change (1 : Matrix (scI s L m) (scI s L m) ℂ).mulVec v.ofLp = v.ofLp
    simp
  rw [h, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem scPolyI (s L : ℕ) (m : ℤ) (i : scI s L m) :
    ∃ P : Polynomial.degreeLT ℂ (L + 1 - SphereLib.Slepian.spinStart s m),
      ∀ θ : ℝ, (scF s L m i θ : ℂ) =
        (scW (m + (s : ℤ)).natAbs (m - (s : ℤ)).natAbs θ : ℂ) *
          (P : Polynomial ℂ).eval (scT θ : ℂ) := by
  obtain ⟨P, hP⟩ := scPolynomial s m (SphereLib.Slepian.spinStart s m + i.val)
  have hi := i.isLt
  change i.val < L + 1 - SphereLib.Slepian.spinStart s m at hi
  have hd := Polynomial.mem_degreeLT.mp P.property
  have hle : SphereLib.Slepian.spinStart s m + i.val - SphereLib.Slepian.spinStart s m + 1 ≤
      L + 1 - SphereLib.Slepian.spinStart s m := by omega
  exact ⟨⟨P.val, Polynomial.mem_degreeLT.mpr (hd.trans_le (by exact_mod_cast hle))⟩, hP⟩

noncomputable def scPMap (s L : ℕ) (m : ℤ) : EuclideanSpace ℂ (scI s L m) →ₗ[ℂ]
    Polynomial.degreeLT ℂ (L + 1 - SphereLib.Slepian.spinStart s m) where
  toFun v := ∑ i : scI s L m, v.ofLp i • Classical.choose (scPolyI s L m i)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, mul_smul]

theorem scPMap_eval (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) (θ : ℝ) :
    scFunSum s L m v θ = (scW (m + (s : ℤ)).natAbs (m - (s : ℤ)).natAbs θ : ℂ) *
      ((scPMap s L m v : Polynomial ℂ).eval (scT θ : ℂ)) := by
  unfold scFunSum
  change (∑ i, v.ofLp i * (scF s L m i θ : ℂ)) = _ *
    (Polynomial.eval (scT θ : ℂ) (∑ i : scI s L m,
      v.ofLp i • Classical.choose (scPolyI s L m i) : Polynomial.degreeLT ℂ _).val)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Classical.choose_spec (scPolyI s L m i) θ]
  ring

theorem scPMap_inj (s L : ℕ) (m : ℤ) : Function.Injective (scPMap s L m) := by
  apply (LinearMap.ker_eq_bot).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hz : scPMap s L m v = 0 := hv
  have hn := scNorm s L m v
  simp only [scPMap_eval, hz, Submodule.coe_zero, Polynomial.eval_zero, mul_zero,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
  exact norm_eq_zero.mp (by simpa using hn)

theorem scPolyRank (n : ℕ) : Module.finrank ℂ (Polynomial.degreeLT ℂ n) = n := by
  rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℂ n), Fintype.card_fin]

noncomputable def scEquiv (s L : ℕ) (m : ℤ) : EuclideanSpace ℂ (scI s L m) ≃ₗ[ℂ]
    Polynomial.degreeLT ℂ (L + 1 - SphereLib.Slepian.spinStart s m) :=
  LinearEquiv.ofBijective (scPMap s L m)
    ⟨scPMap_inj s L m, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := scPMap s L m)
      (by rw [finrank_euclideanSpace, scPolyRank]; simp [scI])).mp (scPMap_inj s L m)⟩

noncomputable def scQ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ℝ)
    (v : EuclideanSpace ℂ ι) : ℝ :=
  RCLike.re (inner ℂ v (Matrix.toEuclideanLin A v)) - x * ‖v‖ ^ 2

theorem scSpectralCompare {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (x : ℝ)
    (eA : E →ₗ[ℂ] EuclideanSpace ℂ ι) (eB : E →ₗ[ℂ] EuclideanSpace ℂ κ)
    (hiA : Function.Injective eA) (hiB : Function.Injective eB)
    (h : ∀ v, scQ B x (eB v) ≤ scQ A x (eA v)) :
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
    have hc := h w.val
    change _ < RCLike.re (inner ℂ (eA w.val) (Matrix.toEuclideanLin A (eA w.val)))
    unfold scQ at hc
    change x * ‖eA w.val‖ ^ 2 < _
    linarith
  have hn := SphereLib.Spectral.finrank_le_card_of_pos hA x (LinearMap.range fA) hpos
  rw [LinearMap.finrank_range_of_inj hfA] at hn
  have hn' : Module.finrank ℂ U ≤ (Finset.univ.filter (fun i => x < hA.eigenvalues i)).card := by
    exact_mod_cast hn
  dsimp [S] at hdim
  omega

noncomputable def scMult (a b : ℕ) : Polynomial ℂ := Polynomial.X ^ a * (1 - Polynomial.X) ^ b

theorem scMultDegree (a b : ℕ) : (scMult a b).natDegree ≤ a + b := by
  simpa [scMult, mul_comm, Nat.add_comm] using scBern b a 1

noncomputable def scMulMap (n d a b : ℕ) (hd : n + a + b ≤ d) :
    Polynomial.degreeLT ℂ n →ₗ[ℂ] Polynomial.degreeLT ℂ d :=
  LinearMap.codRestrict _
    ((LinearMap.mulLeft ℂ (scMult a b)).comp (Polynomial.degreeLT ℂ n).subtype)
    (by
      intro v
      change scMult a b * v.val ∈ Polynomial.degreeLT ℂ d
      by_cases hv : v.val = 0
      · simp [hv]
      have hdeg := Polynomial.mem_degreeLT.mp v.property
      rw [Polynomial.degree_eq_natDegree hv] at hdeg
      have hvn : v.val.natDegree < n := by exact_mod_cast hdeg
      apply Polynomial.mem_degreeLT.mpr
      have ht : (scMult a b * v.val).natDegree < d :=
        Polynomial.natDegree_mul_le.trans_lt (by have := scMultDegree a b; omega)
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast ht))

theorem scMulMap_inj (n d a b : ℕ) (hd : n + a + b ≤ d) :
    Function.Injective (scMulMap n d a b hd) := by
  have h₁ : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h
    have h' := congrArg (Polynomial.eval (0 : ℂ)) h
    simp at h'
  have h₀ : scMult a b ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h₁)
  intro v w hvw
  apply Subtype.ext
  have he : scMult a b * v.val = scMult a b * w.val := congrArg Subtype.val hvw
  exact mul_left_cancel₀ h₀ he

noncomputable def scEmb (s L : ℕ) (m : ℤ) (n a b : ℕ)
    (hd : n + a + b ≤ L + 1 - SphereLib.Slepian.spinStart s m) :
    Polynomial.degreeLT ℂ n →ₗ[ℂ] EuclideanSpace ℂ (scI s L m) :=
  (scEquiv s L m).symm.toLinearMap.comp (scMulMap n _ a b hd)

theorem scEmb_inj (s L : ℕ) (m : ℤ) (n a b : ℕ)
    (hd : n + a + b ≤ L + 1 - SphereLib.Slepian.spinStart s m) :
    Function.Injective (scEmb s L m n a b hd) :=
  (scEquiv s L m).symm.injective.comp (scMulMap_inj n _ a b hd)

theorem scEmb_eval (s L : ℕ) (m : ℤ) (n a b : ℕ)
    (hd : n + a + b ≤ L + 1 - SphereLib.Slepian.spinStart s m)
    (v : Polynomial.degreeLT ℂ n) (θ : ℝ) :
    scFunSum s L m (scEmb s L m n a b hd v) θ =
      (scW ((m + (s : ℤ)).natAbs + 2 * a) ((m - (s : ℤ)).natAbs + 2 * b) θ : ℂ) *
        v.val.eval (scT θ : ℂ) := by
  rw [scPMap_eval]
  have he : scPMap s L m (scEmb s L m n a b hd v) = scMulMap n _ a b hd v :=
    (scEquiv s L m).apply_symm_apply _
  rw [he]
  have hc : (1 : ℂ) - (scT θ : ℂ) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (show 1 - scT θ = Real.cos (θ / 2) ^ 2 by
      unfold scT; linarith [Real.sin_sq_add_cos_sq (θ / 2)])
  change _ * (scMult a b * v.val).eval (scT θ : ℂ) = _
  simp only [scMult, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one, scW, scT, pow_add, pow_mul]
  push_cast only [Complex.ofReal_mul, Complex.ofReal_pow]
  simp only [scT, Complex.ofReal_pow] at hc
  rw [hc]
  ring

noncomputable def scDensity (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) (θ : ℝ) : ℝ :=
  ‖scFunSum s L m v θ‖ ^ 2 * Real.sin θ

theorem scDensity_cont (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m)) :
    Continuous (scDensity s L m v) :=
  ((scFunSum_cont s L m v).norm.pow 2).mul Real.continuous_sin

theorem scQ_split (s L : ℕ) (m : ℤ) (x : ℝ) (v : EuclideanSpace ℂ (scI s L m)) :
    scQ (SphereLib.Slepian.spinBlock s (Real.pi / 2) L m) x v =
      (1 - x) * (∫ θ in (0 : ℝ)..(Real.pi / 2), scDensity s L m v θ) -
        x * (∫ θ in (Real.pi / 2)..Real.pi, scDensity s L m v θ) := by
  have hπ := Real.pi_pos
  have hc := scDensity_cont s L m v
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
  rw [scQ, scQuad s L m _ (by linarith) (by linarith), scNorm]
  change (∫ θ in (0 : ℝ)..(Real.pi / 2), scDensity s L m v θ) -
    x * (∫ θ in (0 : ℝ)..Real.pi, scDensity s L m v θ) = _
  rw [← hs]
  ring

theorem scDensity_nonneg (s L : ℕ) (m : ℤ) (v : EuclideanSpace ℂ (scI s L m))
    (θ : ℝ) (h : θ ∈ Set.Icc (0 : ℝ) Real.pi) : 0 ≤ scDensity s L m v θ :=
  mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)

theorem scUnit (s L : ℕ) (m : ℤ) (i : scI s L m) :
    let lam := (SphereLib.Slepian.spinBlock_isHermitian s (Real.pi / 2) L m).eigenvalues i
    0 ≤ lam ∧ lam ≤ 1 := by
  dsimp only
  let h := SphereLib.Slepian.spinBlock_isHermitian s (Real.pi / 2) L m
  let v := h.eigenvectorBasis i
  have hπ := Real.pi_pos
  have hn : ‖v‖ = 1 := h.eigenvectorBasis.norm_eq_one i
  have hQ (x : ℝ) : scQ (SphereLib.Slepian.spinBlock s (Real.pi / 2) L m) x v =
      h.eigenvalues i - x := by
    have hv : Matrix.toEuclideanLin (SphereLib.Slepian.spinBlock s (Real.pi / 2) L m) v =
        (h.eigenvalues i : ℂ) • v := SphereLib.Spectral.toEuclideanLin_eigenvectorBasis h i
    rw [scQ, hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, pow_two]
    simp
  constructor
  · have hle : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), scDensity s L m v θ :=
      intervalIntegral.integral_nonneg (by linarith) (fun θ hθ =>
        scDensity_nonneg s L m v θ ⟨hθ.1, hθ.2.trans (by linarith)⟩)
    have hq := scQ_split s L m 0 v
    rw [hQ] at hq
    change 0 ≤ h.eigenvalues i
    simp only [sub_zero, one_mul, zero_mul] at hq
    linarith
  · have hle : 0 ≤ ∫ θ in (Real.pi / 2)..Real.pi, scDensity s L m v θ :=
      intervalIntegral.integral_nonneg (by linarith) (fun θ hθ =>
        scDensity_nonneg s L m v θ ⟨(by linarith [hθ.1]), hθ.2⟩)
    have hq := scQ_split s L m 1 v
    rw [hQ] at hq
    change h.eigenvalues i ≤ 1
    simp only [sub_self, zero_mul, one_mul, zero_sub] at hq
    linarith

theorem scDensityFactor (s L : ℕ) (m : ℤ) (n a b : ℕ)
    (hd : n + a + b ≤ L + 1 - SphereLib.Slepian.spinStart s m)
    (v : Polynomial.degreeLT ℂ n) (θ : ℝ) :
    scDensity s L m (scEmb s L m n a b hd v) θ =
      scW ((m + (s : ℤ)).natAbs + 2 * a) ((m - (s : ℤ)).natAbs + 2 * b) θ ^ 2 *
        (‖v.val.eval (scT θ : ℂ)‖ ^ 2 * Real.sin θ) := by
  rw [scDensity, scEmb_eval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

noncomputable def scCount (s L : ℕ) (m : ℤ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => x <
    (SphereLib.Slepian.spinBlock_isHermitian s (Real.pi / 2) L m).eigenvalues i)).card

theorem scCompare (sA sB L : ℕ) (m : ℤ) (n aA bA aB bB : ℕ)
    (hdA : n + aA + bA ≤ L + 1 - SphereLib.Slepian.spinStart sA m)
    (hdB : n + aB + bB ≤ L + 1 - SphereLib.Slepian.spinStart sB m)
    (hp : (m + (sB : ℤ)).natAbs + 2 * aB = (m + (sA : ℤ)).natAbs + 2 * aA + 1)
    (hq : (m - (sA : ℤ)).natAbs + 2 * bA = (m - (sB : ℤ)).natAbs + 2 * bB + 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    scCount sB L m x + n ≤ scCount sA L m x + (L + 1 - SphereLib.Slepian.spinStart sB m) := by
  let eA := scEmb sA L m n aA bA hdA
  let eB := scEmb sB L m n aB bB hdB
  have h := scSpectralCompare
    (SphereLib.Slepian.spinBlock_isHermitian sA (Real.pi / 2) L m)
    (SphereLib.Slepian.spinBlock_isHermitian sB (Real.pi / 2) L m) x eA eB
    (scEmb_inj _ _ _ _ _ _ _) (scEmb_inj _ _ _ _ _ _ _) (by
      intro v
      rw [scQ_split, scQ_split]
      let F := scDensity sA L m (eA v)
      let G := scDensity sB L m (eB v)
      have hπ := Real.pi_pos
      have hf := scDensity_cont sA L m (eA v)
      have hg := scDensity_cont sB L m (eB v)
      have point (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
          0 ≤ Real.cos θ → G θ ≤ F θ := by
        intro hc
        have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
          have hh := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hh
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hlead : Real.sin (θ / 2) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by linarith
        change scDensity sB L m (scEmb sB L m n aB bB hdB v) θ ≤
          scDensity sA L m (scEmb sA L m n aA bA hdA v) θ
        rw [scDensityFactor, scDensityFactor, hp, hq]
        let p := (m + (sA : ℤ)).natAbs + 2 * aA
        let q := (m - (sB : ℤ)).natAbs + 2 * bB
        let K := scW p q θ ^ 2 * (‖v.val.eval (scT θ : ℂ)‖ ^ 2 * Real.sin θ)
        have hnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
        have hK : 0 ≤ K := by dsimp only [K]; positivity
        convert mul_le_mul_of_nonneg_right hlead hK using 1 <;>
          simp only [K, p, q, scW, pow_succ, mul_pow] <;> ring
      have point' (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
          Real.cos θ ≤ 0 → F θ ≤ G θ := by
        intro hc
        have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
          have hh := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hh
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hlead : Real.cos (θ / 2) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by linarith
        change scDensity sA L m (scEmb sA L m n aA bA hdA v) θ ≤
          scDensity sB L m (scEmb sB L m n aB bB hdB v) θ
        rw [scDensityFactor, scDensityFactor, hp, hq]
        let p := (m + (sA : ℤ)).natAbs + 2 * aA
        let q := (m - (sB : ℤ)).natAbs + 2 * bB
        let K := scW p q θ ^ 2 * (‖v.val.eval (scT θ : ℂ)‖ ^ 2 * Real.sin θ)
        have hnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
        have hK : 0 ≤ K := by dsimp only [K]; positivity
        convert mul_le_mul_of_nonneg_right hlead hK using 1 <;>
          simp only [K, p, q, scW, pow_succ, mul_pow] <;> ring
      have h₁ : (∫ θ in (0 : ℝ)..(Real.pi / 2), G θ) ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), F θ :=
        intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _) (fun θ hθ => point θ ⟨hθ.1, hθ.2.trans (by linarith)⟩
            (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩))
      have h₂ : (∫ θ in (Real.pi / 2)..Real.pi, F θ) ≤ ∫ θ in (Real.pi / 2)..Real.pi, G θ :=
        intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _) (fun θ hθ => point' θ ⟨by linarith [hθ.1], hθ.2⟩
            (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])))
      exact sub_le_sub (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx1))
        (mul_le_mul_of_nonneg_left h₂ hx0))
  simpa [scCount, scPolyRank, scI] using h

theorem scCount_le (s L : ℕ) (m : ℤ) (x : ℝ) :
    scCount s L m x ≤ L + 1 - SphereLib.Slepian.spinStart s m := by
  unfold scCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem scCount_full (s L : ℕ) (m : ℤ) (x : ℝ) (hx : x < 0) :
    scCount s L m x = L + 1 - SphereLib.Slepian.spinStart s m := by
  unfold scCount
  rw [Finset.filter_true_of_mem (fun i _ => hx.trans_le (scUnit s L m i).1)]
  simp

theorem scCount_empty (s L : ℕ) (m : ℤ) (x : ℝ) (hx : 1 < x) : scCount s L m x = 0 := by
  unfold scCount
  rw [Finset.filter_false_of_mem (fun i _ => not_lt_of_ge ((scUnit s L m i).2.trans hx.le))]
  rfl

theorem scAbsPos (a : ℤ) (h : 0 ≤ a) : (a.natAbs : ℤ) = a := by
  rw [Int.natCast_natAbs, abs_of_nonneg h]

theorem scAbsNeg (a : ℤ) (h : a ≤ 0) : (a.natAbs : ℤ) = -a := by
  rw [Int.natCast_natAbs, abs_of_nonpos h]

theorem scHemisphere (k L : ℕ) (m : ℤ) (x : ℝ) :
    |(scCount (k + 1) L m x : ℤ) - (scCount k L m x : ℤ)| ≤ 1 := by
  let d := L + 1 - SphereLib.Slepian.spinStart k m
  let e := L + 1 - SphereLib.Slepian.spinStart (k + 1) m
  have hde : e ≤ d ∧ d ≤ e + 1 := by
    dsimp only [d, e, SphereLib.Slepian.spinStart]
    omega
  suffices h : scCount (k + 1) L m x ≤ scCount k L m x + 1 ∧
      scCount k L m x ≤ scCount (k + 1) L m x + 1 by
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hd := scCount_le k L m x
  have he := scCount_le (k + 1) L m x
  change scCount k L m x ≤ d at hd
  change scCount (k + 1) L m x ≤ e at he
  by_cases hsmall : d ≤ 1
  · omega
  by_cases hx0 : x < 0
  · rw [scCount_full _ _ _ _ hx0, scCount_full _ _ _ _ hx0]
    change e ≤ d + 1 ∧ d ≤ e + 1
    omega
  by_cases hx1 : 1 < x
  · simp [scCount_empty _ _ _ _ hx1]
  have h₀ : 0 ≤ x := le_of_not_gt hx0
  have h₁ : x ≤ 1 := le_of_not_gt hx1
  by_cases hm : (k : ℤ) + 1 ≤ m
  · have habs := scAbsPos m (by omega)
    have hdim : d = e := by dsimp only [d, e, SphereLib.Slepian.spinStart]; omega
    have hpa := scAbsPos (m + (k : ℤ)) (by omega)
    have hpb := scAbsPos (m + ((k + 1 : ℕ) : ℤ)) (by omega)
    have hqa := scAbsPos (m - (k : ℤ)) (by omega)
    have hqb := scAbsPos (m - ((k + 1 : ℕ) : ℤ)) (by omega)
    have hforward := scCompare k (k + 1) L m d 0 0 0 0
      (by change d + 0 + 0 ≤ d; omega) (by change d + 0 + 0 ≤ e; omega)
      (by omega) (by omega) x h₀ h₁
    have hback := scCompare (k + 1) k L m (d - 1) 0 1 1 0
      (by change d - 1 + 0 + 1 ≤ e; omega) (by change d - 1 + 1 + 0 ≤ d; omega)
      (by omega) (by omega) x h₀ h₁
    change _ + d ≤ _ + e at hforward
    change _ + (d - 1) ≤ _ + d at hback
    omega
  · by_cases hm' : m ≤ -((k : ℤ) + 1)
    · have habs := scAbsNeg m (by omega)
      have hdim : d = e := by dsimp only [d, e, SphereLib.Slepian.spinStart]; omega
      have hpa := scAbsNeg (m + (k : ℤ)) (by omega)
      have hpb := scAbsNeg (m + ((k + 1 : ℕ) : ℤ)) (by omega)
      have hqa := scAbsNeg (m - (k : ℤ)) (by omega)
      have hqb := scAbsNeg (m - ((k + 1 : ℕ) : ℤ)) (by omega)
      have hforward := scCompare (k + 1) k L m d 0 0 0 0
        (by change d + 0 + 0 ≤ e; omega) (by change d + 0 + 0 ≤ d; omega)
        (by omega) (by omega) x h₀ h₁
      have hback := scCompare k (k + 1) L m (d - 1) 0 1 1 0
        (by change d - 1 + 0 + 1 ≤ d; omega) (by change d - 1 + 1 + 0 ≤ e; omega)
        (by omega) (by omega) x h₀ h₁
      change _ + d ≤ _ + d at hforward
      change _ + (d - 1) ≤ _ + e at hback
      omega
    · have habs : (m.natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs, abs_le]; omega
      have hdim : d = e + 1 := by dsimp only [d, e, SphereLib.Slepian.spinStart] at *; omega
      have hpa := scAbsPos (m + (k : ℤ)) (by omega)
      have hpb := scAbsPos (m + ((k + 1 : ℕ) : ℤ)) (by omega)
      have hqa := scAbsNeg (m - (k : ℤ)) (by omega)
      have hqb := scAbsNeg (m - ((k + 1 : ℕ) : ℤ)) (by omega)
      have hforward := scCompare k (k + 1) L m e 0 1 0 0
        (by change e + 0 + 1 ≤ d; omega) (by change e + 0 + 0 ≤ e; omega)
        (by omega) (by omega) x h₀ h₁
      have hback := scCompare (k + 1) k L m e 0 0 1 0
        (by change e + 0 + 0 ≤ e; omega) (by change e + 1 + 0 ≤ d; omega)
        (by omega) (by omega) x h₀ h₁
      change _ + e ≤ _ + e at hforward
      change _ + e ≤ _ + d at hback
      omega

theorem main : ∀ (s L : ℕ) (m : ℤ), 1 ≤ s →
    let N : ℕ → ℝ → ℝ → ℤ := fun k Θ x =>
      ((Finset.univ.filter (fun i => x <
        (SphereLib.Slepian.spinBlock_isHermitian k Θ L m).eigenvalues i)).card : ℤ)
    ∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Real.pi ∧ ∀ x : ℝ, |N s Θ₀ x - N (s - 1) Θ₀ x| ≤ 1 := by
  intro s L m hs
  have hπ := Real.pi_pos
  refine ⟨Real.pi / 2, by linarith, by linarith, fun x => ?_⟩
  have h := scHemisphere (s - 1) L m x
  rwa [show s - 1 + 1 = s by omega] at h


end SphereLib.Slepian.Internal.SpinBlocks.SmallCap.Proof
