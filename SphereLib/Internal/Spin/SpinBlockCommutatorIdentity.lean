import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.WignerSmallDSecondOrderODE
import SphereLib.Internal.Spin.SpinEigenfunctionRecurrence

/-! leaf COMMUTE_whole of blueprint COMMUTE -/

namespace SphereLib.Internal.Spin.SpinBlockCommutatorIdentity


-- ============ definitions mirroring the statement ============

noncomputable def cwAlpha (m : ℤ) (s : ℕ) (q : ℕ) : ℝ :=
  Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))

noncomputable def cwDiag (b : ℝ) (s : ℕ) (m : ℤ) (L : ℕ) (n : ℕ) : ℝ :=
  -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))

noncomputable def cwOff (m : ℤ) (s : ℕ) (L : ℕ) (n : ℕ) : ℝ :=
  ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * cwAlpha m s (n + 1)

noncomputable def cwL (s : ℕ) (m : ℤ) (L : ℕ) (b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  -((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
    Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
    (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ

noncomputable def cwA (b : ℝ) (t : ℝ) : ℝ := (b - Real.cos t) * Real.sin t

noncomputable def cwW (s : ℕ) (m : ℤ) (n k : ℕ) (t : ℝ) : ℝ :=
  deriv (fun u => SphereLib.Slepian.spinFun s m n u) t * SphereLib.Slepian.spinFun s m k t -
    deriv (fun u => SphereLib.Slepian.spinFun s m k u) t * SphereLib.Slepian.spinFun s m n t

-- ============ smoothness and derivative conversions ============

lemma cw_smooth (s : ℕ) (m : ℤ) (n : ℕ) : ContDiff ℝ 2 (fun t => SphereLib.Slepian.spinFun s m n t) := by
  have h := SphereLib.Wigner.Internal.IntegralOrthogonality.Smooth.main n m (-(s : ℤ))
  show ContDiff ℝ 2 (fun t => Real.sqrt ((2 * (n : ℝ) + 1) / 2) * SphereLib.Wigner.smallD n m (-(s : ℤ)) t)
  exact ContDiff.mul contDiff_const h

lemma cw_val (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ) :
    SphereLib.Slepian.spinFun s m n θ = Real.sqrt ((2 * (n : ℝ) + 1) / 2) * SphereLib.Wigner.smallD n m (-(s : ℤ)) θ := rfl

lemma cw_d1 (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ) :
    deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ
      = Real.sqrt ((2 * (n : ℝ) + 1) / 2) * deriv (fun t => SphereLib.Wigner.smallD n m (-(s : ℤ)) t) θ := by
  show deriv (fun t => Real.sqrt ((2 * (n : ℝ) + 1) / 2) * SphereLib.Wigner.smallD n m (-(s : ℤ)) t) θ = _
  rw [deriv_const_mul_field]

lemma cw_d2 (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ) :
    deriv (deriv (fun t => SphereLib.Slepian.spinFun s m n t)) θ
      = Real.sqrt ((2 * (n : ℝ) + 1) / 2) * deriv (deriv (fun t => SphereLib.Wigner.smallD n m (-(s : ℤ)) t)) θ := by
  have e : deriv (fun t => SphereLib.Slepian.spinFun s m n t)
      = fun t => Real.sqrt ((2 * (n : ℝ) + 1) / 2) * deriv (fun t => SphereLib.Wigner.smallD n m (-(s : ℤ)) t) t := by
    funext t
    exact cw_d1 s m n t
  rw [e]
  show deriv (fun t => Real.sqrt ((2 * (n : ℝ) + 1) / 2) * deriv (fun t => SphereLib.Wigner.smallD n m (-(s : ℤ)) t) t) θ = _
  rw [deriv_const_mul_field]

-- ============ Wronskian ODE identity ============

lemma cw_dW (s : ℕ) (m : ℤ) (n k : ℕ) (θ : ℝ) :
    deriv (fun t => cwW s m n k t) θ
      = deriv (deriv (fun t => SphereLib.Slepian.spinFun s m n t)) θ * SphereLib.Slepian.spinFun s m k θ
        - deriv (deriv (fun t => SphereLib.Slepian.spinFun s m k t)) θ * SphereLib.Slepian.spinFun s m n θ := by
  have hsmN := cw_smooth s m n
  have hsmK := cw_smooth s m k
  have p1 : DifferentiableAt ℝ (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t) θ :=
    hsmN.differentiable_deriv_two.differentiableAt
  have p2 : DifferentiableAt ℝ (fun t => SphereLib.Slepian.spinFun s m k t) θ :=
    (hsmK.differentiable (by norm_num)).differentiableAt
  have p3 : DifferentiableAt ℝ (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t) θ :=
    hsmK.differentiable_deriv_two.differentiableAt
  have p4 : DifferentiableAt ℝ (fun t => SphereLib.Slepian.spinFun s m n t) θ :=
    (hsmN.differentiable (by norm_num)).differentiableAt
  have m1 : deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t)
        * (fun t => SphereLib.Slepian.spinFun s m k t)) θ
      = deriv (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t) θ * SphereLib.Slepian.spinFun s m k θ
        + deriv (fun u => SphereLib.Slepian.spinFun s m n u) θ * deriv (fun t => SphereLib.Slepian.spinFun s m k t) θ :=
    deriv_mul p1 p2
  have m2 : deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t)
        * (fun t => SphereLib.Slepian.spinFun s m n t)) θ
      = deriv (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t) θ * SphereLib.Slepian.spinFun s m n θ
        + deriv (fun u => SphereLib.Slepian.spinFun s m k u) θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ :=
    deriv_mul p3 p4
  have sub : deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t * SphereLib.Slepian.spinFun s m k t)
        - (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t * SphereLib.Slepian.spinFun s m n t)) θ
      = deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t)
          * (fun t => SphereLib.Slepian.spinFun s m k t)) θ
        - deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t)
          * (fun t => SphereLib.Slepian.spinFun s m n t)) θ :=
    deriv_sub (p1.mul p2) (p3.mul p4)
  have e1 : deriv (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t) θ
      = deriv (deriv (fun t => SphereLib.Slepian.spinFun s m n t)) θ := rfl
  have e2 : deriv (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t) θ
      = deriv (deriv (fun t => SphereLib.Slepian.spinFun s m k t)) θ := rfl
  show deriv ((fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t * SphereLib.Slepian.spinFun s m k t)
      - (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m k u) t * SphereLib.Slepian.spinFun s m n t)) θ = _
  rw [sub, m1, m2, e1, e2]
  ring

lemma cw_cross (s : ℕ) (m : ℤ) (n k : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    deriv (fun t => cwW s m n k t) θ + (Real.cos θ / Real.sin θ) * cwW s m n k θ
      + (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) *
        (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ) = 0 := by
  have hwN := SphereLib.Internal.Spin.WignerSmallDSecondOrderODE.main n m (-(s : ℤ)) θ hθ0 hθπ
  have hwK := SphereLib.Internal.Spin.WignerSmallDSecondOrderODE.main k m (-(s : ℤ)) θ hθ0 hθπ
  rw [cw_dW s m n k θ, cwW]
  rw [cw_d2 s m n θ, cw_d2 s m k θ, cw_d1 s m n θ, cw_d1 s m k θ, cw_val s m n θ, cw_val s m k θ]
  linear_combination
      (Real.sqrt ((2 * (k : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)
        * SphereLib.Wigner.smallD k m (-(s : ℤ)) θ) * hwN
    - (Real.sqrt ((2 * (k : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)
        * SphereLib.Wigner.smallD n m (-(s : ℤ)) θ) * hwK

-- ============ derivative of (A * W) ============

lemma cw_dAW (s : ℕ) (Θ : ℝ) (m : ℤ) (n k : ℕ) (t : ℝ) (ht0 : 0 < t) (htπ : t < Real.pi) :
    deriv (fun u => cwA (Real.cos Θ) u * cwW s m n k u) t
      = Real.sin t ^ 2 * cwW s m n k t
        - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos t) * Real.sin t *
            (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t) := by
  have hsin : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_mem_Ioo ⟨ht0, htπ⟩)
  have hsmN := cw_smooth s m n
  have hsmK := cw_smooth s m k
  have dA : DifferentiableAt ℝ (fun u => cwA (Real.cos Θ) u) t := by
    show DifferentiableAt ℝ (fun u => (Real.cos Θ - Real.cos u) * Real.sin u) t
    exact ((differentiableAt_const (Real.cos Θ)).sub (Real.differentiableAt_cos)).mul (Real.differentiableAt_sin)
  have dW : DifferentiableAt ℝ (fun u => cwW s m n k u) t := by
    have q1 : DifferentiableAt ℝ (fun u => deriv (fun v => SphereLib.Slepian.spinFun s m n v) u) t :=
      hsmN.differentiable_deriv_two.differentiableAt
    have q2 : DifferentiableAt ℝ (fun u => SphereLib.Slepian.spinFun s m k u) t :=
      (hsmK.differentiable (by norm_num)).differentiableAt
    have q3 : DifferentiableAt ℝ (fun u => deriv (fun v => SphereLib.Slepian.spinFun s m k v) u) t :=
      hsmK.differentiable_deriv_two.differentiableAt
    have q4 : DifferentiableAt ℝ (fun u => SphereLib.Slepian.spinFun s m n u) t :=
      (hsmN.differentiable (by norm_num)).differentiableAt
    show DifferentiableAt ℝ (fun u => deriv (fun v => SphereLib.Slepian.spinFun s m n v) u *
        SphereLib.Slepian.spinFun s m k u - deriv (fun v => SphereLib.Slepian.spinFun s m k v) u *
        SphereLib.Slepian.spinFun s m n u) t
    exact (q1.mul q2).sub (q3.mul q4)
  have hA : deriv (fun u => cwA (Real.cos Θ) u) t
      = Real.sin t ^ 2 + (Real.cos Θ - Real.cos t) * Real.cos t := by
    have h1 : HasDerivAt (fun u => Real.cos Θ - Real.cos u) (0 - -Real.sin t) t :=
      (hasDerivAt_const t (Real.cos Θ)).sub (Real.hasDerivAt_cos t)
    have h2 : HasDerivAt (fun u => (Real.cos Θ - Real.cos u) * Real.sin u)
        ((0 - -Real.sin t) * Real.sin t + (Real.cos Θ - Real.cos t) * Real.cos t) t :=
      h1.mul (Real.hasDerivAt_sin t)
    have e : (fun u => cwA (Real.cos Θ) u) = (fun u => (Real.cos Θ - Real.cos u) * Real.sin u) := rfl
    rw [e, h2.deriv]
    ring
  have hrel : deriv (fun t => cwW s m n k t) t
      = -((Real.cos t / Real.sin t) * cwW s m n k t
          + (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) *
            (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)) := by
    have := cw_cross s m n k t ht0 htπ
    linear_combination this
  have dmul : deriv ((fun u => cwA (Real.cos Θ) u) * (fun u => cwW s m n k u)) t
      = deriv (fun u => cwA (Real.cos Θ) u) t * cwW s m n k t
        + cwA (Real.cos Θ) t * deriv (fun u => cwW s m n k u) t := deriv_mul dA dW
  show deriv ((fun u => cwA (Real.cos Θ) u) * (fun u => cwW s m n k u)) t = _
  rw [dmul, hA, hrel]
  simp only [cwA]
  field_simp [hsin]
  ring

-- ============ continuity helpers ============

lemma cw_cspin (s : ℕ) (m : ℤ) (n : ℕ) : Continuous (fun t => SphereLib.Slepian.spinFun s m n t) :=
  (cw_smooth s m n).continuous

lemma cw_cdspin (s : ℕ) (m : ℤ) (n : ℕ) : Continuous (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t) :=
  (cw_smooth s m n).differentiable_deriv_two.continuous

lemma cw_cW (s : ℕ) (m : ℤ) (n k : ℕ) : Continuous (fun t => cwW s m n k t) := by
  show Continuous (fun t => deriv (fun u => SphereLib.Slepian.spinFun s m n u) t * SphereLib.Slepian.spinFun s m k t
      - deriv (fun u => SphereLib.Slepian.spinFun s m k u) t * SphereLib.Slepian.spinFun s m n t)
  exact ((cw_cdspin s m n).mul (cw_cspin s m k)).sub ((cw_cdspin s m k).mul (cw_cspin s m n))

lemma cw_cL (s : ℕ) (m : ℤ) (L : ℕ) (b : ℝ) (n : ℕ) : Continuous (fun t => cwL s m L b n t) := by
  show Continuous (fun t => -((n : ℝ) * (n + 1)) * (b - Real.cos t) * SphereLib.Slepian.spinFun s m n t
      + Real.sin t * deriv (fun u => SphereLib.Slepian.spinFun s m n u) t
      - (L : ℝ) * (L + 2) * Real.cos t * SphereLib.Slepian.spinFun s m n t)
  refine Continuous.sub (Continuous.add ?_ ?_) ?_
  · exact ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul (cw_cspin s m n))
  · exact (Real.continuous_sin.mul (cw_cdspin s m n))
  · exact ((continuous_const.mul Real.continuous_cos).mul (cw_cspin s m n))

lemma cw_cF (s : ℕ) (Θ : ℝ) (m : ℤ) (n k : ℕ) :
    Continuous (fun t => Real.sin t ^ 2 * cwW s m n k t
      - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos t) * Real.sin t *
        (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)) := by
  apply Continuous.sub
  · exact (Real.continuous_sin.pow 2).mul (cw_cW s m n k)
  · exact (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul Real.continuous_sin)).mul
      ((cw_cspin s m n).mul (cw_cspin s m k))

lemma cw_cI (s : ℕ) (Θ : ℝ) (m : ℤ) (n k : ℕ) :
    Continuous (fun t => (Real.cos Θ - Real.cos t) * Real.sin t *
        (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)) :=
  ((continuous_const.sub Real.continuous_cos).mul Real.continuous_sin).mul
    ((cw_cspin s m n).mul (cw_cspin s m k))

lemma cw_cAW (s : ℕ) (Θ : ℝ) (m : ℤ) (n k : ℕ) :
    Continuous (fun w => cwA (Real.cos Θ) w * cwW s m n k w) := by
  show Continuous (fun w => (Real.cos Θ - Real.cos w) * Real.sin w * cwW s m n k w)
  exact (((continuous_const.sub Real.continuous_cos).mul Real.continuous_sin).mul (cw_cW s m n k))

-- ============ the key integral identity ============

lemma cw_key (s : ℕ) (Θ : ℝ) (m : ℤ) (n k : ℕ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    ∫ t in (0:ℝ)..Θ, Real.sin t ^ 2 * cwW s m n k t
      = (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) *
          ∫ t in (0:ℝ)..Θ, (Real.cos Θ - Real.cos t) * Real.sin t *
            (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t) := by
  have hAW : ∀ u ∈ Set.Ioo (0:ℝ) Θ,
      HasDerivAt (fun w => cwA (Real.cos Θ) w * cwW s m n k w)
        (Real.sin u ^ 2 * cwW s m n k u
          - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos u) * Real.sin u *
            (SphereLib.Slepian.spinFun s m n u * SphereLib.Slepian.spinFun s m k u)) u := by
    intro u hu
    have hu0 : 0 < u := (Set.mem_Ioo.1 hu).1
    have huπ : u < Real.pi := lt_trans (Set.mem_Ioo.1 hu).2 hΘπ
    have dA : DifferentiableAt ℝ (fun w => cwA (Real.cos Θ) w) u := by
      show DifferentiableAt ℝ (fun w => (Real.cos Θ - Real.cos w) * Real.sin w) u
      exact ((differentiableAt_const (Real.cos Θ)).sub (Real.differentiableAt_cos)).mul (Real.differentiableAt_sin)
    have dW : DifferentiableAt ℝ (fun w => cwW s m n k w) u := by
      have hsmN := cw_smooth s m n
      have hsmK := cw_smooth s m k
      have q1 : DifferentiableAt ℝ (fun w => deriv (fun v => SphereLib.Slepian.spinFun s m n v) w) u :=
        hsmN.differentiable_deriv_two.differentiableAt
      have q2 : DifferentiableAt ℝ (fun w => SphereLib.Slepian.spinFun s m k w) u :=
        (hsmK.differentiable (by norm_num)).differentiableAt
      have q3 : DifferentiableAt ℝ (fun w => deriv (fun v => SphereLib.Slepian.spinFun s m k v) w) u :=
        hsmK.differentiable_deriv_two.differentiableAt
      have q4 : DifferentiableAt ℝ (fun w => SphereLib.Slepian.spinFun s m n w) u :=
        (hsmN.differentiable (by norm_num)).differentiableAt
      show DifferentiableAt ℝ (fun w => deriv (fun v => SphereLib.Slepian.spinFun s m n v) w *
          SphereLib.Slepian.spinFun s m k w - deriv (fun v => SphereLib.Slepian.spinFun s m k v) w *
          SphereLib.Slepian.spinFun s m n w) u
      exact (q1.mul q2).sub (q3.mul q4)
    have h := (dA.mul dW).hasDerivAt
    rw [show deriv ((fun w => cwA (Real.cos Θ) w) * (fun w => cwW s m n k w)) u
          = deriv (fun w => cwA (Real.cos Θ) w * cwW s m n k w) u from rfl] at h
    rw [cw_dAW s Θ m n k u hu0 huπ] at h
    exact h
  have hcont := cw_cF s Θ m n k
  have hftc : ∫ y in (0:ℝ)..Θ, (Real.sin y ^ 2 * cwW s m n k y
        - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) * Real.sin y *
          (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y))
      = cwA (Real.cos Θ) Θ * cwW s m n k Θ - cwA (Real.cos Θ) 0 * cwW s m n k 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun w => cwA (Real.cos Θ) w * cwW s m n k w)
      (f' := fun t => Real.sin t ^ 2 * cwW s m n k t
        - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos t) * Real.sin t *
          (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)) hΘ0.le
      ((cw_cAW s Θ m n k).continuousOn) hAW (hcont.intervalIntegrable 0 Θ)
  have hz : cwA (Real.cos Θ) Θ * cwW s m n k Θ - cwA (Real.cos Θ) 0 * cwW s m n k 0 = 0 := by
    simp [cwA]
  rw [hz] at hftc
  have i1 : IntervalIntegrable (fun y => Real.sin y ^ 2 * cwW s m n k y) MeasureTheory.volume 0 Θ :=
    ((Real.continuous_sin.pow 2).mul (cw_cW s m n k)).intervalIntegrable 0 Θ
  have i2 : IntervalIntegrable (fun y => (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) *
      Real.sin y * (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y))
      MeasureTheory.volume 0 Θ :=
    (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul Real.continuous_sin)).mul
      ((cw_cspin s m n).mul (cw_cspin s m k)) |>.intervalIntegrable 0 Θ
  have hsplit : ∫ y in (0:ℝ)..Θ, (Real.sin y ^ 2 * cwW s m n k y
        - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) * Real.sin y *
          (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y))
      = (∫ y in (0:ℝ)..Θ, Real.sin y ^ 2 * cwW s m n k y)
        - (∫ y in (0:ℝ)..Θ, (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) * Real.sin y *
          (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y)) :=
    intervalIntegral.integral_sub i1 i2
  have hcm : ∫ y in (0:ℝ)..Θ, (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) * Real.sin y *
        (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y)
      = (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) *
          ∫ t in (0:ℝ)..Θ, (Real.cos Θ - Real.cos t) * Real.sin t *
            (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t) := by
    have hr : ∀ t ∈ Set.uIcc (0:ℝ) Θ,
        (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos t) * Real.sin t *
          (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)
        = (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) *
          ((Real.cos Θ - Real.cos t) * Real.sin t * (SphereLib.Slepian.spinFun s m n t * SphereLib.Slepian.spinFun s m k t)) :=
      fun t _ => by ring
    rw [intervalIntegral.integral_congr hr, intervalIntegral.integral_const_mul]
  have hftc2 : ∫ y in (0:ℝ)..Θ, (Real.sin y ^ 2 * cwW s m n k y
        - (((n : ℝ) * (n + 1)) - ((k : ℝ) * (k + 1))) * (Real.cos Θ - Real.cos y) * Real.sin y *
          (SphereLib.Slepian.spinFun s m n y * SphereLib.Slepian.spinFun s m k y)) = 0 := hftc
  rw [hsplit, hcm] at hftc2
  exact sub_eq_zero.1 hftc2

-- ============ symmetry of the LHS form ============

lemma cw_symm (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (n k : ℕ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) :
    ∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ =
    ∫ θ in (0:ℝ)..Θ, SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ := by
  have hpoint : ∀ θ ∈ Set.uIcc (0:ℝ) Θ,
      cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ
        - SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ
      = (((k : ℝ) * (k + 1)) - ((n : ℝ) * (n + 1))) *
          ((Real.cos Θ - Real.cos θ) * Real.sin θ * (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ))
        + Real.sin θ ^ 2 * cwW s m n k θ := by
    intro θ _
    simp only [cwL, cwW]
    ring
  have hcongr : ∫ θ in (0:ℝ)..Θ, (cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ
        - SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ)
      = ∫ θ in (0:ℝ)..Θ, ((((k : ℝ) * (k + 1)) - ((n : ℝ) * (n + 1))) *
          ((Real.cos Θ - Real.cos θ) * Real.sin θ * (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ))
        + Real.sin θ ^ 2 * cwW s m n k θ) :=
    intervalIntegral.integral_congr hpoint
  have i1 : IntervalIntegrable (fun θ => (((k : ℝ) * (k + 1)) - ((n : ℝ) * (n + 1))) *
      ((Real.cos Θ - Real.cos θ) * Real.sin θ * (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ)))
      MeasureTheory.volume 0 Θ :=
    (continuous_const.mul (cw_cI s Θ m n k)).intervalIntegrable 0 Θ
  have i2 : IntervalIntegrable (fun θ => Real.sin θ ^ 2 * cwW s m n k θ) MeasureTheory.volume 0 Θ :=
    ((Real.continuous_sin.pow 2).mul (cw_cW s m n k)).intervalIntegrable 0 Θ
  have hsplit : ∫ θ in (0:ℝ)..Θ, ((((k : ℝ) * (k + 1)) - ((n : ℝ) * (n + 1))) *
          ((Real.cos Θ - Real.cos θ) * Real.sin θ * (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ))
        + Real.sin θ ^ 2 * cwW s m n k θ)
      = (((k : ℝ) * (k + 1)) - ((n : ℝ) * (n + 1))) *
          (∫ θ in (0:ℝ)..Θ, (Real.cos Θ - Real.cos θ) * Real.sin θ * (SphereLib.Slepian.spinFun s m n θ * SphereLib.Slepian.spinFun s m k θ))
        + (∫ θ in (0:ℝ)..Θ, Real.sin θ ^ 2 * cwW s m n k θ) := by
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have j1 : IntervalIntegrable (fun θ => cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ)
      MeasureTheory.volume 0 Θ :=
    (((cw_cL s m L (Real.cos Θ) n).mul (cw_cspin s m k)).mul Real.continuous_sin).intervalIntegrable 0 Θ
  have j2 : IntervalIntegrable (fun θ => SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ)
      MeasureTheory.volume 0 Θ :=
    (((cw_cspin s m n).mul (cw_cL s m L (Real.cos Θ) k)).mul Real.continuous_sin).intervalIntegrable 0 Θ
  have hsub : ∫ θ in (0:ℝ)..Θ, (cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ
        - SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ)
      = (∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) n θ * SphereLib.Slepian.spinFun s m k θ * Real.sin θ)
        - (∫ θ in (0:ℝ)..Θ, SphereLib.Slepian.spinFun s m n θ * cwL s m L (Real.cos Θ) k θ * Real.sin θ) :=
    intervalIntegral.integral_sub j1 j2
  have hkey := cw_key s Θ m n k hΘ0 hΘπ
  linear_combination -hsub + hcongr + hsplit + hkey


-- ============ algebraic small lemmas ============

lemma cw_alpha_zero (m : ℤ) (s : ℕ) : cwAlpha m s (max m.natAbs s) = 0 := by
  have hprod : (((max m.natAbs s : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * (((max m.natAbs s : ℕ) : ℝ) ^ 2 - (s : ℝ) ^ 2) = 0 := by
    rcases le_total m.natAbs s with h | h
    · have hs : (max m.natAbs s : ℕ) = s := max_eq_right h
      rw [hs]; ring
    · have hm : (max m.natAbs s : ℕ) = m.natAbs := max_eq_left h
      rw [hm]
      have h2 : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
        rw [sq, sq, ← Nat.cast_mul]
        have h1 : ((m.natAbs * m.natAbs : ℕ) : ℝ) = (((m.natAbs * m.natAbs : ℕ) : ℤ) : ℝ) := by norm_cast
        rw [h1, Int.natAbs_mul_self, Int.cast_mul]
      rw [h2]; ring
  simp only [cwAlpha, hprod, Real.sqrt_zero, zero_div]

lemma cw_off_L_zero (m : ℤ) (s : ℕ) (L : ℕ) : cwOff m s L L = 0 := by
  simp only [cwOff]
  have : ((L : ℝ) * (L + 2) - (L : ℝ) * (L + 2)) = 0 := by ring
  rw [this]
  simp

lemma cw_coef_split (A B C : ℝ) (n k : ℕ) :
    (if k = n then A else if k = n + 1 then B else if n = k + 1 then C else 0)
      = (if k = n then A else 0) + (if k = n + 1 then B else 0) + (if n = k + 1 then C else 0) := by
  by_cases h1 : k = n
  · have h2 : ¬ k = n + 1 := by omega
    have h3 : ¬ n = k + 1 := by omega
    simp only [if_pos h1, if_neg h2, if_neg h3]
    abel
  · by_cases h2 : k = n + 1
    · have h3 : ¬ n = k + 1 := by omega
      simp only [if_neg h1, if_pos h2, if_neg h3]
      abel
    · by_cases h3 : n = k + 1
      · simp only [if_neg h1, if_neg h2, if_pos h3]
        abel
      · simp only [if_neg h1, if_neg h2, if_neg h3]
        abel

-- ============ finite sums supported on 1..3 points ============

lemma cw_finsum_val {N : ℕ} (c : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin N, (if (j : ℕ) = c then g (j : ℕ) else 0)) = if h : c < N then g c else 0 := by
  by_cases h : c < N
  · have hif : (if h' : c < N then g c else 0) = g c := by simp [h]
    rw [hif]
    have hs : (∑ j : Fin N, (if (j : ℕ) = c then g (j : ℕ) else 0))
        = (∑ j : Fin N, (if j = ⟨c, h⟩ then g (j : ℕ) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = ⟨c, h⟩
      · simp [hj]
      · have hne : (j : ℕ) ≠ c := by
          intro hc
          apply hj
          ext
          exact hc
        simp [hj, hne]
    rw [hs, Finset.sum_ite_eq']
    simp
  · have hif : (if h' : c < N then g c else 0) = 0 := by simp [h]
    rw [hif]
    apply Finset.sum_eq_zero
    intro j _
    have hne : (j : ℕ) ≠ c := by
      intro hc
      apply h
      rw [← hc]
      exact j.isLt
    simp [hne]

lemma cw_finsum_val_succ {N : ℕ} (c : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin N, (if (j : ℕ) = c + 1 then g (j : ℕ) else 0)) = if h : c + 1 < N then g (c + 1) else 0 :=
  cw_finsum_val (c + 1) g

lemma cw_finsum_val_pred {N : ℕ} (c : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin N, (if (c : ℕ) = (j : ℕ) + 1 then g (j : ℕ) else 0))
      = if h : 0 < c ∧ c - 1 < N then g (c - 1) else 0 := by
  by_cases h : 0 < c ∧ c - 1 < N
  · have hif : (if h' : 0 < c ∧ c - 1 < N then g (c - 1) else 0) = g (c - 1) := by simp [h]
    rw [hif]
    have hs : (∑ j : Fin N, (if (c : ℕ) = (j : ℕ) + 1 then g (j : ℕ) else 0))
        = (∑ j : Fin N, (if j = ⟨c - 1, h.2⟩ then g (j : ℕ) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = ⟨c - 1, h.2⟩
      · simp [hj]
        omega
      · have hne : ¬ ((c : ℕ) = (j : ℕ) + 1) := by
          intro hc
          apply hj
          ext
          show (j : ℕ) = c - 1
          omega
        simp [hj, hne]
    rw [hs, Finset.sum_ite_eq']
    simp
  · have hif : (if h' : 0 < c ∧ c - 1 < N then g (c - 1) else 0) = 0 := by simp [h]
    rw [hif]
    apply Finset.sum_eq_zero
    intro j _
    have hjN : (j : ℕ) < N := j.isLt
    have hne : ¬ ((c : ℕ) = (j : ℕ) + 1) := by
      intro hc
      apply h
      constructor
      · omega
      · omega
    simp [hne]

-- ============ matrix data ============

noncomputable def cwCoef (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (i j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) : ℝ :=
  let n := SphereLib.Slepian.spinStart s m + i.val
  let k := SphereLib.Slepian.spinStart s m + j.val
  if k = n then cwDiag (Real.cos Θ) s m L n
  else if k = n + 1 then cwOff m s L n
  else if n = k + 1 then cwOff m s L k
  else 0

noncomputable def cwGint (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (i j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) : ℝ :=
  ∫ θ in (0:ℝ)..Θ, SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) θ *
    SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j) θ * Real.sin θ

noncomputable def cwR (s : ℕ) (m : ℤ) (L : ℕ) (b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (if n = 0 then 0 else cwOff m s L (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) +
    cwDiag b s m L n * SphereLib.Slepian.spinFun s m n θ +
    cwOff m s L n * SphereLib.Slepian.spinFun s m (n + 1) θ

lemma cw_iexp (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ)
    (hn0 : SphereLib.Slepian.spinStart s m ≤ n) (hnL : n ≤ L) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    cwR s m L (Real.cos Θ) n θ = cwL s m L (Real.cos Θ) n θ :=
  (SphereLib.Internal.Spin.SpinEigenfunctionRecurrence.whole s L m (Real.cos Θ) n θ hn0 hnL hθ0 hθπ).symm

-- ============ row identity ============

lemma cw_row (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (i : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (θ : ℝ) :
    (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        cwCoef s Θ L m i j * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
    = cwR s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + i.val) θ := by
  have haN : SphereLib.Slepian.spinStart s m = max m.natAbs s := rfl
  have hiN : i.val < L + 1 - SphereLib.Slepian.spinStart s m := i.isLt
  have haN2 : SphereLib.Slepian.spinStart s m + (L + 1 - SphereLib.Slepian.spinStart s m) = L + 1 := by
    have : SphereLib.Slepian.spinStart s m ≤ L := by omega
    omega
  have hcoef : ∀ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwCoef s Θ L m i j
      = (if (j : ℕ) = i.val then cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val) else 0)
        + (if (j : ℕ) = i.val + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + i.val) else 0)
        + (if (i : ℕ) = (j : ℕ) + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + j.val) else 0) := by
    intro j
    have hs := cw_coef_split (cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val))
      (cwOff m s L (SphereLib.Slepian.spinStart s m + i.val))
      (cwOff m s L (SphereLib.Slepian.spinStart s m + j.val))
      (SphereLib.Slepian.spinStart s m + i.val) (SphereLib.Slepian.spinStart s m + j.val)
    have e1 : (SphereLib.Slepian.spinStart s m + j.val = SphereLib.Slepian.spinStart s m + i.val) ↔ ((j : ℕ) = i.val) :=
      ⟨fun h => by omega, fun h => by omega⟩
    have e2 : (SphereLib.Slepian.spinStart s m + j.val = SphereLib.Slepian.spinStart s m + i.val + 1) ↔ ((j : ℕ) = i.val + 1) :=
      ⟨fun h => by omega, fun h => by omega⟩
    have e3 : (SphereLib.Slepian.spinStart s m + i.val = SphereLib.Slepian.spinStart s m + j.val + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) :=
      ⟨fun h => by omega, fun h => by omega⟩
    show (if SphereLib.Slepian.spinStart s m + j.val = SphereLib.Slepian.spinStart s m + i.val then
        cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val)
      else if SphereLib.Slepian.spinStart s m + j.val = SphereLib.Slepian.spinStart s m + i.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
      else if SphereLib.Slepian.spinStart s m + i.val = SphereLib.Slepian.spinStart s m + j.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + j.val)
      else 0) = _
    rw [hs]
    simp only [e1, e2, e3]
  have hsum : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        cwCoef s Θ L m i j * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
      = (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((if (j : ℕ) = i.val then cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val) else 0)
            + (if (j : ℕ) = i.val + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + i.val) else 0)
            + (if (i : ℕ) = (j : ℕ) + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + j.val) else 0))
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoef]
  rw [hsum]
  simp only [add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (if (j : ℕ) = i.val then cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val) else 0)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
      = cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ := by
    simp only [ite_mul, zero_mul]
    rw [cw_finsum_val i.val (fun t => cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val)
      * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + t) θ)]
    simp [hiN]
  have s2 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (if (j : ℕ) = i.val + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + i.val) else 0)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
      = if i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m then
          cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ else 0 := by
    simp only [ite_mul, zero_mul]
    rw [cw_finsum_val_succ i.val (fun t => cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
      * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + t) θ)]
    show (if h : i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + (i.val + 1)) θ else 0)
      = if i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ else 0
    by_cases h : i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m
    · rw [dif_pos h, if_pos h]
      have e : SphereLib.Slepian.spinStart s m + (i.val + 1) = SphereLib.Slepian.spinStart s m + i.val + 1 := by omega
      rw [e]
    · rw [dif_neg h, if_neg h]
  have s3 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (if (i : ℕ) = (j : ℕ) + 1 then cwOff m s L (SphereLib.Slepian.spinStart s m + j.val) else 0)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
      = if 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m then
          cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ else 0 := by
    simp only [ite_mul, zero_mul]
    rw [cw_finsum_val_pred i.val (fun t => cwOff m s L (SphereLib.Slepian.spinStart s m + t)
      * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + t) θ)]
    show (if h : 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + (i.val - 1))
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + (i.val - 1)) θ else 0)
      = if 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ else 0
    by_cases h : 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m
    · rw [dif_pos h, if_pos h]
      have e : SphereLib.Slepian.spinStart s m + (i.val - 1) = SphereLib.Slepian.spinStart s m + i.val - 1 := by omega
      rw [e]
    · rw [dif_neg h, if_neg h]
  rw [s1, s2, s3]
  show (cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val)
        * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ
      + (if i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m then
          cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ else 0)
      + (if 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m then
          cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ else 0))
    = (if SphereLib.Slepian.spinStart s m + i.val = 0 then 0 else
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ)
      + cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ
      + cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ
  have factA : (if i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ else 0)
      = cwOff m s L (SphereLib.Slepian.spinStart s m + i.val)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val + 1) θ := by
    by_cases h : i.val + 1 < L + 1 - SphereLib.Slepian.spinStart s m
    · simp [h]
    · have hL : SphereLib.Slepian.spinStart s m + i.val = L := by omega
      have hz : cwOff m s L (SphereLib.Slepian.spinStart s m + i.val) = 0 := by rw [hL, cw_off_L_zero]
      simp [h, hz]
  have factB : (if 0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m then
        cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ else 0)
      = (if SphereLib.Slepian.spinStart s m + i.val = 0 then 0 else
          cwOff m s L (SphereLib.Slepian.spinStart s m + i.val - 1)
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val - 1) θ) := by
    by_cases h : 0 < i.val
    · have hlt : i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m := by omega
      have hne : SphereLib.Slepian.spinStart s m + i.val ≠ 0 := by omega
      rw [if_pos ⟨h, hlt⟩, if_neg hne]
    · have h0 : i.val = 0 := by omega
      have hne : ¬ (0 < i.val ∧ i.val - 1 < L + 1 - SphereLib.Slepian.spinStart s m) := by omega
      rw [if_neg hne, h0, add_zero]
      by_cases ha0 : SphereLib.Slepian.spinStart s m = 0
      · rw [ha0]
        rfl
      · rw [if_neg ha0]
        have hoff : cwOff m s L (SphereLib.Slepian.spinStart s m - 1) = 0 := by
          have e2 : (SphereLib.Slepian.spinStart s m - 1 : ℕ) + 1 = SphereLib.Slepian.spinStart s m := by omega
          rw [cwOff, e2, haN, cw_alpha_zero]
          ring
        rw [hoff, zero_mul]
  rw [factA, factB]
  abel

-- ============ complex sum helper ============

lemma cw_cx_sum (N : ℕ) (f g : Fin N → ℝ) :
    (∑ j : Fin N, ((f j : ℝ) : ℂ) * ((g j : ℝ) : ℂ)) = (((∑ j : Fin N, f j * g j : ℝ)) : ℂ) := by
  have h1 : (∑ j : Fin N, ((f j : ℝ) : ℂ) * ((g j : ℝ) : ℂ)) = (∑ j : Fin N, (((f j * g j : ℝ)) : ℂ)) :=
    Finset.sum_congr rfl (fun j _ => (Complex.ofReal_mul _ _).symm)
  rw [h1]
  exact (Complex.ofReal_sum Finset.univ (fun j => f j * g j)).symm

-- ============ symmetry of the coefficient matrix ============

lemma cw_coef_symm (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ)
    (p q : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    cwCoef s Θ L m p q = cwCoef s Θ L m q p := by
  show (if SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val then
        cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + p.val)
      else if SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + p.val)
      else if SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + q.val)
      else 0)
    = (if SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val then
        cwDiag (Real.cos Θ) s m L (SphereLib.Slepian.spinStart s m + q.val)
      else if SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + q.val)
      else if SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1 then
        cwOff m s L (SphereLib.Slepian.spinStart s m + p.val)
      else 0)
  have c1t : SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val ↔ p.val = q.val :=
    ⟨fun h => by omega, fun h => by omega⟩
  by_cases h1 : p.val = q.val
  · have c1 : SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val := by omega
    have c2 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
    have c3 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
    have d1 : SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val := by omega
    have d2 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
    have d3 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
    simp only [if_pos c1, if_neg c2, if_neg c3, if_pos d1, if_neg d2, if_neg d3]
    rw [h1]
  · by_cases h2 : p.val + 1 = q.val
    · have c1 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val) := by omega
      have c2 : SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1 := by omega
      have c3 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
      have d1 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val) := by omega
      have d2 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
      have d3 : SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1 := by omega
      simp only [if_neg c1, if_pos c2, if_neg c3, if_neg d1, if_neg d2, if_pos d3]
    · by_cases h3 : q.val + 1 = p.val
      · have c1 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val) := by omega
        have c2 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
        have c3 : SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1 := by omega
        have d1 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val) := by omega
        have d2 : SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1 := by omega
        have d3 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
        simp only [if_neg c1, if_neg c2, if_pos c3, if_neg d1, if_pos d2, if_neg d3]
      · have c1 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val) := by omega
        have c2 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
        have c3 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
        have d1 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val) := by omega
        have d2 : ¬ (SphereLib.Slepian.spinStart s m + p.val = SphereLib.Slepian.spinStart s m + q.val + 1) := by omega
        have d3 : ¬ (SphereLib.Slepian.spinStart s m + q.val = SphereLib.Slepian.spinStart s m + p.val + 1) := by omega
        simp only [if_neg c1, if_neg c2, if_neg c3, if_neg d1, if_neg d2, if_neg d3]

-- ============ entry identity ============

lemma cw_entry (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi)
    (i k : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwCoef s Θ L m i j * cwGint s Θ L m j k)
    = (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwGint s Θ L m i j * cwCoef s Θ L m j k) := by
  have hgen : ∀ (p q : Fin (L + 1 - SphereLib.Slepian.spinStart s m)),
      (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwCoef s Θ L m p j * cwGint s Θ L m j q)
      = ∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + p.val) θ
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ := by
    intro p q
    have hg : ∀ (r t : Fin (L + 1 - SphereLib.Slepian.spinStart s m)), cwGint s Θ L m r t
        = ∫ θ in (0:ℝ)..Θ, SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + r.val) θ
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + t.val) θ * Real.sin θ := fun r t => rfl
    have hF : ∀ (j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)),
        IntervalIntegrable (fun θ => cwCoef s Θ L m p j *
          (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ))
        MeasureTheory.volume 0 Θ := by
      intro j
      exact (continuous_const.mul (((cw_cspin s m (SphereLib.Slepian.spinStart s m + j.val)).mul
        (cw_cspin s m (SphereLib.Slepian.spinStart s m + q.val))).mul Real.continuous_sin)).intervalIntegrable 0 Θ
    have step1 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwCoef s Θ L m p j * cwGint s Θ L m j q)
        = (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), ∫ θ in (0:ℝ)..Θ,
            cwCoef s Θ L m p j * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
              * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hg j q]
      exact (intervalIntegral.integral_const_mul (cwCoef s Θ L m p j)
        (fun θ => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)).symm
    have hfs : (∫ θ in (0:ℝ)..Θ, (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
            cwCoef s Θ L m p j * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
              * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)))
        = (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), ∫ θ in (0:ℝ)..Θ,
            cwCoef s Θ L m p j * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
              * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)) :=
      intervalIntegral.integral_finsetSum (fun j _ => hF j)
    have step2 := hfs.symm
    have step3 : (∫ θ in (0:ℝ)..Θ, (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
            cwCoef s Θ L m p j * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ
              * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)))
        = (∫ θ in (0:ℝ)..Θ, (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
              cwCoef s Θ L m p j * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)) :=
      intervalIntegral.integral_congr (fun θ _ => by
        refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (Finset.sum_mul _ _ _).symm
        ring)
    have step4 : (∫ θ in (0:ℝ)..Θ, (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
              cwCoef s Θ L m p j * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ)
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ))
        = (∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + p.val) θ
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ)) := by
      have hae : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ∈ Set.uIoc (0:ℝ) Θ →
          (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
              cwCoef s Θ L m p j * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) x)
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) x * Real.sin x)
          = cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + p.val) x
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) x * Real.sin x) :=
        MeasureTheory.ae_of_all _ (fun x hx => by
          have hx2 : x ∈ Set.Ioc (0:ℝ) Θ := by rwa [Set.uIoc_of_le hΘ0.le] at hx
          have hx0 : 0 < x := (Set.mem_Ioc.1 hx2).1
          have hxπ : x < Real.pi := lt_of_le_of_lt (Set.mem_Ioc.1 hx2).2 hΘπ
          rw [cw_row s Θ L m p x]
          rw [cw_iexp s Θ L m (SphereLib.Slepian.spinStart s m + p.val) x (by omega) (by omega) hx0 hxπ])
      exact intervalIntegral.integral_congr_ae hae
    have step5 : (∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + p.val) θ
            * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ))
        = (∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + p.val) θ
            * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + q.val) θ * Real.sin θ) :=
      intervalIntegral.integral_congr (fun θ _ => by ring)
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
  have hL := hgen i k
  have hR : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwGint s Θ L m i j * cwCoef s Θ L m j k)
      = ∫ θ in (0:ℝ)..Θ, cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + k.val) θ
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ * Real.sin θ := by
    have hswap : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwGint s Θ L m i j * cwCoef s Θ L m j k)
        = (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m), cwCoef s Θ L m k j * cwGint s Θ L m j i) := by
      apply Finset.sum_congr rfl
      intro j _
      have hsym : cwGint s Θ L m i j = cwGint s Θ L m j i :=
        intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [mul_comm, hsym, cw_coef_symm s Θ L m j k]
    rw [hswap]
    exact hgen k i
  rw [hL, hR]
  have h := cw_symm s Θ L m (SphereLib.Slepian.spinStart s m + i.val) (SphereLib.Slepian.spinStart s m + k.val) hΘ0 hΘπ
  refine h.trans ?_
  exact intervalIntegral.integral_congr (fun θ _ => by ring)

-- ============ matrix views ============

noncomputable def cwJ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) :
    Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
  fun i j => ((cwCoef s Θ L m i j : ℝ) : ℂ)

noncomputable def cwG (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) :
    Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
  fun i j => ((cwGint s Θ L m i j : ℝ) : ℂ)

-- ============ main ============

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ), 0 < Θ → Θ < Real.pi →
  let b := Real.cos Θ
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  let J : Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
    fun i j =>
      let n := SphereLib.Slepian.spinStart s m + i.val
      let k := SphereLib.Slepian.spinStart s m + j.val
      ((if k = n then diag n else if k = n + 1 then off n else if n = k + 1 then off k else 0 : ℝ) : ℂ)
  J * SphereLib.Slepian.spinBlock s Θ L m = SphereLib.Slepian.spinBlock s Θ L m * J := by
  intro s Θ L m hΘ0 hΘπ
  show cwJ s Θ L m * SphereLib.Slepian.spinBlock s Θ L m
      = SphereLib.Slepian.spinBlock s Θ L m * cwJ s Θ L m
  have hG : SphereLib.Slepian.spinBlock s Θ L m = cwG s Θ L m := rfl
  rw [hG]
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [cwJ, cwG]
  rw [cw_cx_sum, cw_cx_sum]
  exact congrArg ((↑) : ℝ → ℂ) (cw_entry s Θ L m hΘ0 hΘπ i k)


end SphereLib.Internal.Spin.SpinBlockCommutatorIdentity
