import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Service.lean_service.SPINPOLY_whole
import SphereLib.Internal.Service.lean_service.COMMUTE_whole
import SphereLib.Internal.Service.lean_service.WODE_whole

/-! leaf FROB_whole of blueprint FROB -/

namespace SphereLib.Internal.Service.lean_service.FROB_whole

-- FROB_whole: no eigenfunction of the commuting operator vanishes at the cap edge.
-- Route: J v = χ v + IEXP3 + WODE give a second-order ODE A F'' + B F' + C F = 0 for
-- F(θ) = ∑ v_i f_{st+i}(θ); at θ = Θ, A = 0, A' = B = sin³Θ ≠ 0, so F(Θ) = 0 forces all
-- derivatives of F at Θ to vanish; F is analytic, so F ≡ 0 or F has a finite-order zero;
-- both contradict v ≠ 0 (orthogonality of the f's on (0,π)).

noncomputable def Ff (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ) : ℂ :=
  ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
    v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℂ)

noncomputable def Kf (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ) : ℂ :=
  ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
    v i * ((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) *
      (((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ)) : ℝ)) : ℂ) *
      (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℂ)

noncomputable def AA (Θ : ℝ) (θ : ℝ) : ℝ := (Real.cos Θ - Real.cos θ) * Real.sin θ ^ 2

noncomputable def BB (Θ : ℝ) (θ : ℝ) : ℝ := (Real.cos Θ - Real.cos θ) * Real.cos θ * Real.sin θ + Real.sin θ ^ 3

noncomputable def CC (s : ℕ) (m : ℤ) (L : ℕ) (Θ : ℝ) (χ : ℂ) (θ : ℝ) : ℂ :=
  -((((Real.cos Θ - Real.cos θ) * (((m : ℝ) ^ 2 + (s : ℝ) ^ 2 + 2 * (s : ℝ) * (m : ℝ) * Real.cos θ))
      + (L : ℝ) * (L + 2) * Real.cos θ * Real.sin θ ^ 2) : ℝ) : ℂ) - χ * ((Real.sin θ ^ 2 : ℝ) : ℂ)
lemma analytic_spin (s : ℕ) (m : ℤ) (n : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun θ => SphereLib.Slepian.spinFun s m n θ) x := by
  have hsp := SphereLib.Internal.Service.lean_service.SPINPOLY_whole.sp_value s m n
  have key : (fun θ => SphereLib.Slepian.spinFun s m n θ)
      = (fun θ => Real.sin (θ / 2) ^ (m + (s : ℤ)).natAbs)
          * (fun θ => Real.cos (θ / 2) ^ (m - (s : ℤ)).natAbs)
          * (fun θ => Polynomial.eval (Real.cos θ)
              (SphereLib.Internal.Service.lean_service.SPINPOLY_whole.spP n m (-(s : ℤ)))) := by
    funext θ
    simp only [Pi.mul_apply]
    exact hsp θ
  rw [key]
  refine AnalyticAt.mul (AnalyticAt.mul ?_ ?_) ?_
  · refine AnalyticAt.pow ?_ _
    have h0 : (fun θ : ℝ => Real.sin (θ / 2)) = Real.sin ∘ (fun θ : ℝ => θ / 2) := rfl
    rw [h0]
    refine AnalyticAt.comp ?_ ?_
    · exact Real.analyticAt_sin (x := x / 2)
    · have h1 : (fun θ : ℝ => θ / 2) = fun θ => (2 : ℝ)⁻¹ * θ := by
        funext θ
        ring
      rw [h1]
      exact AnalyticAt.mul analyticAt_const analyticAt_id
  · refine AnalyticAt.pow ?_ _
    have h0 : (fun θ : ℝ => Real.cos (θ / 2)) = Real.cos ∘ (fun θ : ℝ => θ / 2) := rfl
    rw [h0]
    refine AnalyticAt.comp ?_ ?_
    · exact Real.analyticAt_cos (x := x / 2)
    · have h1 : (fun θ : ℝ => θ / 2) = fun θ => (2 : ℝ)⁻¹ * θ := by
        funext θ
        ring
      rw [h1]
      exact AnalyticAt.mul analyticAt_const analyticAt_id
  · have h0 : (fun θ : ℝ => Polynomial.eval (Real.cos θ)
        (SphereLib.Internal.Service.lean_service.SPINPOLY_whole.spP n m (-(s : ℤ))))
        = (fun y : ℝ => Polynomial.eval y
            (SphereLib.Internal.Service.lean_service.SPINPOLY_whole.spP n m (-(s : ℤ)))) ∘ Real.cos := rfl
    rw [h0]
    refine AnalyticAt.comp ?_ Real.analyticAt_cos
    exact AnalyticOnNhd.eval_polynomial
      (𝕜 := ℝ) (SphereLib.Internal.Service.lean_service.SPINPOLY_whole.spP n m (-(s : ℤ)))
      (Real.cos x) (Set.mem_univ _)

lemma spin_cdiff_c (s : ℕ) (m : ℤ) (n : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun θ => (SphereLib.Slepian.spinFun s m n θ : ℂ)) x := by
  have h := (ContinuousLinearMap.analyticAt Complex.ofRealCLM
      (SphereLib.Slepian.spinFun s m n x)).comp (analytic_spin s m n x)
  exact h

-- coercions and derivatives of the finite sums

lemma spin_cdiff (s : ℕ) (m : ℤ) (n : ℕ) : ContDiff ℝ 2 (fun θ => SphereLib.Slepian.spinFun s m n θ) :=
  contDiff_iff_contDiffAt.mpr (fun x => (analytic_spin s m n x).contDiffAt)

lemma hasDerivAt_ofReal {g : ℝ → ℝ} {d : ℝ} {x : ℝ} (hg : HasDerivAt g d x) :
    HasDerivAt (fun t => (g t : ℂ)) ((d : ℂ)) x := by
  have h : (fun t : ℝ => (g t : ℂ)) = fun t => (g t : ℝ) • (1 : ℂ) := by
    funext t
    simp
  rw [h]
  have h2 := hg.smul_const (1 : ℂ)
  convert h2 using 1
  simp

lemma deriv_ofReal (g : ℝ → ℝ) (x : ℝ) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => (g t : ℂ)) x = ((deriv g x : ℝ) : ℂ) :=
  (hasDerivAt_ofReal hg.hasDerivAt).deriv

lemma diff_ofReal (g : ℝ → ℝ) (x : ℝ) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun t => (g t : ℂ)) x :=
  (hasDerivAt_ofReal hg.hasDerivAt).differentiableAt

lemma deriv_Ff (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ) :
    deriv (Ff s m L v) θ
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ) := by
  have hd : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      DifferentiableAt ℝ (fun t => v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t : ℂ)) θ := by
    intro i
    exact (AnalyticAt.mul analyticAt_const (spin_cdiff_c s m _ θ)).differentiableAt
  have hsum : deriv (Ff s m L v) θ
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          deriv (fun t => v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t : ℂ)) θ := by
    show deriv (fun t => ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t : ℂ)) θ = _
    rw [deriv_fun_sum]
    intro i _
    exact hd i
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  have hd2 : deriv (fun t => v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t : ℂ)) θ
      = v i * deriv (fun t => (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t : ℂ)) θ :=
    ((spin_cdiff_c s m _ θ).differentiableAt.hasDerivAt.const_mul (v i)).deriv
  rw [hd2, deriv_ofReal _ _ (analytic_spin s m _ θ).differentiableAt]

lemma deriv2_Ff (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ) :
    deriv (deriv (Ff s m L v)) θ
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * ((deriv (deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t)) θ : ℝ) : ℂ) := by
  have hpt : deriv (Ff s m L v) = fun t => ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * ((deriv (fun u => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) u) t : ℝ) : ℂ) :=
    funext (fun t => deriv_Ff s m L v t)
  rw [hpt]
  have hd : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      DifferentiableAt ℝ (fun t => v i * ((deriv (fun u => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) u) t : ℝ) : ℂ)) θ := by
    intro i
    exact (diff_ofReal _ _ ((spin_cdiff s m _).differentiable_deriv_two).differentiableAt).const_mul (v i)
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro i _
    have hd2 : deriv (fun t => v i * ((deriv (fun u => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) u) t : ℝ) : ℂ)) θ
        = v i * deriv (fun t => ((deriv (fun u => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) u) t : ℝ) : ℂ)) θ :=
      ((diff_ofReal _ _ ((spin_cdiff s m _).differentiable_deriv_two).differentiableAt).hasDerivAt.const_mul (v i)).deriv
    rw [hd2, deriv_ofReal _ _ ((spin_cdiff s m _).differentiable_deriv_two).differentiableAt]
  · intro i _
    exact hd i

-- the eigenvalue sum identity

lemma eigen_sum (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (hJ : (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwJ s Θ L m).mulVec v = χ • v)
    (θ : ℝ) :
    (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwR s m L (Real.cos Θ)
        (SphereLib.Slepian.spinStart s m + i.val) θ) : ℂ)) = χ * Ff s m L v θ := by
  have hrow : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ) * v j) = χ * v i := by
    intro i
    exact congrFun hJ i
  have hmode : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwR s m L (Real.cos Θ)
          (SphereLib.Slepian.spinStart s m + i.val) θ) : ℂ)
        = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)
            * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
    intro i
    have h := SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_row s Θ L m i θ
    have h1 : ((∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j
          * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ)
        = ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwR s m L (Real.cos Θ)
            (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ) := by
      rw [h]
    rw [Complex.ofReal_sum] at h1
    have h2 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j
              * SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ))
        = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)
            * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.ofReal_mul]
    rw [h2] at h1
    exact h1.symm
  have hswap : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)
            * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ)))
      = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
          * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
    have s1 : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
            ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)
              * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ))
          = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
            (v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
              * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_comm]
    have s2 : ∀ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
            (v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
              * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ))
          = (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
              v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
            * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
      intro j
      rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => s2 j)
  have hcol : ∀ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)) = χ * v j := by
    intro j
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m j i : ℝ) : ℂ) * v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_coef_symm s Θ L m i j]
    rw [h1, hrow j]
  have hfin : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwR s m L (Real.cos Θ)
        (SphereLib.Slepian.spinStart s m + i.val) θ) : ℂ))
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ)
            * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hmode i]
  rw [hfin, hswap]
  have hlast : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwCoef s Θ L m i j : ℝ) : ℂ))
          * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ))
      = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (χ * v j) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hcol j]
  rw [hlast]
  have h4 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (χ * v j) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ))
      = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        χ * (v j * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j.val) θ : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h4, ← Finset.mul_sum]
  rfl
-- summed IEXP3 left-hand side

lemma lsum (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ) :
    (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))
      = -((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * Kf s m L v θ
        + ((Real.sin θ : ℝ) : ℂ) * deriv (Ff s m L v) θ
        - (((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * Ff s m L v θ := by
  have hpt : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ) = -((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ) - (((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ) := by
    intro i
    simp only [SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL]
    push_cast
    ring
  have hsplit : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))
      = (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (-((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) + (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (((Real.sin θ : ℝ) : ℂ) * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ))) - (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) := by
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL s m L (Real.cos Θ) (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), (v i * (-((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ)) + v i * (((Real.sin θ : ℝ) : ℂ) * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ)) - v i * ((((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hpt i]
      ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (-((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) = -((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * Kf s m L v θ := by
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (-((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((Real.cos Θ - Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ)))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), (-((Real.cos Θ - Real.cos θ : ℝ) : ℂ)) * (v i * (((((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) * ((SphereLib.Slepian.spinStart s m + i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) := by
      apply Finset.sum_congr rfl
      intro i _
      try simp only [Complex.ofReal_mul]
      push_cast
      ring
    rw [h1, ← Finset.mul_sum]
    refine congrArg (fun z => (-(((Real.cos Θ - Real.cos θ) : ℝ) : ℂ)) * z) ?_
    apply Finset.sum_congr rfl
    intro i _
    try simp only [Complex.ofReal_mul]
    push_cast
    ring
  have hs2 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (((Real.sin θ : ℝ) : ℂ) * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ))) = ((Real.sin θ : ℝ) : ℂ) * deriv (Ff s m L v) θ := by
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * (((Real.sin θ : ℝ) : ℂ) * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ)))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), (((Real.sin θ : ℝ) : ℂ)) * (v i * ((deriv (fun t => SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) t) θ : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i _
      try simp only [Complex.ofReal_mul]
      push_cast
      ring
    rw [h1, ← Finset.mul_sum, deriv_Ff]
  have hs3 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ))) = (((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * Ff s m L v θ := by
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), v i * ((((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ) * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ)))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m), ((((L : ℝ) * (L + 2) * Real.cos θ : ℝ) : ℂ)) * (v i * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i _
      try simp only [Complex.ofReal_mul]
      push_cast
      ring
    rw [h1, ← Finset.mul_sum]
    rfl
  rw [hsplit, hs1, hs2, hs3]

-- smoothness / analyticity of the modes and of Ff

lemma contdiff_Ff (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) :
    ContDiff ℝ ⊤ (Ff s m L v) := by
  have hs : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      ContDiff ℝ ⊤ (fun θ => v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℂ)) := by
    intro i
    refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
    exact (AnalyticAt.mul analyticAt_const
      ((Complex.ofRealCLM.analyticAt _).comp (analytic_spin s m _ x))).contDiffAt
  have h : ContDiff ℝ ⊤ (fun θ => ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ : ℂ)) :=
    ContDiff.sum fun i _ => hs i
  exact h

lemma analytic_Ff (s : ℕ) (m : ℤ) (L : ℕ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (x : ℝ) :
    AnalyticAt ℝ (Ff s m L v) x :=
  (contdiff_Ff s m L v).contDiffAt.analyticAt
noncomputable def pot (s : ℕ) (m : ℤ) (θ : ℝ) : ℝ :=
  ( (m : ℝ)^2 + (s : ℝ)^2 + 2 * (s : ℝ) * (m : ℝ) * Real.cos θ ) / Real.sin θ ^ 2

lemma modeK (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    let f := SphereLib.Slepian.spinFun s m n
    (n : ℝ) * (n + 1) * f θ =
      -deriv (deriv f) θ - (Real.cos θ / Real.sin θ) * deriv f θ + pot s m θ * f θ := by
  dsimp only
  rw [SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_d2,
    SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_d1,
    SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_val]
  have h := SphereLib.Internal.Service.lean_service.WODE_whole.main n m (-(s : ℤ)) θ h0 hπ
  push_cast at h
  have hp : ((m : ℝ)^2 + (-(s : ℝ))^2 - 2 * (m : ℝ) * (-(s : ℝ)) * Real.cos θ) /
      Real.sin θ^2 = pot s m θ := by unfold pot; congr 1; ring
  rw [hp] at h
  linear_combination Real.sqrt ((2 * (n : ℝ) + 1) / 2) * h

lemma ksum (s : ℕ) (L : ℕ) (m : ℤ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Kf s m L v θ = -(deriv (deriv (Ff s m L v)) θ)
      - (↑(Real.cos θ / Real.sin θ) : ℂ) * deriv (Ff s m L v) θ
      + (↑(pot s m θ) : ℂ) * Ff s m L v θ := by
  rw [deriv2_Ff, deriv_Ff]
  simp only [Ff, Kf, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg Complex.ofReal (modeK s m (SphereLib.Slepian.spinStart s m + i.val) θ hθ0 hθπ)
  push_cast at h ⊢
  linear_combination v i * h

lemma ode_eq (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hJ : (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwJ s Θ L m).mulVec v = χ • v)
    (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ((AA Θ θ : ℝ) : ℂ) * deriv (deriv (Ff s m L v)) θ + ((BB Θ θ : ℝ) : ℂ) * deriv (Ff s m L v) θ
      + CC s m L Θ χ θ * Ff s m L v θ = 0 := by
  have h := lsum s Θ L m χ v θ
  have hr : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwL s m L (Real.cos Θ)
        (SphereLib.Slepian.spinStart s m + i.val) θ =
      SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwR s m L (Real.cos Θ)
        (SphereLib.Slepian.spinStart s m + i.val) θ := by
    intro i
    exact (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_iexp s Θ L m _ θ
      (Nat.le_add_right _ _) (by have := i.isLt; omega) hθ0 hθπ).symm
  simp only [hr] at h
  rw [eigen_sum s Θ L m χ v hJ, ksum s L m v θ hθ0 hθπ] at h
  have hsin : (↑(Real.sin θ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  unfold AA BB CC
  unfold pot at h
  push_cast at h ⊢
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos] at h ⊢
  linear_combination (norm := (field_simp [hsin]; ring)) -(↑(Real.sin θ) : ℂ)^2 * h
lemma jetMul0 (c f : ℝ → ℂ) (x : ℝ) (k : ℕ)
    (hc : ContDiffAt ℝ k c x) (hf : ContDiffAt ℝ k f x)
    (hz : ∀ j ≤ k, iteratedDeriv j f x = 0) :
    iteratedDeriv k (c * f) x = 0 := by
  rw [iteratedDeriv_mul hc hf]
  apply Finset.sum_eq_zero
  intro j _
  rw [hz _ (Nat.sub_le _ _), mul_zero]

lemma jetMul1 (b f : ℝ → ℂ) (x : ℝ) (k : ℕ)
    (hb : ContDiffAt ℝ k b x) (hf : ContDiffAt ℝ k (deriv f) x)
    (hz : ∀ j ≤ k, iteratedDeriv j f x = 0) :
    iteratedDeriv k (b * deriv f) x = b x * iteratedDeriv (k+1) f x := by
  rw [iteratedDeriv_mul hb hf, Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero, ← iteratedDeriv_succ']
  · intro i hi hi0
    rw [← iteratedDeriv_succ', hz _ (by have := Finset.mem_range.mp hi; omega), mul_zero]
  · simp

lemma jetMul2 (a f : ℝ → ℂ) (x : ℝ) (k : ℕ)
    (ha : ContDiffAt ℝ k a x) (hf : ContDiffAt ℝ k (deriv (deriv f)) x)
    (ha0 : a x = 0) (hz : ∀ j ≤ k, iteratedDeriv j f x = 0) :
    iteratedDeriv k (a * deriv (deriv f)) x = (k : ℂ) * deriv a x * iteratedDeriv (k+1) f x := by
  cases k with
  | zero => simp [iteratedDeriv_zero, ha0]
  | succ k =>
    rw [iteratedDeriv_mul ha hf, Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right, ← iteratedDeriv_succ', iteratedDeriv_one]
    · intro i hi hi1
      by_cases hi0 : i = 0
      · simp [hi0, iteratedDeriv_zero, ha0]
      · rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
          hz _ (by have := Finset.mem_range.mp hi; omega), mul_zero]
    · simp

lemma flat_aux (f a b c : ℝ → ℂ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (hc : ContDiff ℝ ⊤ c)
    (hode : ∀ᶠ θ in nhds x, a θ * deriv (deriv f) θ + b θ * deriv f θ + c θ * f θ = 0)
    (ha0 : a x = 0) (hcoef : ∀ k : ℕ, (k : ℂ) * deriv a x + b x ≠ 0)
    (hf0 : f x = 0) : ∀ k : ℕ, iteratedDeriv k f x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [iteratedDeriv_zero] using hf0
    | succ k =>
      have hz : ∀ j ≤ k, iteratedDeriv j f x = 0 := fun j hj => ih j (by omega)
      have hdf : ContDiff ℝ ⊤ (deriv f) := ContDiff.deriv' (n := ⊤) hf
      have hddf : ContDiff ℝ ⊤ (deriv (deriv f)) := ContDiff.deriv' (n := ⊤) hdf
      have hk (g : ℝ → ℂ) (h : ContDiff ℝ ⊤ g) : ContDiffAt ℝ k g x :=
        (h.of_le le_top).contDiffAt
      have he : (a * deriv (deriv f) + b * deriv f + c * f) =ᶠ[nhds x] (0 : ℝ → ℂ) := hode
      have h := he.iteratedDeriv_eq k
      rw [iteratedDeriv_const_zero,
        iteratedDeriv_add (f := a * deriv (deriv f) + b * deriv f) (g := c * f)
          (hk _ ((ha.mul hddf).add (hb.mul hdf))) (hk _ (hc.mul hf)),
        iteratedDeriv_add (f := a * deriv (deriv f)) (g := b * deriv f)
          (hk _ (ha.mul hddf)) (hk _ (hb.mul hdf)),
        jetMul2 a f x k (hk _ ha) (hk _ hddf) ha0 hz,
        jetMul1 b f x k (hk _ hb) (hk _ hdf) hz,
        jetMul0 c f x k (hk _ hc) (hk _ hf) hz, add_zero, ← add_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hcoef k)

lemma flat_Ff (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi)
    (hJ : (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwJ s Θ L m).mulVec v = χ • v)
    (hsum : Ff s m L v Θ = 0) : ∀ k : ℕ, iteratedDeriv k (Ff s m L v) Θ = 0 := by
  let a : ℝ → ℂ := fun θ => (AA Θ θ : ℂ)
  let b : ℝ → ℂ := fun θ => (BB Θ θ : ℂ)
  have har : ContDiff ℝ ⊤ (AA Θ) := by unfold AA; fun_prop
  have ha : ContDiff ℝ ⊤ a := Complex.ofRealCLM.contDiff.comp har
  have hb : ContDiff ℝ ⊤ b := by
    have hbr : ContDiff ℝ ⊤ (BB Θ) := by unfold BB; fun_prop
    exact Complex.ofRealCLM.contDiff.comp hbr
  have hc : ContDiff ℝ ⊤ (CC s m L Θ χ) := by
    let c : ℝ → ℝ := fun θ => (Real.cos Θ - Real.cos θ) *
      ((m : ℝ)^2 + (s : ℝ)^2 + 2 * (s : ℝ) * (m : ℝ) * Real.cos θ) +
      (L : ℝ) * (L + 2) * Real.cos θ * Real.sin θ^2
    have hcr : ContDiff ℝ ⊤ c := by unfold c; fun_prop
    have hsr : ContDiff ℝ ⊤ (fun θ => Real.sin θ^2) := by fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp hcr).neg).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hsr))
  have hd : deriv a Θ = (↑(Real.sin Θ) : ℂ)^3 := by
    rw [deriv_ofReal _ _ (har.differentiable (by simp)).differentiableAt]
    have h : HasDerivAt (AA Θ) (Real.sin Θ ^ 3) Θ := by
      unfold AA
      convert (((Real.hasDerivAt_cos Θ).const_sub (Real.cos Θ)).mul
        ((Real.hasDerivAt_sin Θ).pow 2)) using 1
      simp [pow_succ, mul_comm]
    rw [h.deriv, Complex.ofReal_pow]
  apply flat_aux _ a b _ Θ (contdiff_Ff s m L v) ha hb hc _ _ _ hsum
  · filter_upwards [Ioo_mem_nhds hΘ0 hΘπ] with θ hθ
    exact ode_eq s Θ L m χ v hΘ0 hΘπ hJ θ hθ.1 hθ.2
  · simp [a, AA]
  · intro k
    have hbval : b Θ = (↑(Real.sin Θ) : ℂ)^3 := by simp [b, BB, Complex.ofReal_pow]
    rw [hd, hbval, ← add_one_mul]
    apply mul_ne_zero
    · exact_mod_cast (Nat.succ_ne_zero k)
    · exact pow_ne_zero _ (by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘπ).ne')
lemma iter_sub1 (z₀ : ℝ) : ∀ k : ℕ,
    iteratedDeriv k (fun z : ℝ => z - z₀) z₀ = if k = 0 then (0:ℝ) else if k = 1 then 1 else 0 := by
  intro k
  cases k with
  | zero => simp [iteratedDeriv_zero]
  | succ k =>
    cases k with
    | zero => simp [iteratedDeriv_succ', iteratedDeriv_zero]
    | succ k =>
      have h1 : iteratedDeriv (k + 2) (fun z : ℝ => z - z₀) z₀
          = iteratedDeriv (k + 1) (deriv (fun z : ℝ => z - z₀)) z₀ := by
        have := congrFun (iteratedDeriv_succ' (n := k + 1) (f := fun z : ℝ => z - z₀)) z₀
        simpa using this
      rw [h1]
      have hd : deriv (fun z : ℝ => z - z₀) = fun _ => (1:ℝ) := by
        funext z
        simp
      rw [hd, iteratedDeriv_const]
      simp

lemma iter_pow_shift (z₀ : ℝ) (r : ℕ) : ∀ k : ℕ,
    iteratedDeriv k (fun z : ℝ => (z - z₀) ^ r) z₀ = if k = r then ((r.factorial : ℕ) : ℝ) else 0 := by
  induction r with
  | zero =>
    intro k
    have h : (fun z : ℝ => (z - z₀) ^ 0) = fun _ => (1:ℝ) := by
      funext z
      simp
    rw [h, iteratedDeriv_const]
    by_cases hk : k = 0 <;> simp [hk]
  | succ r ih =>
    intro k
    have hpow : (fun z : ℝ => (z - z₀) ^ (r + 1)) = fun z => (z - z₀) * (z - z₀) ^ r := by
      funext z
      rw [pow_succ]
      ring
    rw [hpow]
    have hcd1 : ContDiffAt ℝ k (fun z : ℝ => z - z₀) z₀ :=
      (contDiff_id.sub contDiff_const).contDiffAt
    have hcd2 : ContDiffAt ℝ k (fun z : ℝ => (z - z₀) ^ r) z₀ :=
      ((contDiff_id.sub contDiff_const).pow r).contDiffAt
    have hprod : (fun z : ℝ => (z - z₀) * (z - z₀) ^ r)
        = (fun z : ℝ => z - z₀) * fun z => (z - z₀) ^ r := rfl
    rw [hprod, iteratedDeriv_mul hcd1 hcd2]
    have hterm : ∀ i ∈ Finset.range (k + 1), i ≠ 1 →
        (k.choose i : ℝ) * iteratedDeriv i (fun z : ℝ => z - z₀) z₀
            * iteratedDeriv (k - i) (fun z : ℝ => (z - z₀) ^ r) z₀ = 0 := by
      intro i hi hi1
      rw [iter_sub1 z₀ i]
      by_cases h0 : i = 0
      · simp [h0]
      · have h1 : ¬ (i = 1) := hi1
        rw [if_neg h0, if_neg h1]
        simp
    rw [Finset.sum_eq_single 1]
    · rw [iter_sub1 z₀ 1, ih (k - 1)]
      by_cases hk : k = r + 1
      · subst hk
        have hk1 : (r + 1 - 1 : ℕ) = r := by omega
        rw [hk1, if_pos rfl, if_pos rfl]
        rw [Nat.choose_one_right]
        push_cast
        simp [Nat.factorial_succ]
      · by_cases hkr : k - 1 = r
        · by_cases hk0 : k = 0
          · subst hk0
            simp at hkr
            subst hkr
            rw [Nat.choose_eq_zero_of_lt (by norm_num : (0:ℕ) < 1)]
            simp
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hkeq : k = r + 1 := by
              rw [← hkr]
              exact (Nat.sub_add_cancel hk1).symm
            exact absurd hkeq hk
        · rw [if_neg hkr, if_neg hk]
          simp
    · intro b hb
      exact hterm b hb
    · intro hb
      have hk : k = 0 := by
        have h1 : 1 < k + 1 → False := by
          intro hh
          exact hb (Finset.mem_range.mpr hh)
        have h2 : k + 1 ≤ 1 := Nat.not_lt.mp h1
        omega
      subst hk
      simp

lemma iter_pow_shift_c (z₀ : ℝ) (r : ℕ) : ∀ k : ℕ,
    iteratedDeriv k (fun z : ℝ => ((z - z₀) ^ r : ℂ)) z₀ = if k = r then ((r.factorial : ℕ) : ℂ) else 0 := by
  intro k
  have h : (fun z : ℝ => ((z - z₀) ^ r : ℂ)) = fun z => ((z - z₀) ^ r : ℝ) • (1 : ℂ) := by
    funext z
    simp
  rw [h, iteratedDeriv_smul_const (n := k) (v := (1:ℂ)) (f := fun z => (z - z₀) ^ r)]
  · rw [iter_pow_shift z₀ r k]
    by_cases hk : k = r
    · simp [hk]
    · simp [hk]
  · exact ((contDiff_id.sub contDiff_const).pow r).contDiffAt

-- flatness at the edge
-- orthonormality of the spin modes on (0, pi) and its consequence

lemma spin_cont (s : ℕ) (m : ℤ) (n : ℕ) : Continuous (fun θ : ℝ => SphereLib.Slepian.spinFun s m n θ) :=
  (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_smooth s m n).continuous

lemma ofReal_interval (h : ℝ → ℝ) (a b : ℝ) (hh : IntervalIntegrable h MeasureTheory.volume a b) :
    (∫ θ in a..b, Complex.ofReal (h θ)) = Complex.ofReal (∫ θ in a..b, h θ) := by
  have key := Complex.ofRealCLM.intervalIntegral_comp_comm (𝕜 := ℝ) (f := h) hh
  simp only [Complex.ofRealCLM_apply] at key
  exact key

lemma spin_orth (s : ℕ) (m : ℤ) (L : ℕ) (i k : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    (∫ θ in (0:ℝ)..Real.pi,
      SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ *
        (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ * Real.sin θ))
      = if i = k then 1 else 0 := by
  have hst : ∀ j : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      m.natAbs ≤ SphereLib.Slepian.spinStart s m + j.val ∧
      s ≤ SphereLib.Slepian.spinStart s m + j.val := by
    intro j
    have h1 : m.natAbs ≤ SphereLib.Slepian.spinStart s m := by
      unfold SphereLib.Slepian.spinStart
      exact Nat.le_max_left _ _
    have h2 : s ≤ SphereLib.Slepian.spinStart s m := by
      unfold SphereLib.Slepian.spinStart
      exact Nat.le_max_right _ _
    exact ⟨Nat.le_add_right_of_le h1, Nat.le_add_right_of_le h2⟩
  have hval : ∀ (n : ℕ) (θ : ℝ), SphereLib.Slepian.spinFun s m n θ
      = Real.sqrt ((2 * (n : ℝ) + 1) / 2) * SphereLib.Wigner.smallD n m (-(s : ℤ)) θ :=
    fun n θ => SphereLib.Internal.Service.lean_service.COMMUTE_whole.cw_val s m n θ
  have hre : (fun θ : ℝ =>
        SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ *
          (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ * Real.sin θ))
      = (fun θ : ℝ =>
        (Real.sqrt ((2 * ((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) + 1) / 2) *
         Real.sqrt ((2 * ((SphereLib.Slepian.spinStart s m + k.val : ℕ) : ℝ) + 1) / 2)) *
          (SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + i.val) m (-(s : ℤ)) θ *
            (SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + k.val) m (-(s : ℤ)) θ *
              Real.sin θ))) := by
    funext θ
    rw [hval, hval]
    ring
  rw [hre, intervalIntegral.integral_const_mul]
  have hg : (fun θ : ℝ =>
        SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + i.val) m (-(s : ℤ)) θ *
          (SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + k.val) m (-(s : ℤ)) θ *
            Real.sin θ))
      = (fun θ : ℝ =>
        SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + i.val) m (-(s : ℤ)) θ *
          SphereLib.Wigner.smallD (SphereLib.Slepian.spinStart s m + k.val) m (-(s : ℤ)) θ *
            Real.sin θ) := by
    funext θ
    ring
  have hsd : ∀ (j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)),
      |(-(s : ℤ))| ≤ ((SphereLib.Slepian.spinStart s m + j.val : ℕ) : ℤ) := by
    intro j
    rw [show |(-(s : ℤ))| = (s : ℤ) by simp]
    exact_mod_cast (hst j).2
  have hmi : ∀ (j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)),
      |m| ≤ ((SphereLib.Slepian.spinStart s m + j.val : ℕ) : ℤ) := by
    intro j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (hst j).1
  rw [hg, SphereLib.Wigner.smallD_integral_orthogonal
      (SphereLib.Slepian.spinStart s m + i.val) (SphereLib.Slepian.spinStart s m + k.val)
      m (-(s : ℤ)) (hmi i) (hsd i) (hmi k) (hsd k)]
  by_cases hk : i = k
  · subst hk
    rw [if_pos rfl, if_pos rfl]
    have hne : (2 * ((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hs : (0:ℝ) ≤ (2 * ((SphereLib.Slepian.spinStart s m + i.val : ℕ) : ℝ) + 1) / 2 := by positivity
    rw [Real.mul_self_sqrt hs]
    field_simp [hne]
  · have hnn : ¬(SphereLib.Slepian.spinStart s m + i.val = SphereLib.Slepian.spinStart s m + k.val) :=
      fun h => hk (Fin.val_inj.mp (Nat.add_left_cancel h))
    rw [if_neg hnn, if_neg hk, mul_zero]
-- Ff vanishes identically only when all coefficients vanish

lemma orth_exp (s : ℕ) (L : ℕ) (m : ℤ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (k : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    (∫ θ in (0:ℝ)..Real.pi, Ff s m L v θ *
      (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
          Real.sin θ : ℝ) : ℂ))) = v k := by
  have hexp : ∀ θ : ℝ, Ff s m L v θ *
      (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
          Real.sin θ : ℝ) : ℂ))
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        v i * (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ *
          (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
            Real.sin θ : ℝ) : ℝ)) : ℂ) := by
    intro θ
    simp only [Ff, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, ← Complex.ofReal_mul]
  have hcont : ∀ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
      Continuous (fun θ : ℝ => (SphereLib.Slepian.spinFun s m
        (SphereLib.Slepian.spinStart s m + i.val) θ *
          (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
            Real.sin θ : ℝ) : ℝ)) := by
    intro i
    exact (spin_cont s m _).mul ((spin_cont s m _).mul Real.continuous_sin)
  have h1 : (∫ θ in (0:ℝ)..Real.pi, Ff s m L v θ *
      (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
          Real.sin θ : ℝ) : ℂ)))
      = ∫ θ in (0:ℝ)..Real.pi,
        ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ *
            (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
              Real.sin θ : ℝ) : ℝ)) : ℂ) :=
    intervalIntegral.integral_congr (fun θ _ => hexp θ)
  have h2 : (∫ θ in (0:ℝ)..Real.pi,
        ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) θ *
            (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
              Real.sin θ : ℝ) : ℝ)) : ℂ))
      = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
        (∫ θ in (0:ℝ)..Real.pi, v i * (((SphereLib.Slepian.spinFun s m
          (SphereLib.Slepian.spinStart s m + i.val) θ *
            (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
              Real.sin θ : ℝ) : ℝ)) : ℂ)) :=
    intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp (hcont i))).intervalIntegrable _ _)
  rw [h1, h2]
  rw [Finset.sum_eq_single k]
  · rw [intervalIntegral.integral_const_mul,
      ofReal_interval _ 0 Real.pi ((hcont k).intervalIntegrable 0 Real.pi),
      spin_orth s m L k k, if_pos rfl]
    simp
  · intro i _ hk
    rw [intervalIntegral.integral_const_mul,
      ofReal_interval _ 0 Real.pi ((hcont i).intervalIntegrable 0 Real.pi),
      spin_orth s m L i k, if_neg hk, Complex.ofReal_zero, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma orth_zero (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (h : ∀ θ : ℝ, Ff s m L v θ = 0) : v = 0 := by
  funext k
  have h0 : (∫ θ in (0:ℝ)..Real.pi, Ff s m L v θ *
      (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
          Real.sin θ : ℝ) : ℂ))) = 0 := by
    have h2 : (fun θ : ℝ => Ff s m L v θ *
        (((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + k.val) θ *
            Real.sin θ : ℝ) : ℂ))) = fun _ => (0 : ℂ) := by
      funext θ
      rw [h θ, zero_mul]
    rw [h2, intervalIntegral.integral_zero]
  exact (orth_exp s L m v k).symm.trans h0
lemma frob_core (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ)
    (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
    (hΘ0 : 0 < Θ) (hΘπ : Θ < Real.pi) (hv : v ≠ 0)
    (hJ : (SphereLib.Internal.Service.lean_service.COMMUTE_whole.cwJ s Θ L m).mulVec v = χ • v)
    (hsum : Ff s m L v Θ = 0) : False := by
  have han : AnalyticAt ℝ (Ff s m L v) Θ := analytic_Ff s m L v Θ
  have hflat : ∀ k : ℕ, iteratedDeriv k (Ff s m L v) Θ = 0 := flat_Ff s Θ L m χ v hΘ0 hΘπ hJ hsum
  by_cases hz : ∀ᶠ z in nhds Θ, Ff s m L v z = 0
  · have heq : Set.EqOn (Ff s m L v) 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun x _ => analytic_Ff s m L v x) isPreconnected_univ (Set.mem_univ Θ) hz
    have hall : ∀ θ : ℝ, Ff s m L v θ = 0 := fun θ => heq (Set.mem_univ θ)
    exact hv (orth_zero s Θ L m v hall)
  · obtain ⟨n, g, hga, hg0, hgev⟩ :=
      (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff han).mpr hz
    have hgeq : iteratedDeriv n (Ff s m L v) Θ
        = iteratedDeriv n (fun z => (z - Θ) ^ n • g z) Θ :=
      Filter.EventuallyEq.iteratedDeriv_eq n hgev
    have hcalc : iteratedDeriv n (fun z => (z - Θ) ^ n • g z) Θ
        = ((n.factorial : ℕ) : ℂ) * g Θ := by
      have hsm : (fun z : ℝ => (z - Θ) ^ n • g z) = fun z => (((z - Θ) ^ n : ℝ) : ℂ) * g z := by
        funext z
        have h1 : ((z - Θ) ^ n : ℝ) • (g z : ℂ) = (((z - Θ) ^ n : ℝ) : ℂ) * g z :=
          Algebra.smul_def (((z - Θ) ^ n : ℝ)) (g z)
        exact h1
      rw [hsm]
      have hprod : (fun z : ℝ => (((z - Θ) ^ n : ℝ) : ℂ) * g z)
          = (fun z : ℝ => ((z - Θ) ^ n : ℂ)) * g := by
        funext z
        simp only [Pi.mul_apply]
        rw [Complex.ofReal_pow, Complex.ofReal_sub]
      rw [hprod]
      have hcd1 : ContDiffAt ℝ n (fun z : ℝ => ((z - Θ) ^ n : ℂ)) Θ := by
        have h : (fun z : ℝ => ((z - Θ) ^ n : ℂ)) = fun z => ((z - Θ) ^ n : ℝ) • (1 : ℂ) := by
          funext z
          simp
        rw [h]
        exact (((contDiff_id.sub contDiff_const).pow n).smul_const (1 : ℂ)).contDiffAt
      have hcd2 : ContDiffAt ℝ n g Θ := hga.contDiffAt
      rw [iteratedDeriv_mul hcd1 hcd2]
      rw [Finset.sum_eq_single n]
      · rw [iter_pow_shift_c Θ n n, if_pos rfl]
        simp
      · intro b hb hbn
        rw [iter_pow_shift_c Θ n b, if_neg hbn]
        simp
      · intro hn
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) hn
    have h0 : ((n.factorial : ℕ) : ℂ) * g Θ = 0 := by
      rw [← hcalc, ← hgeq, hflat n]
    have hne : ((n.factorial : ℕ) : ℂ) * g Θ ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (Nat.factorial_ne_zero n)
      · exact hg0
    exact (hne h0).elim
theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ),
  0 < Θ → Θ < Real.pi → v ≠ 0 →
  let b := Real.cos Θ
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  let J : Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
    fun i j =>
      let n := SphereLib.Slepian.spinStart s m + i.val
      let k := SphereLib.Slepian.spinStart s m + j.val
      ((if k = n then diag n else if k = n + 1 then off n else if n = k + 1 then off k else 0 : ℝ) : ℂ)
  J.mulVec v = χ • v →
  (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ)) ≠ 0 := by
  intro s Θ L m χ v hΘ0 hΘπ hv b α diag off J hJ hsum
  exact frob_core s Θ L m χ v hΘ0 hΘπ hv hJ hsum


end SphereLib.Internal.Service.lean_service.FROB_whole
