import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.WignerSmallDLadderDerivative

/-! leaf P217B_whole of blueprint P217B -/

namespace SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity

abbrev p217W := SphereLib.Wigner.Internal.Recursion.Proof.sAf
noncomputable abbrev p217Mon := SphereLib.Wigner.Internal.Recursion.Proof.sMonJf
noncomputable abbrev p217K := SphereLib.Wigner.Internal.Recursion.Proof.KDf
noncomputable abbrev p217D := SphereLib.Wigner.smallD
noncomputable abbrev p217A := SphereLib.Wigner.smallDAlpha

noncomputable def p217Term (n : ℕ) (a b t : ℤ) (θ : ℝ) : ℝ :=
  p217W a b n t * p217Mon a b θ n t

noncomputable def p217Coef (n : ℕ) (a b : ℤ) (t : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + (b : ℝ) - (a : ℝ) - 2 * (t : ℝ)) - (a : ℝ) * (b : ℝ)

theorem p217TermDeriv (n t : ℕ) (a b : ℤ) (θ : ℝ) :
    (n : ℝ) * Real.sin θ * deriv (p217Term n a b t) θ =
      ((n : ℝ)^2 * Real.cos θ - (a : ℝ) * (b : ℝ) - p217Coef n a b t) *
        p217Term n a b t θ := by
  by_cases hz : p217W a b n (t : ℤ) = 0
  · have he : p217Term n a b t = fun _ => 0 := by
      funext x
      simp [p217Term, hz]
    rw [he]
    simp
  have hE : 0 ≤ 2 * (n : ℤ) + b - a - 2 * (t : ℤ) := by
    apply le_of_not_gt
    intro h
    apply hz
    apply SphereLib.Wigner.Internal.Recursion.Proof.sAf_zero_of
    omega
  have hF : 0 ≤ a - b + 2 * (t : ℤ) := by
    apply le_of_not_gt
    intro h
    apply hz
    apply SphereLib.Wigner.Internal.Recursion.Proof.sAf_zero_of
    omega
  let E := (2 * (n : ℤ) + b - a - 2 * (t : ℤ)).toNat
  let F := (a - b + 2 * (t : ℤ)).toNat
  have hE' : (E : ℝ) = 2 * (n : ℝ) + (b : ℝ) - (a : ℝ) - 2 * (t : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hE)
    push_cast at h
    exact h
  have hF' : (F : ℝ) = (a : ℝ) - (b : ℝ) + 2 * (t : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hF)
    push_cast at h
    exact h
  let f := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape E F
  have hd := ((SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape_hasDeriv E F θ).const_mul
    (p217W a b n t)).deriv
  have hs := SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_sin_mul_deriv_shape E F θ
  rw [SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape_deriv_eq] at hs
  change (n : ℝ) * Real.sin θ * deriv (fun x => p217W a b n t * f x) θ = _
  rw [hd]
  have hcos : Real.cos θ = Real.cos (θ/2)^2 - Real.sin (θ/2)^2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]
  simp only [p217Coef, p217Term, mul_assoc, mul_left_comm (Real.sin θ)]
  -- Extract the half-angle formula for the derivative before simplifying its powers.
  change (n : ℝ) * (p217W a b n t * (Real.sin θ *
    SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_h1 E F θ)) = _
  rw [hs, hE', hF']
  change _ = _ * (p217W a b n t * f θ)
  simp only [f, SphereLib.Wigner.Internal.IntegralOrthogonality.Ode.wo_shape, pow_add]
  have hunit := Real.sin_sq_add_cos_sq (θ/2)
  linear_combination (norm := ring) -(n : ℝ) *
    ((n : ℝ) + (b : ℝ) - (a : ℝ) - 2 * (t : ℝ)) * p217W a b n t *
    Real.cos (θ/2)^E * Real.sin (θ/2)^F * hunit

noncomputable def p217C (j : ℕ) (a b : ℤ) (θ : ℝ) (u : ℕ) : ℝ :=
  p217W a b j u * p217Mon a b θ (j+1) u

noncomputable def p217S (j : ℕ) (a b : ℤ) (θ : ℝ) (u : ℕ) : ℝ :=
  p217W a b j ((u : ℤ) - 1) * p217Mon a b θ (j+1) u

theorem p217StepCoef (j u : ℕ) (a b : ℤ) (θ : ℝ) :
    p217C j a b θ u + p217S j a b θ u =
      p217Coef (j+1) a b u * p217Term (j+1) a b u θ := by
  have hsign := SphereLib.Wigner.Internal.Recursion.Proof.sgn_pow_pred (a - b + (u : ℤ))
  have e : a - b + ((u : ℤ) - 1) = a - b + (u : ℤ) - 1 := by ring
  simp only [p217C, p217S, p217Term, p217Coef, SphereLib.Wigner.Internal.Recursion.Proof.sAf]
  rw [e, hsign, SphereLib.Wigner.Internal.Recursion.Proof.wA_rec1 a b j u,
    SphereLib.Wigner.Internal.Recursion.Proof.wA_rec2 a b j u]
  obtain ⟨hA, hB, hG, hD⟩ := SphereLib.Wigner.Internal.Recursion.Proof.cast_bridge a b j u
  rw [hA, hB, hG, hD, Nat.cast_add, Nat.cast_one]
  ring

theorem p217LowerSum (j : ℕ) (a b : ℤ) (θ : ℝ) :
    (Finset.sum (Finset.range (2*j+1)) (fun t => p217Term j a b t θ)) =
      Finset.sum (Finset.range (2*(j+1)+1))
        (fun t => p217Coef (j+1) a b t * p217Term (j+1) a b t θ) := by
  have ht : ∀ t : ℤ, (2*j+1 : ℕ) ≤ t → p217W a b j t = 0 := by
    intro t h
    apply SphereLib.Wigner.Internal.Recursion.Proof.sAf_zero_of
    by_contra! hbad
    omega
  have hC : (Finset.sum (Finset.range (2*j+1)) (p217C j a b θ)) =
      Finset.sum (Finset.range (2*(j+1)+1)) (p217C j a b θ) := by
    apply SphereLib.Wigner.Internal.Recursion.Proof.sum_pad (by omega)
    intro t ht' _
    rw [p217C, ht (t : ℤ) (by exact_mod_cast ht'), zero_mul]
  have hS : (Finset.sum (Finset.range (2*j+1)) (fun t => p217S j a b θ (t+1))) =
      Finset.sum (Finset.range (2*(j+1)+1)) (p217S j a b θ) := by
    have hz : p217W a b j ((0 : ℤ) - 1) = 0 :=
      SphereLib.Wigner.Internal.Recursion.Proof.sAf_zero_of (Or.inr (Or.inl (by omega)))
    have hf0 : p217S j a b θ 0 = 0 := by simp only [p217S, Nat.cast_zero, hz, zero_mul]
    rw [SphereLib.Wigner.Internal.Recursion.Proof.sum_shift1 (p217S j a b θ) hf0]
    apply SphereLib.Wigner.Internal.Recursion.Proof.sum_pad (by omega)
    intro t ht' _
    rw [p217S, ht ((t : ℤ) - 1) (by omega), zero_mul]
  calc
    _ = Finset.sum (Finset.range (2*j+1)) (fun t => p217C j a b θ t + p217S j a b θ (t+1)) := by
      apply Finset.sum_congr rfl
      intro t _
      have hc := SphereLib.Wigner.Internal.Recursion.Proof.shift_lemma a b θ j j 1 0 t (by omega)
      have hs := SphereLib.Wigner.Internal.Recursion.Proof.shift_lemma a b θ j j 0 1 t (by omega)
      have he : (((t+1 : ℕ) : ℤ) - 1) = (t : ℤ) := by omega
      simp only [p217C, p217S, he]
      simp only [Nat.mul_one, Nat.mul_zero, pow_zero, mul_one, one_mul, Nat.add_zero,
        SphereLib.Wigner.Internal.Recursion.Proof.sMonf] at hc hs
      rw [← hc, ← hs, ← mul_add, add_comm, Real.sin_sq_add_cos_sq, mul_one]
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, hC, hS, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => p217StepCoef j t a b θ)

theorem p217AbsCast (a : ℤ) (n : ℕ) (h : |a| ≤ (n : ℤ)) : |(a : ℝ)| ≤ (n : ℝ) := by
  exact_mod_cast h

theorem p217PrefScaled (j : ℕ) (a b : ℤ) (ha : |a| ≤ (j : ℤ)) (hb : |b| ≤ (j : ℤ)) :
    ((j+1 : ℕ) : ℝ) * p217A (j+1) a b * p217K a b j = p217K a b (j+1) := by
  have ha' : |a| ≤ ((j+1 : ℕ) : ℤ) := by omega
  have hb' : |b| ≤ ((j+1 : ℕ) : ℤ) := by omega
  have hpos : (((j+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hsqa := SphereLib.Wigner.Internal.Recursion.Proof.sq_diff_nonneg (p217AbsCast a (j+1) ha')
  have hsqb := SphereLib.Wigner.Internal.Recursion.Proof.sq_diff_nonneg (p217AbsCast b (j+1) hb')
  unfold p217A SphereLib.Wigner.smallDAlpha
  rw [mul_comm (((j+1 : ℕ) : ℝ)), div_mul_cancel₀ _ hpos]
  unfold p217K
  rw [SphereLib.Wigner.Internal.Recursion.Proof.KDf_eq a b j ha hb,
    SphereLib.Wigner.Internal.Recursion.Proof.KDf_eq a b (j+1) ha' hb', ← Real.sqrt_mul (mul_nonneg hsqa hsqb),
    SphereLib.Wigner.Internal.Recursion.Proof.NFf_succ a b j ha hb]
  congr 1
  push_cast
  ring

theorem p217Pred (n : ℕ) (a b : ℤ) (θ : ℝ)
    (hn : 1 ≤ n) (ha : |a| ≤ (n : ℤ)) (hb : |b| ≤ (n : ℤ)) :
    (n : ℝ) * Real.sin θ * deriv (p217D n a b) θ =
      ((n : ℝ)^2 * Real.cos θ - (a : ℝ) * (b : ℝ)) * p217D n a b θ -
        (n : ℝ) * p217A n a b * p217D (n-1) a b θ := by
  let N := Finset.range (2*n+1)
  let f : ℕ → ℝ → ℝ := fun t => p217Term n a b t
  let v : ℕ → ℝ := fun t => p217Coef n a b t * f t θ
  have hD (k : ℕ) (x : ℝ) :
      p217D k a b x = p217K a b k * Finset.sum (Finset.range (2*k+1)) (fun t : ℕ => p217Term k a b t x) :=
    SphereLib.Wigner.Internal.Recursion.Proof.smallD_eq_sum k a b x
  have hdiff (t : ℕ) : DifferentiableAt ℝ (f t) θ := by
    unfold f p217Term p217Mon SphereLib.Wigner.Internal.Recursion.Proof.sMonJf
    fun_prop
  have hder : deriv (p217D n a b) θ = p217K a b n * Finset.sum N (fun t => deriv (f t) θ) := by
    have he : p217D n a b = fun x => p217K a b n * Finset.sum N (fun t => f t x) := funext (hD n)
    rw [he]
    exact ((HasDerivAt.fun_sum (u := N) (fun t _ => (hdiff t).hasDerivAt)).const_mul (p217K a b n)).deriv
  have hscaled : (n : ℝ) * p217A n a b * p217D (n-1) a b θ =
      p217K a b n * Finset.sum N v := by
    let j := n-1
    have ej : j + 1 = n := Nat.sub_add_cancel hn
    have hsum : Finset.sum (Finset.range (2*j+1)) (fun t : ℕ => p217Term j a b t θ) =
        Finset.sum N v := by
      simpa only [ej] using p217LowerSum j a b θ
    by_cases hprev : |a| ≤ (j : ℤ) ∧ |b| ≤ (j : ℤ)
    · change (n : ℝ) * p217A n a b * p217D j a b θ = _
      rw [hD j θ, ← mul_assoc, ← ej, p217PrefScaled j a b hprev.1 hprev.2, hsum]
    · have hzero : Finset.sum (Finset.range (2*j+1)) (fun t : ℕ => p217Term j a b t θ) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        have hz : p217W a b j (t : ℤ) = 0 := by
          apply SphereLib.Wigner.Internal.Recursion.Proof.sAf_zero_of
          by_contra! h
          apply hprev
          exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
        simp [p217Term, hz]
      change (n : ℝ) * p217A n a b * p217D j a b θ = _
      rw [hD j θ, ← hsum, hzero]
      ring
  rw [hder, hD n θ, hscaled]
  change (n : ℝ) * Real.sin θ * (p217K a b n * Finset.sum N (fun t => deriv (f t) θ)) = _
  calc
    _ = p217K a b n * Finset.sum N (fun t => (n : ℝ) * Real.sin θ * deriv (f t) θ) := by
      rw [← Finset.mul_sum]; ring
    _ = p217K a b n * Finset.sum N
        (fun t => ((n : ℝ)^2 * Real.cos θ - (a : ℝ) * (b : ℝ)) * f t θ - v t) := by
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [show (n : ℝ) * Real.sin θ * deriv (f t) θ = _ from p217TermDeriv n t a b θ]
      dsimp only [v, f]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change _ = ((n : ℝ)^2 * Real.cos θ - (a : ℝ) * (b : ℝ)) *
        (p217K a b n * Finset.sum N (fun t => f t θ)) - p217K a b n * Finset.sum N v
      ring

theorem p217Combine (x c y d P M v : ℝ) (hx : 0 < x)
    (hp : x * v = (x^2*c-y) * d - x*M)
    (hr : P = (2*x+1)*(c-y/(x*(x+1))) * d - M) :
    v = x / (2*x+1) * P - y/(x*(x+1)) * d - (x+1)/(2*x+1) * M := by
  have h1 : x + 1 ≠ 0 := by positivity
  have h2 : 2*x+1 ≠ 0 := by positivity
  linear_combination (norm := (field_simp [hx.ne', h1, h2] <;> ring))
    (1/x) * hp - (x/(2*x+1)) * hr

noncomputable def p217Norm (x : ℝ) : ℝ := Real.sqrt ((2*x+1)/2)

theorem p217NormPair (x : ℝ) (hx : 1 ≤ x) :
    2 * p217Norm (x-1) * p217Norm x = Real.sqrt (4*x^2-1) := by
  have h1 : 0 ≤ (2*(x-1)+1)/2 := by linarith
  have h2 : 0 ≤ (2*x+1)/2 := by linarith
  unfold p217Norm
  rw [mul_assoc, ← Real.sqrt_mul h1, show (2 : ℝ) = Real.sqrt 4 by norm_num,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

theorem p217NormUp (x A : ℝ) (hx : 1 ≤ x) :
    (A / Real.sqrt (4*(x+1)^2-1)) * p217Norm (x+1) =
      p217Norm x * (A / (2*x+1)) := by
  have h := p217NormPair (x+1) (by linarith)
  rw [add_sub_cancel_right] at h
  rw [← h]
  have hn : p217Norm x ^ 2 = (2*x+1)/2 := Real.sq_sqrt (by linarith)
  have h0 : 0 < p217Norm x := Real.sqrt_pos.2 (by linarith)
  have h1 : 0 < p217Norm (x+1) := Real.sqrt_pos.2 (by linarith)
  have h2 : 2*x+1 ≠ 0 := by linarith
  field_simp [h0.ne', h1.ne', h2]
  linear_combination -2 * A * hn

theorem p217NormDown (x A : ℝ) (hx : 1 ≤ x) :
    (A / Real.sqrt (4*x^2-1)) * p217Norm (x-1) =
      p217Norm x * (A / (2*x+1)) := by
  rw [← p217NormPair x hx]
  have hn : p217Norm x ^ 2 = (2*x+1)/2 := Real.sq_sqrt (by linarith)
  have h0 : 0 < p217Norm x := Real.sqrt_pos.2 (by linarith)
  have h1 : 0 < p217Norm (x-1) := Real.sqrt_pos.2 (by linarith)
  have h2 : 2*x+1 ≠ 0 := by linarith
  field_simp [h0.ne', h1.ne', h2]
  linear_combination -2 * A * hn

theorem p217Alpha (q : ℕ) (m : ℤ) (s : ℕ) :
    Real.sqrt (((q : ℝ)^2 - (m : ℝ)^2) * ((q : ℝ)^2 - (s : ℝ)^2)) /
      ((q : ℝ) * Real.sqrt (4*(q : ℝ)^2-1)) =
        p217A q m (-(s : ℤ)) / Real.sqrt (4*(q : ℝ)^2-1) := by
  simp only [p217A, SphereLib.Wigner.smallDAlpha, Int.cast_neg, Int.cast_natCast, neg_sq, div_div]

theorem main : ∀ (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ), 1 ≤ n → SphereLib.Slepian.spinStart s m ≤ n → 0 < θ → θ < Real.pi →
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ =
    ((n : ℝ) * α (n + 1)) * SphereLib.Slepian.spinFun s m (n + 1) θ +
      ((m : ℝ) * (s : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) * SphereLib.Slepian.spinFun s m n θ -
      (((n : ℝ) + 1) * α n) * SphereLib.Slepian.spinFun s m (n - 1) θ := by
  intro s m n θ hn hstart hθ hπ
  have hs : s ≤ n := (max_le_iff.mp hstart).2
  have hm : m.natAbs ≤ n := (max_le_iff.mp hstart).1
  have hm' : |m| ≤ (n : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hm
  have hs' : |-(s : ℤ)| ≤ (n : ℤ) := by simpa using hs
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (0 : ℝ) < (n : ℝ) := by linarith
  let b := -(s : ℤ)
  let A := fun k => p217A k m b
  let D := fun k => p217D k m b θ
  have hp := p217Pred n m b θ hn hm' hs'
  have hr := SphereLib.Wigner.smallD_recursion n m b θ hn hm' hs'
  have h := p217Combine (n : ℝ) (Real.cos θ) ((m : ℝ) * (b : ℝ)) (D n)
    (A (n+1) * D (n+1)) (A n * D (n-1))
    (Real.sin θ * deriv (p217D n m b) θ) hn'
    (by simpa only [mul_assoc, A, D] using hp) (by exact hr)
  have hd : deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ =
      p217Norm (n : ℝ) * deriv (p217D n m b) θ := by
    have hder := SphereLib.Internal.Spin.WignerSmallDLadderDerivative.main n m b θ hθ hπ
    rw [hder.deriv]
    exact (hder.const_mul (p217Norm (n : ℝ))).deriv
  have ha1 := p217NormUp (n : ℝ) (A (n+1)) h1
  have ha0 := p217NormDown (n : ℝ) (A n) h1
  dsimp only
  rw [p217Alpha (n+1) m s, p217Alpha n m s, hd]
  change Real.sin θ * (p217Norm (n : ℝ) * deriv (p217D n m b) θ) =
    ((n : ℝ) * (A (n+1) / Real.sqrt (4*((n+1 : ℕ) : ℝ)^2-1))) *
        (p217Norm ((n+1 : ℕ) : ℝ) * D (n+1)) +
    ((m : ℝ) * (s : ℝ) / ((n : ℝ) * ((n : ℝ)+1))) * (p217Norm (n : ℝ) * D n) -
    (((n : ℝ)+1) * (A n / Real.sqrt (4*(n : ℝ)^2-1))) * (p217Norm ((n-1 : ℕ) : ℝ) * D (n-1))
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one]
  rw [show Real.sin θ * (p217Norm (n : ℝ) * deriv (p217D n m b) θ) =
    p217Norm (n : ℝ) * (Real.sin θ * deriv (p217D n m b) θ) by ring, h]
  have hbcast : (b : ℝ) = -(s : ℝ) := by simp [b]
  rw [hbcast]
  linear_combination -(n : ℝ) * D (n+1) * ha1 + ((n : ℝ)+1) * D (n-1) * ha0


end SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity
