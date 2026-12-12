import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.DirichletKernelIntegralApproximation
import SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws

/-! leaf P249_whole of blueprint P249 -/

namespace SphereLib.Internal.Interval.EdgeKernelOscillatorySum

lemma edgec_sum_cons {ι R : Type} [Fintype ι] [AddCommMonoid R] (k : ℕ)
    (f : (Fin (k + 1) → ι) → R) :
    (∑ w : Fin (k + 1) → ι, f w) = ∑ a : ι, ∑ w : Fin k → ι, f (Fin.cons a w) := by
  classical
  let E := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
  calc
    (∑ w : Fin (k + 1) → ι, f w) = ∑ v : ι × (Fin k → ι), f (E v) :=
      (Equiv.sum_comp E f).symm
    _ = ∑ a : ι, ∑ w : Fin k → ι, f (Fin.cons a w) := by
      rw [Fintype.sum_prod_type]
      rfl

lemma edgec_walk {ι R : Type} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (M : Matrix ι ι R) (k : ℕ) (a b : ι) :
    (M ^ (k + 1)) a b = ∑ w : Fin k → ι,
      ∏ j : Fin (k + 1), M (@Fin.cons k (fun _ => ι) a w j) (@Fin.snoc k (fun _ => ι) w b j) := by
  classical
  induction k generalizing a b with
  | zero =>
      change (M ^ 1) a b = ∑ w : Fin 0 → ι, ∏ j : Fin 1,
        M (@Fin.cons 0 (fun _ => ι) a w j) (@Fin.snoc 0 (fun _ => ι) w b j)
      rw [pow_one, Fintype.sum_unique, Fin.prod_univ_castSucc]
      have h : Fin.last 0 = (0 : Fin 1) := rfl
      simp only [Fintype.prod_empty, one_mul, h, Fin.cons_zero]
      rw [← h, Fin.snoc_last]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply, edgec_sum_cons]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [ih x b, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Fin.cons_snoc_eq_snoc_cons]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

lemma edgec_trace_cyclic {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (n : ℕ)
    (hn : 1 ≤ n) :
    Matrix.trace (M ^ n) = ∑ w : Fin n → ι, ∏ i : Fin n, M (w i) (w (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ k =>
      rw [Matrix.trace, edgec_sum_cons]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.diag_apply, edgec_walk]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Fin.snoc_eq_cons_rotate]

lemma edgec_hankel_mul (R₁ R₂ : ℕ) (k : ℤ → ℝ) (H : Matrix (Fin R₁) (Fin R₂) ℝ)
    (hH : ∀ u v, H u v = k ((u : ℤ) + (v : ℤ) + 1)) (i j : Fin R₁) :
    (H * H.transpose) i j
      = ∑ v : Fin R₂, k ((i : ℤ) + (v : ℤ) + 1) * k ((j : ℤ) + (v : ℤ) + 1) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hH]

theorem edgec_trace_hankel (R₁ R₂ n : ℕ) (k : ℤ → ℝ) (H : Matrix (Fin R₁) (Fin R₂) ℝ)
    (hH : ∀ u v, H u v = k ((u : ℤ) + (v : ℤ) + 1)) (hn : 1 ≤ n) :
    Matrix.trace ((H * H.transpose) ^ n) =
      ∑ w : Fin n → Fin R₁, ∏ i : Fin n, ∑ v : Fin R₂,
        k ((w i : ℤ) + (v : ℤ) + 1) * k ((w (finRotate n i) : ℤ) + (v : ℤ) + 1) := by
  classical
  rw [edgec_trace_cyclic (H * H.transpose) n hn]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact edgec_hankel_mul R₁ R₂ k H hH (w i) (w (finRotate n i))

theorem edgec_trace_hankel_word (R₁ R₂ n : ℕ) (k : ℤ → ℝ) (H : Matrix (Fin R₁) (Fin R₂) ℝ)
    (hH : ∀ u v, H u v = k ((u : ℤ) + (v : ℤ) + 1)) (hn : 1 ≤ n) :
    Matrix.trace ((H * H.transpose) ^ n) =
      ∑ w : Fin n → Fin R₁, ∑ v : Fin n → Fin R₂,
        ∏ i : Fin n,
          k ((w i : ℤ) + (v i : ℤ) + 1) * k ((w (finRotate n i) : ℤ) + (v i : ℤ) + 1) := by
  classical
  rw [edgec_trace_hankel R₁ R₂ n k H hH hn]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Fintype.prod_sum]

theorem edgec_trace_hankel_one (R₁ R₂ : ℕ) (k : ℤ → ℝ) (H : Matrix (Fin R₁) (Fin R₂) ℝ)
    (hH : ∀ u v, H u v = k ((u : ℤ) + (v : ℤ) + 1)) :
    Matrix.trace (H * H.transpose)
      = ∑ u : Fin R₁, ∑ v : Fin R₂, k ((u : ℤ) + (v : ℤ) + 1) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [edgec_hankel_mul R₁ R₂ k H hH u u]
  exact Finset.sum_congr rfl (fun v _ => (pow_two _).symm)
lemma ec_tel (f : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f (x + j) - f (x + j + 1))) = f x - f (x + N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring_nf

lemma ec_sq_summable (x : ℝ) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((x + j) ^ 2)⁻¹) ≤ 2 / x := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, (2 * ((x + j)⁻¹ - (x + j + 1)⁻¹)) := by
      apply Finset.sum_le_sum
      intro j _
      have h : (1 : ℝ) ≤ x + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
      generalize x + (j : ℝ) = y at h ⊢
      have hy : 0 < y := by linarith
      have hy' : 0 < y + 1 := by linarith
      field_simp
      nlinarith
    _ = 2 * (x⁻¹ - (x + N)⁻¹) := by rw [← Finset.mul_sum, ec_tel]
    _ ≤ 2 / x := by
      rw [div_eq_mul_inv]
      gcongr
      have : 0 ≤ (x + (N : ℝ))⁻¹ := by positivity
      linarith

lemma ec_harmonic_row (x : ℝ) (hx : 1 ≤ x) (N : ℕ) :
    0 ≤ (∑ j ∈ Finset.range N, ((x + j) ^ 2)⁻¹) - (x⁻¹ - (x + N)⁻¹) ∧
    (∑ j ∈ Finset.range N, ((x + j) ^ 2)⁻¹) - (x⁻¹ - (x + N)⁻¹) ≤ (x ^ 2)⁻¹ := by
  have h (y : ℝ) (hy : 1 ≤ y) :
      0 ≤ (y ^ 2)⁻¹ - (y⁻¹ - (y+1)⁻¹) ∧
      (y ^ 2)⁻¹ - (y⁻¹ - (y+1)⁻¹) ≤ (y ^ 2)⁻¹ - ((y+1) ^ 2)⁻¹ := by
    have h0 : 0 < y := by linarith
    have h1 : 0 < y + 1 := by linarith
    constructor <;> field_simp <;> nlinarith
  rw [← ec_tel (fun y => y⁻¹) x N, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun j _ => (h _ (by linarith [Nat.cast_nonneg (α := ℝ) j])).1
  · calc
      _ ≤ ∑ j ∈ Finset.range N, (((x+j)^2)⁻¹ - ((x+j+1)^2)⁻¹) :=
        Finset.sum_le_sum fun j _ => (h _ (by linarith [Nat.cast_nonneg (α := ℝ) j])).2
      _ = (x^2)⁻¹ - ((x+N)^2)⁻¹ := ec_tel (fun y => (y^2)⁻¹) x N
      _ ≤ _ := sub_le_self _ (by positivity)

lemma ec_abel (p f : ℝ → ℝ) (B : ℝ) (hp : ∀ y, |p y| ≤ B)
    (hf : ∀ y, 0 ≤ f y) (hm : ∀ y, 1 ≤ y → f (y+1) ≤ f y) (N : ℕ) :
    ∀ x : ℝ, 1 ≤ x →
      |(∑ j ∈ Finset.range N, (p (x+j+1) - p (x+j)) * f (x+j)) + p x * f x| ≤ B * f x := by
  induction N with
  | zero =>
    intro x _
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, abs_mul, abs_of_nonneg (hf x)]
    exact mul_le_mul_of_nonneg_right (hp x) (hf x)
  | succ N ih =>
    intro x hx
    have hshift (j : ℕ) : x + ((j+1 : ℕ) : ℝ) = x+1+j := by push_cast; ring
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, hshift]
    have h := ih (x+1) (by linarith)
    calc
      _ = |((∑ j ∈ Finset.range N, (p (x+1+j+1) - p (x+1+j)) * f (x+1+j)) +
            p (x+1) * f (x+1)) + p (x+1) * (f x - f (x+1))| := by congr 1; ring
      _ ≤ B * f (x+1) + B * (f x - f (x+1)) := by
        refine (abs_add_le _ _).trans (add_le_add h ?_)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm x hx))]
        exact mul_le_mul_of_nonneg_right (hp _) (sub_nonneg.mpr (hm x hx))
      _ = _ := by ring

lemma ec_osc_row (a : ℝ) (ha : 0 < Real.sin a) (x : ℝ) (hx : 1 ≤ x) (N : ℕ) :
    |∑ j ∈ Finset.range N, Real.cos (2*a*(x+j)) * ((x+j)^2)⁻¹| ≤ (Real.sin a)⁻¹ * (x^2)⁻¹ := by
  let p : ℝ → ℝ := fun y => Real.sin (2*a*y-a) / (2*Real.sin a)
  let f : ℝ → ℝ := fun y => (y^2)⁻¹
  have hp (y : ℝ) : |p y| ≤ 1 / (2*Real.sin a) := by
    dsimp only [p]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin a)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hf (y : ℝ) : 0 ≤ f y := by dsimp [f]; positivity
  have hm (y : ℝ) (hy : 1 ≤ y) : f (y+1) ≤ f y := by
    dsimp [f]
    apply inv_anti₀ (by positivity)
    nlinarith
  have hd (y : ℝ) : p (y+1) - p y = Real.cos (2*a*y) := by
    change Real.sin (2*a*(y+1)-a)/(2*Real.sin a) - Real.sin (2*a*y-a)/(2*Real.sin a) = _
    rw [show 2*a*(y+1)-a = 2*a*y+a by ring, Real.sin_add, Real.sin_sub]
    field_simp
    ring
  have hab := ec_abel p f (1 / (2*Real.sin a)) hp hf hm N x hx
  simp only [hd] at hab
  calc
    _ ≤ |(∑ j ∈ Finset.range N, Real.cos (2*a*(x+j)) * f (x+j)) + p x * f x| + |p x * f x| := by
      simpa only [add_sub_cancel_right] using (abs_sub ((∑ j ∈ Finset.range N, Real.cos (2*a*(x+j)) * f (x+j)) + p x * f x) (p x * f x))
    _ ≤ (1 / (2*Real.sin a)) * f x + (1 / (2*Real.sin a)) * f x := by
      refine add_le_add hab ?_
      rw [abs_mul, abs_of_nonneg (hf x)]
      exact mul_le_mul_of_nonneg_right (hp x) (hf x)
    _ = _ := by dsimp [f]; ring
lemma ec_harmonic_cast (M : ℕ) :
    (∑ i ∈ Finset.range M, (((i : ℝ) + 1)⁻¹)) = (harmonic M : ℝ) := by
  induction M with
  | zero => simp [harmonic_zero]
  | succ M ih => rw [Finset.sum_range_succ, ih, harmonic_succ]; push_cast; rfl

lemma ec_discrete_hs (a A R : ℝ) (ha : 0 < Real.sin a) (hA : 1 ≤ A) (hR : 0 < R)
    (M N : ℕ) (hM : 0 < M) (hl : R / A ≤ (M : ℝ)) (hu : (M : ℝ) ≤ A * R)
    (hv : R / A ≤ (N : ℝ)) :
    |(∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        (Real.sin (a * ((i : ℝ) + 1 + j)) / (Real.pi * ((i : ℝ) + 1 + j))) ^ 2) -
         (1 / (2 * Real.pi^2)) * Real.log R| ≤
      (1 / (2 * Real.pi^2)) * (3 + Real.log A + A^2 + 2 * (Real.sin a)⁻¹) := by
  let T : ℝ := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, (((i : ℝ) + 1 + j)^2)⁻¹
  let U : ℝ := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
    Real.cos (2*a*((i : ℝ) + 1 + j)) * (((i : ℝ) + 1 + j)^2)⁻¹
  let P : ℝ := ∑ i ∈ Finset.range M, ((i : ℝ) + 1 + N)⁻¹
  let Q : ℝ := (harmonic M : ℝ)
  have hrow (i : ℕ) : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsq : (∑ i ∈ Finset.range M, (((i : ℝ)+1)^2)⁻¹) ≤ 2 := by
    simpa [add_comm] using ec_sq_summable 1 le_rfl M
  have hT : 0 ≤ T - (Q-P) ∧ T - (Q-P) ≤ 2 := by
    have he : T - (Q-P) = ∑ i ∈ Finset.range M,
        ((∑ j ∈ Finset.range N, (((i : ℝ)+1+j)^2)⁻¹) -
        (((i : ℝ)+1)⁻¹ - ((i : ℝ)+1+N)⁻¹)) := by
      simp only [Finset.sum_sub_distrib, ec_harmonic_cast, T, Q, P]
    rw [he]
    exact ⟨Finset.sum_nonneg fun i _ => (ec_harmonic_row _ (hrow i) N).1,
      (Finset.sum_le_sum fun i _ => (ec_harmonic_row _ (hrow i) N).2).trans hsq⟩
  have hU : |U| ≤ 2 * (Real.sin a)⁻¹ := by
    calc
      |U| ≤ ∑ i ∈ Finset.range M, |∑ j ∈ Finset.range N,
          Real.cos (2*a*((i : ℝ)+1+j)) * (((i : ℝ)+1+j)^2)⁻¹| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Finset.range M, (Real.sin a)⁻¹ * (((i : ℝ)+1)^2)⁻¹ :=
        Finset.sum_le_sum fun i _ => ec_osc_row a ha _ (hrow i) N
      _ ≤ _ := by rw [← Finset.mul_sum, mul_comm (2 : ℝ)]; gcongr
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : ℝ) := (div_pos hR hAp).trans_le hv
  have hP : 0 ≤ P ∧ P ≤ A^2 := by
    constructor
    · exact Finset.sum_nonneg fun _ _ => by positivity
    calc
      P ≤ ∑ _i ∈ Finset.range M, (N : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        apply inv_anti₀ hNp
        linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = (M : ℝ) / N := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply (div_le_iff₀ hNp).2
        have h := (div_le_iff₀ hAp).1 hv
        nlinarith [mul_le_mul_of_nonneg_left h hAp.le]
  have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlog := SphereLib.Slepian.Internal.SincModelMoments.LogCoordinates.Proof.rect_log_close hA hR hMp hl hu
  have hQlo : Real.log (M : ℝ) ≤ Q := by
    refine (Real.log_le_log hMp (by linarith : (M : ℝ) ≤ (M : ℝ) + 1)).trans ?_
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic M
  have hQhi : Q ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
  have htotal : |T - U - Real.log R| ≤ 3 + Real.log A + A^2 + 2 * (Real.sin a)⁻¹ := by
    rcases abs_le.mp hlog with ⟨hlogl, hlogu⟩
    rcases abs_le.mp hU with ⟨hUl, hUu⟩
    have hlogA := Real.log_nonneg hA
    have hinv : 0 ≤ (Real.sin a)⁻¹ := by positivity
    apply abs_le.mpr
    constructor <;> linarith [hT.1, hT.2, hP.1, hP.2]
  have hid : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        (Real.sin (a * ((i : ℝ) + 1 + j)) / (Real.pi * ((i : ℝ) + 1 + j))) ^ 2) =
      (1 / (2*Real.pi^2)) * (T - U) := by
    simp only [T, U, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    generalize (i : ℝ) + 1 + j = x
    rw [div_pow, mul_assoc 2 a x, Real.cos_two_mul]
    rw [show Real.cos (a*x)^2 = 1 - Real.sin (a*x)^2 by nlinarith [Real.sin_sq_add_cos_sq (a*x)]]
    ring
  rw [hid, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi^2))]
  exact mul_le_mul_of_nonneg_left htotal (by positivity)
theorem ec_model_scaled (n : ℕ) (a M N : ℝ) (ha : 0 < a) :
    SphereLib.Slepian.modelMoment n (a*M) (a*N) =
      SphereLib.Analysis.cycMoment n (Set.Ioo 0 M) (Set.Ioo 0 N)
        (fun x y => Real.sin (a*(x+y))/(Real.pi*(x+y))) := by
  have hi (b : ℝ) : (fun x : ℝ => a*x) '' Set.Ioo 0 b = Set.Ioo 0 (a*b) := by
    simpa only [mul_zero] using Set.image_mul_left_Ioo ha 0 b
  have hd (s : Set ℝ) (x : ℝ) : HasDerivWithinAt (fun x : ℝ => a*x) a s x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a).hasDerivWithinAt (s := s)
  have hinj : Function.Injective (fun x : ℝ => a*x) := fun _ _ h => mul_left_cancel₀ ha.ne' h
  rw [SphereLib.Slepian.modelMoment_eq_cycMoment, ← hi M, ← hi N,
    SphereLib.Analysis.Internal.KernelTransport.Proof.tr_cyc n (Set.Ioo 0 M) (Set.Ioo 0 N)
      (fun x => a*x) (fun x => a*x) (fun _ => a) (fun _ => a) SphereLib.Slepian.sincKernel
      measurableSet_Ioo measurableSet_Ioo (fun x _ => hd _ x) (fun y _ => hd _ y) hinj.injOn hinj.injOn]
  apply SphereLib.Slepian.Internal.CapComparison.Proof.capcmp_cyM_congr n _ _ _ _ measurableSet_Ioo measurableSet_Ioo
  intro x hx y hy
  have hs : 0 < x+y := add_pos hx.1 hy.1
  have ha' : a*x+a*y ≠ 0 := by rw [← mul_add]; exact (mul_pos ha hs).ne'
  rw [abs_of_pos ha, Real.mul_self_sqrt ha.le, SphereLib.Slepian.sincKernel, ite_eq_right ha', ← mul_add]
  field_simp

theorem ec_trace_midpoint (W : ℝ) (M N n : ℕ) (hn : 1 ≤ n) :
    let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
    let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
    let f : ℝ → ℝ → ℝ := fun x y => Real.sin ((2 * Real.pi * W) * (x+y))/(Real.pi*(x+y))
    let m : ℕ → ℝ := fun i => (i : ℝ) + 1/2
    ((H * H.transpose)^n).trace = ∑ u : Fin n → Fin M, ∑ v : Fin n → Fin N,
      ∏ i : Fin n, f (m (u i)) (m (v i)) * f (m (u i)) (m (v (finRotate n i))) := by
  intro k H f m
  rw [edgec_trace_hankel_word M N n k H (fun _ _ => rfl) hn]
  have h (i : Fin M) (j : Fin N) : k ((i:ℤ)+(j:ℤ)+1) = f (m i) (m j) := by
    have hpos : (0 : ℤ) < (i:ℤ)+(j:ℤ)+1 := by positivity
    dsimp only [k, f, m]
    rw [ite_eq_right (ne_of_gt hpos)]
    have hh : (((i.val:ℤ)+(j.val:ℤ)+1 : ℤ):ℝ) = ((i.val:ℝ) + 1/2) + ((j.val:ℝ) + 1/2) := by push_cast; ring
    rw [← hh]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [h]
  have hh (v : Fin n → Fin N) :
      (∏ i : Fin n, f (m (u i)) (m (v i)) * f (m (u (finRotate n i))) (m (v i))) =
      ∏ i : Fin n, f (m (u i)) (m (v ((finRotate n).symm i))) * f (m (u i)) (m (v i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
    congr 1
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp (finRotate n) (fun i => f (m (u i)) (m (v ((finRotate n).symm i))))
  let e : (Fin n → Fin N) ≃ (Fin n → Fin N) := Equiv.arrowCongr (finRotate n).symm (Equiv.refl (Fin N))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hh]
  apply Finset.prod_congr rfl
  intro i _
  simp only [e, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
theorem ec_band_integral (W d : ℝ) :
    (∫ ν in (-W)..W, Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I * (ν : ℂ))) =
      ((if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d) : ℝ) : ℂ) := by
  by_cases hd : d = 0
  · subst d
    simp [intervalIntegral.integral_const, two_mul, sub_eq_add_neg]
  let b := 2 * Real.pi * d
  have hb : b ≠ 0 := by dsimp [b]; exact mul_ne_zero (by positivity) hd
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [ite_eq_right hd, integral_exp_mul_complex (mul_ne_zero hbc Complex.I_ne_zero)]
  change (Complex.exp ((b : ℂ) * Complex.I * (W : ℂ)) -
    Complex.exp ((b : ℂ) * Complex.I * ((-W : ℝ) : ℂ))) / ((b : ℂ) * Complex.I) = _
  rw [show (b : ℂ) * Complex.I * (W : ℂ) = ((b * W : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (b : ℂ) * Complex.I * ((-W : ℝ) : ℂ) = ((-(b * W) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg]
  rw [show b*W = 2*Real.pi*W*d by dsimp [b]; ring]
  dsimp [b] at hbc ⊢
  push_cast at hbc ⊢
  field_simp [Complex.I_ne_zero, show (Real.pi : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    show (d : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hd]
  all_goals ring
noncomputable def ec_dirErr (m : ℕ) (δ : ℝ) : ℂ :=
    (∑ j ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (δ : ℂ))) -
      ∫ t in (0 : ℝ)..(m : ℝ), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))

theorem ec_dir_hs (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      let s := Set.Ioo (-W) W
      MeasureTheory.MemLp (fun p : ℝ × ℝ => ec_dirErr m (p.1-p.2)) 2
        (MeasureTheory.volume.restrict (s ×ˢ s)) ∧
      (∫ p in s ×ˢ s, ‖ec_dirErr m (p.1-p.2)‖ ^ 2) ≤ (2 * W * C) ^ 2 := by
  obtain ⟨D, hD⟩ := SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.main W hW hWt
  let C := max D 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro m s
  have hs : MeasurableSet (s ×ˢ s) := measurableSet_Ioo.prod measurableSet_Ioo
  let μ := MeasureTheory.volume.restrict (s ×ˢ s)
  have hmeas : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) := by fun_prop
  have hi : Measurable (fun δ : ℝ => ∫ t in (0 : ℝ)..(m : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))) := by
    simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg m)]
    exact (hmeas.stronglyMeasurable.integral_prod_right'
      (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (m : ℝ)))).measurable
  have hd : Measurable (ec_dirErr m) := by
    apply Measurable.sub _ hi
    exact Finset.measurable_sum _ fun j _ => by fun_prop
  have hbound : ∀ᵐ p : ℝ × ℝ ∂μ, ‖ec_dirErr m (p.1-p.2)‖ ≤ C := by
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) hs] with p hp
    have hp1 : -W < p.1 ∧ p.1 < W := hp.1
    have hp2 : -W < p.2 ∧ p.2 < W := hp.2
    exact (hD m (p.1-p.2) (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩)).trans (le_max_left _ _)
  have hfin : MeasureTheory.IsFiniteMeasure μ := by
    apply MeasureTheory.isFiniteMeasure_restrict.mpr
    change (MeasureTheory.volume.prod MeasureTheory.volume) (s ×ˢ s) ≠ ⊤
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  constructor
  · exact MeasureTheory.MemLp.of_bound (hd.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable C hbound
  · change (∫ p, ‖ec_dirErr m (p.1-p.2)‖ ^ 2 ∂μ) ≤ _
    calc
      _ ≤ ∫ _p, C^2 ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (MeasureTheory.integrable_const _)
        filter_upwards [hbound] with p hp
        gcongr
      _ = _ := by
        rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ]
        change (MeasureTheory.volume.prod MeasureTheory.volume).real (s ×ˢ s) • C ^ 2 = _
        rw [MeasureTheory.measureReal_prod_prod, Real.volume_real_Ioo_of_le (by linarith : -W ≤ W)]
        rw [smul_eq_mul]
        ring
lemma ec_model_normalized (a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) (n : ℕ)
    (hn : 1 ≤ n) (η : ℝ) (hη : 0 < η) :
    ∃ S : ℝ, ∀ R : ℝ, S ≤ R → 1 < R → ∀ M N : ℝ,
      R / A ≤ M → M ≤ A * R → R / A ≤ N → N ≤ A * R →
      |SphereLib.Slepian.modelMoment n (a*M) (a*N) -
        SphereLib.Slepian.symMomentConstant n * Real.log R| ≤ η * Real.log R := by
  let B := A * (1 + a + a⁻¹)
  have hAp : 0 < A := by linarith
  have hai : 0 ≤ a⁻¹ := by positivity
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hBa : a*A ≤ B := by dsimp [B]; nlinarith
  have hBia : A ≤ a*B := by
    have hh : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    calc
      A = a * (A * a⁻¹) := by rw [mul_left_comm, hh, mul_one]
      _ ≤ a*B := by
        dsimp [B]
        apply mul_le_mul_of_nonneg_left _ ha.le
        apply mul_le_mul_of_nonneg_left _ hAp.le
        linarith
  obtain ⟨S, hS⟩ := SphereLib.Slepian.modelLaw n hn B hB η hη
  refine ⟨S, ?_⟩
  intro R hSR hR M N hMl hMu hNl hNu
  have hRp : 0 < R := by linarith
  have hBpos : 0 < B := by linarith
  have hlo (x : ℝ) (hx : R/A ≤ x) : R/B ≤ a*x := by
    calc
      R/B ≤ a*(R/A) := by
        apply (div_le_iff₀ hBpos).2
        rw [show a * (R/A) * B = (a*B)*(R/A) by ring]
        calc
          R = A * (R/A) := by field_simp
          _ ≤ (a*B)*(R/A) := mul_le_mul_of_nonneg_right hBia (by positivity)
      _ ≤ a*x := mul_le_mul_of_nonneg_left hx ha.le
  have hhi (x : ℝ) (hx : x ≤ A*R) : a*x ≤ B*R := by
    calc
      a*x ≤ a*(A*R) := mul_le_mul_of_nonneg_left hx ha.le
      _ = (a*A)*R := by ring
      _ ≤ B*R := mul_le_mul_of_nonneg_right hBa hRp.le
  have h := hS R hSR (a*M) (a*N) (hlo M hMl) (hhi M hMu) (hlo N hNl) (hhi N hNu)
  have hlog : 0 < Real.log R := Real.log_pos hR
  rw [div_sub' hlog.ne', abs_div, abs_of_pos hlog, div_le_iff₀ hlog] at h
  simpa only [mul_comm (Real.log R)] using h

lemma ec_model_c1 : SphereLib.Slepian.symMomentConstant 1 = 1 / (2 * Real.pi ^ 2) := by
  simp [SphereLib.Slepian.symMomentConstant]

lemma ec_hankel_discrete (W : ℝ) (M N : ℕ) :
    let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
    let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
    (H * H.transpose).trace = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        (Real.sin ((2 * Real.pi * W) * ((i : ℝ) + 1 + j)) / (Real.pi * ((i : ℝ) + 1 + j))) ^ 2 := by
  intro k H
  rw [edgec_trace_hankel_one M N k H (fun _ _ => rfl)]
  have h (i : Fin M) (j : Fin N) : k ((i:ℤ)+(j:ℤ)+1) =
      Real.sin ((2 * Real.pi * W)*((i.val:ℝ)+1+j.val))/(Real.pi*((i.val:ℝ)+1+j.val)) := by
    have hpos : (0 : ℤ) < (i:ℤ)+(j:ℤ)+1 := by positivity
    dsimp only [k]
    rw [ite_eq_right (ne_of_gt hpos)]
    change Real.sin ((2 * Real.pi * W) * (((i.val:ℤ)+(j.val:ℤ)+1 : ℤ):ℝ)) /
      (Real.pi * (((i.val:ℤ)+(j.val:ℤ)+1 : ℤ):ℝ)) = _
    push_cast
    rw [add_right_comm (i.val:ℝ) (j.val:ℝ) 1]
  simp only [h]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (Real.sin (2 * Real.pi * W * ((i.val:ℝ)+1+j)) / (Real.pi*((i.val:ℝ)+1+j)))^2) N

theorem ec_first : ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ A : ℝ, 1 ≤ A → ∀ η > 0,
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ R₁ R₂ : ℕ, R / A ≤ R₁ → (R₁ : ℝ) ≤ A * R → R / A ≤ R₂ → (R₂ : ℝ) ≤ A * R →
    let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
    let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
    |((H * H.transpose) ^ (1 : ℕ)).trace -
        SphereLib.Slepian.modelMoment 1 (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ η * Real.log R := by
  intro W hW hW' A hA η hη
  let a := 2 * Real.pi * W
  have ha : 0 < a := by dsimp [a]; positivity
  have hapi : a < Real.pi := by dsimp [a]; nlinarith [mul_pos Real.pi_pos (show 0 < 1-2*W by linarith)]
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha hapi
  let C := (1 / (2 * Real.pi^2)) * (3 + Real.log A + A^2 + 2 * (Real.sin a)⁻¹)
  obtain ⟨S, hS⟩ := ec_model_normalized a A ha hA 1 le_rfl (η/2) (by positivity)
  refine ⟨max S (max 2 (Real.exp (C/(η/2)))), ?_⟩
  intro R hR M N hMl hMu hNl hNu k H
  obtain ⟨hSR, h2, he⟩ := max_le_iff.mp hR |>.imp_right max_le_iff.mp
  have hR1 : 1 < R := by linarith
  have hb : C ≤ (η/2) * Real.log R := by
    have := (Real.exp_le_exp.mp (he.trans_eq (Real.exp_log (show 0 < R by linarith)).symm))
    nlinarith [(div_le_iff₀ (show 0 < η/2 by positivity)).1 this]
  have hM : 0 < M := by
    have h := (div_pos (show 0 < R by linarith) (show 0 < A by linarith)).trans_le hMl
    exact_mod_cast h
  have hd := ec_discrete_hs a A R hsa hA (by linarith) M N hM hMl hMu hNl
  have hc := hS R hSR hR1 M N hMl hMu hNl hNu
  rw [ec_model_c1] at hc
  have hH : (H * H.transpose).trace = _ := ec_hankel_discrete W M N
  rw [pow_one, hH]
  change |(∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
    (Real.sin (a * ((i:ℝ)+1+j))/(Real.pi*((i:ℝ)+1+j)))^2) -
    SphereLib.Slepian.modelMoment 1 (a*M) (a*N)| ≤ _
  exact (abs_sub_le _ ((1 / (2 * Real.pi^2)) * Real.log R) _).trans (by
    rw [abs_sub_comm _ (SphereLib.Slepian.modelMoment 1 (a*M) (a*N))]
    linarith)
noncomputable def ec_trace (W : ℝ) (n M N : ℕ) : ℝ :=
  let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
  let H : Matrix (Fin M) (Fin N) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
  ((H * H.transpose) ^ n).trace

noncomputable def ec_scaled_model (W : ℝ) (n M N : ℕ) : ℝ :=
  SphereLib.Slepian.modelMoment n (2 * Real.pi * W * M) (2 * Real.pi * W * N)

def ec_uniform (A : ℝ) (F : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ η > 0, ∃ S : ℝ, ∀ R : ℝ, S ≤ R → ∀ M N : ℕ,
    R / A ≤ M → (M : ℝ) ≤ A * R → R / A ≤ N → (N : ℝ) ≤ A * R → |F R M N| ≤ η * Real.log R

lemma ec_uniform_sub (A : ℝ) {F G : ℝ → ℕ → ℕ → ℝ}
    (hF : ec_uniform A F) (hG : ec_uniform A G) :
    ec_uniform A (fun R M N => F R M N - G R M N) := by
  intro η hη
  obtain ⟨SF, hSF⟩ := hF (η/2) (by positivity)
  obtain ⟨SG, hSG⟩ := hG (η/2) (by positivity)
  refine ⟨max SF SG, ?_⟩
  intro R hR M N hMl hMu hNl hNu
  have hf := hSF R ((le_max_left _ _).trans hR) M N hMl hMu hNl hNu
  have hg := hSG R ((le_max_right _ _).trans hR) M N hMl hMu hNl hNu
  exact (abs_sub _ _).trans (by linarith)

/-- It suffices (and is necessary) to establish the discrete asymptotic on its own. -/
theorem ec_edgecmp_iff_discrete (W A : ℝ) (hW : 0 < W) (hA : 1 ≤ A) (n : ℕ) (hn : 1 ≤ n) :
    ec_uniform A (fun _ M N => ec_trace W n M N - ec_scaled_model W n M N) ↔
    ec_uniform A (fun R M N => ec_trace W n M N - SphereLib.Slepian.symMomentConstant n * Real.log R) := by
  let a := 2 * Real.pi * W
  let T : ℝ → ℕ → ℕ → ℝ := fun _ M N => ec_trace W n M N
  let D : ℝ → ℕ → ℕ → ℝ := fun _ M N => ec_scaled_model W n M N
  let L : ℝ → ℕ → ℕ → ℝ := fun R _ _ => SphereLib.Slepian.symMomentConstant n * Real.log R
  have hD : ec_uniform A (fun R M N => L R M N - D R M N) := by
    intro η hη
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨S, hS⟩ := ec_model_normalized a A ha hA n hn η hη
    refine ⟨max S 2, ?_⟩
    intro R hR M N hMl hMu hNl hNu
    have hR1 : 1 < R := by linarith [(le_max_right S 2).trans hR]
    rw [abs_sub_comm]
    exact hS R ((le_max_left _ _).trans hR) hR1 M N hMl hMu hNl hNu
  change ec_uniform A (fun R M N => T R M N - D R M N) ↔
    ec_uniform A (fun R M N => T R M N - L R M N)
  constructor
  · intro h
    have hh := ec_uniform_sub A h hD
    have he (R : ℝ) (M N : ℕ) : (T R M N - D R M N) - (L R M N - D R M N) = T R M N - L R M N := by ring
    simpa only [he] using hh
  · intro h
    have hD' : ec_uniform A (fun R M N => D R M N - L R M N) := by
      intro η hη
      obtain ⟨S, hS⟩ := hD η hη
      exact ⟨S, fun R hR M N hMl hMu hNl hNu =>
        (abs_sub_comm (D R M N) (L R M N)).symm ▸ hS R hR M N hMl hMu hNl hNu⟩
    have hh := ec_uniform_sub A h hD'
    have he (R : ℝ) (M N : ℕ) : (T R M N - L R M N) - (D R M N - L R M N) = T R M N - D R M N := by ring
    simpa only [he] using hh
noncomputable def ec_hartley (t ν : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t * ν) + Real.sin (2 * Real.pi * t * ν)

lemma ec_hartley_mul (t s ν : ℝ) :
    ec_hartley t ν * ec_hartley s ν =
      Real.cos (2 * Real.pi * (t-s) * ν) + Real.sin (2 * Real.pi * (t+s) * ν) := by
  rw [show 2 * Real.pi * (t-s) * ν = (2 * Real.pi * t * ν) - (2 * Real.pi * s * ν) by ring,
    show 2 * Real.pi * (t+s) * ν = (2 * Real.pi * t * ν) + (2 * Real.pi * s * ν) by ring,
    Real.cos_sub, Real.sin_add, ec_hartley, ec_hartley]
  ring

lemma ec_band_real_im (W d : ℝ) :
    (∫ ν in (-W)..W, Real.cos (2 * Real.pi * d * ν)) =
      (if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)) ∧
    (∫ ν in (-W)..W, Real.sin (2 * Real.pi * d * ν)) = 0 := by
  let F : ℝ → ℂ := fun ν => Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I * (ν : ℂ))
  have hF : Continuous F := by unfold F; fun_prop
  have hfi := hF.intervalIntegrable (μ := MeasureTheory.volume) (-W) W
  have hpt (ν : ℝ) : F ν = ((Real.cos (2 * Real.pi * d * ν) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * d * ν) : ℝ) : ℂ) * Complex.I := by
    rw [show F ν = Complex.exp (((2 * Real.pi * d * ν : ℝ) : ℂ) * Complex.I) by unfold F; push_cast; ring,
      Complex.exp_ofReal_mul_I]
  have hor := congrArg Complex.re (ec_band_integral W d)
  have hoi := congrArg Complex.im (ec_band_integral W d)
  change (∫ ν in (-W)..W, F ν).re = _ at hor
  change (∫ ν in (-W)..W, F ν).im = _ at hoi
  have hr := intervalIntegral.intervalIntegral_re hfi
  have hi := intervalIntegral.intervalIntegral_im hfi
  change (∫ ν in (-W)..W, (F ν).re) = (∫ ν in (-W)..W, F ν).re at hr
  change (∫ ν in (-W)..W, (F ν).im) = (∫ ν in (-W)..W, F ν).im at hi
  rw [← hr] at hor
  rw [← hi] at hoi
  constructor
  · simpa only [hpt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hor
  · simpa only [hpt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, zero_mul, mul_one, add_zero, zero_add] using hoi

theorem ec_hartley_gram (W t s : ℝ) :
    (∫ ν in (-W)..W, ec_hartley t ν * ec_hartley s ν) =
      (if t-s = 0 then 2 * W else Real.sin (2 * Real.pi * W * (t-s)) / (Real.pi * (t-s))) := by
  simp_rw [ec_hartley_mul t s]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun ν : ℝ =>
    Real.cos (2 * Real.pi * (t-s) * ν))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun ν : ℝ => Real.sin (2 * Real.pi * (t+s) * ν))).intervalIntegrable _ _),
    (ec_band_real_im W (t-s)).1, (ec_band_real_im W (t+s)).2, add_zero]

theorem ec_hartley_orthog (i j : ℤ) :
    (∫ ν in (-(1/2 : ℝ))..(1/2), ec_hartley (i : ℝ) ν * ec_hartley (j : ℝ) ν) =
      if i = j then 1 else 0 := by
  rw [ec_hartley_gram]
  by_cases h : i = j
  · subst j; norm_num
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.mpr (by exact_mod_cast h))]
    have hh : 2 * Real.pi * (1/2) * ((i : ℝ) - (j : ℝ)) = (((i-j : ℤ) : ℝ)) * Real.pi := by push_cast; ring
    rw [hh, Real.sin_int_mul_pi, zero_div]
theorem ec_hartley_crossing_entry (W : ℝ) (M N : ℕ) (u : Fin M) (v : Fin N) :
    let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
    (∫ ν in (-W)..W, ec_hartley ((u.val : ℝ) + 1) ν * ec_hartley (-(v.val : ℝ)) ν) =
      k ((u : ℤ) + (v : ℤ) + 1) := by
  intro k
  rw [ec_hartley_gram]
  have hd : ((u : ℤ) + (v : ℤ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have hcast : ((u.val : ℝ) + 1) - (-(v.val : ℝ)) =
      (((u : ℤ) + (v : ℤ) + 1 : ℤ) : ℝ) := by
    change ((u.val : ℝ) + 1) - (-(v.val : ℝ)) = (((u.val : ℤ) + (v.val : ℤ) + 1 : ℤ) : ℝ)
    push_cast; ring
  rw [hcast, ite_eq_right (by exact_mod_cast hd)]
  dsimp only [k]
  rw [ite_eq_right hd]
noncomputable def ec_hartley_error (m : ℕ) (x y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range m, ec_hartley (j : ℝ) x * ec_hartley (j : ℝ) y) -
    ∫ t in (0 : ℝ)..(m : ℝ), ec_hartley t x * ec_hartley t y

lemma ec_hartley_cont : Continuous (fun p : ℝ × ℝ =>
    Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) := by fun_prop

lemma ec_dirErr_measurable (m : ℕ) : Measurable (ec_dirErr m) := by
  have hi : Measurable (fun δ : ℝ => ∫ t in (0 : ℝ)..(m : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))) := by
    simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg m)]
    exact (ec_hartley_cont.stronglyMeasurable.integral_prod_right'
      (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (m : ℝ)))).measurable
  apply Measurable.sub _ hi
  exact Finset.measurable_sum _ fun j _ => by fun_prop

lemma ec_hartley_error_eq (m : ℕ) (x y : ℝ) :
    ec_hartley_error m x y = (ec_dirErr m (x-y)).re + (ec_dirErr m (x+y)).im := by
  let F (δ : ℝ) (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (δ : ℂ))
  have hF (δ : ℝ) : Continuous (F δ) := by dsimp [F]; fun_prop
  have hF' (δ t : ℝ) : F δ t = (((Real.cos (2*Real.pi*δ*t) : ℝ) : ℂ) +
      ((Real.sin (2*Real.pi*δ*t) : ℝ) : ℂ) * Complex.I) := by
    rw [show F δ t = Complex.exp (((2*Real.pi*δ*t : ℝ) : ℂ) * Complex.I) by dsimp [F]; push_cast; ring,
      Complex.exp_ofReal_mul_I]
  have hreal (δ t : ℝ) : (F δ t).re = Real.cos (2*Real.pi*δ*t) := by simp only [hF', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have himag (δ t : ℝ) : (F δ t).im = Real.sin (2*Real.pi*δ*t) := by simp only [hF', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  have hprod (t : ℝ) : ec_hartley t x * ec_hartley t y = (F (x-y) t).re + (F (x+y) t).im := by
    have hswap (u : ℝ) : ec_hartley t u = ec_hartley u t := by
      simp only [ec_hartley, mul_right_comm (2*Real.pi) t u]
    rw [hswap x, hswap y, ec_hartley_mul, hreal, himag]
  have hi (δ : ℝ) : IntervalIntegrable (F δ) MeasureTheory.volume (0 : ℝ) (m : ℝ) :=
    (hF δ).intervalIntegrable _ _
  have hr := intervalIntegral.intervalIntegral_re (hi (x-y))
  have hj := intervalIntegral.intervalIntegral_im (hi (x+y))
  change (∫ t in (0 : ℝ)..(m : ℝ), (F (x-y) t).re) = (∫ t in (0 : ℝ)..(m : ℝ), F (x-y) t).re at hr
  change (∫ t in (0 : ℝ)..(m : ℝ), (F (x+y) t).im) = (∫ t in (0 : ℝ)..(m : ℝ), F (x+y) t).im at hj
  unfold ec_hartley_error ec_dirErr
  simp only [hprod, Finset.sum_add_distrib, Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum]
  have hri : IntervalIntegrable (fun t => (F (x-y) t).re) MeasureTheory.volume (0 : ℝ) (m : ℝ) :=
    (Complex.continuous_re.comp (hF (x-y))).intervalIntegrable _ _
  have hii : IntervalIntegrable (fun t => (F (x+y) t).im) MeasureTheory.volume (0 : ℝ) (m : ℝ) :=
    (Complex.continuous_im.comp (hF (x+y))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hri hii, hr, hj]
  dsimp [F]
  push_cast
  ring
theorem ec_hartley_hs (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      SphereLib.Analysis.IsHS (Set.Ioo (-W) W) (Set.Ioo (-W) W) (ec_hartley_error m) ∧
      SphereLib.Analysis.hsNormSq (Set.Ioo (-W) W) (Set.Ioo (-W) W) (ec_hartley_error m) ≤ (4*W*C)^2 := by
  obtain ⟨D, hD⟩ := SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.main W hW hWt
  let C := max D 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro m
  let s := Set.Ioo (-W) W
  let μ := MeasureTheory.volume.restrict (s ×ˢ s)
  have hs : MeasurableSet (s ×ˢ s) := measurableSet_Ioo.prod measurableSet_Ioo
  have hb : ∀ᵐ p : ℝ × ℝ ∂μ, |ec_hartley_error m p.1 p.2| ≤ 2*C := by
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) hs] with p hp
    have hp1 : -W < p.1 ∧ p.1 < W := hp.1
    have hp2 : -W < p.2 ∧ p.2 < W := hp.2
    have hd (δ : ℝ) (hδ : |δ| ≤ 2*W) : ‖ec_dirErr m δ‖ ≤ C := (hD m δ hδ).trans (le_max_left _ _)
    rw [ec_hartley_error_eq]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ ‖ec_dirErr m (p.1-p.2)‖ + ‖ec_dirErr m (p.1+p.2)‖ :=
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      _ ≤ C+C := add_le_add (hd _ (abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩))
        (hd _ (abs_le.mpr ⟨by linarith [hp1.1, hp2.1], by linarith [hp1.2, hp2.2]⟩))
      _ = _ := by ring
  have hm : Measurable (fun p : ℝ × ℝ => ec_hartley_error m p.1 p.2) := by
    simp only [ec_hartley_error_eq]
    exact (Complex.continuous_re.measurable.comp ((ec_dirErr_measurable m).comp (measurable_fst.sub measurable_snd))).add
      (Complex.continuous_im.measurable.comp ((ec_dirErr_measurable m).comp (measurable_fst.add measurable_snd)))
  have hfin : MeasureTheory.IsFiniteMeasure μ := by
    apply MeasureTheory.isFiniteMeasure_restrict.mpr
    change (MeasureTheory.volume.prod MeasureTheory.volume) (s ×ˢ s) ≠ ⊤
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  constructor
  · exact MeasureTheory.MemLp.of_bound hm.aestronglyMeasurable (2*C) (by simpa only [Real.norm_eq_abs] using hb)
  · change (∫ p, (ec_hartley_error m p.1 p.2)^2 ∂μ) ≤ _
    calc
      _ ≤ ∫ _p, (2*C)^2 ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (MeasureTheory.integrable_const _)
        filter_upwards [hb] with p hp
        rw [← sq_abs (ec_hartley_error m p.1 p.2)]
        gcongr
      _ = _ := by
        rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ]
        change (MeasureTheory.volume.prod MeasureTheory.volume).real (s ×ˢ s) • (2*C)^2 = _
        rw [MeasureTheory.measureReal_prod_prod, Real.volume_real_Ioo_of_le (by linarith : -W ≤ W), smul_eq_mul]
        ring
noncomputable abbrev ec_pi {α : Type} [MeasurableSpace α] (n : ℕ)
    (μ : MeasureTheory.Measure α) := MeasureTheory.Measure.pi (fun _ : Fin n => μ)

noncomputable def ec_gram {α β γ : Type} [MeasurableSpace γ]
    (μ : MeasureTheory.Measure γ) (F : α → γ → ℝ) (G : β → γ → ℝ)
    (x : α) (y : β) : ℝ := ∫ z, F x z * G y z ∂μ

lemma ec_bdd_int {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : MeasureTheory.Integrable f μ :=
  MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

lemma ec_prod_bound {α : Type} (n : ℕ) (P : Fin n → α → ℝ) (C : ℝ)
    (hC : ∀ i x, |P i x| ≤ C) (w : Fin n → α) : |∏ i, P i (w i)| ≤ C^n := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin n, C := by gcongr with i _; exact hC i _
    _ = _ := by simp

lemma ec_integral_match {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (P : Fin n → α → ℝ) (Q : Fin n → β → ℝ) :
    (∫ w : (Fin n → α) × (Fin n → β), (∏ i, P i (w.1 i)) * (∏ i, Q i (w.2 i))
      ∂((ec_pi n μ).prod (ec_pi n ν))) =
      (∏ i, ∫ x, P i x ∂μ) * (∏ i, ∫ y, Q i y ∂ν) := by
  rw [MeasureTheory.integral_prod_mul (μ := ec_pi n μ) (ν := ec_pi n ν)
    (fun x : Fin n → α => ∏ i, P i (x i)) (fun y : Fin n → β => ∏ i, Q i (y i))]
  rw [MeasureTheory.integral_fintype_prod_eq_prod P, MeasureTheory.integral_fintype_prod_eq_prod Q]

/-- Fubini exchange between a crossing cycle and two within-side Gram kernels. -/
theorem ec_gram_exchange {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (n : ℕ) (r : Equiv.Perm (Fin n))
    (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) (ρ : MeasureTheory.Measure γ)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] [MeasureTheory.IsFiniteMeasure ρ]
    (F : α → γ → ℝ) (G : β → γ → ℝ)
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hF : ∀ u x, |F u x| ≤ 2) (hG : ∀ v x, |G v x| ≤ 2) :
    (∫ w : (Fin n → α) × (Fin n → β), ∏ i,
      ec_gram ρ F G (w.1 i) (w.2 i) * ec_gram ρ F G (w.1 i) (w.2 (r i))
      ∂((ec_pi n μ).prod (ec_pi n ν))) =
    ∫ z : (Fin n → γ) × (Fin n → γ), ∏ i,
      ec_gram μ (fun x u => F u x) (fun x u => F u x) (z.1 i) (z.2 i) *
      ec_gram ν (fun x v => G v x) (fun x v => G v x) (z.1 i) (z.2 (r i))
      ∂((ec_pi n ρ).prod (ec_pi n ρ)) := by
  let T := (Fin n → α) × (Fin n → β)
  let B := (Fin n → γ) × (Fin n → γ)
  let mT := (ec_pi n μ).prod (ec_pi n ν)
  let mB := (ec_pi n ρ).prod (ec_pi n ρ)
  let K (w : T) (z : B) := (∏ i, F (w.1 i) (z.1 i) * G (w.2 (r i)) (z.1 i)) *
    (∏ i, F (w.1 i) (z.2 i) * G (w.2 i) (z.2 i))
  have hprod (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) : |a*b| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  have hK : MeasureTheory.Integrable (Function.uncurry K) (mT.prod mB) := by
    refine ec_bdd_int _ _ ?_ (4^n * 4^n) ?_
    · have hm (j k l : Fin n) (f : (T × B) → (Fin n → γ)) (hf' : Measurable f) :
          Measurable (fun p : T × B => F (p.1.1 j) (f p k) * G (p.1.2 l) (f p k)) := by
        have hz := (measurable_pi_apply k).comp hf'
        exact (hf.comp (((measurable_pi_apply j).comp
          (measurable_fst.comp measurable_fst)).prodMk hz)).mul
          (hg.comp (((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)).prodMk hz))
      exact (Finset.measurable_prod _ fun i _ => hm i i (r i) (fun p => p.2.1)
        (measurable_fst.comp measurable_snd)).mul
        (Finset.measurable_prod _ fun i _ => hm i i i (fun p => p.2.2)
          (measurable_snd.comp measurable_snd))
    · intro p
      change |(∏ i, F (p.1.1 i) (p.2.1 i) * G (p.1.2 (r i)) (p.2.1 i)) *
        (∏ i, F (p.1.1 i) (p.2.2 i) * G (p.1.2 i) (p.2.2 i))| ≤ _
      rw [abs_mul]
      exact mul_le_mul (ec_prod_bound n (fun i z => F (p.1.1 i) z * G (p.1.2 (r i)) z) 4
        (fun _ _ => hprod _ _ (hF _ _) (hG _ _)) _) (ec_prod_bound n
        (fun i z => F (p.1.1 i) z * G (p.1.2 i) z) 4 (fun _ _ => hprod _ _ (hF _ _) (hG _ _)) _)
        (abs_nonneg _) (by positivity)
  calc
    _ = ∫ w, (∫ z, K w z ∂mB) ∂mT := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with w
      dsimp only [K, mB]
      rw [ec_integral_match n ρ ρ
        (fun i x => F (w.1 i) x * G (w.2 (r i)) x)
        (fun i x => F (w.1 i) x * G (w.2 i) x), Finset.prod_mul_distrib, mul_comm]
      rfl
    _ = ∫ z, (∫ w, K w z ∂mT) ∂mB := MeasureTheory.integral_integral_swap hK
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      have he (w : T) : K w z =
          (∏ i, F (w.1 i) (z.1 i) * F (w.1 i) (z.2 i)) *
          (∏ i, G (w.2 i) (z.1 (r.symm i)) * G (w.2 i) (z.2 i)) := by
        have h := Equiv.prod_comp r (fun i => G (w.2 i) (z.1 (r.symm i)))
        simp only [Equiv.symm_apply_apply] at h
        dsimp only [K]
        simp only [Finset.prod_mul_distrib, h]
        ring
      simp only [he, mT]
      rw [ec_integral_match n μ ν (fun i u => F u (z.1 i) * F u (z.2 i))
        (fun i v => G v (z.1 (r.symm i)) * G v (z.2 i)), Finset.prod_mul_distrib]
      congr 1
      symm
      simpa only [ec_gram, Equiv.symm_apply_apply] using
        (Equiv.prod_comp r (fun i => ec_gram ν (fun x v => G v x) (fun x v => G v x) (z.1 (r.symm i)) (z.2 i)))
noncomputable abbrev ec_band (W : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (-W) W)

lemma ec_hartley_bound (x y : ℝ) : |ec_hartley x y| ≤ 2 := by
  unfold ec_hartley
  exact (abs_add_le _ _).trans ((add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans_eq (by norm_num))

lemma ec_hartley_gram_set (W : ℝ) (hW : 0 ≤ W) (x y : ℝ) :
    ec_gram (ec_band W) ec_hartley ec_hartley x y =
      if x-y = 0 then 2*W else Real.sin (2*Real.pi*W*(x-y))/(Real.pi*(x-y)) := by
  rw [ec_gram, ← SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set _ _ _ (by linarith)]
  exact ec_hartley_gram W x y

noncomputable def ec_Pc (M : ℝ) : ℝ → ℝ → ℝ :=
  ec_gram (MeasureTheory.volume.restrict (Set.Ioo 0 M))
    (fun x u => ec_hartley u x) (fun x u => ec_hartley u x)

noncomputable def ec_Qc (N : ℝ) : ℝ → ℝ → ℝ :=
  ec_gram (MeasureTheory.volume.restrict (Set.Ioo 0 N))
    (fun x v => ec_hartley (-v) x) (fun x v => ec_hartley (-v) x)

noncomputable abbrev ec_cyc {n : ℕ} (W : ℝ) :=
  SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed (n := n)
    (Set.Ioo (-W) W) (Set.Ioo (-W) W)

theorem ec_frequency_cont (W M N : ℝ) (hW : 0 < W) (n : ℕ) :
    SphereLib.Slepian.modelMoment n (2*Real.pi*W*M) (2*Real.pi*W*N) =
      ec_cyc W (fun _ : Fin n => ec_Pc M) (fun _ => ec_Qc N) := by
  rw [ec_model_scaled n _ M N (by positivity),
    ← SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed_const]
  unfold ec_cyc SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
  let F : ℝ → ℝ → ℝ := ec_hartley
  let G : ℝ → ℝ → ℝ := fun y => ec_hartley (-y)
  have hf : Measurable (Function.uncurry F) := by unfold F Function.uncurry ec_hartley; fun_prop
  have hg : Measurable (Function.uncurry G) := by unfold G Function.uncurry ec_hartley; fun_prop
  let μ := MeasureTheory.volume.restrict (Set.Ioo 0 M)
  let ν := MeasureTheory.volume.restrict (Set.Ioo 0 N)
  let ρ := ec_band W
  have hfin (a b : ℝ) : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hμ : MeasureTheory.IsFiniteMeasure μ := hfin _ _
  have hν : MeasureTheory.IsFiniteMeasure ν := hfin _ _
  have hρ : MeasureTheory.IsFiniteMeasure ρ := hfin _ _
  have h := ec_gram_exchange n (finRotate n) μ ν ρ F G hf hg
    (fun x y => ec_hartley_bound x y) (fun x y => ec_hartley_bound (-x) y)
  refine Eq.trans ?_ h
  rw [SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox_eq]
  change (∫ w in (Set.pi Set.univ fun _ : Fin n => Set.Ioo 0 M) ×ˢ
      (Set.pi Set.univ fun _ : Fin n => Set.Ioo 0 N), _) = _
  have hμν : (ec_pi n μ).prod (ec_pi n ν) = MeasureTheory.volume.restrict
      ((Set.pi Set.univ fun _ : Fin n => Set.Ioo 0 M) ×ˢ
      (Set.pi Set.univ fun _ : Fin n => Set.Ioo 0 N)) :=
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox_eq n _ _
  rw [hμν]
  apply MeasureTheory.setIntegral_congr_fun ((MeasurableSet.pi Set.countable_univ
    (fun _ _ => measurableSet_Ioo)).prod (MeasurableSet.pi Set.countable_univ
    (fun _ _ => measurableSet_Ioo)))
  intro w hw
  have hxy (i j : Fin n) : 0 < w.1 i + w.2 j := add_pos
    ((Set.mem_pi.mp hw.1) i (Set.mem_univ i)).1 ((Set.mem_pi.mp hw.2) j (Set.mem_univ j)).1
  apply Finset.prod_congr rfl
  intro i _
  have hh (j : Fin n) : ec_gram ρ F G (w.1 i) (w.2 j) =
      Real.sin (2*Real.pi*W*(w.1 i + w.2 j))/(Real.pi*(w.1 i+w.2 j)) := by
    change ec_gram (ec_band W) ec_hartley ec_hartley (w.1 i) (-w.2 j) = _
    rw [ec_hartley_gram_set W hW.le, sub_neg_eq_add, if_neg (hxy i j).ne']
  rw [hh, hh]
noncomputable def ec_Pd (M : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin M, ec_hartley ((j.val : ℝ)+1) x * ec_hartley ((j.val : ℝ)+1) y

noncomputable def ec_Qd (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ j : Fin N, ec_hartley (-(j.val : ℝ)) x * ec_hartley (-(j.val : ℝ)) y

lemma ec_integral_fin_pair (n M N : ℕ) (f : ((Fin n → Fin M) × (Fin n → Fin N)) → ℝ) :
    (∫ x, f x ∂((ec_pi n MeasureTheory.Measure.count).prod (ec_pi n MeasureTheory.Measure.count))) =
      ∑ x, f x := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro p _
  have hp : ({p} : Set ((Fin n → Fin M) × (Fin n → Fin N))) = {p.1} ×ˢ {p.2} :=
    Set.singleton_prod_singleton.symm
  rw [hp, MeasureTheory.measureReal_prod_prod]
  simp [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton]

theorem ec_frequency_disc (W : ℝ) (hW : 0 < W) (n M N : ℕ) (hn : 1 ≤ n) :
    ec_trace W n M N = ec_cyc W (fun _ : Fin n => ec_Pd M) (fun _ => ec_Qd N) := by
  let ρ := ec_band W
  have hρ : MeasureTheory.IsFiniteMeasure ρ :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let F (u : Fin M) := ec_hartley ((u.val : ℝ)+1)
  let G (v : Fin N) := ec_hartley (-(v.val : ℝ))
  have hf : Measurable (Function.uncurry F) := by unfold F Function.uncurry ec_hartley; fun_prop
  have hg : Measurable (Function.uncurry G) := by unfold G Function.uncurry ec_hartley; fun_prop
  have h := ec_gram_exchange n (finRotate n) MeasureTheory.Measure.count MeasureTheory.Measure.count
    ρ F G hf hg (fun i x => ec_hartley_bound _ _) (fun i x => ec_hartley_bound _ _)
  unfold ec_cyc SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
  have hP (x y : ℝ) : ec_gram MeasureTheory.Measure.count (fun x u => F u x)
      (fun x u => F u x) x y = ec_Pd M x y := by simp [ec_gram, ec_Pd, F]
  have hQ (x y : ℝ) : ec_gram MeasureTheory.Measure.count (fun x v => G v x)
      (fun x v => G v x) x y = ec_Qd N x y := by simp [ec_gram, ec_Qd, G]
  simp only [hP, hQ] at h
  refine Eq.trans ?_ (show _ = _ from h)
  rw [ec_integral_fin_pair, Fintype.sum_prod_type]
  have hc (i : Fin M) (j : Fin N) : ec_gram ρ F G i j =
      Real.sin (2*Real.pi*W*(((i.val:ℝ)+1/2)+((j.val:ℝ)+1/2))) /
        (Real.pi*(((i.val:ℝ)+1/2)+((j.val:ℝ)+1/2))) := by
    change ec_gram (ec_band W) ec_hartley ec_hartley ((i.val:ℝ)+1) (-(j.val:ℝ)) = _
    have hsum : 0 < (i.val : ℝ) + 1 + (j.val : ℝ) := by positivity
    rw [ec_hartley_gram_set W hW.le, sub_neg_eq_add, if_neg hsum.ne']
    rw [show (i.val:ℝ)+1+(j.val:ℝ) = (i.val:ℝ)+1/2+((j.val:ℝ)+1/2) by ring]
  simp only [hc, ec_trace]
  exact ec_trace_midpoint W M N n hn
lemma ec_sign_hartley (t x : ℝ) : ec_hartley (-t) x = ec_hartley t (-x) := by
  unfold ec_hartley
  rw [show 2 * Real.pi * (-t) * x = 2 * Real.pi * t * (-x) by ring]

lemma ec_hartley_error_bound (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) (x y : ℝ), x ∈ Set.Ioo (-W) W → y ∈ Set.Ioo (-W) W →
      |ec_hartley_error m x y| ≤ D := by
  obtain ⟨C, hC⟩ := SphereLib.Internal.Interval.DirichletKernelIntegralApproximation.main W hW hWt
  refine ⟨2 * max C 0, by positivity, ?_⟩
  intro m x y hx hy
  obtain ⟨hx₁, hx₂⟩ : -W < x ∧ x < W := hx
  obtain ⟨hy₁, hy₂⟩ : -W < y ∧ y < W := hy
  have h (δ : ℝ) (hδ : |δ| ≤ 2*W) : ‖ec_dirErr m δ‖ ≤ max C 0 :=
    (hC m δ hδ).trans (le_max_left _ _)
  rw [ec_hartley_error_eq]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (Complex.abs_re_le_norm (ec_dirErr m (x-y))).trans
    (h (x-y) (abs_le.mpr ⟨by linarith, by linarith⟩))
  have h₂ := (Complex.abs_im_le_norm (ec_dirErr m (x+y))).trans
    (h (x+y) (abs_le.mpr ⟨by linarith, by linarith⟩))
  linarith

lemma ec_P_error_eq (m : ℕ) (x y : ℝ) :
    ec_Pd m x y - ec_Pc m x y = ec_hartley_error m x y +
      (ec_hartley (m : ℝ) x * ec_hartley (m : ℝ) y - ec_hartley 0 x * ec_hartley 0 y) := by
  let f (t : ℝ) := ec_hartley t x * ec_hartley t y
  have hshift : (∑ i ∈ Finset.range m, f (i+1)) =
      (∑ i ∈ Finset.range m, f i) + f m - f 0 := by
    have h := (Finset.sum_range_succ' (fun i : ℕ => f i) m).symm.trans
      (Finset.sum_range_succ (fun i : ℕ => f i) m)
    push_cast at h
    linarith
  unfold ec_Pc ec_Pd ec_hartley_error ec_gram
  rw [← SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set _ _ _ (Nat.cast_nonneg m)]
  change (∑ i : Fin m, f ((i.val : ℝ)+1)) - _ = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f ((i : ℝ)+1)) m]
  change (∑ i ∈ Finset.range m, f (i+1)) - _ = _
  rw [hshift]
  change _ - _ = (_ - _) + (f m - f 0)
  ring

lemma ec_Q_error_eq (m : ℕ) (x y : ℝ) :
    ec_Qd m x y - ec_Qc m x y = ec_hartley_error m (-x) (-y) := by
  unfold ec_Qd ec_Qc ec_hartley_error ec_gram
  simp only [ec_sign_hartley]
  rw [← SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set _ _ _ (Nat.cast_nonneg m)]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ec_hartley (i : ℝ) (-x) * ec_hartley (i : ℝ) (-y)) m]

theorem ec_frequency_error (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (x y : ℝ), x ∈ Set.Ioo (-W) W → y ∈ Set.Ioo (-W) W →
      |ec_Pd m x y - ec_Pc m x y| ≤ B ∧ |ec_Qd m x y - ec_Qc m x y| ≤ B := by
  obtain ⟨D, hD, hd⟩ := ec_hartley_error_bound W hW hWt
  refine ⟨D+8, by positivity, ?_⟩
  intro m x y hx hy
  have h (t : ℝ) : |ec_hartley t x * ec_hartley t y| ≤ 4 := by
    rw [abs_mul]
    calc
      _ ≤ (2:ℝ) * 2 := mul_le_mul (ec_hartley_bound ..) (ec_hartley_bound ..) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  constructor
  · rw [ec_P_error_eq]
    apply (abs_add_le _ _).trans
    have h1 := hd m x y hx hy
    have h2 := (abs_sub _ _).trans (add_le_add (h m) (h 0))
    linarith
  · rw [ec_Q_error_eq]
    have hneg {z : ℝ} (hz : z ∈ Set.Ioo (-W) W) : -z ∈ Set.Ioo (-W) W :=
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    exact (hd m (-x) (-y) (hneg hx) (hneg hy)).trans (by linarith)
lemma ec_Pd_meas (m : ℕ) : Measurable (Function.uncurry (ec_Pd m)) := by
  unfold Function.uncurry ec_Pd ec_hartley
  exact Finset.measurable_sum _ (fun i _ => by fun_prop)

lemma ec_Qd_meas (m : ℕ) : Measurable (Function.uncurry (ec_Qd m)) := by
  unfold Function.uncurry ec_Qd ec_hartley
  exact Finset.measurable_sum _ (fun i _ => by fun_prop)

lemma ec_cont_meas (r : ℝ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ => ∫ t in Set.Ioo (0 : ℝ) r,
      ec_hartley (ε*t) p.1 * ec_hartley (ε*t) p.2) := by
  have h : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ec_hartley (ε*p.2) p.1.1 * ec_hartley (ε*p.2) p.1.2) := by
    unfold ec_hartley
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := MeasureTheory.volume.restrict (Set.Ioo 0 r))).measurable

lemma ec_Pc_meas (r : ℝ) : Measurable (Function.uncurry (ec_Pc r)) :=
  by
    change Measurable (fun p : ℝ × ℝ => ∫ t in Set.Ioo (0 : ℝ) r,
      ec_hartley t p.1 * ec_hartley t p.2)
    simpa only [one_mul] using ec_cont_meas r 1

lemma ec_Qc_meas (r : ℝ) : Measurable (Function.uncurry (ec_Qc r)) :=
  by
    change Measurable (fun p : ℝ × ℝ => ∫ t in Set.Ioo (0 : ℝ) r,
      ec_hartley (-t) p.1 * ec_hartley (-t) p.2)
    simpa only [neg_mul, one_mul] using ec_cont_meas r (-1)

lemma ec_band_hs (W : ℝ) (hW : 0 ≤ W) (K : ℝ → ℝ → ℝ) (C : ℝ)
    (hK : Measurable (Function.uncurry K))
    (hC : ∀ x y, x ∈ Set.Ioo (-W) W → y ∈ Set.Ioo (-W) W → |K x y| ≤ C) :
    SphereLib.Analysis.IsHS (Set.Ioo (-W) W) (Set.Ioo (-W) W) K ∧
      SphereLib.Analysis.hsNormSq (Set.Ioo (-W) W) (Set.Ioo (-W) W) K ≤ (2*W*C)^2 := by
  let s := Set.Ioo (-W) W
  let μ := (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict (s ×ˢ s)
  have hm : MeasurableSet (s ×ˢ s) := measurableSet_Ioo.prod measurableSet_Ioo
  have hfin : MeasureTheory.IsFiniteMeasure μ := by
    apply MeasureTheory.isFiniteMeasure_restrict.mpr
    change (MeasureTheory.volume.prod MeasureTheory.volume) (s ×ˢ s) ≠ ⊤
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have he : ∀ᵐ p ∂μ, |K p.1 p.2| ≤ C := by
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) hm] with p hp
    exact hC _ _ hp.1 hp.2
  constructor
  · exact MeasureTheory.MemLp.of_bound hK.aestronglyMeasurable C
      (by simpa only [Real.norm_eq_abs] using he)
  · change (∫ p, (K p.1 p.2)^2 ∂μ) ≤ _
    calc
      _ ≤ ∫ _p, C^2 ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (MeasureTheory.integrable_const _)
        filter_upwards [he] with p hp
        rw [← sq_abs (K p.1 p.2)]
        gcongr
      _ = _ := by
        rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ]
        change (MeasureTheory.volume.prod MeasureTheory.volume).real (s ×ˢ s) • C^2 = _
        rw [MeasureTheory.measureReal_prod_prod, Real.volume_real_Ioo_of_le (by linarith : -W ≤ W), smul_eq_mul]
        ring

theorem ec_frequency_hs_error (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℕ,
      let s := Set.Ioo (-W) W
      let P := fun x y => ec_Pd M x y - ec_Pc M x y
      let Q := fun x y => ec_Qd N x y - ec_Qc N x y
      (SphereLib.Analysis.IsHS s s P ∧ SphereLib.Analysis.hsNormSq s s P ≤ C^2) ∧
      (SphereLib.Analysis.IsHS s s Q ∧ SphereLib.Analysis.hsNormSq s s Q ≤ C^2) := by
  obtain ⟨B, hB, hb⟩ := ec_frequency_error W hW hWt
  refine ⟨2*W*B, by positivity, ?_⟩
  intro M N s P Q
  exact ⟨ec_band_hs W hW.le P B ((ec_Pd_meas M).sub (ec_Pc_meas M))
    (fun x y hx hy => (hb M x y hx hy).1),
    ec_band_hs W hW.le Q B ((ec_Qd_meas N).sub (ec_Qc_meas N))
    (fun x y hx hy => (hb N x y hx hy).2)⟩

/-- The remaining higher-order estimate, stated entirely on the frequency band. -/
def ec_frequency_budget : Prop :=
    ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 2 ≤ n → ∀ A : ℝ, 1 ≤ A →
      ∃ S C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, S ≤ R → 2 ≤ R → ∀ M N : ℕ,
        R/A ≤ M → (M : ℝ) ≤ A*R → R/A ≤ N → (N : ℝ) ≤ A*R →
        |ec_cyc W (fun _ : Fin n => ec_Pd M) (fun _ => ec_Qd N) -
          ec_cyc W (fun _ : Fin n => ec_Pc M) (fun _ => ec_Qc N)| ≤ C * Real.sqrt (Real.log R)

/-- Conditional assembly; the frequency estimate is not assumed by the original item. -/
theorem ec_edgec_main (hbudget : ec_frequency_budget) :
    ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 1 ≤ n → ∀ A : ℝ, 1 ≤ A → ∀ η > 0,
      ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ R₁ R₂ : ℕ, R / A ≤ R₁ → (R₁ : ℝ) ≤ A * R → R / A ≤ R₂ → (R₂ : ℝ) ≤ A * R →
      let k : ℤ → ℝ := fun d => if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d)
      let H : Matrix (Fin R₁) (Fin R₂) ℝ := fun u v => k ((u : ℤ) + (v : ℤ) + 1)
      |((H * H.transpose) ^ n).trace -
        SphereLib.Slepian.modelMoment n (2 * Real.pi * W * R₁) (2 * Real.pi * W * R₂)| ≤ η * Real.log R := by
  intro W hW hWt n hn A hA η hη
  by_cases h1 : n = 1
  · subst n
    exact ec_first W hW hWt A hA η hη
  obtain ⟨S, C, hC, h⟩ := hbudget W hW hWt n (by omega) A hA
  refine ⟨max S (max 2 (Real.exp ((C/η)^2))), ?_⟩
  intro R hR M N hMl hMu hNl hNu
  obtain ⟨hS, h2, he⟩ := max_le_iff.mp hR |>.imp_right max_le_iff.mp
  have hRp : 0 < R := by linarith
  have hlog : (C/η)^2 ≤ Real.log R := Real.exp_le_exp.mp (he.trans_eq (Real.exp_log hRp).symm)
  have hcs : C/η ≤ Real.sqrt (Real.log R) := by
    rw [← Real.sqrt_sq (div_nonneg hC hη.le)]
    exact Real.sqrt_le_sqrt hlog
  have hprod := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hcs) (Real.sqrt_nonneg (Real.log R))
  have hfin : C * Real.sqrt (Real.log R) ≤ η * Real.log R := by
    calc
      _ ≤ Real.sqrt (Real.log R) * η * Real.sqrt (Real.log R) := hprod
      _ = η * (Real.sqrt (Real.log R))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ((sq_nonneg _).trans hlog)]
  change |ec_trace W n M N - ec_scaled_model W n M N| ≤ _
  rw [ec_frequency_disc W hW n M N hn, ec_scaled_model, ec_frequency_cont W M N hW n]
  exact (h R hS h2 M N hMl hMu hNl hNu).trans hfin

noncomputable abbrev ec_comp (W : ℝ) :=
  SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)

lemma ec_rect_integrable (l r : ℝ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    MeasureTheory.IntegrableOn f (Set.Ioo l r ×ˢ Set.Ioo l r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

theorem ec_orthogonal_rect {ι : Type} [Fintype ι] [DecidableEq ι] (l r : ℝ)
    (F G : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (horth : ∀ i j, (∫ x in Set.Ioo l r, F i x * F j x) * (∫ y in Set.Ioo l r, G i y * G j y) =
      if i = j then 1 else 0) (a : ι → ℝ) :
    SphereLib.Analysis.hsNormSq (Set.Ioo l r) (Set.Ioo l r)
      (fun x y => ∑ i, a i * (F i x * G i y)) = ∑ i, a i ^ 2 := by
  let J := Set.Ioo l r
  let Z (i j : ι) (p : ℝ × ℝ) := a i * a j * ((F i p.1 * F j p.1) * (G i p.2 * G j p.2))
  have hZ (i j : ι) : MeasureTheory.Integrable (Z i j)
      (MeasureTheory.volume.restrict (J ×ˢ J)) := by
    apply ec_rect_integrable
    exact (continuous_const (y := a i * a j)).mul
      ((((hF i).comp continuous_fst).mul ((hF j).comp continuous_fst)).mul
      (((hG i).comp continuous_snd).mul ((hG j).comp continuous_snd)))
  have hz (p : ℝ × ℝ) : (∑ i, a i * (F i p.1 * G i p.2)) ^ 2 = ∑ i, ∑ j, Z i j p := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold Z; ring
  unfold SphereLib.Analysis.hsNormSq
  simp only [hz]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hZ i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hZ i j)]
  have h (j : ι) : (∫ p in J ×ˢ J, Z i j p) = if i = j then a i ^ 2 else 0 := by
    unfold Z
    rw [MeasureTheory.integral_const_mul,
      SphereLib.Slepian.Internal.CapFormBound.Proof.capform_setIntegral_prod_mul
        (fun x => F i x * F j x) (fun y => G i y * G j y) J J, horth i j]
    split_ifs with hij
    · subst j; ring
    · ring
  simp [h]

noncomputable def ec_cross (W : ℝ) (M N : ℕ) (i : Fin M) (j : Fin N) :=
  ec_gram (ec_band W) ec_hartley ec_hartley ((i.val : ℝ)+1) (-(j.val : ℝ))

lemma ec_comp_disc (W : ℝ) (M N : ℕ) (x y : ℝ) :
    ec_comp W (ec_Pd M) (ec_Qd N) x y =
      ∑ p : Fin M × Fin N, ec_cross W M N p.1 p.2 *
        (ec_hartley ((p.1.val : ℝ)+1) x * ec_hartley (-(p.2.val : ℝ)) y) := by
  let F (i : Fin M) := ec_hartley ((i.val : ℝ)+1)
  let G (j : Fin N) := ec_hartley (-(j.val : ℝ))
  let z (i : Fin M) (j : Fin N) (t : ℝ) := (F i x * G j y) * (F i t * G j t)
  have hi (i : Fin M) (j : Fin N) : MeasureTheory.Integrable (z i j) (ec_band W) := by
    exact ((show Continuous (z i j) by unfold z F G ec_hartley; fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc (a := -W) (b := W))).mono_set Set.Ioo_subset_Icc_self
  change (∫ t, (∑ j, G j y * G j t) * (∑ i, F i x * F i t) ∂ec_band W) = _
  have he (t : ℝ) : (∑ j, G j y * G j t) * (∑ i, F i x * F i t) = ∑ i, ∑ j, z i j t := by
    rw [mul_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [z]; ring
  simp only [he, Fintype.sum_prod_type]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold z
  rw [MeasureTheory.integral_const_mul, mul_comm]
  rfl

lemma ec_cross_eq (W : ℝ) (hW : 0 ≤ W) (M N : ℕ) (i : Fin M) (j : Fin N) :
    ec_cross W M N i j =
      Real.sin (2 * Real.pi * W * ((i.val : ℝ) + 1 + j.val)) /
        (Real.pi * ((i.val : ℝ) + 1 + j.val)) := by
  have h : 0 < (i.val : ℝ) + 1 + j.val := by positivity
  rw [ec_cross, ec_hartley_gram_set W hW, sub_neg_eq_add, ite_eq_right h.ne']

theorem ec_discrete_adjacent (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) (M N : ℕ) :
    let s := Set.Ioo (-W) W
    let K := ec_comp W (ec_Pd M) (ec_Qd N)
    SphereLib.Analysis.IsHS s s K ∧
      SphereLib.Analysis.hsNormSq s s K ≤ ec_trace W 1 M N := by
  intro s K
  let J := Set.Ioo (-(1/2 : ℝ)) (1/2)
  let F (p : Fin M × Fin N) := ec_hartley ((p.1.val : ℝ)+1)
  let G (p : Fin M × Fin N) := ec_hartley (-(p.2.val : ℝ))
  let a (p : Fin M × Fin N) := ec_cross W M N p.1 p.2
  let K' (x y : ℝ) := ∑ p, a p * (F p x * G p y)
  have hK : K = K' := funext fun x => funext fun y => ec_comp_disc W M N x y
  have hcF (p : Fin M × Fin N) : Continuous (F p) := by unfold F ec_hartley; fun_prop
  have hcG (p : Fin M × Fin N) : Continuous (G p) := by unfold G ec_hartley; fun_prop
  have hc : Continuous (Function.uncurry K') := by
    change Continuous (fun w : ℝ × ℝ => ∑ p, a p * (F p w.1 * G p w.2))
    fun_prop
  have horth (i j : Fin M × Fin N) :
      (∫ x in J, F i x * F j x) * (∫ y in J, G i y * G j y) =
        if i = j then 1 else 0 := by
    have ho (x y : ℤ) : (∫ u in J, ec_hartley (x : ℝ) u * ec_hartley (y : ℝ) u) =
      if x = y then 1 else 0 := by
      rw [← SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set _ _ _ (by norm_num : -(1/2:ℝ) ≤ 1/2)]
      exact ec_hartley_orthog x y
    have hf : (∫ x in J, F i x * F j x) = if i.1 = j.1 then 1 else 0 := by
      simpa [F, Fin.ext_iff] using ho ((i.1.val : ℤ)+1) ((j.1.val : ℤ)+1)
    have hg : (∫ x in J, G i x * G j x) = if i.2 = j.2 then 1 else 0 := by
      simpa [G, Fin.ext_iff] using ho (-(i.2.val : ℤ)) (-(j.2.val : ℤ))
    rw [hf, hg]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [Prod.ext_iff, h1, h2]
  have hsub : s ⊆ J := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hK]
  refine ⟨?_, ?_⟩
  · exact (MeasureTheory.memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).2
      (ec_rect_integrable _ _ _ (hc.pow 2))
  · calc
      _ ≤ SphereLib.Analysis.hsNormSq J J K' :=
        MeasureTheory.setIntegral_mono_set
          (ec_rect_integrable _ _ _ (hc.pow 2))
          (Filter.Eventually.of_forall (fun p => sq_nonneg (K' p.1 p.2)))
          (Filter.Eventually.of_forall (Set.prod_mono hsub hsub))
      _ = ∑ p, a p ^ 2 := ec_orthogonal_rect _ _ F G hcF hcG horth a
      _ = _ := by
        have he : ec_trace W 1 M N = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
              (Real.sin (2 * Real.pi * W * ((i:ℝ)+1+j))/(Real.pi*((i:ℝ)+1+j)))^2 := by
          simpa only [ec_trace, pow_one] using ec_hankel_discrete W M N
        rw [he]
        simp only [a, ec_cross_eq W hW.le, Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (Real.sin (2 * Real.pi * W * ((i:ℝ)+1+j))/(Real.pi*((i:ℝ)+1+j)))^2) N

theorem ec_discrete_adjacent_log (W A : ℝ) (hW : 0 < W) (hWt : W < 1/2) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ M N : ℕ,
      R/A ≤ M → (M : ℝ) ≤ A*R → R/A ≤ N →
      let s := Set.Ioo (-W) W
      SphereLib.Analysis.hsNormSq s s (ec_comp W (ec_Pd M) (ec_Qd N)) ≤
        Real.log R / (2*Real.pi^2) + C := by
  let a := 2*Real.pi*W
  have ha : 0 < a := by dsimp [a]; positivity
  have hπ : a < Real.pi := by
    dsimp [a]
    nlinarith [mul_pos Real.pi_pos (show 0 < 1-2*W by linarith)]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hπ
  let C := (1 / (2 * Real.pi^2)) * (3 + Real.log A + A^2 + 2 * (Real.sin a)⁻¹)
  have hlogA := Real.log_nonneg hA
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R hR M N hMl hMu hNl s
  have hRp : 0 < R := by linarith
  have hAp : 0 < A := by linarith
  have hM : 0 < M := by
    exact_mod_cast (div_pos hRp hAp).trans_le hMl
  have hh := (ec_discrete_adjacent W hW hWt M N).2
  refine hh.trans ?_
  have he := ec_hankel_discrete W M N
  have htr : ec_trace W 1 M N = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      (Real.sin (2 * Real.pi * W * ((i:ℝ)+1+j))/(Real.pi*((i:ℝ)+1+j)))^2 := by
    simpa only [ec_trace, pow_one] using he
  rw [htr]
  have hd := (abs_le.mp (ec_discrete_hs a A R hs hA hRp M N hM hMl hMu hNl)).2
  dsimp [a, C] at hd ⊢
  rw [div_eq_mul_inv, mul_comm (Real.log R)]
  simp only [one_div] at hd ⊢
  linarith [hd]

lemma ec_orth_bessel {ι : Type} [Fintype ι] [DecidableEq ι] (μ : MeasureTheory.Measure ℝ)
    (F : ι → ℝ → ℝ) (hF : ∀ i, MeasureTheory.MemLp (F i) 2 μ)
    (ho : ∀ i j, (∫ x, F i x * F j x ∂μ) = if i = j then 1 else 0)
    (f : ℝ → ℝ) (hf : MeasureTheory.MemLp f 2 μ) :
    (∑ i, (∫ x, f x * F i x ∂μ)^2) ≤ ∫ x, f x ^ 2 ∂μ := by
  let e (i : ι) := (hF i).toLp (F i)
  let g := hf.toLp f
  have hinner (u v : ℝ → ℝ) (hu : MeasureTheory.MemLp u 2 μ) (hv : MeasureTheory.MemLp v 2 μ) :
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have he : Orthonormal ℝ e := orthonormal_iff_ite.mpr (fun i j => (hinner _ _ _ _).trans (ho i j))
  have hh := SphereLib.Slepian.Internal.CapFormBound.Proof.capform_bessel e he g
  have hg (i : ι) : inner ℝ g (e i) = ∫ x, f x * F i x ∂μ := hinner _ _ _ _
  have hhg : inner ℝ g g = ∫ x, f x ^ 2 ∂μ := by
    simpa only [pow_two] using hinner f f hf hf
  simpa only [hg, hhg] using hh

lemma ec_band_bessel {ι : Type} [Fintype ι] [DecidableEq ι] (W : ℝ) (hWt : W < 1/2)
    (j : ι → ℤ) (hj : Function.Injective j) (f : ℝ → ℝ)
    (hf : MeasureTheory.MemLp f 2 (ec_band W)) :
    (∑ i, (∫ x, f x * ec_hartley (j i : ℝ) x ∂ec_band W)^2) ≤ ∫ x, f x ^ 2 ∂ec_band W := by
  let s := Set.Ioo (-W) W
  let J := Set.Ioo (-(1/2 : ℝ)) (1/2)
  let μ := MeasureTheory.volume.restrict J
  let F (i : ι) := ec_hartley (j i : ℝ)
  have hsub : s ⊆ J := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hμs : μ.restrict s = ec_band W := by
    change (MeasureTheory.volume.restrict J).restrict s = MeasureTheory.volume.restrict s
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
  have hFi (i : ι) : MeasureTheory.MemLp (F i) 2 μ := by
    have hμ : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hc : Continuous (F i) := by unfold F ec_hartley; fun_prop
    exact MeasureTheory.MemLp.of_bound hc.measurable.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using ec_hartley_bound (j i : ℝ) x)
  have he (i k : ι) : (∫ x, F i x * F k x ∂μ) = if i = k then 1 else 0 := by
    change (∫ x in J, ec_hartley (j i : ℝ) x * ec_hartley (j k : ℝ) x) = _
    rw [← SphereLib.Slepian.Internal.KernelForm.Proof.kform_interval_eq_set _ _ _ (by norm_num : -(1/2:ℝ) ≤ 1/2),
      ec_hartley_orthog]
    simp only [hj.eq_iff]
  have hfi : MeasureTheory.MemLp (s.indicator f) 2 μ :=
    (MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (by rwa [hμs])
  have hb := ec_orth_bessel μ F hFi he (s.indicator f) hfi
  have e1 (i : ι) (x : ℝ) : s.indicator f x * F i x = s.indicator (fun y => f y * F i y) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  have e2 (x : ℝ) : s.indicator f x ^ 2 = s.indicator (fun y => f y ^ 2) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  have hsm : MeasurableSet s := measurableSet_Ioo
  simpa only [e1, e2, MeasureTheory.integral_indicator hsm, hμs, F] using hb

lemma ec_band_hartley_mem (W t : ℝ) : MeasureTheory.MemLp (ec_hartley t) 2 (ec_band W) := by
  have hμ : MeasureTheory.IsFiniteMeasure (ec_band W) := MeasureTheory.isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hc : Continuous (ec_hartley t) := by unfold ec_hartley; fun_prop
  exact MeasureTheory.MemLp.of_bound hc.measurable.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using ec_hartley_bound t x)

theorem ec_band_gram_form {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ℝ) (hWt : W < 1/2) (j : ι → ℤ) (hj : Function.Injective j) :
    SphereLib.Analysis.FormBound (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (fun x y => ∑ i, ec_hartley (j i : ℝ) x * ec_hartley (j i : ℝ) y) 1 := by
  let s := Set.Ioo (-W) W
  let F (i : ι) := ec_hartley (j i : ℝ)
  intro f g hf hg
  have hmem (i : ι) := ec_band_hartley_mem W (j i : ℝ)
  have hi (i : ι) : MeasureTheory.Integrable
      (fun p : ℝ × ℝ => (f p.1 * F i p.1) * (g p.2 * F i p.2))
      (MeasureTheory.volume.restrict (s ×ˢ s)) := by
    have h := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.integrable3 s s f g
      (fun x y => F i x * F i y) hf hg
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.memLp_pair s s (F i) (F i) (hmem i) (hmem i))
    convert h using 1
    funext p
    ring
  have he (p : ℝ × ℝ) : f p.1 * (∑ i, F i p.1 * F i p.2) * g p.2 =
      ∑ i, (f p.1 * F i p.1) * (g p.2 * F i p.2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  change |∫ p in s ×ˢ s, f p.1 * (∑ i, F i p.1 * F i p.2) * g p.2| ≤ _
  simp only [he]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => hi i)]
  have hsplit (i : ι) := SphereLib.Slepian.Internal.CapFormBound.Proof.capform_setIntegral_prod_mul
    (fun x => f x * F i x) (fun y => g y * F i y) s s
  simp only [hsplit]
  simp only [one_mul]
  refine (SphereLib.Slepian.Internal.CapFormBound.Proof.capform_sum_cs
    (fun i => ∫ x in s, f x * F i x) (fun i => ∫ y in s, g y * F i y)).trans ?_
  gcongr
  · exact ec_band_bessel W hWt j hj f hf
  · exact ec_band_bessel W hWt j hj g hg

theorem ec_frequency_form_disc (W : ℝ) (hWt : W < 1/2) (M N : ℕ) :
    let s := Set.Ioo (-W) W
    SphereLib.Analysis.FormBound s s (ec_Pd M) 1 ∧
      SphereLib.Analysis.FormBound s s (ec_Qd N) 1 := by
  intro s
  have hM : Function.Injective (fun i : Fin M => (i.val : ℤ)+1) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel h
  have hN : Function.Injective (fun j : Fin N => -(j.val : ℤ)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast neg_injective h
  have hP : ec_Pd M = (fun x y => ∑ i : Fin M,
      ec_hartley ((((i.val : ℤ)+1 : ℤ) : ℝ)) x * ec_hartley ((((i.val : ℤ)+1 : ℤ) : ℝ)) y) := by
    funext x y
    simp [ec_Pd]
  have hQ : ec_Qd N = (fun x y => ∑ i : Fin N,
      ec_hartley (((-(i.val : ℤ)) : ℤ) : ℝ) x * ec_hartley (((-(i.val : ℤ)) : ℤ) : ℝ) y) := by
    funext x y
    simp [ec_Qd]
  rw [hP, hQ]
  exact ⟨ec_band_gram_form W hWt _ hM, ec_band_gram_form W hWt _ hN⟩

lemma ec_form_from_hs (s : Set ℝ) (K : ℝ → ℝ → ℝ) (hK : SphereLib.Analysis.IsHS s s K)
    (C : ℝ) (hC : 0 ≤ C) (h : SphereLib.Analysis.hsNormSq s s K ≤ C ^ 2) :
    SphereLib.Analysis.FormBound s s K C := by
  intro f g hf hg
  let μ := MeasureTheory.volume.restrict (s ×ˢ s)
  have hfg := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.memLp_pair s s f g hf hg
  have hcs := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_cs_measure μ
    (fun p => K p.1 p.2) (fun p => f p.1 * g p.2) hK hfg
  have hnorm : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyL2 μ
      (fun p => f p.1 * g p.2) =
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ y in s, g y ^ 2) := by
    unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyL2
    simp only [μ, mul_pow]
    rw [SphereLib.Slepian.Internal.CapFormBound.Proof.capform_setIntegral_prod_mul
      (fun x => f x ^ 2) (fun y => g y ^ 2) s s, Real.sqrt_mul (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
  have hk : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyL2 μ
      (fun p => K p.1 p.2) ≤ C := by
    change Real.sqrt (SphereLib.Analysis.hsNormSq s s K) ≤ C
    simpa only [Real.sqrt_sq hC] using Real.sqrt_le_sqrt h
  calc
    _ = |∫ p, K p.1 p.2 * (f p.1 * g p.2) ∂μ| := by congr 1; apply MeasureTheory.integral_congr_ae; filter_upwards with p; ring
    _ ≤ _ := hcs.trans (by rw [hnorm, ← mul_assoc]; gcongr)

lemma ec_form_sub (s : Set ℝ) (K E : ℝ → ℝ → ℝ) (hK : SphereLib.Analysis.IsHS s s K)
    (hE : SphereLib.Analysis.IsHS s s E) (a b : ℝ)
    (hFK : SphereLib.Analysis.FormBound s s K a) (hFE : SphereLib.Analysis.FormBound s s E b) :
    SphereLib.Analysis.FormBound s s (fun x y => K x y - E x y) (a+b) := by
  intro f g hf hg
  have hterm (T : ℝ → ℝ → ℝ) (hT : SphereLib.Analysis.IsHS s s T) :
      MeasureTheory.Integrable (fun p : ℝ × ℝ => f p.1 * T p.1 p.2 * g p.2)
        (MeasureTheory.volume.restrict (s ×ˢ s)) := by
    have h := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.integrable3 s s f g T hf hg hT
    convert h using 1
    funext p
    ring
  have he (p : ℝ × ℝ) : f p.1 * (K p.1 p.2 - E p.1 p.2) * g p.2 =
      f p.1 * K p.1 p.2 * g p.2 - f p.1 * E p.1 p.2 * g p.2 := by ring
  simp only [he]
  rw [MeasureTheory.integral_sub (hterm K hK) (hterm E hE)]
  exact (abs_sub _ _).trans ((add_le_add (hFK f g hf hg) (hFE f g hf hg)).trans_eq (by ring))

lemma ec_frequency_disc_isHS (W : ℝ) (M N : ℕ) :
    let s := Set.Ioo (-W) W
    SphereLib.Analysis.IsHS s s (ec_Pd M) ∧ SphereLib.Analysis.IsHS s s (ec_Qd N) := by
  have h (K : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry K)) :
      SphereLib.Analysis.IsHS (Set.Ioo (-W) W) (Set.Ioo (-W) W) K :=
    (MeasureTheory.memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).2
      (ec_rect_integrable _ _ _ (hc.pow 2))
  exact ⟨h _ (by unfold Function.uncurry ec_Pd ec_hartley; fun_prop),
    h _ (by unfold Function.uncurry ec_Qd ec_hartley; fun_prop)⟩

theorem ec_frequency_form_cont (W : ℝ) (hW : 0 < W) (hWt : W < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M N : ℕ,
      let s := Set.Ioo (-W) W
      SphereLib.Analysis.FormBound s s (ec_Pc M) C ∧
        SphereLib.Analysis.FormBound s s (ec_Qc N) C := by
  obtain ⟨B, hB, hb⟩ := ec_frequency_hs_error W hW hWt
  refine ⟨1+B, by linarith, ?_⟩
  intro M N s
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩⟩ := hb M N
  obtain ⟨hP, hQ⟩ := ec_frequency_disc_isHS W M N
  obtain ⟨hFp, hFq⟩ := ec_frequency_form_disc W hWt M N
  have eP : (fun x y => ec_Pd M x y - (ec_Pd M x y - ec_Pc M x y)) = ec_Pc M := by
    funext x y; ring
  have eQ : (fun x y => ec_Qd N x y - (ec_Qd N x y - ec_Qc N x y)) = ec_Qc N := by
    funext x y; ring
  rw [← eP, ← eQ]
  exact ⟨ec_form_sub s _ _ hP hp 1 B hFp (ec_form_from_hs s _ hp B hB hp'),
    ec_form_sub s _ _ hQ hq 1 B hFq (ec_form_from_hs s _ hq B hB hq')⟩

/-- Compress the pair at positions B 0, A 1 before bounding the mixed word. -/
theorem ec_mixed_pair_zero (n : ℕ) (s t : Set ℝ) (A B : Fin (n+2) → ℝ → ℝ → ℝ)
    (hA : ∀ i, SphereLib.Analysis.IsHS s t (A i))
    (hB : ∀ i, SphereLib.Analysis.IsHS s t (B i))
    (hFA : ∀ i ≠ 0, SphereLib.Analysis.FormBound s t (A i) 1)
    (hFB : ∀ i, SphereLib.Analysis.FormBound s t (B i) 1)
    (hPair : SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp t (B 0) (A 1))) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s t A B| ≤
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t (A 0) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp t (B 0) (A 1)) := by
  let e := (1 : Fin (n + 2)).succAbove
  let P := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp t (B 0) (A 1)
  let C := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyCollapse s t (B 0) (A 1) (B 1)
  let A' := A ∘ e
  let B' := Function.update (B ∘ e) 0 C
  have hz : (1 : Fin (n + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hE (i : Fin (n+1)) (hi : i ≠ 0) : e i ≠ 0 := Fin.succAbove_ne_zero hz hi
  have hC := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp_contract s t s P
    (fun y x => B 1 x y) hPair
    (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_hs_transpose s t _ (hB 1))
    (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_form_transpose s t _ (hFB 1))
  have hB' (i : Fin (n+1)) : SphereLib.Analysis.IsHS s t (B' i) := by
    by_cases hi : i = 0
    · subst i
      simpa only [B', Function.update_self] using (show SphereLib.Analysis.IsHS s t C from hC.1)
    · simpa [B', Function.update_of_ne hi] using hB (e i)
  have hc := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed_bound_zero n s t A' B'
    (fun j => hA (e j)) hB' (fun i hi => hFA _ (hE i hi))
    (fun i hi => by simpa only [B', Function.update_of_ne hi, Function.comp_apply] using hFB (e i))
  rw [SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed_collapse s t A B hA hB]
  change |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s t A' B'| ≤ _
  refine hc.trans ?_
  simp only [A', B', e, Function.comp_apply, Fin.one_succAbove_zero, Function.update_self]
  exact mul_le_mul_of_nonneg_left hC.2 (Real.sqrt_nonneg (SphereLib.Analysis.hsNormSq s t (A 0)))

theorem ec_mixed_rotate (n : ℕ) (s t : Set ℝ) (i : Fin (n+1))
    (A B : Fin (n+1) → ℝ → ℝ → ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s t A B =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s t
        (A ∘ Equiv.addRight i) (B ∘ Equiv.addRight i) := by
  let e : Equiv.Perm (Fin (n+1)) := Equiv.addRight i
  have hr (j : Fin (n+1)) : finRotate (n+1) (e j) = e (finRotate (n+1) j) := by
    simp only [finRotate_apply]
    exact add_right_comm j i 1
  change _ = SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s t (A ∘ e) (B ∘ e)
  rw [SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyGrouped,
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyGrouped]
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin (n+1) => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPair s t) e
  rw [← hmp.integral_comp' (g := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord A B)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with w
  symm
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyWord
  rw [← e.symm.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hrot : finRotate (n+1) (e.symm j) = e.symm (finRotate (n+1) j) := by
    apply e.injective
    rw [← hr, e.apply_symm_apply, e.apply_symm_apply]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq, hrot]
/-! ## Batch 1: scaling and composition algebra -/

lemma ec_hs_scale (s t : Set ℝ) (K : ℝ → ℝ → ℝ) (c : ℝ) :
    SphereLib.Analysis.hsNormSq s t (fun x y => c * K x y) = c ^ 2 * SphereLib.Analysis.hsNormSq s t K := by
  unfold SphereLib.Analysis.hsNormSq
  simp only [mul_pow]
  exact MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (s ×ˢ t)) (c ^ 2) _

lemma ec_cyHS_scale (s t : Set ℝ) (K : ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t (fun x y => c * K x y) =
      c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t K := by
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
  rw [ec_hs_scale, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg hc]

lemma ec_form_scale {s t : Set ℝ} {K : ℝ → ℝ → ℝ} {c : ℝ}
    (h : SphereLib.Analysis.FormBound s t K c) (hc : 0 < c) :
    SphereLib.Analysis.FormBound s t (fun x y => c⁻¹ * K x y) 1 := by
  intro f g hf hg
  have hkey (x y : ℝ) : f x * (c⁻¹ * K x y) * g y = c⁻¹ * (f x * K x y * g y) := by ring
  have h1 : (∫ p in s ×ˢ t, f p.1 * (c⁻¹ * K p.1 p.2) * g p.2) =
      c⁻¹ * (∫ p in s ×ˢ t, f p.1 * K p.1 p.2 * g p.2) := by
    simp only [hkey]
    exact MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (s ×ˢ t)) _ _
  have h2 := h f g hf hg
  rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hc), one_mul]
  have h3 : c⁻¹ * (c * Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ y in t, g y ^ 2)) =
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ y in t, g y ^ 2) := by
    field_simp [hc.ne']
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)

lemma ec_isHS_scale {s t : Set ℝ} {K : ℝ → ℝ → ℝ} {c : ℝ} (h : SphereLib.Analysis.IsHS s t K) :
    SphereLib.Analysis.IsHS s t (fun x y => c * K x y) := by
  change MeasureTheory.MemLp (fun p : ℝ × ℝ => c * K p.1 p.2) 2
    (MeasureTheory.volume.restrict (s ×ˢ t))
  exact MeasureTheory.MemLp.const_mul h c

lemma ec_isHS_scale_inv {s t : Set ℝ} {K : ℝ → ℝ → ℝ} {c : ℝ} (h : SphereLib.Analysis.IsHS s t K) :
    SphereLib.Analysis.IsHS s t (fun x y => c⁻¹ * K x y) :=
  ec_isHS_scale (c := c⁻¹) h

lemma ec_cyComp_scale_first (u : Set ℝ) (K L : ℝ → ℝ → ℝ) (c : ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u (fun a b => c * K a b) L =
      fun x y => c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K L x y := by
  funext x y
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp
  have h : (fun z => L y z * (c * K x z)) = (fun z => c * (L y z * K x z)) := by
    funext z; ring
  rw [h, MeasureTheory.integral_const_mul]

lemma ec_cyComp_scale_second (u : Set ℝ) (K L : ℝ → ℝ → ℝ) (c : ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K (fun a b => c * L a b) =
      fun x y => c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K L x y := by
  funext x y
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp
  have h : (fun z => (c * L y z) * K x z) = (fun z => c * (L y z * K x z)) := by
    funext z; ring
  rw [h, MeasureTheory.integral_const_mul]

lemma ec_cyComp_swap (u : Set ℝ) (K L : ℝ → ℝ → ℝ) :
    (fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K L y x) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u L K := by
  funext x y
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp
  exact MeasureTheory.integral_congr_ae (by filter_upwards [] with z; ring)

lemma ec_cyHS_transpose (s t : Set ℝ) (K : ℝ → ℝ → ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t (fun x y => K y x) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS t s K := by
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
  rw [SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws.hsNormSq_transpose]

lemma ec_cyComp_sub_second (u : Set ℝ) (K L1 L2 : ℝ → ℝ → ℝ)
    (h1 : ∀ x y, MeasureTheory.Integrable (fun z => L1 y z * K x z) (MeasureTheory.volume.restrict u))
    (h2 : ∀ x y, MeasureTheory.Integrable (fun z => L2 y z * K x z) (MeasureTheory.volume.restrict u)) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K (fun a b => L1 a b - L2 a b) =
      fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K L1 x y -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K L2 x y := by
  funext x y
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp
  have h : (fun z => (L1 y z - L2 y z) * K x z) =
      (fun z => L1 y z * K x z) - (fun z => L2 y z * K x z) := by
    funext z; rw [Pi.sub_apply]; ring
  rw [h]
  exact MeasureTheory.integral_sub (μ := MeasureTheory.volume.restrict u) (h1 x y) (h2 x y)

lemma ec_cyComp_sub_first (u : Set ℝ) (K1 K2 L : ℝ → ℝ → ℝ)
    (h1 : ∀ x y, MeasureTheory.Integrable (fun z => L y z * K1 x z) (MeasureTheory.volume.restrict u))
    (h2 : ∀ x y, MeasureTheory.Integrable (fun z => L y z * K2 x z) (MeasureTheory.volume.restrict u)) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u (fun a b => K1 a b - K2 a b) L =
      fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K1 L x y -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp u K2 L x y := by
  funext x y
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp
  have h : (fun z => L y z * (K1 x z - K2 x z)) =
      (fun z => L y z * K1 x z) - (fun z => L y z * K2 x z) := by
    funext z; rw [Pi.sub_apply]; ring
  rw [h]
  exact MeasureTheory.integral_sub (μ := MeasureTheory.volume.restrict u) (h1 x y) (h2 x y)
/-! ## Batch 2: mixed-word scaling and contraction with constants -/

lemma ec_cyMixed_scale (n : ℕ) (s : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ) (l m : Fin n → ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun i => fun x y => l i * A i x y) (fun i => fun x y => m i * B i x y) =
      (∏ i, l i * m i) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A B := by
  have hpt (w : (Fin n → ℝ) × (Fin n → ℝ)) :
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
          (fun i => fun x y => l i * A i x y) (fun i => fun x y => m i * B i x y) w =
        (∏ i, l i * m i) *
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B w := by
    unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
    have h : ∀ i : Fin n,
        (l i * A i (w.1 i) (w.2 i)) * (m i * B i (w.1 i) (w.2 (finRotate n i))) =
          (l i * m i) * (A i (w.1 i) (w.2 i) * B i (w.1 i) (w.2 (finRotate n i))) := by
      intro i; ring
    simp only [h]
    exact Finset.prod_mul_distrib
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
  have h2 : (∫ w, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
        (fun i => fun x y => l i * A i x y) (fun i => fun x y => m i * B i x y) w
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)) =
      (∫ w, (∏ i, l i * m i) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B w
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with w
    exact hpt w
  rw [h2, MeasureTheory.integral_const_mul]

lemma ec_comp_contract_right (s : Set ℝ) (K L : ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hK : SphereLib.Analysis.IsHS s s K) (hL : SphereLib.Analysis.IsHS s s L)
    (hb : SphereLib.Analysis.FormBound s s L c) :
    SphereLib.Analysis.IsHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K L) ∧
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K L) ≤
        c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s K := by
  have hL' : SphereLib.Analysis.IsHS s s (fun x y => c⁻¹ * L x y) :=
    ec_isHS_scale (c := c⁻¹) hL
  have hfb' : SphereLib.Analysis.FormBound s s (fun x y => c⁻¹ * L x y) 1 :=
    ec_form_scale hb hc
  have hcontract := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp_contract
    s s s K (fun x y => c⁻¹ * L x y) hK hL' hfb'
  have hsc : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K
        (fun a b => c * (c⁻¹ * L a b)) =
      fun x y => c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K
        (fun a b => c⁻¹ * L a b) x y :=
    ec_cyComp_scale_second s K (fun a b => c⁻¹ * L a b) c
  have hker : (fun a b => c * (c⁻¹ * L a b)) = L := by
    funext a b
    rw [← mul_assoc c c⁻¹ (L a b), mul_inv_cancel₀ hc.ne', one_mul]
  rw [hker] at hsc
  constructor
  · rw [hsc]
    exact ec_isHS_scale (K := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K
      (fun a b => c⁻¹ * L a b)) hcontract.1
  · rw [hsc, ec_cyHS_scale s s _ c hc.le]
    exact mul_le_mul_of_nonneg_left hcontract.2 hc.le

lemma ec_comp_contract_left (s : Set ℝ) (K L : ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hK : SphereLib.Analysis.IsHS s s K) (hL : SphereLib.Analysis.IsHS s s L)
    (hb : SphereLib.Analysis.FormBound s s K c) :
    SphereLib.Analysis.IsHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K L) ∧
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K L) ≤
        c * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s L := by
  have hswap : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s K L =
      fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s L K y x := by
    rw [ec_cyComp_swap]
  have h := ec_comp_contract_right s L K c hc hL hK hb
  constructor
  · rw [hswap]
    exact SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_hs_transpose s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s L K) h.1
  · rw [hswap, ec_cyHS_transpose]
    exact h.2
/-! ## Batch 3: odd rotation of the mixed word (swap of the two constant families) -/

lemma ec_piShift (n : ℕ) (u : Fin n → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (finRotate n)) u
      = (fun j => u ((finRotate n).symm j)) := by
  funext j
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]

lemma ec_odd_rotate (n : ℕ) (s : Set ℝ) (A B : Fin n → ℝ → ℝ → ℝ)
    (hA : ∀ i x y, A i x y = A i y x) (hB : ∀ i x y, B i x y = B i y x) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A B =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun i => B i) (fun i => A (finRotate n i)) := by
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
  set W2 : MeasurableEquiv ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (finRotate n)) with hW2def
  have hW2 : MeasureTheory.MeasurePreserving W2
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s) :=
    (MeasureTheory.MeasurePreserving.id
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPi n s)).prod
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_reindex s (finRotate n).symm)
  have hswap : MeasureTheory.MeasurePreserving Prod.swap
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s) :=
    MeasureTheory.Measure.measurePreserving_swap
      (μ := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPi n s)
      (ν := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyPi n s)
  have hW2app (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      W2 p = (p.1, fun j => p.2 ((finRotate n).symm j)) := by
    rw [hW2def]
    show (p.1, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (finRotate n)) p.2) = _
    rw [ec_piShift]
  have hpoint (w : (Fin n → ℝ) × (Fin n → ℝ)) :
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B
          (W2 (Prod.swap w)) =
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
          (fun i => B i) (fun i => A (finRotate n i)) w := by
    rcases w with ⟨u, v⟩
    show SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B
        (W2 (v, u)) = _
    rw [hW2app]
    unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
    have hsymm (i : Fin n) : (finRotate n).symm (finRotate n i) = i :=
      (finRotate n).symm_apply_apply i
    simp only [hsymm]
    have hfac (i : Fin n) :
        A i (v i) (u ((finRotate n).symm i)) * B i (v i) (u i) =
          B i (u i) (v i) * A i (u ((finRotate n).symm i)) (v i) := by
      rw [hA, hB]
      ring
    have h1 : (∏ i : Fin n, A i (v i) (u ((finRotate n).symm i)) * B i (v i) (u i)) =
        (∏ i : Fin n, B i (u i) (v i)) *
          (∏ i : Fin n, A i (u ((finRotate n).symm i)) (v i)) := by
      simp only [hfac]
      exact Finset.prod_mul_distrib
    have h2 : (∏ i : Fin n, A i (u ((finRotate n).symm i)) (v i)) =
        (∏ i : Fin n, A (finRotate n i) (u i) (v (finRotate n i))) := by
      have h := Equiv.prod_comp (finRotate n)
        (fun i => A i (u ((finRotate n).symm i)) (v i))
      simp only [Equiv.symm_apply_apply] at h
      exact h.symm
    rw [h1, h2]
    exact (Finset.prod_mul_distrib).symm
  have h2int := hW2.integral_comp'
    (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B)
  have h1int := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun z => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B (W2 z))
  calc
    (∫ w, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B w
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s))
        = (∫ w, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B (W2 w)
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)) := h2int.symm
    _ = (∫ w, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun A B
          (W2 (Prod.swap w))
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)) := h1int.symm
    _ = (∫ w, SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixedFun
          (fun i => B i) (fun i => A (finRotate n i)) w
        ∂(SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyBox n s s)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with w
      exact hpoint w
/-! ## Batch 4: squared triangle for cyHS, length transport, scaled pair lemma -/

lemma ec_cyHS_add (s t : Set ℝ) (K L : ℝ → ℝ → ℝ)
    (hK : SphereLib.Analysis.IsHS s t K) (hL : SphereLib.Analysis.IsHS s t L) :
    SphereLib.Analysis.hsNormSq s t (fun x y => K x y + L x y) ≤
      2 * SphereLib.Analysis.hsNormSq s t K + 2 * SphereLib.Analysis.hsNormSq s t L := by
  unfold SphereLib.Analysis.hsNormSq
  let μ := MeasureTheory.volume.restrict (s ×ˢ t)
  have hmK : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2) μ := hK.aestronglyMeasurable
  have hmL : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => L p.1 p.2) μ := hL.aestronglyMeasurable
  have iK : MeasureTheory.Integrable (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmK).mp hK
  have iL : MeasureTheory.Integrable (fun p : ℝ × ℝ => L p.1 p.2 ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmL).mp hL
  have i2K : MeasureTheory.Integrable (fun p : ℝ × ℝ => 2 * (K p.1 p.2) ^ 2) μ :=
    iK.const_mul 2
  have i2L : MeasureTheory.Integrable (fun p : ℝ × ℝ => 2 * (L p.1 p.2) ^ 2) μ :=
    iL.const_mul 2
  have hpt (p : ℝ × ℝ) : (K p.1 p.2 + L p.1 p.2) ^ 2 ≤
      2 * (K p.1 p.2) ^ 2 + 2 * (L p.1 p.2) ^ 2 := by
    have hsq : 0 ≤ (K p.1 p.2 - L p.1 p.2) ^ 2 := sq_nonneg _
    nlinarith
  have hmono : (∫ p in s ×ˢ t, (K p.1 p.2 + L p.1 p.2) ^ 2) ≤
      (∫ p in s ×ˢ t, 2 * (K p.1 p.2) ^ 2 + 2 * (L p.1 p.2) ^ 2) := by
    simp only [μ] at i2K i2L hpt ⊢
    refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
    · exact (MeasureTheory.memLp_two_iff_integrable_sq
        ((hK.add hL).aestronglyMeasurable)).mp (MeasureTheory.MemLp.add hK hL)
    · exact MeasureTheory.Integrable.add i2K i2L
    · filter_upwards [] with p
      exact hpt p
  calc
    (∫ p in s ×ˢ t, (K p.1 p.2 + L p.1 p.2) ^ 2)
        ≤ (∫ p in s ×ˢ t, 2 * (K p.1 p.2) ^ 2 + 2 * (L p.1 p.2) ^ 2) := hmono
    _ = (∫ p in s ×ˢ t, 2 * (K p.1 p.2) ^ 2) + (∫ p in s ×ˢ t, 2 * (L p.1 p.2) ^ 2) := by
      simp only [μ] at i2K i2L ⊢
      exact MeasureTheory.integral_add i2K i2L
    _ = 2 * (∫ p in s ×ˢ t, (K p.1 p.2) ^ 2) + 2 * (∫ p in s ×ˢ t, (L p.1 p.2) ^ 2) := by
      simp only [μ] at iK iL ⊢
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

lemma ec_cyMixed_len {m k : ℕ} (h : m = k) (s t : Set ℝ)
    (A : Fin m → ℝ → ℝ → ℝ) (B : Fin m → ℝ → ℝ → ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed (n := m) s t A B =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed (n := k) s t
        (fun i => A (Fin.cast h.symm i)) (fun i => B (Fin.cast h.symm i)) := by
  subst h
  simp only [Fin.cast_refl]
  rfl

lemma ec_pair_scaled (n : ℕ) (s : Set ℝ) (A B : Fin (n + 2) → ℝ → ℝ → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hA : ∀ i, SphereLib.Analysis.IsHS s s (A i)) (hB : ∀ i, SphereLib.Analysis.IsHS s s (B i))
    (hFA : ∀ i ≠ 0, SphereLib.Analysis.FormBound s s (A i) c)
    (hFB : ∀ i, SphereLib.Analysis.FormBound s s (B i) c)
    (hPair : SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1))) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A B| ≤
      c ^ (2 * n + 4) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  set A' : Fin (n + 2) → ℝ → ℝ → ℝ := fun i => fun x y => c⁻¹ * A i x y with hA'
  set B' : Fin (n + 2) → ℝ → ℝ → ℝ := fun i => fun x y => c⁻¹ * B i x y with hB'
  have hFA' : ∀ i ≠ 0, SphereLib.Analysis.FormBound s s (A' i) 1 := by
    intro i hi
    simp only [hA']
    exact ec_form_scale (hFA i hi) hc0
  have hFB' : ∀ i, SphereLib.Analysis.FormBound s s (B' i) 1 := by
    intro i
    simp only [hB']
    exact ec_form_scale (hFB i) hc0
  have hA's : ∀ i, SphereLib.Analysis.IsHS s s (A' i) := by
    intro i
    simp only [hA']
    exact ec_isHS_scale (c := c⁻¹) (hA i)
  have hB's : ∀ i, SphereLib.Analysis.IsHS s s (B' i) := by
    intro i
    simp only [hB']
    exact ec_isHS_scale (c := c⁻¹) (hB i)
  have h1c : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
        (fun a b => c⁻¹ * B 0 a b) (fun a b => c⁻¹ * A 1 a b) =
      fun x y => c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
        (fun a b => c⁻¹ * B 0 a b) (A 1) x y :=
    ec_cyComp_scale_second s (fun a b => c⁻¹ * B 0 a b) (A 1) c⁻¹
  have h2c : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
        (fun a b => c⁻¹ * B 0 a b) (A 1) =
      fun x y => c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1) x y :=
    ec_cyComp_scale_first s (B 0) (A 1) c⁻¹
  have hcompscale : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B' 0) (A' 1) =
      fun x y => (c⁻¹ * c⁻¹) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1) x y := by
    simp only [hA', hB']
    rw [h2c] at h1c
    have h3 : (fun x y => c⁻¹ * (c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1) x y))
        = (fun x y => (c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1) x y) := by
      funext x y
      ring
    rw [← h3]
    exact h1c
  have hPair' : SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B' 0) (A' 1)) := by
    rw [hcompscale]
    exact ec_isHS_scale hPair
  have hcore := ec_mixed_pair_zero n s s A' B'
    hA's hB's hFA' hFB' hPair'
  have hA'0 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A' 0) =
      c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) := by
    simp only [hA']
    exact ec_cyHS_scale s s (A 0) c⁻¹ (inv_nonneg.mpr hc0.le)
  have hpairhs : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B' 0) (A' 1)) =
      (c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) := by
    rw [hcompscale]
    exact ec_cyHS_scale s s _ (c⁻¹ * c⁻¹) (by positivity)
  have hcore' : |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A' B'| ≤
      (c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0)) *
        ((c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1))) := by
    rw [← hA'0, ← hpairhs]
    exact hcore
  have hAA' : A = fun i => fun x y => c * A' i x y := by
    funext i x y
    simp only [hA']
    rw [← mul_assoc c c⁻¹ (A i x y), mul_inv_cancel₀ hc0.ne', one_mul]
  have hBB' : B = fun i => fun x y => c * B' i x y := by
    funext i x y
    simp only [hB']
    rw [← mul_assoc c c⁻¹ (B i x y), mul_inv_cancel₀ hc0.ne', one_mul]
  have hscale : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A B =
      (∏ i : Fin (n + 2), c * c) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A' B' := by
    rw [hAA', hBB', ec_cyMixed_scale]
  have hprod : (∏ i : Fin (n + 2), c * c) = c ^ (2 * n + 4) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_add,
      show (n + 2) + (n + 2) = 2 * n + 4 by omega]
  have hX : 0 ≤ SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) :=
    Real.sqrt_nonneg _
  have hY : 0 ≤ SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) :=
    Real.sqrt_nonneg _
  rw [hscale, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i : Fin (n + 2), c * c), hprod]
  have hi : c⁻¹ ≤ 1 := (inv_le_one₀ hc0).mpr hc
  have hi2 : c⁻¹ * c⁻¹ ≤ 1 := by
    have hii := mul_le_mul hi hi (inv_nonneg.mpr hc0.le) zero_le_one
    simpa using hii
  have h1 : c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) ≤
      1 * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) :=
    mul_le_mul_of_nonneg_right hi hX
  have h2 : (c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) ≤
      1 * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) :=
    mul_le_mul_of_nonneg_right hi2 hY
  simp only [one_mul] at h1 h2
  have h3 : (c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0)) *
      ((c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1))) ≤
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)) :=
    mul_le_mul h1 h2 (by positivity) hX
  refine (mul_le_mul_of_nonneg_left hcore' (by positivity)).trans ?_
  have h4 : (c ^ (2 * n + 4)) *
      ((c⁻¹ * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0)) *
        ((c⁻¹ * c⁻¹) * SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1)))) ≤
      (c ^ (2 * n + 4)) *
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s (A 0) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s (B 0) (A 1))) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  simpa [mul_assoc] using h4
/-! ## Batch 5: telescoping a one-family change of slots -/

lemma ec_telescope_A (n : ℕ) (s : Set ℝ) (P p B : ℝ → ℝ → ℝ)
    (hP : SphereLib.Analysis.IsHS s s P) (hp : SphereLib.Analysis.IsHS s s p)
    (hB : SphereLib.Analysis.IsHS s s B) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun _ : Fin (n + 2) => P) (fun _ : Fin (n + 2) => B) -
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun _ : Fin (n + 2) => p) (fun _ : Fin (n + 2) => B)| ≤
      ∑ k : Fin (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (Function.update (fun i : Fin (n + 2) => if (i : ℕ) < k.val then p else P) k
            (fun x y => P x y - p x y)) (fun _ : Fin (n + 2) => B)| := by
  let C : ℕ → Fin (n + 2) → ℝ → ℝ → ℝ := fun m i => if (i : ℕ) < m then p else P
  have hC (m : ℕ) (i : Fin (n + 2)) : C m i = if (i : ℕ) < m then p else P := rfl
  have hC0 : C 0 = fun _ : Fin (n + 2) => P := by
    funext i
    show (if (i : ℕ) < 0 then p else P) = P
    rw [if_neg]
    intro h
    omega
  have hCn : C (n + 2) = fun _ : Fin (n + 2) => p := by
    funext i
    show (if (i : ℕ) < n + 2 then p else P) = p
    rw [if_pos i.isLt]
  have hIsC (m : ℕ) (i : Fin (n + 2)) : SphereLib.Analysis.IsHS s s (C m i) := by
    rw [hC]
    by_cases h : (i : ℕ) < m
    · rw [if_pos h]; exact hp
    · rw [if_neg h]; exact hP
  have hUp (k : Fin (n + 2)) : Function.update (C k.val) k P = C k.val := by
    funext i
    by_cases h : i = k
    · subst i
      rw [Function.update_self, hC, if_neg]
      intro h2; omega
    · rw [Function.update_of_ne h]
  have hUp2 (k : Fin (n + 2)) : Function.update (C k.val) k p = C (k.val + 1) := by
    funext i
    by_cases h : i = k
    · subst i
      simp only [Function.update_self]
      rw [hC, if_pos]
      omega
    · rw [Function.update_of_ne h, hC, hC]
      by_cases h2 : (i : ℕ) < k.val
      · rw [if_pos h2, if_pos]; omega
      · rw [if_neg h2, if_neg]; omega
  have hstep (k : Fin (n + 2)) :
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C k.val)
          (fun _ : Fin (n + 2) => B) -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (k.val + 1))
          (fun _ : Fin (n + 2) => B) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (Function.update (C k.val) k (fun x y => P x y - p x y))
        (fun _ : Fin (n + 2) => B) := by
    have hu := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_update_A s s
      (C k.val) (fun _ : Fin (n + 2) => B) k P p
      (hIsC k.val) (fun _ => hB) hP hp
    rw [hUp, hUp2] at hu
    exact hu
  have htel : ∀ m ≤ n + 2,
      |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C 0)
          (fun _ : Fin (n + 2) => B) -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C m)
          (fun _ : Fin (n + 2) => B)| ≤
        ∑ j ∈ Finset.range m,
          |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C j)
              (fun _ : Fin (n + 2) => B) -
            SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (j + 1))
              (fun _ : Fin (n + 2) => B)| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ n + 2 := by omega
      have h1 := ih hm'
      have h2 := hstep ⟨m, by omega⟩
      have hsplit : (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C 0)
          (fun _ : Fin (n + 2) => B) -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (m + 1))
          (fun _ : Fin (n + 2) => B)) =
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C 0)
            (fun _ : Fin (n + 2) => B) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C m)
            (fun _ : Fin (n + 2) => B)) +
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C m)
            (fun _ : Fin (n + 2) => B) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (m + 1))
            (fun _ : Fin (n + 2) => B)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [Finset.sum_range_succ]
      have h2' : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C m)
            (fun _ : Fin (n + 2) => B) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (m + 1))
            (fun _ : Fin (n + 2) => B) =
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (Function.update (C m) ⟨m, by omega⟩ (fun x y => P x y - p x y))
            (fun _ : Fin (n + 2) => B) := h2
      exact add_le_add h1 le_rfl
  have hfin := htel (n + 2) le_rfl
  rw [hC0, hCn] at hfin
  have hsum : (∑ j ∈ Finset.range (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C j)
            (fun _ : Fin (n + 2) => B) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (C (j + 1))
            (fun _ : Fin (n + 2) => B)|) =
      (∑ k : Fin (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (Function.update (fun i : Fin (n + 2) => if (i : ℕ) < k.val then p else P) k
            (fun x y => P x y - p x y)) (fun _ : Fin (n + 2) => B)|) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hstep]
  rw [hsum] at hfin
  exact hfin

lemma ec_telescope_B (n : ℕ) (s : Set ℝ) (P Q q : ℝ → ℝ → ℝ)
    (hP : SphereLib.Analysis.IsHS s s P) (hQ : SphereLib.Analysis.IsHS s s Q)
    (hq : SphereLib.Analysis.IsHS s s q) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun _ : Fin (n + 2) => P) (fun _ : Fin (n + 2) => Q) -
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun _ : Fin (n + 2) => P) (fun _ : Fin (n + 2) => q)| ≤
      ∑ k : Fin (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P)
          (Function.update (fun i : Fin (n + 2) => if (i : ℕ) < k.val then q else Q) k
            (fun x y => Q x y - q x y))| := by
  let C : ℕ → Fin (n + 2) → ℝ → ℝ → ℝ := fun m i => if (i : ℕ) < m then q else Q
  have hC (m : ℕ) (i : Fin (n + 2)) : C m i = if (i : ℕ) < m then q else Q := rfl
  have hC0 : C 0 = fun _ : Fin (n + 2) => Q := by
    funext i
    show (if (i : ℕ) < 0 then q else Q) = Q
    rw [if_neg]
    intro h
    omega
  have hCn : C (n + 2) = fun _ : Fin (n + 2) => q := by
    funext i
    show (if (i : ℕ) < n + 2 then q else Q) = q
    rw [if_pos i.isLt]
  have hIsC (m : ℕ) (i : Fin (n + 2)) : SphereLib.Analysis.IsHS s s (C m i) := by
    rw [hC]
    by_cases h : (i : ℕ) < m
    · rw [if_pos h]; exact hq
    · rw [if_neg h]; exact hQ
  have hUp (k : Fin (n + 2)) : Function.update (C k.val) k Q = C k.val := by
    funext i
    by_cases h : i = k
    · subst i
      rw [Function.update_self, hC, if_neg]
      intro h2; omega
    · rw [Function.update_of_ne h]
  have hUp2 (k : Fin (n + 2)) : Function.update (C k.val) k q = C (k.val + 1) := by
    funext i
    by_cases h : i = k
    · subst i
      simp only [Function.update_self]
      rw [hC, if_pos]
      omega
    · rw [Function.update_of_ne h, hC, hC]
      by_cases h2 : (i : ℕ) < k.val
      · rw [if_pos h2, if_pos]; omega
      · rw [if_neg h2, if_neg]; omega
  have hstep (k : Fin (n + 2)) :
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P) (C k.val) -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P) (C (k.val + 1)) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun _ : Fin (n + 2) => P)
        (Function.update (C k.val) k (fun x y => Q x y - q x y)) := by
    have hu := SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cy_update_B s s
      (fun _ : Fin (n + 2) => P) (C k.val) k Q q
      (fun _ => hP) (hIsC k.val) hQ hq
    rw [hUp, hUp2] at hu
    exact hu
  have htel : ∀ m ≤ n + 2,
      |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P) (C 0) -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P) (C m)| ≤
        ∑ j ∈ Finset.range m,
          |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
              (fun _ : Fin (n + 2) => P) (C j) -
            SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
              (fun _ : Fin (n + 2) => P) (C (j + 1))| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ n + 2 := by omega
      have h1 := ih hm'
      have h2 := hstep ⟨m, by omega⟩
      have hsplit : (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C 0) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C (m + 1))) =
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C 0) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C m)) +
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C m) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C (m + 1))) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [Finset.sum_range_succ]
      exact add_le_add h1 le_rfl
  have hfin := htel (n + 2) le_rfl
  rw [hC0, hCn] at hfin
  have hsum : (∑ j ∈ Finset.range (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C j) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
            (fun _ : Fin (n + 2) => P) (C (j + 1))|) =
      (∑ k : Fin (n + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
          (fun _ : Fin (n + 2) => P)
          (Function.update (fun i : Fin (n + 2) => if (i : ℕ) < k.val then q else Q) k
            (fun x y => Q x y - q x y))|) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hstep]
  rw [hsum] at hfin
  exact hfin
/-! ## Batch 6a: kernel symmetry, bounds, integrability helpers -/

lemma ec_Pd_symm (M : ℕ) (x y : ℝ) : ec_Pd M x y = ec_Pd M y x := by
  unfold ec_Pd
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma ec_Qd_symm (N : ℕ) (x y : ℝ) : ec_Qd N x y = ec_Qd N y x := by
  unfold ec_Qd
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma ec_Pc_symm (M : ℕ) (x y : ℝ) : ec_Pc M x y = ec_Pc M y x := by
  unfold ec_Pc ec_gram
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  ring

lemma ec_Qc_symm (N : ℕ) (x y : ℝ) : ec_Qc N x y = ec_Qc N y x := by
  unfold ec_Qc ec_gram
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  ring

lemma ec_Pd_bound (M : ℕ) (x y : ℝ) : |ec_Pd M x y| ≤ 4 * (M : ℝ) := by
  unfold ec_Pd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 4 (fun j _ => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (ec_hartley_bound _ _) (ec_hartley_bound _ _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      |>.trans (by norm_num)
  · simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring_nf
    linarith

lemma ec_Qd_bound (N : ℕ) (x y : ℝ) : |ec_Qd N x y| ≤ 4 * (N : ℝ) := by
  unfold ec_Qd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 4 (fun j _ => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (ec_hartley_bound _ _) (ec_hartley_bound _ _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      |>.trans (by norm_num)
  · simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring_nf
    linarith

lemma ec_Pc_bound (M : ℕ) (x y : ℝ) : |ec_Pc M x y| ≤ 4 * (M : ℝ) := by
  unfold ec_Pc ec_gram
  have hpt (u : ℝ) : |ec_hartley u x * ec_hartley u y| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (ec_hartley_bound _ _) (ec_hartley_bound _ _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2))
      |>.trans (by norm_num)
  have h1 := MeasureTheory.abs_integral_le_integral_abs
    (μ := MeasureTheory.volume.restrict (Set.Ioo 0 (M : ℝ)))
    (f := fun z => ec_hartley z x * ec_hartley z y)
  refine h1.trans ?_
  have hfin : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo 0 (M : ℝ))) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h2 : (∫ z in Set.Ioo 0 (M : ℝ), |ec_hartley z x * ec_hartley z y|)
      ≤ (∫ _z in Set.Ioo 0 (M : ℝ), (4 : ℝ)) := by
    refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
    · refine ec_bdd_int _ _ ?_ 4 ?_
      · exact (by unfold ec_hartley; fun_prop : Measurable (fun z : ℝ => |ec_hartley z x * ec_hartley z y|))
      · intro u; rw [abs_abs]; exact hpt u
    · refine ec_bdd_int _ _ ?_ 4 ?_
      · exact (by fun_prop : Measurable (fun _ : ℝ => (4 : ℝ)))
      · intro u; norm_num
    · filter_upwards [] with u
      exact hpt u
  refine h2.trans ?_
  have h3 : (∫ _z in Set.Ioo 0 (M : ℝ), (4 : ℝ)) = (4 : ℝ) * (M : ℝ) := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le (Nat.cast_nonneg M), smul_eq_mul]
    push_cast
    ring
  linarith

lemma ec_Qc_bound (N : ℕ) (x y : ℝ) : |ec_Qc N x y| ≤ 4 * (N : ℝ) := by
  unfold ec_Qc ec_gram
  have hpt (u : ℝ) : |ec_hartley (-u) x * ec_hartley (-u) y| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (ec_hartley_bound _ _) (ec_hartley_bound _ _) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2))
      |>.trans (by norm_num)
  have h1 := MeasureTheory.abs_integral_le_integral_abs
    (μ := MeasureTheory.volume.restrict (Set.Ioo 0 (N : ℝ)))
    (f := fun z => ec_hartley (-z) x * ec_hartley (-z) y)
  refine h1.trans ?_
  have hfin : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo 0 (N : ℝ))) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h2 : (∫ z in Set.Ioo 0 (N : ℝ), |ec_hartley (-z) x * ec_hartley (-z) y|)
      ≤ (∫ _z in Set.Ioo 0 (N : ℝ), (4 : ℝ)) := by
    refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
    · refine ec_bdd_int _ _ ?_ 4 ?_
      · exact (by unfold ec_hartley; fun_prop : Measurable (fun z : ℝ => |ec_hartley (-z) x * ec_hartley (-z) y|))
      · intro u; rw [abs_abs]; exact hpt u
    · refine ec_bdd_int _ _ ?_ 4 ?_
      · exact (by fun_prop : Measurable (fun _ : ℝ => (4 : ℝ)))
      · intro u; norm_num
    · filter_upwards [] with u
      exact hpt u
  refine h2.trans ?_
  have h3 : (∫ _z in Set.Ioo 0 (N : ℝ), (4 : ℝ)) = (4 : ℝ) * (N : ℝ) := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le (Nat.cast_nonneg N), smul_eq_mul]
    push_cast
    ring
  linarith

lemma ec_prod_int (l r : ℝ) (K L : ℝ → ℝ → ℝ)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (BK BL : ℝ) (hBK : ∀ x y, |K x y| ≤ BK) (hBL : ∀ x y, |L x y| ≤ BL) (x y : ℝ) :
    MeasureTheory.Integrable (fun z => L y z * K x z) (MeasureTheory.volume.restrict (Set.Ioo l r)) := by
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo l r)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine ec_bdd_int (μ := MeasureTheory.volume.restrict (Set.Ioo l r)) _ ?_ (BL * BK) ?_
  · have hm1 : Measurable (fun z : ℝ => (y, z)) := measurable_const.prodMk measurable_id
    have hm2 : Measurable (fun z : ℝ => (x, z)) := measurable_const.prodMk measurable_id
    exact (hL.comp hm1).mul (hK.comp hm2)
  · intro z
    rw [abs_mul]
    exact mul_le_mul (hBL y z) (hBK x z) (abs_nonneg _) (le_trans (abs_nonneg _) (hBL y z))

lemma ec_cyHS_neg (s t : Set ℝ) (K : ℝ → ℝ → ℝ) :
    SphereLib.Analysis.hsNormSq s t (fun x y => - K x y) = SphereLib.Analysis.hsNormSq s t K := by
  unfold SphereLib.Analysis.hsNormSq
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  ring

lemma ec_cyHS_sub (s t : Set ℝ) (K L : ℝ → ℝ → ℝ)
    (hK : SphereLib.Analysis.IsHS s t K) (hL : SphereLib.Analysis.IsHS s t L) :
    SphereLib.Analysis.hsNormSq s t (fun x y => K x y - L x y) ≤
      2 * SphereLib.Analysis.hsNormSq s t K + 2 * SphereLib.Analysis.hsNormSq s t L := by
  have hL' : SphereLib.Analysis.IsHS s t (fun x y => - L x y) := by
    change MeasureTheory.MemLp (fun p : ℝ × ℝ => - L p.1 p.2) 2 _
    exact MeasureTheory.MemLp.neg hL
  have h := ec_cyHS_add s t K (fun x y => - L x y) hK hL'
  have he : (fun x y => K x y + - L x y) = (fun x y => K x y - L x y) := by
    funext x y; ring
  rw [he, ec_cyHS_neg] at h
  exact h

lemma ec_form_mono {s t : Set ℝ} {K : ℝ → ℝ → ℝ} {c d : ℝ}
    (h : SphereLib.Analysis.FormBound s t K c) (hcd : c ≤ d) :
    SphereLib.Analysis.FormBound s t K d := by
  intro f g hf hg
  refine (h f g hf hg).trans ?_
  have hA : 0 ≤ Real.sqrt (∫ x in s, f x ^ 2) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (∫ y in t, g y ^ 2) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcd hA) hB

lemma ec_isHS_sub {s t : Set ℝ} {K L : ℝ → ℝ → ℝ}
    (hK : SphereLib.Analysis.IsHS s t K) (hL : SphereLib.Analysis.IsHS s t L) :
    SphereLib.Analysis.IsHS s t (fun x y => K x y - L x y) :=
  MeasureTheory.MemLp.sub hK hL

lemma ec_sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
/-! ## Batch 6b: uniform pair bounds, per-term bounds, and the frequency budget -/

lemma ec_hs_nonneg (s t : Set ℝ) (K : ℝ → ℝ → ℝ) :
    0 ≤ SphereLib.Analysis.hsNormSq s t K := by
  unfold SphereLib.Analysis.hsNormSq
  exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

lemma ec_cyHS_sq (s t : Set ℝ) (K : ℝ → ℝ → ℝ) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t K ^ 2 =
      SphereLib.Analysis.hsNormSq s t K := by
  unfold SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
  exact Real.sq_sqrt (ec_hs_nonneg s t K)

lemma ec_sq_le {a b : ℝ} (h : a ≤ b) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

lemma ec_cyHS_le_sqrt (s t : Set ℝ) (K : ℝ → ℝ → ℝ) (X : ℝ)
    (h : SphereLib.Analysis.hsNormSq s t K ≤ X) :
    SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s t K ≤ Real.sqrt X :=
  Real.sqrt_le_sqrt h

lemma ec_pair_sqrt_bound (U0 Bd C0 : ℝ) (hU0 : 0 ≤ U0) (hBd : 0 ≤ Bd) (hC0 : 0 ≤ C0) :
    Bd ≤ Real.sqrt (4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2)) := by
  have h : Bd ^ 2 ≤ 4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) := by nlinarith
  have hnn : 0 ≤ 4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) := by positivity
  exact (Real.le_sqrt hBd hnn).mpr h

lemma ec_pair_sqrt_bound2 (U0 Bd C0 : ℝ) (hU0 : 0 ≤ U0) (hBd : 0 ≤ Bd) (hC0 : 0 ≤ C0) :
    C0 * Bd ≤ Real.sqrt (4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2)) := by
  have h : (C0 * Bd) ^ 2 ≤ 4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) := by nlinarith
  have hnn : 0 ≤ 4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) := by positivity
  have hnn2 : 0 ≤ C0 * Bd := mul_nonneg hC0 hBd
  exact (Real.le_sqrt hnn2 hnn).mpr h

/-- Uniform bound for the four adjacent pair compositions. -/
lemma ec_pair4 (s : Set ℝ) (P p Q q' DP DQ : ℝ → ℝ → ℝ) (Bd C0 U0 : ℝ)
    (hDP : ∀ x y, DP x y = P x y - p x y) (hDQ : ∀ x y, DQ x y = Q x y - q' x y)
    (hBd : 0 ≤ Bd) (hC0 : 1 ≤ C0) (hU0 : 0 ≤ U0)
    (hP : SphereLib.Analysis.IsHS s s P) (hp : SphereLib.Analysis.IsHS s s p)
    (hQ : SphereLib.Analysis.IsHS s s Q) (hq : SphereLib.Analysis.IsHS s s q')
    (hDPi : SphereLib.Analysis.IsHS s s DP) (hDQi : SphereLib.Analysis.IsHS s s DQ)
    (hDPb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s DP ≤ Bd)
    (hDQb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s DQ ≤ Bd)
    (hFP : SphereLib.Analysis.FormBound s s P 1) (hFQ : SphereLib.Analysis.FormBound s s Q 1)
    (hFp : SphereLib.Analysis.FormBound s s p C0) (hFq : SphereLib.Analysis.FormBound s s q' C0)
    (hadj : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P Q) ≤ U0)
    (iPQ : ∀ x y, MeasureTheory.Integrable (fun z => P y z * Q x z)
      (MeasureTheory.volume.restrict s))
    (iDPQ : ∀ x y, MeasureTheory.Integrable (fun z => DP y z * Q x z)
      (MeasureTheory.volume.restrict s))
    (iQp : ∀ x y, MeasureTheory.Integrable (fun z => Q y z * p x z)
      (MeasureTheory.volume.restrict s))
    (iDQp : ∀ x y, MeasureTheory.Integrable (fun z => DQ y z * p x z)
      (MeasureTheory.volume.restrict s)) :
    SphereLib.Analysis.hsNormSq s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q P) ≤
      4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) ∧
    SphereLib.Analysis.hsNormSq s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q p) ≤
      4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) ∧
    SphereLib.Analysis.hsNormSq s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p Q) ≤
      4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) ∧
    SphereLib.Analysis.hsNormSq s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p q') ≤
      4 * (U0 + Bd ^ 2 + (C0 * Bd) ^ 2) := by
  have hC0pos : 0 < C0 := lt_of_lt_of_le one_pos hC0
  have hBd2 : 0 ≤ Bd ^ 2 := sq_nonneg Bd
  have hC2 : 0 ≤ (C0 * Bd) ^ 2 := sq_nonneg _
  have hQP : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q P) ≤ U0 := by
    rw [← ec_cyComp_swap s P Q]
    rw [SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws.hsNormSq_transpose s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P Q)]
    exact hadj
  have cQP := ec_comp_contract_right s Q P 1 (by norm_num) hQ hP hFP
  have cQDP := ec_comp_contract_left s Q DP 1 (by norm_num) hQ hDPi hFQ
  have cpQ := ec_comp_contract_right s p Q 1 (by norm_num) hp hQ hFQ
  have cpDQ := ec_comp_contract_left s p DQ C0 hC0pos hp hDQi hFp
  have hQDP : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q DP) ≤ Bd ^ 2 := by
    have h1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q DP) ≤ Bd := by
      have h := cQDP.2
      rw [one_mul] at h
      exact h.trans hDPb
    have h2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q DP) ^ 2 ≤ Bd ^ 2 :=
      ec_sq_le h1 (Real.sqrt_nonneg _) hBd
    rwa [ec_cyHS_sq] at h2
  have hDQp : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p DQ) ≤ (C0 * Bd) ^ 2 := by
    have h1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p DQ) ≤ C0 * Bd :=
      cpDQ.2.trans (mul_le_mul_of_nonneg_left hDQb (le_of_lt hC0pos))
    have h2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p DQ) ^ 2 ≤ (C0 * Bd) ^ 2 :=
      ec_sq_le h1 (Real.sqrt_nonneg _) (by positivity)
    rwa [ec_cyHS_sq] at h2
  have heP : (fun a b => P a b - DP a b) = p := by
    funext a b
    rw [hDP a b]
    ring
  have hQpEQ : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q p =
      fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q P x y -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q DP x y := by
    rw [← heP]
    exact ec_cyComp_sub_second s Q P DP iPQ iDPQ
  have hQp : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q p) ≤ 2 * U0 + 2 * Bd ^ 2 := by
    rw [hQpEQ]
    refine (ec_cyHS_sub s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q P)
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q DP)
        cQP.1 cQDP.1).trans ?_
    linarith [hQP, hQDP]
  have hpQ : SphereLib.Analysis.hsNormSq s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p Q) ≤ 2 * U0 + 2 * Bd ^ 2 := by
    rw [← ec_cyComp_swap s Q p]
    rw [SphereLib.Internal.Interval.HilbertSchmidtCompositionLaws.hsNormSq_transpose s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q p)]
    exact hQp
  have heQ : (fun a b => Q a b - DQ a b) = q' := by
    funext a b
    rw [hDQ a b]
    ring
  have hpqEQ : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p q' =
      fun x y => SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p Q x y -
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p DQ x y := by
    rw [← heQ]
    exact ec_cyComp_sub_second s p Q DQ iQp iDQp
  have hpq' : SphereLib.Analysis.hsNormSq s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p q') ≤
      4 * U0 + 4 * Bd ^ 2 + 2 * (C0 * Bd) ^ 2 := by
    rw [hpqEQ]
    refine (ec_cyHS_sub s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p Q)
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s p DQ)
        cpQ.1 cpDQ.1).trans ?_
    linarith [hpQ, hDQp]
  refine ⟨hQP.trans ?_, hQp.trans ?_, hpQ.trans ?_, hpq'.trans ?_⟩ <;>
    nlinarith [hBd2, hC2, hU0]

/-- One telescope term with the exceptional factor in the first family. -/
lemma ec_termA (m : ℕ) (s : Set ℝ) (P p Q : ℝ → ℝ → ℝ) (c Bd U : ℝ)
    (hc : 1 ≤ c) (hBd : 0 ≤ Bd) (hU : 0 ≤ U)
    (hP : SphereLib.Analysis.IsHS s s P) (hp : SphereLib.Analysis.IsHS s s p)
    (hQ : SphereLib.Analysis.IsHS s s Q)
    (hDPi : SphereLib.Analysis.IsHS s s (fun x y => P x y - p x y))
    (hFP : SphereLib.Analysis.FormBound s s P c) (hFp : SphereLib.Analysis.FormBound s s p c)
    (hFDP : SphereLib.Analysis.FormBound s s (fun x y => P x y - p x y) c)
    (hFQ : SphereLib.Analysis.FormBound s s Q c)
    (hDPb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (fun x y => P x y - p x y) ≤ Bd)
    (hPA : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q (fun x y => P x y - p x y)) ≤ U)
    (hPB : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q P) ≤ U)
    (hPp : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q p) ≤ U)
    (k : Fin (m + 2)) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (Function.update (fun i : Fin (m + 2) => if (i : ℕ) < k.val then p else P) k
          (fun x y => P x y - p x y)) (fun _ : Fin (m + 2) => Q)| ≤
      c ^ (2 * m + 4) * Bd * U := by
  set A0 : Fin (m + 2) → ℝ → ℝ → ℝ :=
    Function.update (fun i : Fin (m + 2) => if (i : ℕ) < k.val then p else P) k
      (fun x y => P x y - p x y) with hA0
  set B0 : Fin (m + 2) → ℝ → ℝ → ℝ := (fun _ => Q) with hB0
  have hIsA (i : Fin (m + 2)) : SphereLib.Analysis.IsHS s s (A0 i) := by
    rw [hA0]
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      exact ec_isHS_sub hP hp
    · rw [Function.update_of_ne hi]
      by_cases hlt : (i : ℕ) < k.val
      · rw [if_pos hlt]; exact hp
      · rw [if_neg hlt]; exact hP
  have hFA (i : Fin (m + 2)) : SphereLib.Analysis.FormBound s s (A0 i) c := by
    rw [hA0]
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      exact hFDP
    · rw [Function.update_of_ne hi]
      by_cases hlt : (i : ℕ) < k.val
      · rw [if_pos hlt]; exact hFp
      · rw [if_neg hlt]; exact hFP
  have hA00 : A0 (Equiv.addRight k (0 : Fin (m + 2))) = (fun x y => P x y - p x y) := by
    show A0 (0 + k) = _
    rw [zero_add, hA0]
    simp only [Function.update_self]
  have hPairIs : SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q
        (A0 (Equiv.addRight k (1 : Fin (m + 2))))) :=
    (ec_comp_contract_right s Q (A0 (Equiv.addRight k (1 : Fin (m + 2)))) c
      (lt_of_lt_of_le one_pos hc) hQ (hIsA _) (hFA _)).1
  have hrot : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s A0 B0 =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (A0 ∘ Equiv.addRight k) (B0 ∘ Equiv.addRight k) :=
    ec_mixed_rotate (m + 1) s s k A0 B0
  have hcore : |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
      (A0 ∘ Equiv.addRight k) (B0 ∘ Equiv.addRight k)| ≤ c ^ (2 * m + 4) * Bd * U := by
    have hps := ec_pair_scaled m s (A0 ∘ Equiv.addRight k) (B0 ∘ Equiv.addRight k) c hc
      (fun i => hIsA (Equiv.addRight k i)) (fun i => hQ) (fun i _ => hFA _) (fun i => hFQ) hPairIs
    have hb1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        ((A0 ∘ Equiv.addRight k) 0) ≤ Bd := by
      show SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (A0 (Equiv.addRight k (0 : Fin (m + 2)))) ≤ Bd
      rw [hA00]
      exact hDPb
    have hb2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
          ((B0 ∘ Equiv.addRight k) 0) ((A0 ∘ Equiv.addRight k) 1)) ≤ U := by
      show SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s Q
            (A0 (Equiv.addRight k (1 : Fin (m + 2))))) ≤ U
      by_cases h : Equiv.addRight k (1 : Fin (m + 2)) = k
      · rw [h, hA0]
        simp only [Function.update_self]
        exact hPA
      · rw [hA0, Function.update_of_ne h]
        by_cases hlt : ((Equiv.addRight k (1 : Fin (m + 2))) : ℕ) < k.val
        · rw [if_pos hlt]; exact hPp
        · rw [if_neg hlt]; exact hPB
    have h1 : c ^ (2 * m + 4) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          ((A0 ∘ Equiv.addRight k) 0) ≤ c ^ (2 * m + 4) * Bd :=
      mul_le_mul_of_nonneg_left hb1 (pow_nonneg (by positivity) _)
    refine hps.trans ?_
    exact mul_le_mul h1 hb2 (Real.sqrt_nonneg _) (by positivity)
  rw [hrot]
  exact hcore

/-- One telescope term with the exceptional factor in the second family. -/
lemma ec_termB (m : ℕ) (s : Set ℝ) (P Q q' : ℝ → ℝ → ℝ) (c Bd U : ℝ)
    (hc : 1 ≤ c) (hBd : 0 ≤ Bd) (hU : 0 ≤ U)
    (hPs : ∀ x y, P x y = P y x) (hQs : ∀ x y, Q x y = Q y x)
    (hqs : ∀ x y, q' x y = q' y x)
    (hP : SphereLib.Analysis.IsHS s s P) (hQ : SphereLib.Analysis.IsHS s s Q)
    (hq : SphereLib.Analysis.IsHS s s q')
    (hDQi : SphereLib.Analysis.IsHS s s (fun x y => Q x y - q' x y))
    (hFP : SphereLib.Analysis.FormBound s s P c) (hFQ : SphereLib.Analysis.FormBound s s Q c)
    (hFq : SphereLib.Analysis.FormBound s s q' c)
    (hFDQ : SphereLib.Analysis.FormBound s s (fun x y => Q x y - q' x y) c)
    (hDQb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (fun x y => Q x y - q' x y) ≤ Bd)
    (hPA : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P (fun x y => Q x y - q' x y)) ≤ U)
    (hPB : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P Q) ≤ U)
    (hPq : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P q') ≤ U)
    (k : Fin (m + 2)) :
    |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s (fun _ : Fin (m + 2) => P)
        (Function.update (fun i : Fin (m + 2) => if (i : ℕ) < k.val then q' else Q) k
          (fun x y => Q x y - q' x y))| ≤ c ^ (2 * m + 4) * Bd * U := by
  set A0 : Fin (m + 2) → ℝ → ℝ → ℝ := (fun _ => P) with hA0
  set B0 : Fin (m + 2) → ℝ → ℝ → ℝ :=
    Function.update (fun i : Fin (m + 2) => if (i : ℕ) < k.val then q' else Q) k
      (fun x y => Q x y - q' x y) with hB0
  have hIsB (i : Fin (m + 2)) : SphereLib.Analysis.IsHS s s (B0 i) := by
    rw [hB0]
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      exact ec_isHS_sub hQ hq
    · rw [Function.update_of_ne hi]
      by_cases hlt : (i : ℕ) < k.val
      · rw [if_pos hlt]; exact hq
      · rw [if_neg hlt]; exact hQ
  have hFB (i : Fin (m + 2)) : SphereLib.Analysis.FormBound s s (B0 i) c := by
    rw [hB0]
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      exact hFDQ
    · rw [Function.update_of_ne hi]
      by_cases hlt : (i : ℕ) < k.val
      · rw [if_pos hlt]; exact hFq
      · rw [if_neg hlt]; exact hFQ
  have hB0s : ∀ i x y, B0 i x y = B0 i y x := by
    intro i x y
    rw [hB0]
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self]
      show Q x y - q' x y = Q y x - q' y x
      rw [hQs x y, hqs x y]
    · rw [Function.update_of_ne hi]
      by_cases hlt : (i : ℕ) < k.val
      · rw [if_pos hlt]; exact hqs x y
      · rw [if_neg hlt]; exact hQs x y
  have hAs : ∀ i x y, A0 i x y = A0 i y x := by
    intro i x y
    rw [hA0]
    exact hPs x y
  have hodd := ec_odd_rotate (m + 2) s A0 B0 hAs hB0s
  have hrot : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        (fun i : Fin (m + 2) => B0 i) (fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        ((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k)
        ((fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) ∘ Equiv.addRight k) :=
    ec_mixed_rotate (m + 1) s s k (fun i : Fin (m + 2) => B0 i)
      (fun i : Fin (m + 2) => A0 (finRotate (m + 2) i))
  have hPairIs : SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
        (((fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) ∘ Equiv.addRight k) 0)
        (((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k) 1)) := by
    show SphereLib.Analysis.IsHS s s
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P
        (B0 (Equiv.addRight k (1 : Fin (m + 2)))))
    by_cases h : Equiv.addRight k (1 : Fin (m + 2)) = k
    · rw [h, hB0]
      simp only [Function.update_self]
      exact (ec_comp_contract_right s P (fun x y => Q x y - q' x y) c
        (lt_of_lt_of_le one_pos hc) hP (ec_isHS_sub hQ hq) hFDQ).1
    · rw [hB0, Function.update_of_ne h]
      by_cases hlt : ((Equiv.addRight k (1 : Fin (m + 2))) : ℕ) < k.val
      · rw [if_pos hlt]
        exact (ec_comp_contract_right s P q' c (lt_of_lt_of_le one_pos hc) hP hq hFq).1
      · rw [if_neg hlt]
        exact (ec_comp_contract_right s P Q c (lt_of_lt_of_le one_pos hc) hP hQ hFQ).1
  have hcore : |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed s s
        ((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k)
        ((fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) ∘ Equiv.addRight k)| ≤
      c ^ (2 * m + 4) * Bd * U := by
    have hps := ec_pair_scaled m s
      ((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k)
      ((fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) ∘ Equiv.addRight k) c hc
      (fun i => hIsB (Equiv.addRight k i)) (fun i => hP) (fun i _ => hFB _)
      (fun i => hFP) hPairIs
    have hb1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k) 0) ≤ Bd := by
      show SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (B0 (0 + k)) ≤ Bd
      rw [zero_add, hB0]
      simp only [Function.update_self]
      exact hDQb
    have hb2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s
          (((fun i : Fin (m + 2) => A0 (finRotate (m + 2) i)) ∘ Equiv.addRight k) 0)
          (((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k) 1)) ≤ U := by
      show SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp s P
            (B0 (1 + k))) ≤ U
      by_cases h : (1 + k : Fin (m + 2)) = k
      · rw [h, hB0]
        simp only [Function.update_self]
        exact hPA
      · rw [hB0, Function.update_of_ne h]
        by_cases hlt : ((1 + k : Fin (m + 2)) : ℕ) < k.val
        · rw [if_pos hlt]; exact hPq
        · rw [if_neg hlt]; exact hPB
    have h1 : c ^ (2 * m + 4) *
        SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS s s
          (((fun i : Fin (m + 2) => B0 i) ∘ Equiv.addRight k) 0) ≤ c ^ (2 * m + 4) * Bd :=
      mul_le_mul_of_nonneg_left hb1 (pow_nonneg (by positivity) _)
    refine hps.trans ?_
    exact mul_le_mul h1 hb2 (Real.sqrt_nonneg _) (by positivity)
  rw [hodd, hrot]
  exact hcore

theorem ec_budget : ec_frequency_budget := by
  intro W hW hWt n hn A hA
  obtain ⟨Bd, hBd0, hBd⟩ := ec_frequency_hs_error W hW hWt
  obtain ⟨C0, hC01, hC0⟩ := ec_frequency_form_cont W hW hWt
  obtain ⟨Ca, hCa0, hCa⟩ := ec_discrete_adjacent_log W A hW hWt hA
  have hlen : (n - 2) + 2 = n := Nat.sub_add_cancel hn
  set cD : ℝ := 1 + C0 with hcD
  have hcD1 : 1 ≤ cD := by linarith
  have hcD0 : 0 ≤ cD := by positivity
  set K0 : ℝ := Ca + Bd ^ 2 + (C0 * Bd) ^ 2 with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hslog2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  refine ⟨(2:ℝ), 4 * (((n - 2 + 2 : ℕ) : ℝ)) * Bd * cD ^ (2 * (n - 2) + 4) *
      (1 + Real.sqrt K0 / Real.sqrt (Real.log 2)), ?_, ?_⟩
  · have h1 : 0 ≤ 1 + Real.sqrt K0 / Real.sqrt (Real.log 2) := by
      apply add_nonneg (by norm_num)
      exact div_nonneg (Real.sqrt_nonneg _) (le_of_lt hslog2)
    have h2 : 0 ≤ cD ^ (2 * (n - 2) + 4) := pow_nonneg hcD0 _
    have h3 : 0 ≤ (4:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h3 hBd0) h2) h1
  intro R hSR h2R M N hMl hMu hNl hNu
  have h1R : (1:ℝ) < R := by linarith
  have hlogR0 : 0 ≤ Real.log R := (Real.log_pos h1R).le
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) h2R
  have hU0 : 0 ≤ Real.log R / (2 * Real.pi ^ 2) + Ca := by
    have h : 0 ≤ Real.log R / (2 * Real.pi ^ 2) := div_nonneg hlogR0 (by positivity)
    linarith
  obtain ⟨hPdHS, hQdHS⟩ := ec_frequency_disc_isHS W M N
  obtain ⟨hPdFB, hQdFB⟩ := ec_frequency_form_disc W hWt M N
  obtain ⟨hPcFB, hQcFB⟩ := hC0 M N
  obtain ⟨⟨hDPi, hDPn⟩, ⟨hDQi, hDQn⟩⟩ := hBd M N
  have hPcHS : SphereLib.Analysis.IsHS (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (ec_Pc (M:ℝ)) := by
    have h := ec_isHS_sub hPdHS hDPi
    have he : (fun x y => ec_Pd M x y - (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y) x y) =
        ec_Pc (M:ℝ) := by
      funext x y
      show ec_Pd M x y - (ec_Pd M x y - ec_Pc (M:ℝ) x y) = ec_Pc (M:ℝ) x y
      ring
    rw [he] at h
    exact h
  have hQcHS : SphereLib.Analysis.IsHS (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (ec_Qc (N:ℝ)) := by
    have h := ec_isHS_sub hQdHS hDQi
    have he : (fun x y => ec_Qd N x y - (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y) x y) =
        ec_Qc (N:ℝ) := by
      funext x y
      show ec_Qd N x y - (ec_Qd N x y - ec_Qc (N:ℝ) x y) = ec_Qc (N:ℝ) x y
      ring
    rw [he] at h
    exact h
  have hDPb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y) ≤ Bd := by
    have h : Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y)) ≤ Real.sqrt (Bd ^ 2) :=
      Real.sqrt_le_sqrt hDPn
    rw [Real.sqrt_sq hBd0] at h
    exact h
  have hDQb : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y) ≤ Bd := by
    have h : Real.sqrt (SphereLib.Analysis.hsNormSq (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y)) ≤ Real.sqrt (Bd ^ 2) :=
      Real.sqrt_le_sqrt hDQn
    rw [Real.sqrt_sq hBd0] at h
    exact h
  have hDPpt : ∀ x y, |ec_Pd M x y - ec_Pc (M:ℝ) x y| ≤ 8 * (M:ℝ) := by
    intro x y
    have hsub : |ec_Pd M x y - ec_Pc (M:ℝ) x y| ≤ |ec_Pd M x y| + |ec_Pc (M:ℝ) x y| := by
      simpa using abs_sub_le (ec_Pd M x y) 0 (ec_Pc (M:ℝ) x y)
    refine hsub.trans ?_
    have h := add_le_add (ec_Pd_bound M x y) (ec_Pc_bound M x y)
    convert h using 1
    ring
  have hDQpt : ∀ x y, |ec_Qd N x y - ec_Qc (N:ℝ) x y| ≤ 8 * (N:ℝ) := by
    intro x y
    have hsub : |ec_Qd N x y - ec_Qc (N:ℝ) x y| ≤ |ec_Qd N x y| + |ec_Qc (N:ℝ) x y| := by
      simpa using abs_sub_le (ec_Qd N x y) 0 (ec_Qc (N:ℝ) x y)
    refine hsub.trans ?_
    have h := add_le_add (ec_Qd_bound N x y) (ec_Qc_bound N x y)
    convert h using 1
    ring
  have iPQ : ∀ x y, MeasureTheory.Integrable
      (fun z => ec_Pd M y z * ec_Qd N x z) (MeasureTheory.volume.restrict (Set.Ioo (-W) W)) :=
    ec_prod_int (-W) W (ec_Qd N) (ec_Pd M) (ec_Qd_meas N) (ec_Pd_meas M)
      (4 * (N:ℝ)) (4 * (M:ℝ)) (fun x y => ec_Qd_bound N x y) (fun x y => ec_Pd_bound M x y)
  have iDPQ : ∀ x y, MeasureTheory.Integrable
      (fun z => (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y) y z * ec_Qd N x z)
      (MeasureTheory.volume.restrict (Set.Ioo (-W) W)) :=
    ec_prod_int (-W) W (ec_Qd N) (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y)
      (ec_Qd_meas N) ((ec_Pd_meas M).sub (ec_Pc_meas (M:ℝ)))
      (4 * (N:ℝ)) (8 * (M:ℝ)) (fun x y => ec_Qd_bound N x y) hDPpt
  have iQp : ∀ x y, MeasureTheory.Integrable
      (fun z => ec_Qd N y z * ec_Pc (M:ℝ) x z) (MeasureTheory.volume.restrict (Set.Ioo (-W) W)) :=
    ec_prod_int (-W) W (ec_Pc (M:ℝ)) (ec_Qd N) (ec_Pc_meas (M:ℝ)) (ec_Qd_meas N)
      (4 * (M:ℝ)) (4 * (N:ℝ)) (fun x y => ec_Pc_bound M x y) (fun x y => ec_Qd_bound N x y)
  have iDQp : ∀ x y, MeasureTheory.Integrable
      (fun z => (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y) y z * ec_Pc (M:ℝ) x z)
      (MeasureTheory.volume.restrict (Set.Ioo (-W) W)) :=
    ec_prod_int (-W) W (ec_Pc (M:ℝ)) (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y)
      (ec_Pc_meas (M:ℝ)) ((ec_Qd_meas N).sub (ec_Qc_meas (N:ℝ)))
      (4 * (M:ℝ)) (8 * (N:ℝ)) (fun x y => ec_Pc_bound M x y) hDQpt
  have hpairs := ec_pair4 (Set.Ioo (-W) W) (ec_Pd M) (ec_Pc (M:ℝ)) (ec_Qd N) (ec_Qc (N:ℝ))
    (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y) (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y)
    Bd C0 (Real.log R / (2 * Real.pi ^ 2) + Ca)
    (fun x y => rfl) (fun x y => rfl) hBd0 hC01 hU0
    hPdHS hPcHS hQdHS hQcHS hDPi hDQi hDPb hDQb hPdFB hQdFB hPcFB hQcFB
    (hCa R h2R M N hMl hMu hNl) iPQ iDPQ iQp iDQp
  have hU1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Qd N) (ec_Pd M)) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_cyHS_le_sqrt _ _ _ _ hpairs.1
  have hU2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Qd N) (ec_Pc (M:ℝ))) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_cyHS_le_sqrt _ _ _ _ hpairs.2.1
  have hU3 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Pc (M:ℝ)) (ec_Qd N)) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_cyHS_le_sqrt _ _ _ _ hpairs.2.2.1
  have hU4 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Pc (M:ℝ)) (ec_Qc (N:ℝ))) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_cyHS_le_sqrt _ _ _ _ hpairs.2.2.2
  have hU5 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Qd N) (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y)) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) := by
    have h := (ec_comp_contract_left (Set.Ioo (-W) W) (ec_Qd N)
      (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y) 1 (by norm_num) hQdHS hDPi hQdFB).2
    rw [one_mul] at h
    refine (h.trans hDPb).trans ?_
    exact ec_pair_sqrt_bound (Real.log R / (2 * Real.pi ^ 2) + Ca) Bd C0 hU0 hBd0
      (le_of_lt (lt_of_lt_of_le one_pos hC01))
  have hU6 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyHS
      (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyComp (Set.Ioo (-W) W)
        (ec_Pc (M:ℝ)) (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y)) ≤
      Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) := by
    have h := (ec_comp_contract_left (Set.Ioo (-W) W) (ec_Pc (M:ℝ))
      (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y) C0 (lt_of_lt_of_le one_pos hC01) hPcHS hDQi
      hPcFB).2
    refine (h.trans (mul_le_mul_of_nonneg_left hDQb (le_of_lt (lt_of_lt_of_le one_pos hC01)))).trans ?_
    exact ec_pair_sqrt_bound2 (Real.log R / (2 * Real.pi ^ 2) + Ca) Bd C0 hU0 hBd0
      (le_of_lt (lt_of_lt_of_le one_pos hC01))
  have hUbound : Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) ≤
      2 * (1 + Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log R) := by
    have hX : (Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2 =
        Real.log R / (2 * Real.pi ^ 2) + K0 := by rw [hK0]; ring
    have hs1 : 0 ≤ Real.log R / (2 * Real.pi ^ 2) := div_nonneg hlogR0 (by positivity)
    have h1 : Real.sqrt ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2) ≤
        Real.sqrt (Real.log R / (2 * Real.pi ^ 2)) + Real.sqrt K0 := by
      rw [hX]
      exact ec_sqrt_add_le _ _ hs1 hK0nn
    have h2 : Real.sqrt (Real.log R / (2 * Real.pi ^ 2)) ≤ Real.sqrt (Real.log R) := by
      apply Real.sqrt_le_sqrt
      refine div_le_self hlogR0 ?_
      have hpi : (1:ℝ) ≤ Real.pi :=
        SphereLib.Slepian.Internal.SincModelMoments.CrossTerms.Proof.wPi_ge
      nlinarith [sq_nonneg (Real.pi - 1)]
    have h3 : Real.sqrt K0 ≤ (Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log R) := by
      have h3a : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log R) := Real.sqrt_le_sqrt hlogR
      have h3b : 0 ≤ Real.sqrt K0 := Real.sqrt_nonneg K0
      have h3d : (Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2) = Real.sqrt K0 := by
        field_simp
      calc
        Real.sqrt K0 = (Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2) := h3d.symm
        _ ≤ (Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log R) :=
          mul_le_mul_of_nonneg_left h3a (div_nonneg h3b (le_of_lt hslog2))
    have h4 : Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) =
        2 * Real.sqrt ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    rw [h4]
    nlinarith [h1, h2, h3]
  have htelA := ec_telescope_A (n - 2) (Set.Ioo (-W) W) (ec_Pd M) (ec_Pc (M:ℝ)) (ec_Qd N)
    hPdHS hPcHS hQdHS
  have htelB := ec_telescope_B (n - 2) (Set.Ioo (-W) W) (ec_Pc (M:ℝ)) (ec_Qd N) (ec_Qc (N:ℝ))
    hPcHS hQdHS hQcHS
  have hTA (k : Fin ((n - 2) + 2)) :
      |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
          (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
          (Function.update
            (fun i : Fin ((n - 2) + 2) => if (i : ℕ) < k.val then ec_Pc (M:ℝ) else ec_Pd M) k
            (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y))
          (fun _ : Fin ((n - 2) + 2) => ec_Qd N)| ≤
        cD ^ (2 * (n - 2) + 4) * Bd *
          Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_termA (n - 2) (Set.Ioo (-W) W) (ec_Pd M) (ec_Pc (M:ℝ)) (ec_Qd N)
      cD Bd
      (Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)))
      hcD1 hBd0 (Real.sqrt_nonneg _) hPdHS hPcHS hQdHS hDPi
      (ec_form_mono hPdFB hcD1) (ec_form_mono hPcFB (by linarith))
      (ec_form_sub (Set.Ioo (-W) W) (ec_Pd M) (ec_Pc (M:ℝ)) hPdHS hPcHS 1 C0 hPdFB hPcFB)
      (ec_form_mono hQdFB hcD1) hDPb hU5 hU1 hU2 k
  have hTB (k : Fin ((n - 2) + 2)) :
      |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
          (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
          (fun _ : Fin ((n - 2) + 2) => ec_Pc (M:ℝ))
          (Function.update
            (fun i : Fin ((n - 2) + 2) => if (i : ℕ) < k.val then ec_Qc (N:ℝ) else ec_Qd N) k
            (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y))| ≤
        cD ^ (2 * (n - 2) + 4) * Bd *
          Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) :=
    ec_termB (n - 2) (Set.Ioo (-W) W) (ec_Pc (M:ℝ)) (ec_Qd N) (ec_Qc (N:ℝ))
      cD Bd
      (Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)))
      hcD1 hBd0 (Real.sqrt_nonneg _)
      (fun x y => ec_Pc_symm M x y) (fun x y => ec_Qd_symm N x y) (fun x y => ec_Qc_symm N x y)
      hPcHS hQdHS hQcHS hDQi
      (ec_form_mono hPcFB (by linarith)) (ec_form_mono hQdFB hcD1)
      (ec_form_mono hQcFB (by linarith))
      (ec_form_sub (Set.Ioo (-W) W) (ec_Qd N) (ec_Qc (N:ℝ)) hQdHS hQcHS 1 C0 hQdFB hQcFB)
      hDQb hU6 hU3 hU4 k
  have hsumA : (∑ k : Fin ((n - 2) + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
          (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
          (Function.update
            (fun i : Fin ((n - 2) + 2) => if (i : ℕ) < k.val then ec_Pc (M:ℝ) else ec_Pd M) k
            (fun x y => ec_Pd M x y - ec_Pc (M:ℝ) x y))
          (fun _ : Fin ((n - 2) + 2) => ec_Qd N)|) ≤
      (((n - 2 + 2 : ℕ) : ℝ)) *
        (cD ^ (2 * (n - 2) + 4) * Bd *
          Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2))) := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ (fun k _ => hTA k)).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul]
  have hsumB : (∑ k : Fin ((n - 2) + 2),
        |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
          (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
          (fun _ : Fin ((n - 2) + 2) => ec_Pc (M:ℝ))
          (Function.update
            (fun i : Fin ((n - 2) + 2) => if (i : ℕ) < k.val then ec_Qc (N:ℝ) else ec_Qd N) k
            (fun x y => ec_Qd N x y - ec_Qc (N:ℝ) x y))|) ≤
      (((n - 2 + 2 : ℕ) : ℝ)) *
        (cD ^ (2 * (n - 2) + 4) * Bd *
          Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2))) := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ (fun k _ => hTB k)).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul]
  have hsplit : |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin ((n - 2) + 2) => ec_Pd M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N) -
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qc N)| ≤
      (2:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) *
        (cD ^ (2 * (n - 2) + 4) * Bd *
          Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2))) := by
    have hchain :
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pd M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qc N)) =
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pd M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N)) +
        (SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
            (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qc N)) := by
      ring
    rw [hchain]
    refine (abs_add_le _ _).trans ?_
    have h1 := htelA
    have h2 := htelB
    linarith [h1, h2, hsumA, hsumB]
  have hout1 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin n => ec_Pd M) (fun _ : Fin n => ec_Qd N) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin ((n - 2) + 2) => ec_Pd M) (fun _ : Fin ((n - 2) + 2) => ec_Qd N) :=
    ec_cyMixed_len hlen.symm (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (fun _ : Fin n => ec_Pd M) (fun _ : Fin n => ec_Qd N)
  have hout2 : SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin n => ec_Pc M) (fun _ : Fin n => ec_Qc N) =
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := (n - 2) + 2) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin ((n - 2) + 2) => ec_Pc M) (fun _ : Fin ((n - 2) + 2) => ec_Qc N) :=
    ec_cyMixed_len hlen.symm (Set.Ioo (-W) W) (Set.Ioo (-W) W)
      (fun _ : Fin n => ec_Pc M) (fun _ : Fin n => ec_Qc N)
  change |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin n => ec_Pd M) (fun _ : Fin n => ec_Qd N) -
      SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed
        (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
        (fun _ : Fin n => ec_Pc M) (fun _ : Fin n => ec_Qc N)| ≤
      (4 * (((n - 2 + 2 : ℕ) : ℝ)) * Bd * cD ^ (2 * (n - 2) + 4) *
        (1 + Real.sqrt K0 / Real.sqrt (Real.log 2))) * Real.sqrt (Real.log R)
  rw [hout1, hout2]
  refine hsplit.trans ?_
  have hnn : 0 ≤ (2:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) * (cD ^ (2 * (n - 2) + 4) * Bd) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hUbound hnn
  have heq1 : (2:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) *
      (cD ^ (2 * (n - 2) + 4) * Bd *
        Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2))) =
      (2:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) * (cD ^ (2 * (n - 2) + 4) * Bd) *
        Real.sqrt (4 * ((Real.log R / (2 * Real.pi ^ 2) + Ca) + Bd ^ 2 + (C0 * Bd) ^ 2)) := by
    ring
  rw [heq1]
  refine hmul.trans ?_
  have heq2 : (2:ℝ) * (((n - 2 + 2 : ℕ) : ℝ)) * (cD ^ (2 * (n - 2) + 4) * Bd) *
      (2 * (1 + Real.sqrt K0 / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log R)) =
      (4 * (((n - 2 + 2 : ℕ) : ℝ)) * Bd * cD ^ (2 * (n - 2) + 4) *
        (1 + Real.sqrt K0 / Real.sqrt (Real.log 2))) * Real.sqrt (Real.log R) := by
    ring
  exact le_of_eq heq2

theorem main :
  ∀ W : ℝ, 0 < W → W < 1 / 2 → ∀ n : ℕ, 2 ≤ n → ∀ A : ℝ, 1 ≤ A →
    ∃ S C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, S ≤ R → 2 ≤ R → ∀ M N : ℕ,
      R / A ≤ (M : ℝ) → (M : ℝ) ≤ A * R → R / A ≤ (N : ℝ) → (N : ℝ) ≤ A * R →
      let hartley : ℝ → ℝ → ℝ := fun t ν => Real.cos (2 * Real.pi * t * ν) + Real.sin (2 * Real.pi * t * ν)
      let Pd : ℝ → ℝ → ℝ := fun x y => ∑ j : Fin M, hartley ((j.val : ℝ) + 1) x * hartley ((j.val : ℝ) + 1) y
      let Qd : ℝ → ℝ → ℝ := fun x y => ∑ j : Fin N, hartley (-(j.val : ℝ)) x * hartley (-(j.val : ℝ)) y
      let Pc : ℝ → ℝ → ℝ := fun x y => ∫ u in Set.Ioo (0 : ℝ) (M : ℝ), hartley u x * hartley u y
      let Qc : ℝ → ℝ → ℝ := fun x y => ∫ v in Set.Ioo (0 : ℝ) (N : ℝ), hartley (-v) x * hartley (-v) y
      |SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin n => Pd) (fun _ : Fin n => Qd) -
          SphereLib.Analysis.Internal.CyclicTelescoping.Proof.cyMixed (n := n) (Set.Ioo (-W) W) (Set.Ioo (-W) W)
            (fun _ : Fin n => Pc) (fun _ : Fin n => Qc)| ≤ C * Real.sqrt (Real.log R) :=
  ec_budget


end SphereLib.Internal.Interval.EdgeKernelOscillatorySum
