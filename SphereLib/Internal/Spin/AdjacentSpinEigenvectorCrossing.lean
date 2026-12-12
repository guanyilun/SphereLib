import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.Spin.AdjacentSpinEigenfunctionIdentity

/-! leaf CROSSING_whole of blueprint CROSSING -/

namespace SphereLib.Internal.Spin.AdjacentSpinEigenvectorCrossing


noncomputable def wC (s q : ℕ) : ℂ :=
  ((Real.sqrt (((q : ℝ) - s + 1) * ((q : ℝ) + s)) : ℝ) : ℂ)

noncomputable def wF (s : ℕ) (m : ℤ) (l : ℕ) (θ : ℝ) : ℂ :=
  ((SphereLib.Slepian.spinFun s m l θ : ℝ) : ℂ)

noncomputable def wI (s : ℕ) (Θ : ℝ) (m : ℤ) (l l' : ℕ) : ℂ :=
  ((∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ *
      Real.sin θ : ℝ) : ℂ)

def extc {n : ℕ} (v : Fin n → ℂ) (t : ℕ) : ℂ := if h : t < n then v ⟨t, h⟩ else 0

theorem extc_eq {n : ℕ} (v : Fin n → ℂ) (t : ℕ) (ht : t < n) : extc v t = v ⟨t, ht⟩ := dif_pos ht

theorem wC_pred (s : ℕ) (hs : 1 ≤ s) : wC s (s - 1) = 0 := by
  have h1 : (((s - 1 : ℕ) : ℝ) - s + 1) * (((s - 1 : ℕ) : ℝ) + s) = 0 := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  unfold wC
  rw [h1, Real.sqrt_zero, Complex.ofReal_zero]

theorem cross_pair (s : ℕ) (Θ : ℝ) (m : ℤ) (hs : 1 ≤ s) (hΘ : 0 < Θ) (hΘp : Θ < Real.pi)
    (l l' : ℕ) (hl : SphereLib.Slepian.spinStart (s - 1) m ≤ l)
    (hl' : SphereLib.Slepian.spinStart s m ≤ l') :
    wC s l * wI s Θ m l l' = wC s l' * wI (s - 1) Θ m l l' +
      ((Real.sin Θ : ℝ) : ℂ) * wF (s - 1) m l Θ * wF s m l' Θ := by
  have hreal : (Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s))) *
        (∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ *
            Real.sin θ) =
      (Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s))) *
          (∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun (s - 1) m l θ *
              SphereLib.Slepian.spinFun (s - 1) m l' θ * Real.sin θ) +
        Real.sin Θ * SphereLib.Slepian.spinFun (s - 1) m l Θ * SphereLib.Slepian.spinFun s m l' Θ := by
    have h := SphereLib.Internal.Spin.AdjacentSpinEigenfunctionIdentity.main s m l l' Θ hs hΘ hΘp hl hl'
    dsimp only at h
    have hne : Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ≠ 0 := by
      have hsle : (s : ℝ) ≤ (l' : ℝ) := by
        have h1 : s ≤ SphereLib.Slepian.spinStart s m := le_max_right _ _
        exact_mod_cast le_trans h1 hl'
      have hpos : (0 : ℝ) < ((l' : ℝ) - s + 1) * ((l' : ℝ) + s) := by
        have h2 : (0 : ℝ) < (l' : ℝ) - s + 1 := by linarith
        have h3 : (0 : ℝ) < (l' : ℝ) + s := by positivity
        exact mul_pos h2 h3
      exact (Real.sqrt_pos.mpr hpos).ne'
    have h3 : Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        ((Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s))) *
          (∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ *
              Real.sin θ)) =
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        ((Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s))) *
            (∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun (s - 1) m l θ *
                SphereLib.Slepian.spinFun (s - 1) m l' θ * Real.sin θ) +
          Real.sin Θ * SphereLib.Slepian.spinFun (s - 1) m l Θ * SphereLib.Slepian.spinFun s m l' Θ) := by
      linear_combination h
    exact mul_left_cancel₀ hne h3
  have h2 := congrArg ((↑) : ℝ → ℂ) hreal
  simp only [Complex.ofReal_add, Complex.ofReal_mul] at h2
  exact h2

theorem spinBlock_symm (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ)
    (i j : Fin (L + 1 - SphereLib.Slepian.spinStart s m)) :
    SphereLib.Slepian.spinBlock s Θ L m i j = SphereLib.Slepian.spinBlock s Θ L m j i := by
  show ((∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) θ *
      SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j) θ * Real.sin θ : ℝ) : ℂ) =
    ((∫ θ in (0 : ℝ)..Θ, SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + j) θ *
      SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) θ * Real.sin θ : ℝ) : ℂ)
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem nat_cross1 (A B L j : ℕ) (h1 : j < L + 1 - A) (h2 : B ≤ A + j) : A + j - B < L + 1 - B := by
  omega

theorem nat_cross2 (A B L i : ℕ) (h1 : i < L + 1 - B) (h2 : A ≤ B) : B + i - A < L + 1 - A := by
  omega

theorem nat_cross3 (A B i : ℕ) (h2 : A ≤ B) : A + (B + i - A) = B + i := by
  omega

theorem nat_cross4 (A B L : ℕ) (h : B = A + 1) (h1 : 0 < L + 1 - A) : L + 1 - A = (L + 1 - B) + 1 := by
  omega

theorem nat_cross5 (A B j : ℕ) (hle : ¬ B ≤ A + j) (hAleB : A ≤ B) (hBleA1 : B ≤ A + 1) :
    j = 0 ∧ B = A + 1 := by
  constructor <;> omega

theorem nat_cross6 (A B i : ℕ) (h : B = A + 1) :
    B ≤ A + (i + 1) ∧ A + (i + 1) - B = i ∧ A + (i + 1) = B + i ∧ B + i - A = i + 1 := by
  repeat' constructor <;> omega

theorem nat_cross7 (A B : ℕ) (h : B = A + 1) : ¬ B ≤ A + 0 := by
  omega

theorem nat_cross8 (k s : ℕ) : max k (s - 1) ≤ max k s := by
  omega

theorem nat_cross9 (k s : ℕ) : max k s ≤ max k (s - 1) + 1 := by
  omega

theorem nat_cross10 (k s : ℕ) (hs : 1 ≤ s) (h : max k s = max k (s - 1) + 1) : max k (s - 1) = s - 1 := by
  omega

theorem crossing_core (L A B : ℕ) (μ : ℂ) (sinC : ℂ)
    (v : Fin (L + 1 - B) → ℂ) (w : Fin (L + 1 - A) → ℂ)
    (V W : ℕ → ℂ)
    (Gs : Matrix (Fin (L + 1 - B)) (Fin (L + 1 - B)) ℂ)
    (Gp : Matrix (Fin (L + 1 - A)) (Fin (L + 1 - A)) ℂ)
    (u f c : ℕ → ℂ) (I J : ℕ → ℕ → ℂ)
    (hv : Gs.mulVec v = μ • v) (hw : Gp.mulVec w = μ • w)
    (hsym : ∀ a b : Fin (L + 1 - A), Gp a b = Gp b a)
    (hGs : ∀ i j : Fin (L + 1 - B), Gs i j = I (B + i) (B + j))
    (hGp : ∀ i j : Fin (L + 1 - A), Gp i j = J (A + i) (A + j))
    (hV : ∀ (t : ℕ) (ht : t < L + 1 - B), V t = v ⟨t, ht⟩)
    (hW : ∀ (t : ℕ) (ht : t < L + 1 - A), W t = w ⟨t, ht⟩)
    (hpair : ∀ l l' : ℕ, A ≤ l → B ≤ l' → c l * I l l' = c l' * J l l' + sinC * u l * f l')
    (hAB : B = A ∨ B = A + 1) (hcz : B = A + 1 → c A = 0) (hsin : sinC ≠ 0) :
    (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i)) *
      (∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) = 0 := by
  by_cases hB0 : L + 1 - B = 0
  · have hz : (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i)) = 0 := by
      rw [hB0]
      simp
    rw [hz]
    ring
  by_cases hA0 : L + 1 - A = 0
  · have hz : (∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) = 0 := by
      rw [hA0]
      simp
    rw [hz]
    ring
  have hrow : ∀ t : ℕ, t < L + 1 - B →
      ∑ i ∈ Finset.range (L + 1 - B), I (B + t) (B + i) * V i = μ * V t := by
    intro t ht
    have h1 : ∑ j : Fin (L + 1 - B), Gs ⟨t, ht⟩ j * v j = μ * v ⟨t, ht⟩ := by
      have h := congrFun hv ⟨t, ht⟩
      simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have h2 : (∑ i ∈ Finset.range (L + 1 - B), I (B + t) (B + i) * V i)
        = ∑ j : Fin (L + 1 - B), Gs ⟨t, ht⟩ j * v j := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val < L + 1 - B := j.isLt
      have hVj : V j.val = v j := hV j.val hj
      have hG : Gs ⟨t, ht⟩ j = I (B + t) (B + j) := by
        rw [hGs ⟨t, ht⟩ j]
      rw [hVj, hG]
    rw [h2, h1]
    rw [hV t ht]
  have hcol : ∀ t : ℕ, t < L + 1 - A →
      ∑ i ∈ Finset.range (L + 1 - A), J (A + i) (A + t) * W i = μ * W t := by
    intro t ht
    have h1 : ∑ j : Fin (L + 1 - A), Gp ⟨t, ht⟩ j * w j = μ * w ⟨t, ht⟩ := by
      have h := congrFun hw ⟨t, ht⟩
      simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have h1' : ∑ j : Fin (L + 1 - A), Gp j ⟨t, ht⟩ * w j = μ * w ⟨t, ht⟩ := by
      rw [← h1]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsym j ⟨t, ht⟩]
    have h2 : (∑ i ∈ Finset.range (L + 1 - A), J (A + i) (A + t) * W i)
        = ∑ j : Fin (L + 1 - A), Gp j ⟨t, ht⟩ * w j := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val < L + 1 - A := j.isLt
      have hWj : W j.val = w j := hW j.val hj
      have hG : Gp j ⟨t, ht⟩ = J (A + j) (A + t) := by
        rw [hGp j ⟨t, ht⟩]
      rw [hWj, hG]
    rw [h2, h1']
    rw [hW t ht]
  have hAleB : A ≤ B := by
    rcases hAB with h | h <;> omega
  have hBleA1 : B ≤ A + 1 := by
    rcases hAB with h | h <;> omega
  have hB1 : 0 < L + 1 - B := Nat.pos_of_ne_zero hB0
  have hA1 : 0 < L + 1 - A := Nat.pos_of_ne_zero hA0
  clear hB0 hA0
  have hPQR : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
        (W j * V i) * (c (A + j) * I (A + j) (B + i)))
      = (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (B + i) * J (A + j) (B + i)))
        + (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (sinC * u (A + j) * f (B + i))) := by
    have hsplit : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (A + j) * I (A + j) (B + i)))
        = (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
            ((W j * V i) * (c (B + i) * J (A + j) (B + i))
              + (W j * V i) * (sinC * u (A + j) * f (B + i)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      have hp := hpair (A + j) (B + i) (Nat.le_add_right A j) (Nat.le_add_right B i)
      rw [hp]
      ring
    rw [hsplit]
    have hinner : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          ((W j * V i) * (c (B + i) * J (A + j) (B + i))
            + (W j * V i) * (sinC * u (A + j) * f (B + i))))
        = (∑ j ∈ Finset.range (L + 1 - A),
            ((∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (c (B + i) * J (A + j) (B + i)))
              + ∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (sinC * u (A + j) * f (B + i)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_add_distrib
    rw [hinner]
    exact Finset.sum_add_distrib
  have hP : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
        (W j * V i) * (c (A + j) * I (A + j) (B + i)))
      = μ * (∑ j ∈ Finset.range (L + 1 - A), W j * c (A + j) *
          (if B ≤ A + j then V (A + j - B) else 0)) := by
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < L + 1 - A := Finset.mem_range.mp hj
    by_cases hle : B ≤ A + j
    · have hj'' : j < L + 1 - A := Finset.mem_range.mp hj
      have hlt : A + j - B < L + 1 - B := nat_cross1 A B L j hj'' hle
      have hrowj := hrow (A + j - B) hlt
      have hidx : B + (A + j - B) = A + j := Nat.add_sub_cancel' hle
      rw [hidx] at hrowj
      rw [if_pos hle]
      have hre : (∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (c (A + j) * I (A + j) (B + i)))
          = W j * c (A + j) * ∑ i ∈ Finset.range (L + 1 - B), I (A + j) (B + i) * V i := by
        have hre0 : (∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (c (A + j) * I (A + j) (B + i)))
            = ∑ i ∈ Finset.range (L + 1 - B), (W j * c (A + j)) * (I (A + j) (B + i) * V i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hre0]
        exact (Finset.mul_sum (Finset.range (L + 1 - B)) (fun i => I (A + j) (B + i) * V i)
          (W j * c (A + j))).symm
      rw [hre, hrowj]
      ring
    · rw [if_neg hle]
      have hj'' : j < L + 1 - A := Finset.mem_range.mp hj
      have hzz := nat_cross5 A B j hle hAleB hBleA1
      have hjz : j = 0 := hzz.1
      have hBA : B = A + 1 := hzz.2
      have hcz0 : c A = 0 := hcz hBA
      have hczj : c (A + j) = 0 := by
        rw [hjz, add_zero]
        exact hcz0
      have hre : (∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (c (A + j) * I (A + j) (B + i)))
          = W j * c (A + j) * ∑ i ∈ Finset.range (L + 1 - B), I (A + j) (B + i) * V i := by
        have hre0 : (∑ i ∈ Finset.range (L + 1 - B), (W j * V i) * (c (A + j) * I (A + j) (B + i)))
            = ∑ i ∈ Finset.range (L + 1 - B), (W j * c (A + j)) * (I (A + j) (B + i) * V i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hre0]
        exact (Finset.mul_sum (Finset.range (L + 1 - B)) (fun i => I (A + j) (B + i) * V i)
          (W j * c (A + j))).symm
      rw [hre, hczj]
      ring
  have hQ : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
        (W j * V i) * (c (B + i) * J (A + j) (B + i)))
      = μ * (∑ i ∈ Finset.range (L + 1 - B), V i * c (B + i) * W (B + i - A)) := by
    have hcomm : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (B + i) * J (A + j) (B + i)))
        = (∑ i ∈ Finset.range (L + 1 - B), ∑ j ∈ Finset.range (L + 1 - A),
          (W j * V i) * (c (B + i) * J (A + j) (B + i))) :=
      Finset.sum_comm
    rw [hcomm]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < L + 1 - B := Finset.mem_range.mp hi
    have hlt : B + i - A < L + 1 - A := nat_cross2 A B L i hi' hAleB
    have hcoli := hcol (B + i - A) hlt
    have hidx : A + (B + i - A) = B + i := nat_cross3 A B i hAleB
    rw [hidx] at hcoli
    have hre : (∑ j ∈ Finset.range (L + 1 - A), (W j * V i) * (c (B + i) * J (A + j) (B + i)))
        = V i * c (B + i) * ∑ j ∈ Finset.range (L + 1 - A), J (A + j) (B + i) * W j := by
      have hre0 : (∑ j ∈ Finset.range (L + 1 - A), (W j * V i) * (c (B + i) * J (A + j) (B + i)))
          = ∑ j ∈ Finset.range (L + 1 - A), (V i * c (B + i)) * (J (A + j) (B + i) * W j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hre0]
      exact (Finset.mul_sum (Finset.range (L + 1 - A)) (fun j => J (A + j) (B + i) * W j)
        (V i * c (B + i))).symm
    rw [hre, hcoli]
    ring
  have hR : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
        (W j * V i) * (sinC * u (A + j) * f (B + i)))
      = sinC * ((∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) *
          (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i))) := by
    have hterm : ∀ j ∈ Finset.range (L + 1 - A), ∀ i ∈ Finset.range (L + 1 - B),
        (W j * V i) * (sinC * u (A + j) * f (B + i))
          = (sinC * (W j * u (A + j))) * (V i * f (B + i)) := by
      intros
      ring
    have h1 : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (sinC * u (A + j) * f (B + i)))
        = (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
            (sinC * (W j * u (A + j))) * (V i * f (B + i))) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm j hj i hi
    rw [h1]
    have h2 : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (sinC * (W j * u (A + j))) * (V i * f (B + i)))
        = (∑ j ∈ Finset.range (L + 1 - A), sinC * (W j * u (A + j))) *
          (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i)) :=
      (Finset.sum_mul_sum (Finset.range (L + 1 - A)) (Finset.range (L + 1 - B))
        (fun j => sinC * (W j * u (A + j))) (fun i => V i * f (B + i))).symm
    rw [h2]
    have h3 : (∑ j ∈ Finset.range (L + 1 - A), sinC * (W j * u (A + j)))
        = sinC * (∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) :=
      (Finset.mul_sum (Finset.range (L + 1 - A)) (fun j => W j * u (A + j)) sinC).symm
    rw [h3]
    ring
  have hSS : (∑ j ∈ Finset.range (L + 1 - A), W j * c (A + j) *
        (if B ≤ A + j then V (A + j - B) else 0))
      = (∑ i ∈ Finset.range (L + 1 - B), V i * c (B + i) * W (B + i - A)) := by
    rcases hAB with h | h
    · rw [h]
      apply Finset.sum_congr rfl
      intro j hj
      have hle : A ≤ A + j := Nat.le_add_right A j
      rw [if_pos hle]
      have h1 : A + j - A = j := Nat.add_sub_cancel_left A j
      rw [h1]
      ring
    · have hAB2 : L + 1 - A = (L + 1 - B) + 1 := nat_cross4 A B L h hA1
      have hcz0 : c A = 0 := hcz h
      have hsplit : (∑ j ∈ Finset.range (L + 1 - A), W j * c (A + j) *
            (if B ≤ A + j then V (A + j - B) else 0))
          = (∑ i ∈ Finset.range (L + 1 - B), W (i + 1) * c (A + (i + 1)) *
                (if B ≤ A + (i + 1) then V (A + (i + 1) - B) else 0))
              + (W 0 * c (A + 0) * (if B ≤ A + 0 then V (A + 0 - B) else 0)) := by
        conv_lhs => rw [hAB2]
        exact Finset.sum_range_succ' _ _
      rw [hsplit]
      have hne0 : ¬ B ≤ A + 0 := nat_cross7 A B h
      rw [if_neg hne0, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have hzz := nat_cross6 A B i h
      have hle : B ≤ A + (i + 1) := hzz.1
      rw [if_pos hle]
      have h2 : A + (i + 1) - B = i := hzz.2.1
      have h3 : A + (i + 1) = B + i := hzz.2.2.1
      have h4 : B + i - A = i + 1 := hzz.2.2.2
      rw [h2, h3, h4]
      ring
  have hRz : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
      (W j * V i) * (sinC * u (A + j) * f (B + i))) = 0 := by
    have e1 : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (A + j) * I (A + j) (B + i)))
        - (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (B + i) * J (A + j) (B + i)))
        = (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (sinC * u (A + j) * f (B + i))) := by
      linear_combination hPQR
    have e2 : (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (A + j) * I (A + j) (B + i)))
        - (∑ j ∈ Finset.range (L + 1 - A), ∑ i ∈ Finset.range (L + 1 - B),
          (W j * V i) * (c (B + i) * J (A + j) (B + i)))
        = μ * (∑ j ∈ Finset.range (L + 1 - A), W j * c (A + j) *
            (if B ≤ A + j then V (A + j - B) else 0))
          - μ * (∑ i ∈ Finset.range (L + 1 - B), V i * c (B + i) * W (B + i - A)) := by
      rw [hP, hQ]
    have e3 : μ * (∑ j ∈ Finset.range (L + 1 - A), W j * c (A + j) *
          (if B ≤ A + j then V (A + j - B) else 0))
        - μ * (∑ i ∈ Finset.range (L + 1 - B), V i * c (B + i) * W (B + i - A)) = 0 := by
      rw [hSS]
      ring
    rw [← e1, e2, e3]
  have hfin : sinC * ((∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) *
      (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i))) = 0 := by
    rw [← hR]
    exact hRz
  have hprod : (∑ j ∈ Finset.range (L + 1 - A), W j * u (A + j)) *
      (∑ i ∈ Finset.range (L + 1 - B), V i * f (B + i)) = 0 := by
    rcases mul_eq_zero.mp hfin with h | h
    · exact absurd h hsin
    · exact h
  rw [mul_comm]
  exact hprod

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (μ : ℂ)
  (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
  (w : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m) → ℂ),
  1 ≤ s → 0 < Θ → Θ < Real.pi →
  (SphereLib.Slepian.spinBlock s Θ L m).mulVec v = μ • v →
  (SphereLib.Slepian.spinBlock (s - 1) Θ L m).mulVec w = μ • w →
  (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ)) *
    (∑ j, w j * (SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ : ℂ)) = 0 := by
  intro s Θ L m μ v w hs hΘ hΘp hv hw
  have hFV : (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ))
      = ∑ i ∈ Finset.range (L + 1 - SphereLib.Slepian.spinStart s m),
          extc v i * wF s m (SphereLib.Slepian.spinStart s m + i) Θ := by
    have h1 : (∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ))
        = ∑ i : Fin (L + 1 - SphereLib.Slepian.spinStart s m),
          (fun t : ℕ => extc v t * wF s m (SphereLib.Slepian.spinStart s m + t) Θ) (i : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hvi : extc v i.val = v i := by rw [extc_eq v i.val i.isLt]
      show v i * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℝ) : ℂ)
        = extc v i.val * ((SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i.val) Θ : ℝ) : ℂ)
      rw [hvi]
    rw [h1]
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ => extc v t * wF s m (SphereLib.Slepian.spinStart s m + t) Θ)
      (L + 1 - SphereLib.Slepian.spinStart s m)
  have hFW : (∑ j, w j * (SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ : ℂ))
      = ∑ j ∈ Finset.range (L + 1 - SphereLib.Slepian.spinStart (s - 1) m),
          extc w j * wF (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ := by
    have h1 : (∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m),
          w j * (SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ : ℂ))
        = ∑ j : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m),
          (fun t : ℕ => extc w t * wF (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + t) Θ) (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hwj : extc w j.val = w j := by rw [extc_eq w j.val j.isLt]
      show w j * ((SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ : ℝ) : ℂ)
        = extc w j.val * ((SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j.val) Θ : ℝ) : ℂ)
      rw [hwj]
    rw [h1]
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ => extc w t * wF (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + t) Θ)
      (L + 1 - SphereLib.Slepian.spinStart (s - 1) m)
  rw [hFV, hFW]
  refine crossing_core L (SphereLib.Slepian.spinStart (s - 1) m) (SphereLib.Slepian.spinStart s m) μ
    (((Real.sin Θ : ℝ) : ℂ)) v w (extc v) (extc w)
    (SphereLib.Slepian.spinBlock s Θ L m) (SphereLib.Slepian.spinBlock (s - 1) Θ L m)
    (fun l => wF (s - 1) m l Θ) (fun l => wF s m l Θ) (fun q => wC s q)
    (fun l l' => wI s Θ m l l') (fun l l' => wI (s - 1) Θ m l l')
    hv hw (fun a b => spinBlock_symm (s - 1) Θ L m a b)
    (fun i j => ?_) (fun i j => ?_) (fun t ht => extc_eq v t ht) (fun t ht => extc_eq w t ht)
    (fun l l' hl hl' => cross_pair s Θ m hs hΘ hΘp l l' hl hl') ?_ ?_ ?_
  · rfl
  · rfl
  · have h1 : max m.natAbs (s - 1) ≤ max m.natAbs s := nat_cross8 m.natAbs s
    have h2 : max m.natAbs s ≤ max m.natAbs (s - 1) + 1 := nat_cross9 m.natAbs s
    have h3 : SphereLib.Slepian.spinStart (s - 1) m ≤ SphereLib.Slepian.spinStart s m := h1
    have h4 : SphereLib.Slepian.spinStart s m ≤ SphereLib.Slepian.spinStart (s - 1) m + 1 := h2
    by_cases h : SphereLib.Slepian.spinStart s m = SphereLib.Slepian.spinStart (s - 1) m
    · exact Or.inl h
    · right
      have hlt : SphereLib.Slepian.spinStart (s - 1) m < SphereLib.Slepian.spinStart s m :=
        Nat.lt_of_le_of_ne h3 (Ne.symm h)
      exact le_antisymm h4 (Nat.succ_le_of_lt hlt)
  · intro h
    have hA : SphereLib.Slepian.spinStart (s - 1) m = s - 1 :=
      nat_cross10 m.natAbs s hs h
    rw [hA]
    exact wC_pred s hs
  · exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hΘ hΘp).ne'


end SphereLib.Internal.Spin.AdjacentSpinEigenvectorCrossing
