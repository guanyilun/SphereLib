import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
open Matrix

/-! leaf ECTRACE2_whole of blueprint ECTRACE2 -/

namespace SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion

noncomputable def cA (W : ℝ) (m i : ℕ) : ℝ := -W + 2 * W * (i : ℝ) / (m : ℝ)
noncomputable def cB (W : ℝ) (m i : ℕ) : ℝ := -W + 2 * W * ((i : ℝ) + 1) / (m : ℝ)
noncomputable def ph (f : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * ((f x : ℝ) : ℂ))
noncomputable def chi (s x : ℝ) : ℂ := if s ≤ x then 1 else 0
noncomputable def remn (W : ℝ) (H : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ s in (-W)..x, ∫ t in (-W)..y, H s t
noncomputable def Cm (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  ((m / (2 * W) : ℝ) : ℂ) * ∫ x in cA W m i.val..cB W m i.val,
    ∫ y in cA W m j.val..cB W m j.val, K x y

lemma cB_sub_cA (W : ℝ) (m i : ℕ) : cB W m i - cA W m i = 2 * W / (m : ℝ) := by
  simp only [cA, cB]
  ring

lemma cA_le_cB {W : ℝ} (hW : 0 ≤ W) (m i : ℕ) : cA W m i ≤ cB W m i := by
  have h : 0 ≤ 2 * W / (m : ℝ) := by positivity
  linarith [cB_sub_cA W m i]

lemma negW_le_cA {W : ℝ} (hW : 0 ≤ W) (m i : ℕ) : -W ≤ cA W m i := by
  have h : 0 ≤ 2 * W * (i : ℝ) / (m : ℝ) := by positivity
  simp only [cA]
  linarith

lemma cB_le_W {W : ℝ} (hW : 0 ≤ W) {m : ℕ} {i : ℕ} (hi : i < m) : cB W m i ≤ W := by
  have hi2 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero fun h => by omega)
  have h1 : ((i : ℝ) + 1) / (m : ℝ) ≤ 1 := (div_le_one hm).2 hi2
  have h2 : 2 * W * ((i : ℝ) + 1) / (m : ℝ) ≤ 2 * W := by
    have e : 2 * W * ((i : ℝ) + 1) / (m : ℝ) = 2 * W * (((i : ℝ) + 1) / (m : ℝ)) := by ring
    rw [e]
    have : 2 * W * (((i : ℝ) + 1) / (m : ℝ)) ≤ 2 * W * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  simp only [cB]
  linarith

lemma ph_mul (p q : ℝ → ℝ) (x y : ℝ) :
    ph p x * ph q y = Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) := by
  simp only [ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_ph (f : ℝ → ℝ) (x : ℝ) : ‖ph f x‖ = 1 := by
  simp only [ph, Complex.norm_exp]
  have h : (Complex.I * ((f x : ℝ) : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

lemma cs_dot {m : ℕ} (x y : Fin m → ℂ) :
    ‖∑ i, x i * y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  have h1 : ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine (norm_sum_le Finset.univ (fun i => x i * y i)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => norm_mul (x i) (y i)
  have hA : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC : 0 ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h3 : (∑ i, ‖x i‖ * ‖y i‖) ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  have h4 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt ((∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2) :=
    (Real.le_sqrt hC (mul_nonneg hA hB)).2 h3
  refine h1.trans (h4.trans (le_of_eq ?_))
  exact Real.sqrt_mul hA _

lemma re_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    Complex.re (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.re (f i) := by
  simp only [← Complex.coe_reAddGroupHom]
  exact map_sum Complex.reAddGroupHom f s

lemma star_mul_self (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) w * w = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma nsq_eq {m : ℕ} (z : Fin m → ℂ) : (star z ⬝ᵥ z).re = ∑ i, ‖z i‖ ^ 2 := by
  have e1 : star z ⬝ᵥ z = ∑ i, star (z i) * z i := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [e1, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul_self (z i), Complex.ofReal_re]

lemma inner_bound {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    (U V : Fin m → ℂ) :
    ‖∑ i, V i * (T *ᵥ U) i‖ ≤ Real.sqrt (∑ i, ‖V i‖ ^ 2) * Real.sqrt (∑ i, ‖U i‖ ^ 2) := by
  have h := cs_dot V (T *ᵥ U)
  have hTU : (star (T *ᵥ U) ⬝ᵥ (T *ᵥ U)).re ≤ (star U ⬝ᵥ U).re := hT U
  rw [nsq_eq, nsq_eq] at hTU
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTU) (Real.sqrt_nonneg _))

/- cell integral bound -/
lemma cell_int_norm_le {W : ℝ} (hW : 0 < W) {m : ℕ} (f : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hfi : ∀ i : ℕ, i < m → IntervalIntegrable f MeasureTheory.volume (cA W m i) (cB W m i))
    (hf : ∀ x ∈ Set.Icc (-W) W, ‖f x‖ ≤ M) (i : ℕ) (hi : i < m) :
    ‖∫ x in cA W m i..cB W m i, f x‖ ≤ (2 * W / (m : ℝ)) * M := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hab : cA W m i ≤ cB W m i := cA_le_cB hW0 m i
  have hsub : ∀ x ∈ Set.Icc (cA W m i) (cB W m i), ‖f x‖ ≤ M := by
    intro x hx
    apply hf x
    exact ⟨le_trans (negW_le_cA hW0 m i) hx.1, le_trans hx.2 (cB_le_W hW0 hi)⟩
  have hconst : IntervalIntegrable (fun _ => M) MeasureTheory.volume (cA W m i) (cB W m i) :=
    Continuous.intervalIntegrable continuous_const (cA W m i) (cB W m i)
  calc ‖∫ x in cA W m i..cB W m i, f x‖
      ≤ ∫ x in cA W m i..cB W m i, ‖f x‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in cA W m i..cB W m i, M :=
        intervalIntegral.integral_mono_on hab (hfi i hi).norm hconst hsub
    _ = (cB W m i - cA W m i) * M := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
    _ = (2 * W / (m : ℝ)) * M := by rw [cB_sub_cA]

/- trace expansion -/
lemma Cm_apply (W : ℝ) (m : ℕ) (K : ℝ → ℝ → ℂ) (i j : Fin m) :
    Cm W m K i j = ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in cA W m i.val..cB W m i.val, ∫ y in cA W m j.val..cB W m j.val, K x y :=
  rfl

lemma trace_exp {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) (W : ℝ) (K : ℝ → ℝ → ℂ) :
    (T * Cm W m K).trace =
      ((m / (2 * W) : ℝ) : ℂ) * ∑ i : Fin m, ∑ k : Fin m,
        T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K x y) := by
  have h1 : (T * Cm W m K).trace = ∑ i : Fin m, ∑ k : Fin m, T i k * Cm W m K k i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [h1]
  simp only [Cm_apply]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/- rank one trace bound -/
noncomputable def cellInt (W : ℝ) (m : ℕ) (f : ℝ → ℂ) (i : Fin m) : ℂ :=
  ∫ x in cA W m i.val..cB W m i.val, f x

lemma trace_rankone {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    (W : ℝ) (hW : 0 < W) (u v : ℝ → ℂ) (Mu Mv : ℝ)
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hu : ∀ x ∈ Set.Icc (-W) W, ‖u x‖ ≤ Mu) (hv : ∀ y ∈ Set.Icc (-W) W, ‖v y‖ ≤ Mv)
    (huI : ∀ i : ℕ, i < m → IntervalIntegrable u MeasureTheory.volume (cA W m i) (cB W m i))
    (hvI : ∀ i : ℕ, i < m → IntervalIntegrable v MeasureTheory.volume (cA W m i) (cB W m i)) :
    ‖(T * Cm W m (fun x y => u x * v y)).trace‖ ≤ 2 * W * Mu * Mv := by
  by_cases hm : m = 0
  · subst hm
    have : (T * Cm W 0 (fun x y => u x * v y)).trace = 0 :=
      Matrix.trace_eq_zero_of_isEmpty _
    rw [this, norm_zero]
    positivity
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hW0 : 0 ≤ W := le_of_lt hW
    have hU : ∀ k : Fin m, ‖cellInt W m u k‖ ≤ (2 * W / (m : ℝ)) * Mu := by
      intro k
      exact cell_int_norm_le hW u hMu huI hu k.val k.isLt
    have hV : ∀ i : Fin m, ‖cellInt W m v i‖ ≤ (2 * W / (m : ℝ)) * Mv := by
      intro i
      exact cell_int_norm_le hW v hMv hvI hv i.val i.isLt
    have hX : 0 ≤ (2 * W / (m : ℝ)) * Mu := by positivity
    have hY : 0 ≤ (2 * W / (m : ℝ)) * Mv := by positivity
    have hU2 : ∑ i : Fin m, ‖cellInt W m u i‖ ^ 2 ≤ (m : ℝ) * ((2 * W / (m : ℝ)) * Mu) ^ 2 := by
      calc ∑ i : Fin m, ‖cellInt W m u i‖ ^ 2
          ≤ ∑ _i : Fin m, ((2 * W / (m : ℝ)) * Mu) ^ 2 :=
            Finset.sum_le_sum fun i _ => by nlinarith [hU i, hX, norm_nonneg (cellInt W m u i)]
        _ = (m : ℝ) * ((2 * W / (m : ℝ)) * Mu) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hV2 : ∑ i : Fin m, ‖cellInt W m v i‖ ^ 2 ≤ (m : ℝ) * ((2 * W / (m : ℝ)) * Mv) ^ 2 := by
      calc ∑ i : Fin m, ‖cellInt W m v i‖ ^ 2
          ≤ ∑ _i : Fin m, ((2 * W / (m : ℝ)) * Mv) ^ 2 :=
            Finset.sum_le_sum fun i _ => by nlinarith [hV i, hY, norm_nonneg (cellInt W m v i)]
        _ = (m : ℝ) * ((2 * W / (m : ℝ)) * Mv) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsU : Real.sqrt (∑ i : Fin m, ‖cellInt W m u i‖ ^ 2)
        ≤ Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mu) := by
      have e : Real.sqrt ((m : ℝ) * ((2 * W / (m : ℝ)) * Mu) ^ 2)
          = Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mu) := by
        rw [Real.sqrt_mul (by exact_mod_cast Nat.zero_le m), Real.sqrt_sq hX]
      calc Real.sqrt (∑ i : Fin m, ‖cellInt W m u i‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * ((2 * W / (m : ℝ)) * Mu) ^ 2) := Real.sqrt_le_sqrt hU2
        _ = Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mu) := e
    have hsV : Real.sqrt (∑ i : Fin m, ‖cellInt W m v i‖ ^ 2)
        ≤ Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mv) := by
      have e : Real.sqrt ((m : ℝ) * ((2 * W / (m : ℝ)) * Mv) ^ 2)
          = Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mv) := by
        rw [Real.sqrt_mul (by exact_mod_cast Nat.zero_le m), Real.sqrt_sq hY]
      calc Real.sqrt (∑ i : Fin m, ‖cellInt W m v i‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * ((2 * W / (m : ℝ)) * Mv) ^ 2) := Real.sqrt_le_sqrt hV2
        _ = Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mv) := e
    have hcell : ∀ (i k : Fin m),
        (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, u x * v y)
        = cellInt W m u k * cellInt W m v i := by
      intro i k
      have e1 : ∀ x : ℝ, (∫ y in cA W m i.val..cB W m i.val, u x * v y)
          = u x * (∫ y in cA W m i.val..cB W m i.val, v y) := by
        intro x
        exact intervalIntegral.integral_const_mul (u x) v
      simp_rw [e1]
      have e2 : (∫ x in cA W m k.val..cB W m k.val, u x * (∫ y in cA W m i.val..cB W m i.val, v y))
          = (∫ x in cA W m k.val..cB W m k.val, u x) * (∫ y in cA W m i.val..cB W m i.val, v y) :=
        intervalIntegral.integral_mul_const (∫ y in cA W m i.val..cB W m i.val, v y) u
      rw [e2]
      rfl
    have hkey : (T * Cm W m (fun x y => u x * v y)).trace
        = ((m / (2 * W) : ℝ) : ℂ) * ∑ i : Fin m, cellInt W m v i * (T *ᵥ cellInt W m u) i := by
      rw [trace_exp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hcell]
      conv_rhs => rw [Matrix.mulVec_apply_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hS : ‖∑ i : Fin m, cellInt W m v i * (T *ᵥ cellInt W m u) i‖
        ≤ Real.sqrt (∑ i, ‖cellInt W m v i‖ ^ 2) * Real.sqrt (∑ i, ‖cellInt W m u i‖ ^ 2) :=
      inner_bound T hT (cellInt W m u) (cellInt W m v)
    have hmain : ‖∑ i : Fin m, cellInt W m v i * (T *ᵥ cellInt W m u) i‖
        ≤ (Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mv)) * (Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mu)) :=
      hS.trans (mul_le_mul hsV hsU (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hY))
    have hnorm : ‖(T * Cm W m (fun x y => u x * v y)).trace‖
        = ((m / (2 * W) : ℝ)) * ‖∑ i : Fin m, cellInt W m v i * (T *ᵥ cellInt W m u) i‖ := by
      have hn : ‖((m / (2 * W) : ℝ) : ℂ)‖ = |(m / (2 * W) : ℝ)| := RCLike.norm_ofReal _
      rw [hkey, norm_mul, hn,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) (by positivity : 0 ≤ 2 * W))]
    calc ‖(T * Cm W m (fun x y => u x * v y)).trace‖
        = ((m / (2 * W) : ℝ)) * ‖∑ i : Fin m, cellInt W m v i * (T *ᵥ cellInt W m u) i‖ := hnorm
      _ ≤ ((m / (2 * W) : ℝ)) * ((Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mv)) *
            (Real.sqrt (m : ℝ) * ((2 * W / (m : ℝ)) * Mu))) :=
          mul_le_mul_of_nonneg_left hmain (div_nonneg (Nat.cast_nonneg m) (by positivity))
      _ = 2 * W * Mu * Mv := by
          have hm0' : (m : ℝ) ≠ 0 := hm0
          have hWn : (2 * W : ℝ) ≠ 0 := by positivity
          have hmn : 0 ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
          ring_nf
          rw [Real.sq_sqrt hmn]
          field_simp [hm0', hWn]

/- set-integral form of a cell double integral -/
lemma cell_setIntegral {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (K : ℝ → ℝ → ℂ) (i k : ℕ)
    (hi : i < m) (hk : k < m)
    (hK : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume) :
    ∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K x y
      = ∫ z in (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)), K z.1 z.2 := by
  have hk' : cA W m k ≤ cB W m k := cA_le_cB hW m k
  have hi' : cA W m i ≤ cB W m i := cA_le_cB hW m i
  have hsub : (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i))
      ⊆ (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hK' : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    hK.mono_set hsub
  simp only [intervalIntegral.integral_of_le hk', intervalIntegral.integral_of_le hi']
  symm
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ => K z.1 z.2) hK'

/- splitting a cell double integral over a sum of four kernels -/
lemma cell_split4 {W : ℝ} (hW : 0 ≤ W) (m : ℕ) (K K1 K2 K3 K4 : ℝ → ℝ → ℂ) (i k : ℕ)
    (hi : i < m) (hk : k < m)
    (hcong : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
      K x y = K1 x y + K2 x y + K3 x y + K4 x y)
    (hK : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume)
    (h1 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume)
    (h2 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K2 z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume)
    (h3 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K3 z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume)
    (h4 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K4 z.1 z.2)
      (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) MeasureTheory.volume) :
    ∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K x y
      = (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K1 x y)
      + (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K2 x y)
      + (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K3 x y)
      + (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K4 x y) := by
  have hR : (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i))
      ⊆ (Set.Icc (cA W m k) (cB W m k) ×ˢ Set.Icc (cA W m i) (cB W m i)) :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have h1' : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h1.mono_set hR
  have h2' : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K2 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h2.mono_set hR
  have h3' : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K3 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h3.mono_set hR
  have h4' : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K4 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h4.mono_set hR
  rw [cell_setIntegral hW m K i k hi hk hK, cell_setIntegral hW m K1 i k hi hk h1,
    cell_setIntegral hW m K2 i k hi hk h2, cell_setIntegral hW m K3 i k hi hk h3,
    cell_setIntegral hW m K4 i k hi hk h4]
  have hc : ∀ z : ℝ × ℝ, z ∈ (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) →
      K z.1 z.2 = K1 z.1 z.2 + K2 z.1 z.2 + K3 z.1 z.2 + K4 z.1 z.2 := by
    intro z hz
    have hz' := Set.mem_prod.mp hz
    have hz1 : z.1 ∈ Set.Ioc (cA W m k) (cB W m k) := hz'.1
    have hz2 : z.2 ∈ Set.Ioc (cA W m i) (cB W m i) := hz'.2
    have hA : z.1 ∈ Set.Icc (-W) W :=
      ⟨le_trans (negW_le_cA hW m k) (le_of_lt hz1.1), le_trans hz1.2 (cB_le_W hW hk)⟩
    have hB : z.2 ∈ Set.Icc (-W) W :=
      ⟨le_trans (negW_le_cA hW m i) (le_of_lt hz2.1), le_trans hz2.2 (cB_le_W hW hi)⟩
    exact hcong z.1 hA z.2 hB
  rw [MeasureTheory.setIntegral_congr_fun (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc) hc]
  have h12 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2 + K2 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h1'.add h2'
  have h123 : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2 + K2 z.1 z.2 + K3 z.1 z.2)
      (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)) MeasureTheory.volume :=
    h12.add h3'
  have e4 := MeasureTheory.integral_add h123 h4'
  have e3 := MeasureTheory.integral_add h12 h3'
  have e2 := MeasureTheory.integral_add h1' h2'
  exact Eq.trans e4
    (congrArg (fun w => w + (∫ z in (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)),
        (fun z : ℝ × ℝ => K4 z.1 z.2) z))
      (Eq.trans e3
        (congrArg (fun w => w + (∫ z in (Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)),
          (fun z : ℝ × ℝ => K3 z.1 z.2) z)) e2)))

/- truncated version of H: globally measurable, equal to H on the box -/
noncomputable def Hb (W : ℝ) (H : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ :=
  (Set.Icc (-W) W ×ˢ Set.Icc (-W) W).piecewise (fun z : ℝ × ℝ => H z.1 z.2) (fun _ => 0)

lemma Hb_measurable (W : ℝ) (H : ℝ → ℝ → ℂ)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) :
    Measurable (Hb W H) := by
  have hs : MeasurableSet (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    MeasurableSet.prod isClosed_Icc.measurableSet isClosed_Icc.measurableSet
  exact ContinuousOn.measurable_piecewise hHc continuousOn_const hs

lemma Hb_eq (W : ℝ) (H : ℝ → ℝ → ℂ) (z : ℝ × ℝ)
    (hz : z ∈ Set.Icc (-W) W ×ˢ Set.Icc (-W) W) : Hb W H z = H z.1 z.2 :=
  Set.piecewise_eq_of_mem _ _ _ hz

lemma Hb_eq_pair (W : ℝ) (H : ℝ → ℝ → ℂ) (x y : ℝ)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    Hb W H (x, y) = H x y :=
  Hb_eq W H (x, y) ⟨hx, hy⟩

lemma Hb_bdd (W : ℝ) (H : ℝ → ℝ → ℂ) (hW : 0 ≤ W)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × ℝ, ‖Hb W H z‖ ≤ M := by
  have hs : IsCompact (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    isCompact_Icc.prod isCompact_Icc
  have hn : (Set.Icc (-W) W ×ˢ Set.Icc (-W) W).Nonempty := by
    refine ⟨(-W, -W), ⟨?_, ?_⟩⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
  obtain ⟨z0, hz0, hmax⟩ := hs.exists_isMaxOn hn (hHc.norm)
  refine ⟨‖H z0.1 z0.2‖, norm_nonneg _, ?_⟩
  intro z
  by_cases hz : z ∈ (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)
  · have e : Hb W H z = H z.1 z.2 := Hb_eq W H z hz
    rw [e]
    exact hmax hz
  · have e : Hb W H z = 0 := Set.piecewise_eq_of_notMem _ _ _ hz
    rw [e, norm_zero]
    exact norm_nonneg _

/- integrability of bounded measurable functions -/
lemma integrableOn_bdd {α : Type} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {E : Type} [NormedAddCommGroup E] {f : α → E} {s : Set α}
    (hs : MeasurableSet s)
    (hsm : MeasureTheory.AEStronglyMeasurable f (μ.restrict s))
    (hfin : μ s < ⊤) {M : ℝ}
    (hbdd : ∀ x ∈ s, ‖f x‖ ≤ M) :
    MeasureTheory.IntegrableOn f s μ := by
  refine ⟨hsm, MeasureTheory.HasFiniteIntegral.restrict_of_bounded M hfin ?_⟩
  filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
  exact hbdd x hx

lemma chi_measurable (x : ℝ) : Measurable (fun t : ℝ => chi t x) := by
  have : (fun t : ℝ => chi t x) = (Set.Iic x).piecewise (fun _ => (1:ℂ)) (fun _ => 0) := by
    funext t
    simp [chi, Set.piecewise, Set.mem_Iic]
  rw [this]
  exact Measurable.piecewise measurableSet_Iic measurable_const measurable_const

lemma chi_norm_le (s x : ℝ) : ‖chi s x‖ ≤ 1 := by
  simp only [chi]
  split_ifs <;> simp

lemma chi_eq_one {s x : ℝ} (h : s ≤ x) : chi s x = 1 := by simp [chi, h]
lemma chi_eq_zero {s x : ℝ} (h : ¬ s ≤ x) : chi s x = 0 := by simp [chi, h]

/- interval integrability from strong measurability + a bound on an interval -/
lemma ii_of_bdd {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hsm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc a b)))
    {M : ℝ} (hbdd : ∀ x ∈ Set.Ioc a b, ‖f x‖ ≤ M) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact integrableOn_bdd measurableSet_Ioc hsm (by simpa using MeasureTheory.measure_Ioc_lt_top a b) hbdd

/- the cumulative-integral indicator identity -/
lemma cum_ext {W : ℝ} (hW : 0 < W) (A : ℝ → ℂ) (x : ℝ) (hx : x ∈ Set.Icc (-W) W)
    (hsm : MeasureTheory.StronglyMeasurable A)
    {M : ℝ} (hAb : ∀ s ∈ Set.Icc (-W) W, ‖A s‖ ≤ M) :
    ∫ s in (-W)..W, A s * chi s x = ∫ s in (-W)..x, A s := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hx1 : -W ≤ x := hx.1
  have hx2 : x ≤ W := hx.2
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hAb (-W) ⟨le_rfl, le_trans hx1 hx2⟩)
  have hmul : ∀ s ∈ Set.Icc (-W) W, ‖A s * chi s x‖ ≤ M := by
    intro s hs
    calc ‖A s * chi s x‖ = ‖A s‖ * ‖chi s x‖ := norm_mul _ _
      _ ≤ M * 1 := mul_le_mul (hAb s hs) (chi_norm_le s x) (norm_nonneg _) hM
      _ = M := by ring
  have hG : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => A s * chi s x)
      MeasureTheory.volume :=
    (hsm.aestronglyMeasurable.mul (chi_measurable x).aestronglyMeasurable)
  have hsmW : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => A s * chi s x)
      (MeasureTheory.volume.restrict (Set.Ioc (-W) W)) :=
    hG.mono_measure MeasureTheory.Measure.restrict_le_self
  have hsm1 : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => A s * chi s x)
      (MeasureTheory.volume.restrict (Set.Ioc (-W) x)) :=
    hG.mono_measure MeasureTheory.Measure.restrict_le_self
  have hsm2 : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => A s * chi s x)
      (MeasureTheory.volume.restrict (Set.Ioc x W)) :=
    hG.mono_measure MeasureTheory.Measure.restrict_le_self
  have hI_1 : IntervalIntegrable (fun s => A s * chi s x) MeasureTheory.volume (-W) x :=
    ii_of_bdd hx1 hsm1 (fun s hs => hmul s ⟨le_of_lt hs.1, le_trans hs.2 hx2⟩)
  have hI_2 : IntervalIntegrable (fun s => A s * chi s x) MeasureTheory.volume x W :=
    ii_of_bdd hx2 hsm2 (fun s hs => hmul s ⟨le_trans hx1 (le_of_lt hs.1), hs.2⟩)
  have hsplit : (∫ s in (-W)..x, A s * chi s x) + (∫ s in x..W, A s * chi s x)
      = ∫ s in (-W)..W, A s * chi s x :=
    intervalIntegral.integral_add_adjacent_intervals hI_1 hI_2
  have l1 : (∫ s in (-W)..x, A s * chi s x) = ∫ s in (-W)..x, A s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc (-W) x := by
      rw [← Set.uIcc_of_le hx1]
      exact hs
    show A s * chi s x = A s
    rw [chi_eq_one hs'.2, mul_one]
  have l2 : (∫ s in x..W, A s * chi s x) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo]
    · rw [intervalIntegral.integral_zero]
    · intro s hs
      have : ¬ s ≤ x := by
        have h1 : x < s := by
          have h2 := hs.1
          rwa [min_eq_left hx2] at h2
        linarith
      show A s * chi s x = 0
      rw [chi_eq_zero this, mul_zero]
  rw [← hsplit, l1, l2, add_zero]

lemma Hb_strong (W : ℝ) (H : ℝ → ℝ → ℂ)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) (s : ℝ) :
    MeasureTheory.StronglyMeasurable (fun t : ℝ => Hb W H (s, t)) :=
  ((Hb_measurable W H hHc).comp (Continuous.prodMk_right s).measurable).stronglyMeasurable

/- the remainder as a box integral of the truncated H with chi factors -/
lemma remn_eq_box {W : ℝ} (hW : 0 < W) (H : ℝ → ℝ → ℂ)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    (x y : ℝ) (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    remn W H x y
      = ∫ s in (-W)..W, ∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hx1 : -W ≤ x := hx.1
  have hx2 : x ≤ W := hx.2
  have hy1 : -W ≤ y := hy.1
  have hy2 : y ≤ W := hy.2
  obtain ⟨M, hM0, hMb⟩ := Hb_bdd W H hW0 hHc
  have hB : ∀ s t : ℝ, ‖Hb W H (s, t)‖ ≤ M := fun s t => hMb (s, t)
  -- step 1: inner t integral
  have hinner : ∀ s : ℝ, (∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x)
      = (∫ t in (-W)..W, Hb W H (s, t) * chi t y) * chi s x := by
    intro s
    exact intervalIntegral.integral_mul_const (chi s x) (fun t => Hb W H (s, t) * chi t y)
  -- step 2: cum_ext for fixed s
  have hA : ∀ s : ℝ, (∫ t in (-W)..W, Hb W H (s, t) * chi t y) = ∫ t in (-W)..y, Hb W H (s, t) := by
    intro s
    exact cum_ext hW (fun t => Hb W H (s, t)) y hy (Hb_strong W H hHc s)
      (fun t ht => hB s t)
  -- combine steps 1-2
  have hS : (∫ s in (-W)..W, ∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x)
      = ∫ s in (-W)..W, (∫ t in (-W)..y, Hb W H (s, t)) * chi s x := by
    simp_rw [hinner, hA]
  rw [hS]
  -- step 3: cum_ext for the s integral
  set A : ℝ → ℂ := fun s => ∫ t in (-W)..y, Hb W H (s, t)
  have hAeq : (fun s => ∫ t in (-W)..y, Hb W H (s, t)) = A := rfl
  have hAstrong : MeasureTheory.StronglyMeasurable A := by
    have h1 : MeasureTheory.StronglyMeasurable
        (fun s : ℝ => ∫ t, (Set.Ioc (-W) y).indicator (fun t => Hb W H (s, t)) t ∂MeasureTheory.volume) := by
      refine MeasureTheory.StronglyMeasurable.integral_prod_right ?_
      have hunc : Function.uncurry (fun (s t : ℝ) => (Set.Ioc (-W) y).indicator (fun t => Hb W H (s, t)) t)
          = (fun w : ℝ × ℝ => (Set.Ioc (-W) y).indicator (fun t => Hb W H (w.1, t)) w.2) := by
        funext w
        simp only [Function.uncurry]
      rw [hunc]
      refine (Measurable.ite ?_ (Hb_measurable W H hHc) measurable_const).stronglyMeasurable
      show MeasurableSet (Prod.snd ⁻¹' Set.Ioc (-W) y)
      exact MeasurableSet.preimage measurableSet_Ioc measurable_snd
    have h2 : (fun s : ℝ => ∫ t, (Set.Ioc (-W) y).indicator (fun t => Hb W H (s, t)) t ∂MeasureTheory.volume) = A := by
      funext s
      have e1 : (∫ t, (Set.Ioc (-W) y).indicator (fun t => Hb W H (s, t)) t ∂MeasureTheory.volume)
          = ∫ t in Set.Ioc (-W) y, Hb W H (s, t) := by
        rw [MeasureTheory.integral_indicator measurableSet_Ioc]
      rw [e1]
      have e2 : (∫ t in Set.Ioc (-W) y, Hb W H (s, t)) = ∫ t in (-W)..y, Hb W H (s, t) := by
        rw [intervalIntegral.integral_of_le hy1]
      rw [e2]
    rw [← h2]
    exact h1
  have hAb : ∀ s ∈ Set.Icc (-W) W, ‖A s‖ ≤ 2 * W * M := by
    intro s hs
    have hsmn : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => ‖Hb W H (s, t)‖)
        (MeasureTheory.volume.restrict (Set.Ioc (-W) y)) :=
      (Hb_strong W H hHc s).norm.aestronglyMeasurable.mono_measure
        MeasureTheory.Measure.restrict_le_self
    have hii0 : IntervalIntegrable (fun t : ℝ => Hb W H (s, t)) MeasureTheory.volume (-W) y := by
      have hsm0 : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => Hb W H (s, t))
          (MeasureTheory.volume.restrict (Set.Ioc (-W) y)) :=
        (Hb_strong W H hHc s).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      exact ii_of_bdd hy1 hsm0 (fun t ht => hB s t)
    have hii : IntervalIntegrable (fun t : ℝ => ‖Hb W H (s, t)‖) MeasureTheory.volume (-W) y :=
      hii0.norm
    have hconst : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume (-W) y :=
      Continuous.intervalIntegrable continuous_const (-W) y
    have hle : ‖∫ t in (-W)..y, Hb W H (s, t)‖ ≤ ∫ t in (-W)..y, ‖Hb W H (s, t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hy1
    have hle2 : (∫ t in (-W)..y, ‖Hb W H (s, t)‖) ≤ (∫ t in (-W)..y, M) :=
      intervalIntegral.integral_mono_on hy1 hii hconst (fun t ht => hB s t)
    have hle3 : (∫ t in (-W)..y, M) = (y - (-W)) * M := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    calc ‖A s‖ = ‖∫ t in (-W)..y, Hb W H (s, t)‖ := rfl
      _ ≤ ∫ t in (-W)..y, ‖Hb W H (s, t)‖ := hle
      _ ≤ ∫ t in (-W)..y, M := hle2
      _ = (y - (-W)) * M := hle3
      _ ≤ 2 * W * M := by nlinarith [hM0, hy1, hy2]
  have h3 : (∫ s in (-W)..W, A s * chi s x) = ∫ s in (-W)..x, A s :=
    cum_ext hW A x hx hAstrong hAb
  rw [h3]
  -- step 4: back to remn via Hb = H on the box
  have hconv : (∫ s in (-W)..x, A s) = ∫ s in (-W)..x, ∫ t in (-W)..y, H s t := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc (-W) x := by
      rw [← Set.uIcc_of_le hx1]
      exact hs
    show (∫ t in (-W)..y, Hb W H (s, t)) = ∫ t in (-W)..y, H s t
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (-W) y := by
      rw [← Set.uIcc_of_le hy1]
      exact ht
    exact Hb_eq_pair W H s t ⟨hs'.1, le_trans hs'.2 hx2⟩ ⟨ht'.1, le_trans ht'.2 hy2⟩
  rw [hconv]
  rfl


/- =============================================================
   Piece IV: the double-integral remainder
   ============================================================= -/

lemma chi2_measurable (t : ℝ) : Measurable (fun y : ℝ => chi t y) := by
  have h : (fun y : ℝ => chi t y) = (Set.Ici t).piecewise (fun _ => (1:ℂ)) (fun _ => 0) := by
    funext y
    simp [chi, Set.piecewise, Set.mem_Ici]
  rw [h]
  exact Measurable.piecewise measurableSet_Ici measurable_const measurable_const

lemma chiU_measurable : Measurable (fun w : ℝ × ℝ => chi w.1 w.2) := by
  have h : (fun w : ℝ × ℝ => chi w.1 w.2)
      = ({w : ℝ × ℝ | w.1 ≤ w.2}).piecewise (fun _ => (1:ℂ)) (fun _ => 0) := by
    funext w
    simp [chi, Set.piecewise]
  rw [h]
  exact Measurable.piecewise (measurableSet_le measurable_fst measurable_snd)
    measurable_const measurable_const

lemma ph_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (ph f) := by
  show Continuous (fun x : ℝ => Complex.exp (Complex.I * ((f x : ℝ) : ℂ)))
  fun_prop

lemma ph_meas {f : ℝ → ℝ} (hf : Continuous f) : Measurable (ph f) :=
  (ph_cont hf).measurable

noncomputable def K4k (W : ℝ) (H : ℝ → ℝ → ℂ) (p q : ℝ → ℝ) (x y : ℝ) : ℂ :=
  ph p x * (ph q y * remn W H x y)

noncomputable def Phi4 (W : ℝ) (H : ℝ → ℝ → ℂ) (p q : ℝ → ℝ) (x y s t : ℝ) : ℂ :=
  Hb W H (s, t) * (ph p x * chi s x) * (ph q y * chi t y)

noncomputable def Pint (W : ℝ) (m : ℕ) (p : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℂ :=
  ∫ x in cA W m k..cB W m k, ph p x * chi s x

noncomputable def Qint (W : ℝ) (m : ℕ) (q : ℝ → ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ∫ y in cA W m i..cB W m i, ph q y * chi t y

lemma Phi4_joint {W : ℝ} {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Phi4 W H p q w.1.1 w.1.2 w.2.1 w.2.2) := by
  show Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    Hb W H (w.2.1, w.2.2) * (ph p w.1.1 * chi w.2.1 w.1.1) * (ph q w.1.2 * chi w.2.2 w.1.2))
  have m1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Hb W H (w.2.1, w.2.2)) :=
    (Hb_measurable W H hHc).comp measurable_snd
  have m2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ph p w.1.1) :=
    (ph_meas hp).comp (measurable_fst.comp measurable_fst)
  have m3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ph q w.1.2) :=
    (ph_meas hq).comp (measurable_snd.comp measurable_fst)
  have m4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => chi w.2.1 w.1.1) :=
    chiU_measurable.comp
      (Measurable.prodMk (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst))
  have m5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => chi w.2.2 w.1.2) :=
    chiU_measurable.comp
      (Measurable.prodMk (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  exact (m1.mul (m2.mul m4)).mul (m3.mul m5)

lemma Phi4_bnd {W : ℝ} (hW : 0 ≤ W) {H : ℝ → ℝ → ℂ} (p q : ℝ → ℝ)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y s t : ℝ, ‖Phi4 W H p q x y s t‖ ≤ M := by
  obtain ⟨M, hM0, hMb⟩ := Hb_bdd W H hW hHc
  refine ⟨M, hM0, ?_⟩
  intro x y s t
  have a1 : ‖ph p x * chi s x‖ ≤ 1 := by
    rw [norm_mul, norm_ph]
    rw [one_mul]
    exact chi_norm_le s x
  have a2 : ‖ph q y * chi t y‖ ≤ 1 := by
    rw [norm_mul, norm_ph]
    rw [one_mul]
    exact chi_norm_le t y
  have e : ‖Phi4 W H p q x y s t‖
      = ‖Hb W H (s, t)‖ * ‖ph p x * chi s x‖ * ‖ph q y * chi t y‖ := by
    simp only [Phi4]
    rw [norm_mul, norm_mul]
  rw [e]
  calc ‖Hb W H (s, t)‖ * ‖ph p x * chi s x‖ * ‖ph q y * chi t y‖
      ≤ ‖Hb W H (s, t)‖ * 1 * 1 := by gcongr
    _ = ‖Hb W H (s, t)‖ := by ring
    _ ≤ M := hMb (s, t)

lemma prod_lt_top {α : Type} {β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    (s : Set α) (t : Set β) (hs : μ s < ⊤) (ht : ν t < ⊤) :
    (μ.prod ν) (s ×ˢ t) < ⊤ := by
  rw [MeasureTheory.Measure.prod_prod s t]
  exact ENNReal.mul_lt_top hs ht

lemma prod_vol_lt_top {α : Type} {β : Type}
    [MeasureTheory.MeasureSpace α] [MeasureTheory.MeasureSpace β]
    [MeasureTheory.SFinite (MeasureTheory.volume : MeasureTheory.Measure α)]
    [MeasureTheory.SFinite (MeasureTheory.volume : MeasureTheory.Measure β)]
    (s : Set α) (t : Set β) (hs : MeasureTheory.volume s < ⊤) (ht : MeasureTheory.volume t < ⊤) :
    MeasureTheory.volume (s ×ˢ t) < ⊤ := by
  show (MeasureTheory.volume.prod MeasureTheory.volume) (s ×ˢ t) < ⊤
  exact prod_lt_top s t hs ht

lemma ioc_vol_lt_top (a b : ℝ) : MeasureTheory.volume (Set.Ioc a b) < ⊤ :=
  measure_Ioc_lt_top

/- set-integral form of a double interval integral over a general rectangle -/
lemma rect_setIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℂ)
    (hf : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => f w.1 w.2)
      (Set.Ioc a b ×ˢ Set.Ioc c d) MeasureTheory.volume) :
    ∫ x in a..b, ∫ y in c..d, f x y
      = ∫ w in (Set.Ioc a b ×ˢ Set.Ioc c d), f w.1 w.2 := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  symm
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ => f z.1 z.2) hf

/- K4k equals the box integral of Phi4 -/
lemma K4k_eq {W : ℝ} (hW : 0 < W) {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    (x y : ℝ) (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    K4k W H p q x y = ∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t := by
  have h := remn_eq_box hW H hHc x y hx hy
  show ph p x * (ph q y * remn W H x y) = _
  rw [h]
  rw [(intervalIntegral.integral_const_mul (ph q y)
      (fun s : ℝ => ∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x)).symm]
  rw [(intervalIntegral.integral_const_mul (ph p x)
      (fun s : ℝ => ph q y * (∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x))).symm]
  apply intervalIntegral.integral_congr
  intro s hs
  beta_reduce
  have e2 : ph p x * (ph q y * (∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x))
      = (ph p x * ph q y) * (∫ t in (-W)..W, Hb W H (s, t) * chi t y * chi s x) := by ring
  rw [e2]
  rw [(intervalIntegral.integral_const_mul (ph p x * ph q y)
      (fun t : ℝ => Hb W H (s, t) * chi t y * chi s x)).symm]
  apply intervalIntegral.integral_congr
  intro t ht
  beta_reduce
  show (ph p x * ph q y) * (Hb W H (s, t) * chi t y * chi s x) = Phi4 W H p q x y s t
  simp only [Phi4]
  ring


/- Fubini exchange for the four-fold integral in piece 4 -/
lemma piece4_swap {W : ℝ} (hW : 0 < W) {m : ℕ} {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    (k i : ℕ) (hk : k < m) (hi : i < m) :
    ∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i,
        (∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t)
      = ∫ s in (-W)..W, ∫ t in (-W)..W,
        (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, Phi4 W H p q x y s t) := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hkab : cA W m k ≤ cB W m k := cA_le_cB hW0 m k
  have hiab : cA W m i ≤ cB W m i := cA_le_cB hW0 m i
  have hWab : (-W : ℝ) ≤ W := by linarith
  set RA : Set (ℝ × ℝ) := Set.Ioc (cA W m k) (cB W m k) ×ˢ Set.Ioc (cA W m i) (cB W m i)
  set RB : Set (ℝ × ℝ) := Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W
  have hR12m : MeasureTheory.volume
      (RA) < ⊤ :=
    prod_vol_lt_top _ _ (ioc_vol_lt_top _ _) (ioc_vol_lt_top _ _)
  have hR34m : MeasureTheory.volume (RB) < ⊤ :=
    prod_vol_lt_top _ _ (ioc_vol_lt_top (-W) W) (ioc_vol_lt_top (-W) W)
  obtain ⟨M, hM0, hMb⟩ := Phi4_bnd hW0 p q hHc
  -- joint integrability on the product of the two rectangles
  have hJ : MeasureTheory.IntegrableOn
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Phi4 W H p q w.1.1 w.1.2 w.2.1 w.2.2)
      ((RA)
        ×ˢ (RB)) MeasureTheory.volume := by
    have hs : MeasurableSet ((RA)
        ×ˢ (RB)) :=
      (measurableSet_Ioc.prod measurableSet_Ioc).prod (measurableSet_Ioc.prod measurableSet_Ioc)
    have hsm : MeasureTheory.AEStronglyMeasurable
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Phi4 W H p q w.1.1 w.1.2 w.2.1 w.2.2)
        (MeasureTheory.volume.restrict
          ((RA)
            ×ˢ (RB))) :=
      (Phi4_joint hp hq hHc).aestronglyMeasurable.mono_measure
        MeasureTheory.Measure.restrict_le_self
    have hfin : MeasureTheory.volume
        ((RA)
          ×ˢ (RB)) < ⊤ :=
      prod_vol_lt_top _ _ hR12m hR34m
    exact integrableOn_bdd hs hsm hfin (fun w _ => hMb w.1.1 w.1.2 w.2.1 w.2.2)
  have hj : MeasureTheory.Integrable
      (Function.uncurry (fun z w : ℝ × ℝ => Phi4 W H p q z.1 z.2 w.1 w.2))
      ((MeasureTheory.volume.restrict
          (RA)).prod
        (MeasureTheory.volume.restrict (RB))) := by
    have e : ((MeasureTheory.volume.restrict
          (RA)).prod
        (MeasureTheory.volume.restrict (RB)))
        = MeasureTheory.volume.restrict
          ((RA)
            ×ˢ (RB)) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    rw [e]
    exact hJ
  -- inner equality: double interval integral = product set integral
  have hinner : ∀ x y : ℝ,
      (∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t)
      = ∫ w in (RB), Phi4 W H p q x y w.1 w.2 := by
    intro x y
    have hsl : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => Phi4 W H p q x y w.1 w.2)
        (RB) MeasureTheory.volume := by
      refine integrableOn_bdd (measurableSet_Ioc.prod measurableSet_Ioc) ?_ hR34m
        (fun w _ => hMb x y w.1 w.2)
      exact ((Phi4_joint hp hq hHc).comp (Measurable.prodMk
        (Measurable.prodMk measurable_const measurable_const) measurable_id)).aestronglyMeasurable
        |>.mono_measure MeasureTheory.Measure.restrict_le_self
    exact rect_setIntegral hWab hWab (fun s t => Phi4 W H p q x y s t) hsl
  have hinner2 : ∀ s t : ℝ,
      (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, Phi4 W H p q x y s t)
      = ∫ z in (RA),
          Phi4 W H p q z.1 z.2 s t := by
    intro s t
    have hsl : MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => Phi4 W H p q z.1 z.2 s t)
        (RA) MeasureTheory.volume := by
      refine integrableOn_bdd (measurableSet_Ioc.prod measurableSet_Ioc) ?_ hR12m
        (fun z _ => hMb z.1 z.2 s t)
      exact ((Phi4_joint hp hq hHc).comp (Measurable.prodMk measurable_id
        (Measurable.prodMk measurable_const measurable_const))).aestronglyMeasurable
        |>.mono_measure MeasureTheory.Measure.restrict_le_self
    exact rect_setIntegral hkab hiab (fun x y => Phi4 W H p q x y s t) hsl
  -- marginal integrability
  have hA : MeasureTheory.IntegrableOn
      (fun z : ℝ × ℝ => ∫ w in (RB),
        Phi4 W H p q z.1 z.2 w.1 w.2)
      (RA) MeasureTheory.volume :=
    MeasureTheory.Integrable.integral_prod_left hj
  have hB : MeasureTheory.IntegrableOn
      (fun w : ℝ × ℝ => ∫ z in (RA),
        Phi4 W H p q z.1 z.2 w.1 w.2)
      (RB) MeasureTheory.volume :=
    MeasureTheory.Integrable.integral_prod_right hj
  -- assemble the chain
  have h1a : (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i,
        (∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t))
      = (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i,
        (∫ w in (RB), Phi4 W H p q x y w.1 w.2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    exact hinner x y
  have h1b : (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i,
        (∫ w in (RB), Phi4 W H p q x y w.1 w.2))
      = ∫ z in (RA),
        (∫ w in (RB), Phi4 W H p q z.1 z.2 w.1 w.2) :=
    rect_setIntegral hkab hiab
      (fun x y => ∫ w in (RB), Phi4 W H p q x y w.1 w.2) hA
  have hswap : (∫ z in RA, (∫ w in RB, Phi4 W H p q z.1 z.2 w.1 w.2)) = (∫ w in RB, (∫ z in RA, Phi4 W H p q z.1 z.2 w.1 w.2)) :=
    MeasureTheory.integral_integral_swap hj
  have h3a : (∫ s in (-W)..W, ∫ t in (-W)..W,
        (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, Phi4 W H p q x y s t))
      = (∫ s in (-W)..W, ∫ t in (-W)..W,
        (∫ z in RA, Phi4 W H p q z.1 z.2 s t)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro t ht
    exact hinner2 s t
  have h3b : (∫ s in (-W)..W, ∫ t in (-W)..W,
        (∫ z in RA, Phi4 W H p q z.1 z.2 s t))
      = (∫ w in RB, (∫ z in RA, Phi4 W H p q z.1 z.2 w.1 w.2)) :=
    rect_setIntegral hWab hWab
      (fun s t => ∫ z in RA, Phi4 W H p q z.1 z.2 s t) hB
  exact (h1a.trans h1b).trans (hswap.trans (h3b.symm.trans h3a.symm))

/- piece 4 cell integral in factored form -/
lemma piece4_cell {W : ℝ} (hW : 0 < W) {m : ℕ} {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    (k i : ℕ) (hk : k < m) (hi : i < m) :
    ∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K4k W H p q x y
      = ∫ s in (-W)..W, ∫ t in (-W)..W,
          Hb W H (s, t) * Pint W m p k s * Qint W m q i t := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hkab : cA W m k ≤ cB W m k := cA_le_cB hW0 m k
  have hiab : cA W m i ≤ cB W m i := cA_le_cB hW0 m i
  have hK : ∀ x ∈ Set.Icc (cA W m k) (cB W m k), ∀ y ∈ Set.Icc (cA W m i) (cB W m i),
      K4k W H p q x y = ∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t := by
    intro x hx y hy
    have hxb : x ∈ Set.Icc (-W) W :=
      ⟨le_trans (negW_le_cA hW0 m k) hx.1, le_trans hx.2 (cB_le_W hW0 hk)⟩
    have hyb : y ∈ Set.Icc (-W) W :=
      ⟨le_trans (negW_le_cA hW0 m i) hy.1, le_trans hy.2 (cB_le_W hW0 hi)⟩
    exact K4k_eq hW hHc x y hxb hyb
  have step1 : (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, K4k W H p q x y)
      = (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i,
          ∫ s in (-W)..W, ∫ t in (-W)..W, Phi4 W H p q x y s t) := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    have hxi : x ∈ Set.Icc (cA W m k) (cB W m k) := by
      rw [← Set.uIcc_of_le hkab]
      exact hx
    have hyi : y ∈ Set.Icc (cA W m i) (cB W m i) := by
      rw [← Set.uIcc_of_le hiab]
      exact hy
    exact hK x hxi y hyi
  rw [step1, piece4_swap hW hp hq hHc k i hk hi]
  apply intervalIntegral.integral_congr
  intro s hs
  beta_reduce
  apply intervalIntegral.integral_congr
  intro t ht
  beta_reduce
  have h1 : ∀ x : ℝ, (∫ y in cA W m i..cB W m i, Phi4 W H p q x y s t)
      = (Hb W H (s, t) * (ph p x * chi s x)) * Qint W m q i t := by
    intro x
    have e : (fun y : ℝ => Phi4 W H p q x y s t)
        = (fun y => (Hb W H (s, t) * (ph p x * chi s x)) * (ph q y * chi t y)) := by
      funext y
      rfl
    rw [e]
    have e2 : (∫ y in cA W m i..cB W m i,
        (Hb W H (s, t) * (ph p x * chi s x)) * (ph q y * chi t y))
        = (Hb W H (s, t) * (ph p x * chi s x)) * (∫ y in cA W m i..cB W m i, ph q y * chi t y) :=
      intervalIntegral.integral_const_mul _ _
    rw [e2]
    rfl
  have hstep : (∫ x in cA W m k..cB W m k, ∫ y in cA W m i..cB W m i, Phi4 W H p q x y s t)
      = (∫ x in cA W m k..cB W m k,
          (Hb W H (s, t) * (ph p x * chi s x)) * Qint W m q i t) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact h1 x
  rw [hstep]
  have e3 : (fun x : ℝ => (Hb W H (s, t) * (ph p x * chi s x)) * Qint W m q i t)
      = (fun x => (Hb W H (s, t) * Qint W m q i t) * (ph p x * chi s x)) := by
    funext x
    ring
  rw [e3]
  have e4 : (∫ x in cA W m k..cB W m k,
      (Hb W H (s, t) * Qint W m q i t) * (ph p x * chi s x))
      = (Hb W H (s, t) * Qint W m q i t) * (∫ x in cA W m k..cB W m k, ph p x * chi s x) :=
    intervalIntegral.integral_const_mul _ _
  rw [e4]
  have e5 : (∫ x in cA W m k..cB W m k, ph p x * chi s x) = Pint W m p k s := rfl
  rw [e5]
  ring


/- strong measurability of cell integrals in the free variable -/
lemma Pint_strong {W : ℝ} (hW : 0 < W) {m : ℕ} {p : ℝ → ℝ} (hp : Continuous p) (k : ℕ) :
    MeasureTheory.StronglyMeasurable (fun s : ℝ => Pint W m p k s) := by
  have hjoint : MeasureTheory.StronglyMeasurable (fun w : ℝ × ℝ => ph p w.2 * chi w.1 w.2) :=
    (((ph_meas hp).comp measurable_snd).mul chiU_measurable).stronglyMeasurable
  have h1 : MeasureTheory.StronglyMeasurable (fun s : ℝ =>
      ∫ x, (fun w : ℝ × ℝ => ph p w.2 * chi w.1 w.2) (s, x)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (cA W m k) (cB W m k)))) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' hjoint
  have h2 : (fun s : ℝ => ∫ x in Set.Ioc (cA W m k) (cB W m k), ph p x * chi s x)
      = (fun s : ℝ => Pint W m p k s) := by
    funext s
    exact (intervalIntegral.integral_of_le (cA_le_cB (le_of_lt hW) m k)).symm
  have h3 : (fun s : ℝ => ∫ x in Set.Ioc (cA W m k) (cB W m k), ph p x * chi s x)
      = (fun s : ℝ => ∫ x, (fun w : ℝ × ℝ => ph p w.2 * chi w.1 w.2) (s, x)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (cA W m k) (cB W m k)))) := by
    funext s
    rfl
  rw [← h2, ← h3]
  exact h1

lemma Qint_strong {W : ℝ} (hW : 0 < W) {m : ℕ} {q : ℝ → ℝ} (hq : Continuous q) (i : ℕ) :
    MeasureTheory.StronglyMeasurable (fun t : ℝ => Qint W m q i t) := by
  have hjoint : MeasureTheory.StronglyMeasurable (fun w : ℝ × ℝ => ph q w.2 * chi w.1 w.2) :=
    (((ph_meas hq).comp measurable_snd).mul chiU_measurable).stronglyMeasurable
  have h1 : MeasureTheory.StronglyMeasurable (fun t : ℝ =>
      ∫ y, (fun w : ℝ × ℝ => ph q w.2 * chi w.1 w.2) (t, y)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (cA W m i) (cB W m i)))) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' hjoint
  have h2 : (fun t : ℝ => ∫ y in Set.Ioc (cA W m i) (cB W m i), ph q y * chi t y)
      = (fun t : ℝ => Qint W m q i t) := by
    funext t
    exact (intervalIntegral.integral_of_le (cA_le_cB (le_of_lt hW) m i)).symm
  have h3 : (fun t : ℝ => ∫ y in Set.Ioc (cA W m i) (cB W m i), ph q y * chi t y)
      = (fun t : ℝ => ∫ y, (fun w : ℝ × ℝ => ph q w.2 * chi w.1 w.2) (t, y)
        ∂(MeasureTheory.volume.restrict (Set.Ioc (cA W m i) (cB W m i)))) := by
    funext t
    rfl
  rw [← h2, ← h3]
  exact h1

/- contraction bound for the vector of cell integrals -/
lemma inner_cell_bound {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (s t : ℝ) :
    ‖∑ i : Fin m, Qint W m q i t * (T *ᵥ (fun k => Pint W m p k s)) i‖ ≤ 4 * W ^ 2 / (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hW0 : 0 ≤ W := le_of_lt hW
    have hp1 : ∀ x ∈ Set.Icc (-W) W, ‖ph p x * chi s x‖ ≤ 1 := by
      intro x hx
      rw [norm_mul, norm_ph, one_mul]
      exact chi_norm_le s x
    have hq1 : ∀ x ∈ Set.Icc (-W) W, ‖ph q x * chi t x‖ ≤ 1 := by
      intro x hx
      rw [norm_mul, norm_ph, one_mul]
      exact chi_norm_le t x
    have hpi : ∀ j : ℕ, j < m →
        IntervalIntegrable (fun x => ph p x * chi s x) MeasureTheory.volume (cA W m j) (cB W m j) := by
      intro j hj
      have hsm : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => ph p x * chi s x)
          (MeasureTheory.volume.restrict (Set.Ioc (cA W m j) (cB W m j))) :=
        ((Measurable.mul (ph_meas hp) (chi2_measurable s))).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      refine ii_of_bdd (cA_le_cB hW0 m j) hsm (M := 1) ?_
      intro x hx
      exact hp1 x ⟨le_trans (negW_le_cA hW0 m j) (le_of_lt hx.1), le_trans hx.2 (cB_le_W hW0 hj)⟩
    have hqi : ∀ j : ℕ, j < m →
        IntervalIntegrable (fun x => ph q x * chi t x) MeasureTheory.volume (cA W m j) (cB W m j) := by
      intro j hj
      have hsm : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => ph q x * chi t x)
          (MeasureTheory.volume.restrict (Set.Ioc (cA W m j) (cB W m j))) :=
        ((Measurable.mul (ph_meas hq) (chi2_measurable t))).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      refine ii_of_bdd (cA_le_cB hW0 m j) hsm (M := 1) ?_
      intro x hx
      exact hq1 x ⟨le_trans (negW_le_cA hW0 m j) (le_of_lt hx.1), le_trans hx.2 (cB_le_W hW0 hj)⟩
    have hUb : ∀ k : Fin m, ‖Pint W m p k s‖ ≤ 2 * W / (m : ℝ) := by
      intro k
      have h := cell_int_norm_le hW (fun x => ph p x * chi s x) (by norm_num) hpi hp1 k.val k.isLt
      show ‖∫ x in cA W m k..cB W m k, ph p x * chi s x‖ ≤ 2 * W / (m : ℝ)
      simpa only [mul_one] using h
    have hVb : ∀ i : Fin m, ‖Qint W m q i t‖ ≤ 2 * W / (m : ℝ) := by
      intro i
      have h := cell_int_norm_le hW (fun x => ph q x * chi t x) (by norm_num) hqi hq1 i.val i.isLt
      show ‖∫ x in cA W m i..cB W m i, ph q x * chi t x‖ ≤ 2 * W / (m : ℝ)
      simpa only [mul_one] using h
    have hX : 0 ≤ 2 * W / (m : ℝ) := by positivity
    have hU2 : ∑ k : Fin m, ‖Pint W m p k s‖ ^ 2 ≤ (m : ℝ) * (2 * W / (m : ℝ)) ^ 2 := by
      calc ∑ k : Fin m, ‖Pint W m p k s‖ ^ 2
          ≤ ∑ _k : Fin m, (2 * W / (m : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ => by nlinarith [hUb k, hX, norm_nonneg (Pint W m p k s)]
        _ = (m : ℝ) * (2 * W / (m : ℝ)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hV2 : ∑ i : Fin m, ‖Qint W m q i t‖ ^ 2 ≤ (m : ℝ) * (2 * W / (m : ℝ)) ^ 2 := by
      calc ∑ i : Fin m, ‖Qint W m q i t‖ ^ 2
          ≤ ∑ _i : Fin m, (2 * W / (m : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by nlinarith [hVb i, hX, norm_nonneg (Qint W m q i t)]
        _ = (m : ℝ) * (2 * W / (m : ℝ)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hsU : Real.sqrt (∑ k : Fin m, ‖Pint W m p k s‖ ^ 2)
        ≤ Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := by
      have e : Real.sqrt ((m : ℝ) * (2 * W / (m : ℝ)) ^ 2)
          = Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := by
        rw [Real.sqrt_mul (by exact_mod_cast Nat.zero_le m), Real.sqrt_sq hX]
      calc Real.sqrt (∑ k : Fin m, ‖Pint W m p k s‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * (2 * W / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hU2
        _ = Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := e
    have hsV : Real.sqrt (∑ i : Fin m, ‖Qint W m q i t‖ ^ 2)
        ≤ Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := by
      have e : Real.sqrt ((m : ℝ) * (2 * W / (m : ℝ)) ^ 2)
          = Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := by
        rw [Real.sqrt_mul (by exact_mod_cast Nat.zero_le m), Real.sqrt_sq hX]
      calc Real.sqrt (∑ i : Fin m, ‖Qint W m q i t‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * (2 * W / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hV2
        _ = Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)) := e
    have hS : ‖∑ i : Fin m, Qint W m q i t * (T *ᵥ (fun k => Pint W m p k s)) i‖
        ≤ Real.sqrt (∑ i : Fin m, ‖Qint W m q i t‖ ^ 2)
            * Real.sqrt (∑ k : Fin m, ‖Pint W m p k s‖ ^ 2) :=
      inner_bound T hT (fun k => Pint W m p k s) (fun i => Qint W m q i t)
    have hmain : ‖∑ i : Fin m, Qint W m q i t * (T *ᵥ (fun k => Pint W m p k s)) i‖
        ≤ (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ))) * (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ))) :=
      hS.trans (mul_le_mul hsV hsU (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hX))
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hmR)
    have hfin : (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ))) * (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)))
        = 4 * W ^ 2 / (m : ℝ) := by
      have e1 : (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ))) * (Real.sqrt (m : ℝ) * (2 * W / (m : ℝ)))
          = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * ((2 * W / (m : ℝ)) * (2 * W / (m : ℝ))) := by
        ring
      rw [e1, hsq]
      field_simp [hm0]
      ring
    rw [hfin] at hmain
    exact hmain


/- scalar field of the piece-4 summands -/

noncomputable def Xi (W : ℝ) (m : ℕ) (T : Matrix (Fin m) (Fin m) ℂ) (p q : ℝ → ℝ) (s t : ℝ) : ℂ :=
  ∑ i : Fin m, Qint W m q i t * (T *ᵥ (fun k => Pint W m p k s)) i

lemma Xi_strong {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) :
    MeasureTheory.StronglyMeasurable (fun w : ℝ × ℝ => Xi W m T p q w.1 w.2) := by
  have hpM : ∀ k : Fin m, Measurable (fun s : ℝ => Pint W m p k s) :=
    fun k => (Pint_strong hW hp k).measurable
  have hqM : ∀ i : Fin m, Measurable (fun t : ℝ => Qint W m q i t) :=
    fun i => (Qint_strong hW hq i).measurable
  have h : (fun w : ℝ × ℝ => Xi W m T p q w.1 w.2)
      = fun w => ∑ i : Fin m, ∑ k : Fin m, Qint W m q i w.2 * (T i k * Pint W m p k w.1) := by
    funext w
    show (∑ i : Fin m, Qint W m q i w.2 * (T *ᵥ (fun k => Pint W m p k w.1)) i)
      = ∑ i : Fin m, ∑ k : Fin m, Qint W m q i w.2 * (T i k * Pint W m p k w.1)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  rw [h]
  refine Finset.stronglyMeasurable_fun_sum (f := fun i : Fin m => fun w : ℝ × ℝ =>
      ∑ k : Fin m, Qint W m q i w.2 * (T i k * Pint W m p k w.1))
    (Finset.univ : Finset (Fin m)) (fun i _ => ?_)
  refine Finset.stronglyMeasurable_fun_sum (f := fun k : Fin m => fun w : ℝ × ℝ =>
      Qint W m q i w.2 * (T i k * Pint W m p k w.1))
    (Finset.univ : Finset (Fin m)) (fun k _ => ?_)
  show MeasureTheory.StronglyMeasurable (fun w : ℝ × ℝ =>
    Qint W m q i w.2 * (T i k * Pint W m p k w.1))
  have hconst : Measurable (fun _ : ℝ × ℝ => T i k) := measurable_const
  have hpf : Measurable (fun w : ℝ × ℝ => T i k * Pint W m p k w.1) :=
    hconst.mul ((hpM k).comp measurable_fst)
  exact (((hqM i).comp measurable_snd).mul hpf).stronglyMeasurable

lemma Xi_bnd {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (s t : ℝ) :
    ‖Xi W m T p q s t‖ ≤ 4 * W ^ 2 / (m : ℝ) :=
  inner_cell_bound hW T hT hp hq s t

/- a contraction has entries of norm at most one -/
lemma contr_entry_le {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re) (i k : Fin m) :
    ‖T i k‖ ≤ 1 := by
  have hs1 : ∀ x : Fin m, ‖(Pi.single k 1 : Fin m → ℂ) x‖ ^ 2 = (if x = k then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : x = k
    · subst hx
      simp [Pi.single_apply]
    · simp [Pi.single_apply, hx]
  have hv : (star (Pi.single k 1 : Fin m → ℂ) ⬝ᵥ Pi.single k 1).re = 1 := by
    rw [nsq_eq]
    rw [Finset.sum_congr rfl (fun x _ => hs1 x)]
    simp
  have hTv := hT (Pi.single k 1 : Fin m → ℂ)
  rw [hv, nsq_eq] at hTv
  have hterm : (T *ᵥ (Pi.single k 1 : Fin m → ℂ)) i = T i k := by
    simp [Matrix.mulVec_apply_eq_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
  have hge : ‖T i k‖ ^ 2 ≤ ∑ j : Fin m, ‖(T *ᵥ (Pi.single k 1 : Fin m → ℂ)) j‖ ^ 2 := by
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j : Fin m => ‖(T *ᵥ (Pi.single k 1 : Fin m → ℂ)) j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 : ‖T i k‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (1 - ‖T i k‖)]

/- sum of the piece-4 summands equals the scalar field times the contraction pairing -/
lemma sum_cellK {W : ℝ} {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (s t : ℝ) :
    (∑ i : Fin m, ∑ k : Fin m, T i k * (Hb W H (s, t) * Pint W m p k s * Qint W m q i t))
      = Hb W H (s, t) * Xi W m T p q s t := by
  show (∑ i : Fin m, ∑ k : Fin m, T i k * (Hb W H (s, t) * Pint W m p k s * Qint W m q i t))
      = Hb W H (s, t) * (∑ i : Fin m, Qint W m q i t * (T *ᵥ (fun k => Pint W m p k s)) i)
  simp_rw [Matrix.mulVec_apply_eq_sum]
  have h1 : ∀ i k : Fin m, T i k * (Hb W H (s, t) * Pint W m p k s * Qint W m q i t)
      = Hb W H (s, t) * (Qint W m q i t * (T i k * Pint W m p k s)) := by
    intro i k
    ring
  simp_rw [h1]
  have e0 : ∀ i : Fin m, (∑ k : Fin m,
        Hb W H (s, t) * (Qint W m q i t * (T i k * Pint W m p k s)))
      = Hb W H (s, t) * (∑ k : Fin m, Qint W m q i t * (T i k * Pint W m p k s)) := by
    intro i
    exact (Finset.mul_sum Finset.univ (fun k : Fin m => Qint W m q i t * (T i k * Pint W m p k s))
      (Hb W H (s, t))).symm
  simp_rw [e0]
  have e1 : (∑ i : Fin m,
        Hb W H (s, t) * (∑ k : Fin m, Qint W m q i t * (T i k * Pint W m p k s)))
      = Hb W H (s, t) * (∑ i : Fin m, ∑ k : Fin m, Qint W m q i t * (T i k * Pint W m p k s)) :=
    (Finset.mul_sum Finset.univ
      (fun i : Fin m => ∑ k : Fin m, Qint W m q i t * (T i k * Pint W m p k s))
      (Hb W H (s, t))).symm
  rw [e1]
  have e2 : (∑ i : Fin m, ∑ k : Fin m, Qint W m q i t * (T i k * Pint W m p k s))
      = ∑ i : Fin m, (Qint W m q i t * (∑ k : Fin m, T i k * Pint W m p k s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.mul_sum Finset.univ (fun k : Fin m => T i k * Pint W m p k s) (Qint W m q i t)).symm
  rw [e2]

/- constant pulls for set integrals -/
lemma setInt_mul_leftC {R : Set (ℝ × ℝ)} (c : ℂ) (f : ℝ × ℝ → ℂ) :
    (∫ w in R, c * f w) = c * (∫ w in R, f w) := by
  have h : (∫ w in R, c • f w) = c • (∫ w in R, f w) :=
    MeasureTheory.integral_smul c f
  exact h

lemma setInt_mul_leftR {R : Set (ℝ × ℝ)} (c : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ w in R, c * f w) = c * (∫ w in R, f w) := by
  have h : (∫ w in R, c • f w) = c • (∫ w in R, f w) :=
    MeasureTheory.integral_smul c f
  exact h

/- norm of a set integral is at most the integral of the norm -/
lemma setNorm_le {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) (F : ℝ × ℝ → ℂ) :
    ‖∫ w in R, F w‖ ≤ ∫ w in R, ‖F w‖ := by
  have e1 : (∫ w in R, F w) = ∫ w, R.indicator F w :=
    (MeasureTheory.integral_indicator (s := R) (f := F) hR).symm
  have e2 : (∫ w, ‖R.indicator F w‖) = ∫ w in R, ‖F w‖ := by
    have key : ∀ w : ℝ × ℝ, ‖R.indicator F w‖ = R.indicator (fun v => ‖F v‖) w :=
      fun w => norm_indicator_eq_indicator_norm F w
    simp_rw [key]
    exact MeasureTheory.integral_indicator (s := R) (f := fun v => ‖F v‖) hR
  rw [e1]
  exact le_trans (MeasureTheory.norm_integral_le_integral_norm (R.indicator F)) (le_of_eq e2)

lemma rect_setIntegral_real {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => f w.1 w.2)
      (Set.Ioc a b ×ˢ Set.Ioc c d) MeasureTheory.volume) :
    ∫ x in a..b, ∫ y in c..d, f x y
      = ∫ w in (Set.Ioc a b ×ˢ Set.Ioc c d), f w.1 w.2 := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  symm
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ => f z.1 z.2) hf

lemma piece4_bound {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {H : ℝ → ℝ → ℂ} {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hHc : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)) :
    ‖(T * Cm W m (K4k W H p q)).trace‖ ≤ 2 * W * (∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hWab : (-W : ℝ) ≤ W := by linarith
  have hHnn : 0 ≤ ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖ := by
    apply intervalIntegral.integral_nonneg hWab
    intro s hs
    apply intervalIntegral.integral_nonneg hWab
    intro t ht
    exact norm_nonneg _
  by_cases hm : m = 0
  · subst hm
    have : (T * Cm W 0 (K4k W H p q)).trace = 0 := Matrix.trace_eq_zero_of_isEmpty _
    rw [this, norm_zero]
    nlinarith
  · have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    obtain ⟨M, hM0, hMb⟩ := Hb_bdd W H hW0 hHc
    have hXi : ∀ s t : ℝ, ‖Xi W m T p q s t‖ ≤ 4 * W ^ 2 / (m : ℝ) :=
      Xi_bnd hW T hT hp hq
    have hRm : MeasurableSet (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hRvol : MeasureTheory.volume (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) < ⊤ :=
      prod_vol_lt_top _ _ (ioc_vol_lt_top (-W) W) (ioc_vol_lt_top (-W) W)
    -- joint measurability and bounds for the summands
    have hcellK_meas : ∀ (k i : Fin m),
        MeasureTheory.StronglyMeasurable (fun w : ℝ × ℝ =>
          Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2) := by
      intro k i
      refine (((Hb_measurable W H hHc).mul
        ((Pint_strong hW hp k.val).measurable.comp measurable_fst)).mul
        ((Qint_strong hW hq i.val).measurable.comp measurable_snd)).stronglyMeasurable
    have hcellK_bnd : ∀ (k i : Fin m) (w : ℝ × ℝ),
        ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖ ≤ M * (4 * W ^ 2 / (m : ℝ)) := by
      intro k i w
      have a1 : ‖Pint W m p k.val w.1‖ ≤ 2 * W / (m : ℝ) := by
        show ‖∫ x in cA W m k.val..cB W m k.val, ph p x * chi w.1 x‖ ≤ 2 * W / (m : ℝ)
        have hfi : ∀ j : ℕ, j < m → IntervalIntegrable (fun x : ℝ => ph p x * chi w.1 x)
            MeasureTheory.volume (cA W m j) (cB W m j) := by
          intro j hj
          refine ii_of_bdd (M := 1) (cA_le_cB hW0 m j) ?_ ?_
          · exact ((Measurable.mul (ph_meas hp) (chi2_measurable w.1))).aestronglyMeasurable.mono_measure
              MeasureTheory.Measure.restrict_le_self
          · intro x hx
            rw [norm_mul, norm_ph, one_mul]
            exact chi_norm_le w.1 x
        have h := cell_int_norm_le hW (fun x : ℝ => ph p x * chi w.1 x) (M := 1) (by norm_num) hfi
          (fun x hx => by
            rw [norm_mul, norm_ph, one_mul]
            exact chi_norm_le w.1 x) k.val k.isLt
        simpa using h
      have a2 : ‖Qint W m q i.val w.2‖ ≤ 2 * W / (m : ℝ) := by
        show ‖∫ y in cA W m i.val..cB W m i.val, ph q y * chi w.2 y‖ ≤ 2 * W / (m : ℝ)
        have hfi : ∀ j : ℕ, j < m → IntervalIntegrable (fun y : ℝ => ph q y * chi w.2 y)
            MeasureTheory.volume (cA W m j) (cB W m j) := by
          intro j hj
          refine ii_of_bdd (M := 1) (cA_le_cB hW0 m j) ?_ ?_
          · exact ((Measurable.mul (ph_meas hq) (chi2_measurable w.2))).aestronglyMeasurable.mono_measure
              MeasureTheory.Measure.restrict_le_self
          · intro y hy
            rw [norm_mul, norm_ph, one_mul]
            exact chi_norm_le w.2 y
        have h := cell_int_norm_le hW (fun y : ℝ => ph q y * chi w.2 y) (M := 1) (by norm_num) hfi
          (fun y hy => by
            rw [norm_mul, norm_ph, one_mul]
            exact chi_norm_le w.2 y) i.val i.isLt
        simpa using h
      have e : ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖
          = ‖Hb W H (w.1, w.2)‖ * ‖Pint W m p k.val w.1‖ * ‖Qint W m q i.val w.2‖ := by
        rw [norm_mul, norm_mul]
      rw [e]
      have b1 : ‖Hb W H (w.1, w.2)‖ * ‖Pint W m p k.val w.1‖ * ‖Qint W m q i.val w.2‖
          ≤ M * (2 * W / (m : ℝ)) * (2 * W / (m : ℝ)) := by
        have n2 : 0 ≤ ‖Pint W m p k.val w.1‖ := norm_nonneg _
        have n3 : 0 ≤ ‖Qint W m q i.val w.2‖ := norm_nonneg _
        have n4 : 0 ≤ (2 * W / (m : ℝ)) := by positivity
        have e1 : ‖Hb W H (w.1, w.2)‖ * ‖Pint W m p k.val w.1‖ ≤ M * (2 * W / (m : ℝ)) :=
          mul_le_mul (hMb (w.1, w.2)) a1 n2 hM0
        exact mul_le_mul e1 a2 n3 (mul_nonneg hM0 n4)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
      have e2 : (2 * W / (m : ℝ)) * (2 * W / (m : ℝ)) = 4 * W ^ 2 / (m : ℝ) ^ 2 := by
        field_simp [hm0]
        ring
      have hdiv : 4 * W ^ 2 / (m : ℝ) ^ 2 ≤ 4 * W ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hmR) (by nlinarith [hm1])
      have b2 : M * (2 * W / (m : ℝ)) * (2 * W / (m : ℝ)) ≤ M * (4 * W ^ 2 / (m : ℝ)) := by
        have e2' : M * (2 * W / (m : ℝ)) * (2 * W / (m : ℝ)) = M * (4 * W ^ 2 / (m : ℝ) ^ 2) := by
          calc M * (2 * W / (m : ℝ)) * (2 * W / (m : ℝ))
              = M * ((2 * W / (m : ℝ)) * (2 * W / (m : ℝ))) := by ring
            _ = M * (4 * W ^ 2 / (m : ℝ) ^ 2) := by rw [e2]
        rw [e2']
        exact mul_le_mul_of_nonneg_left hdiv hM0
      exact le_trans b1 b2
    -- bound for one summand
    have hsummand_bnd : ∀ (i k : Fin m) (w : ℝ × ℝ),
        ‖T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)‖
          ≤ M * (4 * W ^ 2 / (m : ℝ)) := by
      intro i k w
      have h1 : ‖T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)‖
          = ‖T i k‖ * ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖ := norm_mul _ _
      rw [h1]
      have h2 : ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖
          ≤ M * (4 * W ^ 2 / (m : ℝ)) := hcellK_bnd k i w
      have hTk : ‖T i k‖ ≤ 1 := contr_entry_le T hT i k
      calc ‖T i k‖ * ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖
          ≤ 1 * (M * (4 * W ^ 2 / (m : ℝ))) := by gcongr
        _ = M * (4 * W ^ 2 / (m : ℝ)) := one_mul _
    -- integrability of the cell summands on the open rectangle
    have hcellK_int : ∀ (i k : Fin m),
        MeasureTheory.IntegrableOn (fun w : ℝ × ℝ =>
          Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)
          (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      intro i k
      have hs : MeasureTheory.AEStronglyMeasurable (fun w : ℝ × ℝ =>
          Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)
          (MeasureTheory.volume.restrict (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W)) :=
        (hcellK_meas k i).aestronglyMeasurable.mono_measure MeasureTheory.Measure.restrict_le_self
      have hb : ∀ w ∈ (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
          ‖Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2‖ ≤ M * (4 * W ^ 2 / (m : ℝ)) :=
        fun w _ => hcellK_bnd k i w
      exact integrableOn_bdd hRm hs hRvol hb
    -- integrability of the summands
    have hsummand : ∀ (i k : Fin m),
        MeasureTheory.IntegrableOn (fun w : ℝ × ℝ =>
          T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2))
          (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      intro i k
      refine integrableOn_bdd (M := M * (4 * W ^ 2 / (m : ℝ))) hRm ?_ hRvol ?_
      · exact ((measurable_const.mul (hcellK_meas k i).measurable)).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      · intro w hw
        exact hsummand_bnd i k w
    -- trace expansion and cell replacement
    have htr := trace_exp T W (K4k W H p q)
    have hcell : (∑ i : Fin m, ∑ k : Fin m, T i k *
          (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4k W H p q x y))
        = (∑ i : Fin m, ∑ k : Fin m, T i k *
          (∫ s in (-W)..W, ∫ t in (-W)..W, Hb W H (s, t) * Pint W m p k.val s * Qint W m q i.val t)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [piece4_cell hW hp hq hHc k.val i.val k.isLt i.isLt]
    -- each cell integral as a set integral on the rectangle
    have hrect : ∀ (i k : Fin m),
        (∫ s in (-W)..W, ∫ t in (-W)..W, Hb W H (s, t) * Pint W m p k.val s * Qint W m q i.val t)
        = ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
            Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2 := by
      intro i k
      exact rect_setIntegral hWab hWab
        (fun s t => Hb W H (s, t) * Pint W m p k.val s * Qint W m q i.val t)
        (hcellK_int i k)
    have hstep1 : (∑ i : Fin m, ∑ k : Fin m, T i k *
          (∫ s in (-W)..W, ∫ t in (-W)..W, Hb W H (s, t) * Pint W m p k.val s * Qint W m q i.val t))
        = (∑ i : Fin m, ∑ k : Fin m,
            ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
              T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrect i k]
      exact (setInt_mul_leftC (T i k)
        (fun w : ℝ × ℝ => Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)).symm
    -- sum inside the integral
    have hper : ∀ i : Fin m,
        (∑ k : Fin m, ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
            T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2))
        = ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
            (∑ k : Fin m, T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)) := by
      intro i
      exact (MeasureTheory.integral_finsetSum Finset.univ
        (fun k _ => hsummand i k)).symm
    have hksum : ∀ (i : Fin m),
        MeasureTheory.IntegrableOn
          (fun w : ℝ × ℝ => ∑ k : Fin m,
            T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2))
          (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      intro i
      refine integrableOn_bdd (M := 4 * W ^ 2 * M) hRm ?_ hRvol ?_
      · exact (Finset.measurable_sum Finset.univ (fun k _ =>
          (measurable_const.mul (hcellK_meas k i).measurable))).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      · intro w hw
        have hnorm : ‖(∑ k : Fin m,
            T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2))‖
            ≤ ∑ k : Fin m,
              ‖T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)‖ :=
          norm_sum_le Finset.univ _
        have hsum : (∑ k : Fin m,
            ‖T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)‖)
            ≤ (m : ℝ) * (M * (4 * W ^ 2 / (m : ℝ))) := by
          calc (∑ k : Fin m,
              ‖T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)‖)
              ≤ ∑ k : Fin m, M * (4 * W ^ 2 / (m : ℝ)) :=
                Finset.sum_le_sum fun k _ => hsummand_bnd i k w
            _ = (m : ℝ) * (M * (4 * W ^ 2 / (m : ℝ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hfin : (m : ℝ) * (M * (4 * W ^ 2 / (m : ℝ))) = 4 * W ^ 2 * M := by
          field_simp [hm0]
          try ring
        rw [hfin] at hsum
        have hpos : 0 ≤ 4 * W ^ 2 * M := by positivity
        nlinarith [hnorm, hsum, hpos]
    have hsumint : (∑ i : Fin m, ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), (∑ k : Fin m,
          T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)))
        = ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), (∑ i : Fin m, ∑ k : Fin m,
          T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2)) :=
      (MeasureTheory.integral_finsetSum Finset.univ
        (fun i _ => hksum i)).symm
    -- combine with sum_cellK
    have hcellK : ∀ w : ℝ × ℝ, (∑ i : Fin m, ∑ k : Fin m,
          T i k * (Hb W H (w.1, w.2) * Pint W m p k.val w.1 * Qint W m q i.val w.2))
        = Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2 := by
      intro w
      exact sum_cellK T w.1 w.2
    -- pull the scale factor out of the integral
    have hpull : ((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
          (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)
        = ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
            (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2) :=
      (setInt_mul_leftC ((((m : ℝ) / (2 * W)) : ℝ) : ℂ)
        (fun w : ℝ × ℝ => Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)).symm
    -- norm chain
    have hnorm : ‖(∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
          (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2))‖
        ≤ ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
          (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖ :=
      setNorm_le hRm _
    have hFj : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => ((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
        (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2))
        (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      refine integrableOn_bdd (M := 2 * W * M) hRm ?_ hRvol ?_
      · exact ((measurable_const.mul ((Hb_measurable W H hHc).mul
          (Xi_strong hW T hp hq).measurable))).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      · intro w hw
        have e : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
            (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖
            = ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ * ‖Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2‖ :=
          norm_mul _ _
        rw [e]
        have hsc : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ = (m : ℝ) / (2 * W) := by
          have h1 : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ = |(m : ℝ) / (2 * W)| := Complex.norm_real _
          rw [h1]
          exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg m)
            (mul_nonneg (by norm_num) (le_of_lt hW)))
        rw [hsc]
        have hx : ‖Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2‖
            = ‖Hb W H (w.1, w.2)‖ * ‖Xi W m T p q w.1 w.2‖ := norm_mul _ _
        rw [hx]
        have hsc0 : 0 ≤ (m : ℝ) / (2 * W) := by positivity
        calc ((m : ℝ) / (2 * W)) * (‖Hb W H (w.1, w.2)‖ * ‖Xi W m T p q w.1 w.2‖)
            ≤ ((m : ℝ) / (2 * W)) * (M * (4 * W ^ 2 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hMb (w.1, w.2)) (hXi w.1 w.2) (norm_nonneg _) hM0) hsc0
          _ = 2 * W * M := by field_simp [hm0, ne_of_gt hW]; ring
    have hGj : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => 2 * W * ‖Hb W H (w.1, w.2)‖)
        (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      refine integrableOn_bdd (M := 2 * W * M) hRm ?_ hRvol ?_
      · exact ((measurable_const.mul (Hb_measurable W H hHc).norm)).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      · intro w hw
        have e : ‖(2 * W * ‖Hb W H (w.1, w.2)‖ : ℝ)‖ = 2 * W * ‖Hb W H (w.1, w.2)‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          positivity
        rw [e]
        have n1 : (0 : ℝ) ≤ 2 * W := by positivity
        exact mul_le_mul_of_nonneg_left (hMb (w.1, w.2)) n1
    have hmono : (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
          (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖)
        ≤ ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), (2 * W * ‖Hb W H (w.1, w.2)‖ : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on ?_ ?_ hRm ?_
      · exact hFj.norm
      · exact hGj
      · intro w hw
        have e : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
            (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖
            = ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ * ‖Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2‖ :=
          norm_mul _ _
        rw [e]
        have hsc : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ = (m : ℝ) / (2 * W) := by
          have h1 : ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ)‖ = |(m : ℝ) / (2 * W)| := Complex.norm_real _
          rw [h1]
          exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg m)
            (mul_nonneg (by norm_num) (le_of_lt hW)))
        rw [hsc]
        have hx : ‖Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2‖
            = ‖Hb W H (w.1, w.2)‖ * ‖Xi W m T p q w.1 w.2‖ := norm_mul _ _
        rw [hx]
        have hsc0 : 0 ≤ (m : ℝ) / (2 * W) := by positivity
        calc ((m : ℝ) / (2 * W)) * (‖Hb W H (w.1, w.2)‖ * ‖Xi W m T p q w.1 w.2‖)
            ≤ ((m : ℝ) / (2 * W)) * (‖Hb W H (w.1, w.2)‖ * (4 * W ^ 2 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hXi w.1 w.2) (norm_nonneg (Hb W H (w.1, w.2)))) hsc0
          _ = 2 * W * ‖Hb W H (w.1, w.2)‖ := by field_simp [hm0, ne_of_gt hW]; ring
    have h2 : (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), (2 * W * ‖Hb W H (w.1, w.2)‖ : ℝ))
        = 2 * W * (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖Hb W H (w.1, w.2)‖) :=
      setInt_mul_leftR (2 * W) (fun w : ℝ × ℝ => ‖Hb W H (w.1, w.2)‖)
    have hHbn_int : MeasureTheory.IntegrableOn (fun w : ℝ × ℝ => ‖Hb W H (w.1, w.2)‖)
        (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W) MeasureTheory.volume := by
      refine integrableOn_bdd (M := M) hRm ?_ hRvol ?_
      · exact ((Hb_measurable W H hHc).norm).aestronglyMeasurable.mono_measure
          MeasureTheory.Measure.restrict_le_self
      · intro w hw
        have e : ‖(‖Hb W H (w.1, w.2)‖ : ℝ)‖ = ‖Hb W H (w.1, w.2)‖ :=
          Real.norm_of_nonneg (norm_nonneg _)
        rw [e]
        exact hMb (w.1, w.2)
    have h3 : (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖Hb W H (w.1, w.2)‖)
        = ∫ s in (-W)..W, ∫ t in (-W)..W, ‖Hb W H (s, t)‖ :=
      (rect_setIntegral_real hWab hWab (fun s t => ‖Hb W H (s, t)‖) hHbn_int).symm
    have h4 : (∫ s in (-W)..W, ∫ t in (-W)..W, ‖Hb W H (s, t)‖)
        = ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖ := by
      apply intervalIntegral.integral_congr
      intro s hs
      apply intervalIntegral.integral_congr
      intro t ht
      beta_reduce
      have hst : (s, t) ∈ Set.Icc (-W) W ×ˢ Set.Icc (-W) W := by
        have hs' : s ∈ Set.Icc (-W) W := by
          rwa [Set.uIcc_of_le hWab] at hs
        have ht' : t ∈ Set.Icc (-W) W := by
          rwa [Set.uIcc_of_le hWab] at ht
        exact ⟨hs', ht'⟩
      rw [Hb_eq W H (s, t) hst]
    calc ‖(T * Cm W m (K4k W H p q)).trace‖
        = ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
            (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W),
              Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖ := by
            rw [htr, hcell, hstep1]
            simp_rw [hper]
            rw [hsumint]
            simp_rw [hcellK]
      _ ≤ ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖((((m : ℝ) / (2 * W)) : ℝ) : ℂ) *
            (Hb W H (w.1, w.2) * Xi W m T p q w.1 w.2)‖ := by
            rw [hpull]
            exact hnorm
      _ ≤ ∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), (2 * W * ‖Hb W H (w.1, w.2)‖ : ℝ) := hmono
      _ = 2 * W * (∫ w in (Set.Ioc (-W) W ×ˢ Set.Ioc (-W) W), ‖Hb W H (w.1, w.2)‖) := h2
      _ = 2 * W * (∫ s in (-W)..W, ∫ t in (-W)..W, ‖Hb W H (s, t)‖) := by rw [h3]
      _ = 2 * W * (∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := by rw [h4]


/- the three rank-one pieces -/
lemma piece1_bound {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {G : ℝ → ℝ → ℂ} (hGc : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    {β₁ : ℝ} (hβ₁ : ∀ y ∈ Set.Icc (-W) W, ‖G (-W) y‖ ≤ β₁) :
    ‖(T * Cm W m (fun x y => ph p x * (ph q y * G (-W) y))).trace‖ ≤ 2 * W * β₁ := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hβ₁0 : 0 ≤ β₁ := by
    have : ‖G (-W) (-W)‖ ≤ β₁ := hβ₁ (-W) ⟨le_rfl, by linarith⟩
    exact le_trans (norm_nonneg _) this
  have hu : ∀ x ∈ Set.Icc (-W) W, ‖ph p x‖ ≤ 1 := fun x _ => le_of_eq (norm_ph p x)
  have hv : ∀ y ∈ Set.Icc (-W) W, ‖ph q y * G (-W) y‖ ≤ β₁ := by
    intro y hy
    rw [norm_mul, norm_ph, one_mul]
    exact hβ₁ y hy
  have huI : ∀ j : ℕ, j < m → IntervalIntegrable (fun x => ph p x) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    exact (ph_cont hp).intervalIntegrable (cA W m j) (cB W m j)
  have hvI : ∀ j : ℕ, j < m → IntervalIntegrable (fun y => ph q y * G (-W) y) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    have hcont : ContinuousOn (fun y : ℝ => ph q y * G (-W) y) (Set.uIcc (cA W m j) (cB W m j)) := by
      refine ContinuousOn.mul (ph_cont hq).continuousOn ?_
      have hg : ContinuousOn (fun y : ℝ => G (-W) y) (Set.Icc (-W) W) :=
        hGc.comp (Continuous.prodMk_right (-W)).continuousOn
          (fun y hy => ⟨⟨le_rfl, by linarith⟩, hy⟩)
      refine hg.mono ?_
      intro y hy
      have hy' : y ∈ Set.Icc (cA W m j) (cB W m j) := by
        rwa [Set.uIcc_of_le (cA_le_cB hW0 m j)] at hy
      exact ⟨le_trans (negW_le_cA hW0 m j) hy'.1, le_trans hy'.2 (cB_le_W hW0 hj)⟩
    exact ContinuousOn.intervalIntegrable hcont
  have h := trace_rankone T hT W hW (fun x => ph p x) (fun y => ph q y * G (-W) y) 1 β₁
    (by norm_num) hβ₁0 hu hv huI hvI
  simpa only [mul_one, one_mul] using h

lemma piece2_bound {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {G : ℝ → ℝ → ℂ} (hGc : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W))
    {β₂ : ℝ} (hβ₂ : ∀ x ∈ Set.Icc (-W) W, ‖G x (-W)‖ ≤ β₂) :
    ‖(T * Cm W m (fun x y => (ph p x * G x (-W)) * ph q y)).trace‖ ≤ 2 * W * β₂ := by
  have hW0 : 0 ≤ W := le_of_lt hW
  have hβ₂0 : 0 ≤ β₂ := by
    have : ‖G (-W) (-W)‖ ≤ β₂ := hβ₂ (-W) ⟨le_rfl, by linarith⟩
    exact le_trans (norm_nonneg _) this
  have hu : ∀ x ∈ Set.Icc (-W) W, ‖ph p x * G x (-W)‖ ≤ β₂ := by
    intro x hx
    rw [norm_mul, norm_ph, one_mul]
    exact hβ₂ x hx
  have hv : ∀ y ∈ Set.Icc (-W) W, ‖ph q y‖ ≤ 1 := fun y _ => le_of_eq (norm_ph q y)
  have huI : ∀ j : ℕ, j < m → IntervalIntegrable (fun x => ph p x * G x (-W)) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    have hcont : ContinuousOn (fun x : ℝ => ph p x * G x (-W)) (Set.uIcc (cA W m j) (cB W m j)) := by
      refine ContinuousOn.mul (ph_cont hp).continuousOn ?_
      have hg : ContinuousOn (fun x : ℝ => G x (-W)) (Set.Icc (-W) W) :=
        hGc.comp (Continuous.prodMk_left (-W)).continuousOn
          (fun x hx => ⟨hx, ⟨le_rfl, by linarith⟩⟩)
      refine hg.mono ?_
      intro x hx
      have hx' : x ∈ Set.Icc (cA W m j) (cB W m j) := by
        rwa [Set.uIcc_of_le (cA_le_cB hW0 m j)] at hx
      exact ⟨le_trans (negW_le_cA hW0 m j) hx'.1, le_trans hx'.2 (cB_le_W hW0 hj)⟩
    exact ContinuousOn.intervalIntegrable hcont
  have hvI : ∀ j : ℕ, j < m → IntervalIntegrable (fun y => ph q y) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    exact (ph_cont hq).intervalIntegrable (cA W m j) (cB W m j)
  have h := trace_rankone T hT W hW (fun x => ph p x * G x (-W)) (fun y => ph q y) β₂ 1
    hβ₂0 (by norm_num) hu hv huI hvI
  simpa only [mul_one, one_mul] using h

lemma piece3_bound {W : ℝ} (hW : 0 < W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (G0 : ℂ) :
    ‖(T * Cm W m (fun x y => ph p x * (ph q y * (-G0)))).trace‖ ≤ 2 * W * ‖G0‖ := by
  have hu : ∀ x ∈ Set.Icc (-W) W, ‖ph p x‖ ≤ 1 := fun x _ => le_of_eq (norm_ph p x)
  have hv : ∀ y ∈ Set.Icc (-W) W, ‖ph q y * (-G0)‖ ≤ ‖G0‖ := by
    intro y hy
    rw [norm_mul, norm_ph, one_mul, norm_neg]
  have huI : ∀ j : ℕ, j < m → IntervalIntegrable (fun x => ph p x) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    exact (ph_cont hp).intervalIntegrable (cA W m j) (cB W m j)
  have hvI : ∀ j : ℕ, j < m → IntervalIntegrable (fun y => ph q y * (-G0)) MeasureTheory.volume
      (cA W m j) (cB W m j) := by
    intro j hj
    exact ((ph_cont hq).mul continuous_const).intervalIntegrable (cA W m j) (cB W m j)
  have h := trace_rankone T hT W hW (fun x => ph p x) (fun y => ph q y * (-G0)) 1 ‖G0‖
    (by norm_num) (norm_nonneg G0) hu hv huI hvI
  simpa only [mul_one, one_mul] using h

/- additivity of the trace over four pieces -/
lemma trace_sum4 {W : ℝ} (hW0 : 0 ≤ W) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (K K1 K2 K3 K4 : ℝ → ℝ → ℂ)
    (hcong : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
      K x y = K1 x y + K2 x y + K3 x y + K4 x y)
    (hK : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume)
    (h1 : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume)
    (h2 : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K2 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume)
    (h3 : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K3 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume)
    (h4 : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K4 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume) :
    (T * Cm W m K).trace
      = (T * Cm W m K1).trace + (T * Cm W m K2).trace + (T * Cm W m K3).trace
        + (T * Cm W m K4).trace := by
  have htr := trace_exp T W K
  have htr1 := trace_exp T W K1
  have htr2 := trace_exp T W K2
  have htr3 := trace_exp T W K3
  have htr4 := trace_exp T W K4
  rw [htr, htr1, htr2, htr3, htr4]
  have hcell : ∀ (i k : Fin m),
      (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K x y)
      = (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K1 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K2 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K3 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4 x y) := by
    intro i k
    exact cell_split4 hW0 m K K1 K2 K3 K4 i.val k.val i.isLt k.isLt
      (fun x hx y hy => hcong x hx y hy) (hK i k) (h1 i k) (h2 i k) (h3 i k) (h4 i k)
  simp_rw [hcell]
  have hp : ∀ (i k : Fin m),
      T i k * ((∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K1 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K2 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K3 x y)
        + (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4 x y))
      = T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K1 x y)
        + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K2 x y)
        + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K3 x y)
        + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4 x y) := by
    intro i k
    ring
  simp_rw [hp]
  have hk : ∀ i : Fin m,
      (∑ k : Fin m,
        (T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K1 x y)
          + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K2 x y)
          + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K3 x y)
          + T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4 x y)))
      = (∑ k : Fin m, T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K1 x y))
        + (∑ k : Fin m, T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K2 x y))
        + (∑ k : Fin m, T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K3 x y))
        + (∑ k : Fin m, T i k * (∫ x in cA W m k.val..cB W m k.val, ∫ y in cA W m i.val..cB W m i.val, K4 x y)) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [hk]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

theorem main : ∀ (W : ℝ), 0 < W → ∀ (m : ℕ) (G H : ℝ → ℝ → ℂ) (p q : ℝ → ℝ) (T : Matrix (Fin m) (Fin m) ℂ) (β₁ β₂ : ℝ),
  ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) →
  ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) → Continuous p → Continuous q →
  (∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    G x y = G (-W) y + G x (-W) - G (-W) (-W) + ∫ s in (-W)..x, ∫ t in (-W)..y, H s t) →
  (∀ y ∈ Set.Icc (-W) W, ‖G (-W) y‖ ≤ β₁) → (∀ x ∈ Set.Icc (-W) W, ‖G x (-W)‖ ≤ β₂) →
  (∀ z : Fin m → ℂ, (star (T *ᵥ z) ⬝ᵥ (T *ᵥ z)).re ≤ (star z ⬝ᵥ z).re) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  ‖(T * C (fun x y => Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) * G x y)).trace‖ ≤
    2 * W * (β₁ + β₂ + ‖G (-W) (-W)‖ + ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := by
  intro W hW m G H p q T β₁ β₂ hGc hHc hp hq hrep hβ₁ hβ₂ hT
  show ‖(T * Cm W m (fun x y => Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) * G x y)).trace‖ ≤
    2 * W * (β₁ + β₂ + ‖G (-W) (-W)‖ + ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖)
  have hW0 : 0 ≤ W := le_of_lt hW
  -- rewrite the kernel in terms of ph
  have hkern : (fun x y : ℝ => Complex.exp (Complex.I * ((p x + q y : ℝ) : ℂ)) * G x y)
      = (fun x y : ℝ => ph p x * (ph q y * G x y)) := by
    funext x y
    rw [← ph_mul p q x y]
    ring
  rw [hkern]
  set KK : ℝ → ℝ → ℂ := fun x y => ph p x * (ph q y * G x y)
  set K1 : ℝ → ℝ → ℂ := fun x y => ph p x * (ph q y * G (-W) y)
  set K2 : ℝ → ℝ → ℂ := fun x y => (ph p x * G x (-W)) * ph q y
  set K3 : ℝ → ℝ → ℂ := fun x y => ph p x * (ph q y * (-G (-W) (-W)))
  set K4 : ℝ → ℝ → ℂ := K4k W H p q
  -- decomposition of the kernel on the box
  have hcong : ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
      KK x y = K1 x y + K2 x y + K3 x y + K4 x y := by
    intro x hx y hy
    have h := hrep x hx y hy
    show ph p x * (ph q y * G x y)
      = ph p x * (ph q y * G (-W) y) + (ph p x * G x (-W)) * ph q y
        + ph p x * (ph q y * (-G (-W) (-W)))
        + ph p x * (ph q y * (∫ s in (-W)..x, ∫ t in (-W)..y, H s t))
    rw [h]
    ring
  -- cells lie inside the box
  have rect_sub : ∀ i k : Fin m,
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
        ⊆ (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    intro i k
    refine Set.prod_mono ?_ ?_
    · intro x hx
      exact ⟨le_trans (negW_le_cA hW0 m k.val) hx.1, le_trans hx.2 (cB_le_W hW0 k.isLt)⟩
    · intro y hy
      exact ⟨le_trans (negW_le_cA hW0 m i.val) hy.1, le_trans hy.2 (cB_le_W hW0 i.isLt)⟩
  -- continuity of the three continuous pieces
  have h1c : ContinuousOn (fun z : ℝ × ℝ => ph p z.1) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    (ph_cont hp).continuousOn.comp continuousOn_fst (fun z hz => hz.1)
  have h2c : ContinuousOn (fun z : ℝ × ℝ => ph q z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
    (ph_cont hq).continuousOn.comp continuousOn_snd (fun z hz => hz.2)
  have hG1c : ContinuousOn (fun z : ℝ × ℝ => G z.1 (-W)) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn ((fun z : ℝ × ℝ => G z.1 z.2) ∘ (fun z : ℝ × ℝ => (z.1, (-W : ℝ))))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)
    have h1 : ContinuousOn (fun z : ℝ × ℝ => (z.1, (-W : ℝ))) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
      (continuous_fst.prodMk (continuous_const : Continuous (fun _ : ℝ × ℝ => (-W : ℝ)))).continuousOn
    refine ContinuousOn.comp hGc h1 ?_
    intro z hz
    exact ⟨hz.1, ⟨le_rfl, by linarith⟩⟩
  have hG2c : ContinuousOn (fun z : ℝ × ℝ => G (-W) z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn ((fun z : ℝ × ℝ => G z.1 z.2) ∘ (fun z : ℝ × ℝ => ((-W : ℝ), z.2)))
      (Set.Icc (-W) W ×ˢ Set.Icc (-W) W)
    have h2 : ContinuousOn (fun z : ℝ × ℝ => ((-W : ℝ), z.2)) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) :=
      ((continuous_const : Continuous (fun _ : ℝ × ℝ => (-W : ℝ))).prodMk
        continuous_snd).continuousOn
    refine ContinuousOn.comp hGc h2 ?_
    intro z hz
    exact ⟨⟨le_rfl, by linarith⟩, hz.2⟩
  have hcontK : ContinuousOn (fun z : ℝ × ℝ => KK z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn (fun z : ℝ × ℝ => ph p z.1 * (ph q z.2 * G z.1 z.2)) _
    exact ContinuousOn.mul h1c (ContinuousOn.mul h2c hGc)
  have hcont1 : ContinuousOn (fun z : ℝ × ℝ => K1 z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn (fun z : ℝ × ℝ => ph p z.1 * (ph q z.2 * G (-W) z.2)) _
    exact ContinuousOn.mul h1c (ContinuousOn.mul h2c hG2c)
  have hcont2 : ContinuousOn (fun z : ℝ × ℝ => K2 z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn (fun z : ℝ × ℝ => (ph p z.1 * G z.1 (-W)) * ph q z.2) _
    exact ContinuousOn.mul (ContinuousOn.mul h1c hG1c) h2c
  have hcont3 : ContinuousOn (fun z : ℝ × ℝ => K3 z.1 z.2) (Set.Icc (-W) W ×ˢ Set.Icc (-W) W) := by
    show ContinuousOn (fun z : ℝ × ℝ => ph p z.1 * (ph q z.2 * (-G (-W) (-W)))) _
    exact ContinuousOn.mul h1c (ContinuousOn.mul h2c continuousOn_const)
  have hKint : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => KK z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume := by
    intro i k
    exact (hcontK.mono (rect_sub i k)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1int : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K1 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume := by
    intro i k
    exact (hcont1.mono (rect_sub i k)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h2int : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K2 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume := by
    intro i k
    exact (hcont2.mono (rect_sub i k)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h3int : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K3 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume := by
    intro i k
    exact (hcont3.mono (rect_sub i k)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h4int : ∀ i k : Fin m, MeasureTheory.IntegrableOn (fun z : ℝ × ℝ => K4 z.1 z.2)
      (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
      MeasureTheory.volume := by
    intro i k
    have hsub : MeasureTheory.IntegrableOn
        (fun z : ℝ × ℝ => KK z.1 z.2 - K1 z.1 z.2 - K2 z.1 z.2 - K3 z.1 z.2)
        (Set.Icc (cA W m k.val) (cB W m k.val) ×ˢ Set.Icc (cA W m i.val) (cB W m i.val))
        MeasureTheory.volume :=
      (((hKint i k).sub (h1int i k)).sub (h2int i k)).sub (h3int i k)
    refine MeasureTheory.IntegrableOn.congr_fun hsub ?_ ?_
    · intro z hz
      have hz1 : z.1 ∈ Set.Icc (-W) W := (rect_sub i k hz).1
      have hz2 : z.2 ∈ Set.Icc (-W) W := (rect_sub i k hz).2
      have h := hcong z.1 hz1 z.2 hz2
      show KK z.1 z.2 - K1 z.1 z.2 - K2 z.1 z.2 - K3 z.1 z.2 = K4 z.1 z.2
      rw [h]
      ring
    · exact isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet
  -- trace additivity
  have hsum : (T * Cm W m KK).trace
      = (T * Cm W m K1).trace + (T * Cm W m K2).trace + (T * Cm W m K3).trace
        + (T * Cm W m K4).trace :=
    trace_sum4 hW0 T KK K1 K2 K3 K4 hcong hKint h1int h2int h3int h4int
  -- triangle inequality
  have htri : ‖(T * Cm W m KK).trace‖
      ≤ ‖(T * Cm W m K1).trace‖ + ‖(T * Cm W m K2).trace‖ + ‖(T * Cm W m K3).trace‖
        + ‖(T * Cm W m K4).trace‖ := by
    rw [hsum]
    have t1 := norm_add_le ((T * Cm W m K1).trace + (T * Cm W m K2).trace + (T * Cm W m K3).trace)
      (T * Cm W m K4).trace
    have t2 := norm_add_le ((T * Cm W m K1).trace + (T * Cm W m K2).trace) (T * Cm W m K3).trace
    have t3 := norm_add_le (T * Cm W m K1).trace (T * Cm W m K2).trace
    linarith
  -- individual bounds
  have b1 : ‖(T * Cm W m K1).trace‖ ≤ 2 * W * β₁ :=
    piece1_bound hW T hT hp hq hGc hβ₁
  have b2 : ‖(T * Cm W m K2).trace‖ ≤ 2 * W * β₂ :=
    piece2_bound hW T hT hp hq hGc hβ₂
  have b3 : ‖(T * Cm W m K3).trace‖ ≤ 2 * W * ‖G (-W) (-W)‖ :=
    piece3_bound hW T hT hp hq (G (-W) (-W))
  have b4 : ‖(T * Cm W m K4).trace‖ ≤ 2 * W * (∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) :=
    piece4_bound hW T hT hp hq hHc
  have hr : 2 * W * β₁ + 2 * W * β₂ + 2 * W * ‖G (-W) (-W)‖
        + 2 * W * (∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖)
      = 2 * W * (β₁ + β₂ + ‖G (-W) (-W)‖ + ∫ s in (-W)..W, ∫ t in (-W)..W, ‖H s t‖) := by
    ring
  linarith [htri, b1, b2, b3, b4, hr]



end SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
