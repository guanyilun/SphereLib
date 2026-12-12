import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.EdgeKernelOscillatorySum
open Matrix

/-! leaf ECCONTR2_whole of blueprint ECCONTR2 -/

namespace SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof

-- Item ECCONTR2_whole: contraction bounds for the cell-averaged discrete and continuous
-- Dirichlet-type kernels.  Helper lemmas first; `theorem main` at the end.

noncomputable def wexp (k t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k * t : ℝ) : ℂ))

noncomputable def wfreq (σ : ℝ) (u : ℕ) : ℝ := ((u : ℝ) + 1 / 2) * σ

lemma wstar_mul (x y : ℂ) : star (x * y) = star x * star y :=
  (star_mul x y).trans (mul_comm _ _)
lemma wstar_two : star (2 : ℂ) = (2 : ℂ) := by
  rw [RCLike.star_def]
  exact RCLike.conj_ofNat 2
lemma wstar_ofReal (t : ℝ) : star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := Complex.conj_ofReal t
lemma wstar_I : star Complex.I = -Complex.I := Complex.conj_I
lemma wstar_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := (Complex.exp_conj z).symm

lemma wexp_add (k k' t : ℝ) : wexp k t * wexp k' t = wexp (k + k') t := by
  simp only [wexp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wexp_conj (k t : ℝ) : star (wexp k t) = wexp (-k) t := by
  simp only [wexp, wstar_exp]
  congr 1
  simp only [wstar_mul, wstar_ofReal, wstar_I, wstar_two]
  push_cast
  ring

lemma wexp_cont (k : ℝ) : Continuous (wexp k) := by
  show Continuous (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((k * t : ℝ) : ℂ)))
  fun_prop

lemma wexp_band (W d : ℝ) :
    (∫ t in (-W)..W, wexp d t) =
      ((if d = 0 then 2 * W else Real.sin (2 * Real.pi * W * d) / (Real.pi * d) : ℝ) : ℂ) := by
  have h : ∀ t : ℝ, wexp d t =
      Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    simp only [wexp]
    congr 1
    push_cast
    ring
  have h2 : (∫ t in (-W)..W, wexp d t) =
      (∫ t in (-W)..W, Complex.exp (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I * (t : ℂ))) :=
    intervalIntegral.integral_congr (fun t _ => h t)
  rw [h2]
  exact SphereLib.Internal.Interval.EdgeKernelOscillatorySum.ec_band_integral W d

lemma wexp_half (d : ℝ) (hd : ∃ k : ℤ, d = (k : ℝ)) :
    (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp d t) = if d = 0 then (1 : ℂ) else 0 := by
  rw [wexp_band (1 / 2 : ℝ) d]
  by_cases hd0 : d = 0
  · rw [if_pos hd0, if_pos hd0]
    norm_num
  · rw [if_neg hd0, if_neg hd0]
    obtain ⟨k, hk⟩ := hd
    have hsin : Real.sin (2 * Real.pi * (1 / 2 : ℝ) * d) = 0 := by
      rw [hk]
      have h1 : (2 * Real.pi * (1 / 2 : ℝ) * (k : ℝ)) = Real.pi * (k : ℝ) := by ring
      rw [h1, mul_comm (Real.pi : ℝ), Real.sin_int_mul_pi]
    rw [hsin, zero_div, Complex.ofReal_zero]

lemma wexp_orth (k k' : ℝ) (hd : ∃ n : ℤ, k - k' = (n : ℝ)) :
    (∫ t in (-(1 / 2 : ℝ))..(1 / 2), star (wexp k' t) * wexp k t) =
      if k = k' then (1 : ℂ) else 0 := by
  have h1 : ∀ t : ℝ, star (wexp k' t) * wexp k t = wexp (k - k') t := by
    intro t
    rw [wexp_conj, wexp_add]
    ring
  have h2 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), star (wexp k' t) * wexp k t) =
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (k - k') t) :=
    intervalIntegral.integral_congr (fun t _ => h1 t)
  rw [h2, wexp_half (k - k') hd]
  by_cases hk : k = k'
  · rw [if_pos hk, if_pos (sub_eq_zero.mpr hk)]
  · rw [if_neg hk, if_neg (sub_ne_zero.mpr hk)]

lemma wfreq_sub (σ : ℝ) (u v : ℕ) : wfreq σ u - wfreq σ v = (((u : ℝ) - (v : ℝ)) * σ) := by
  simp only [wfreq]
  ring

lemma wfreq_int (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (u v : ℕ) :
    ∃ n : ℤ, wfreq σ u - wfreq σ v = (n : ℝ) := by
  rcases hσ with h | h
  · subst h
    refine ⟨(u : ℤ) - (v : ℤ), ?_⟩
    rw [wfreq_sub]
    push_cast
    ring
  · subst h
    refine ⟨(v : ℤ) - (u : ℤ), ?_⟩
    rw [wfreq_sub]
    push_cast
    ring

lemma wfreq_inj (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {u v : ℕ} (h : wfreq σ u = wfreq σ v) : u = v := by
  rcases hσ with hs | hs <;> subst hs
  · have h2 : ((u : ℝ) + 1 / 2) = ((v : ℝ) + 1 / 2) := by
      simpa [wfreq] using h
    exact_mod_cast (by linarith : (u : ℝ) = (v : ℝ))
  · have h2 : ((u : ℝ) + 1 / 2) = ((v : ℝ) + 1 / 2) := by
      have h3 : ((u : ℝ) + 1 / 2) * (-1 : ℝ) = ((v : ℝ) + 1 / 2) * (-1 : ℝ) := by
        simpa [wfreq] using h
      linarith
    exact_mod_cast (by linarith : (u : ℝ) = (v : ℝ))

lemma wnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

lemma wmul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := RCLike.mul_conj z
  rw [h]
  norm_cast

lemma wnorm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [wmul_star]
  exact Complex.ofReal_re _

lemma wsum_star {ι : Type} [Fintype ι] (f : ι → ℂ) : star (∑ i, f i) = ∑ i, star (f i) :=
  map_sum (starRingEnd ℂ) f Finset.univ

lemma walg_key (I S M J : ℝ) (hM : 0 ≤ M) (h : 0 ≤ S - 2 * J * I + M * J ^ 2) (hI : J * M = I) :
    I ^ 2 ≤ M * S := by
  have h0 : (0 : ℝ) ≤ (S - 2 * J * I + M * J ^ 2) * M ^ 2 := mul_nonneg h (sq_nonneg M)
  have hid : (S - 2 * J * I + M * J ^ 2) * M ^ 2 = S * M ^ 2 - I ^ 2 * M := by
    rw [← hI]
    ring
  rw [hid] at h0
  have h6 : S * M ^ 2 - I ^ 2 * M = M * (M * S - I ^ 2) := by ring
  rw [h6] at h0
  by_cases hM0 : M = 0
  · subst hM0
    simp at hI
    nlinarith
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have h5 : (0 : ℝ) ≤ M * S - I ^ 2 := (mul_nonneg_iff_of_pos_left hMpos).mp h0
    nlinarith

lemma real_cell_cs (a b : ℝ) (hab : a ≤ b) (u : ℝ → ℝ)
    (hu : IntervalIntegrable u MeasureTheory.volume a b)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) MeasureTheory.volume a b) :
    (∫ x in a..b, u x) ^ 2 ≤ (b - a) * ∫ x in a..b, u x ^ 2 := by
  by_cases hba : b = a
  · subst hba
    simp
  have hlt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
  have hpos : 0 < b - a := sub_pos.mpr hlt
  have hne : b - a ≠ 0 := ne_of_gt hpos
  have hkey : ∀ t : ℝ,
      (0 : ℝ) ≤ (∫ x in a..b, u x ^ 2) - 2 * t * (∫ x in a..b, u x) + (b - a) * t ^ 2 := by
    intro t
    have h0 : (0 : ℝ) ≤ ∫ x in a..b, (u x - t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hneg : IntervalIntegrable (fun x => -(2 * t) * u x) MeasureTheory.volume a b :=
      hu.const_mul (-(2 * t))
    have h1 : (∫ x in a..b, (u x - t) ^ 2)
        = (∫ x in a..b, u x ^ 2) - 2 * t * (∫ x in a..b, u x) + (b - a) * t ^ 2 := by
      have heq : ∀ x : ℝ, (u x - t) ^ 2 = u x ^ 2 + (-(2 * t) * u x + t ^ 2) := fun x => by ring
      rw [show (∫ x in a..b, (u x - t) ^ 2) = (∫ x in a..b, u x ^ 2 + (-(2 * t) * u x + t ^ 2)) from
        intervalIntegral.integral_congr (fun x _ => heq x)]
      rw [intervalIntegral.integral_add hu2 (hneg.add intervalIntegrable_const)]
      rw [intervalIntegral.integral_add hneg intervalIntegrable_const]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hI : (∫ x in a..b, u x) / (b - a) * (b - a) = (∫ x in a..b, u x) :=
    div_mul_cancel₀ _ hne
  exact walg_key (∫ x in a..b, u x) (∫ x in a..b, u x ^ 2) (b - a)
    ((∫ x in a..b, u x) / (b - a)) (le_of_lt hpos) (hkey _) hI

lemma wcell_cs (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) (hf : Continuous f) :
    ‖∫ x in a..b, f x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖f x‖ ^ 2 := by
  have hfi : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  have hre : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf
  have him : Continuous (fun x => (f x).im) := Complex.continuous_im.comp hf
  have hreI : IntervalIntegrable (fun x => (f x).re) MeasureTheory.volume a b :=
    hre.intervalIntegrable a b
  have himI : IntervalIntegrable (fun x => (f x).im) MeasureTheory.volume a b :=
    him.intervalIntegrable a b
  have hre2 : IntervalIntegrable (fun x => (f x).re ^ 2) MeasureTheory.volume a b :=
    (hre.pow 2).intervalIntegrable a b
  have him2 : IntervalIntegrable (fun x => (f x).im ^ 2) MeasureTheory.volume a b :=
    (him.pow 2).intervalIntegrable a b
  have h1 : (∫ x in a..b, (f x).re) = (∫ x in a..b, f x).re :=
    intervalIntegral.intervalIntegral_re hfi
  have h2 : (∫ x in a..b, (f x).im) = (∫ x in a..b, f x).im :=
    intervalIntegral.intervalIntegral_im hfi
  have hA := real_cell_cs a b hab (fun x => (f x).re) hreI hre2
  have hB := real_cell_cs a b hab (fun x => (f x).im) himI him2
  rw [wnorm_sq, ← h1, ← h2]
  have hsplit : (∫ x in a..b, ‖f x‖ ^ 2)
      = (∫ x in a..b, (f x).re ^ 2) + (∫ x in a..b, (f x).im ^ 2) := by
    have heq : ∀ x : ℝ, ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := fun x => by
      rw [wnorm_sq]
      ring
    rw [show (∫ x in a..b, ‖f x‖ ^ 2) = (∫ x in a..b, (f x).re ^ 2 + (f x).im ^ 2) from
      intervalIntegral.integral_congr (fun x _ => heq x)]
    exact intervalIntegral.integral_add hre2 him2
  rw [hsplit]
  nlinarith

lemma wparseval {R : ℕ} (d : Fin R → ℂ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u * wexp (wfreq σ u.val) t‖ ^ 2)
      = ∑ u : Fin R, ‖d u‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ∑ u : Fin R, d u * wexp (wfreq σ u.val) t) := by
    refine continuous_finsetSum Finset.univ (fun u _ => ?_)
    exact continuous_const.mul (wexp_cont (wfreq σ u.val))
  have hterm : ∀ (u v : Fin R) (t : ℝ),
      (d u * wexp (wfreq σ u.val) t) * (star (d v) * star (wexp (wfreq σ v.val) t))
        = d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t := by
    intro u v t
    have h0 : wexp (wfreq σ u.val) t * wexp (-(wfreq σ v.val)) t
        = wexp (wfreq σ u.val - wfreq σ v.val) t := by
      rw [wexp_add]
      ring
    rw [wexp_conj,
      show (d u * wexp (wfreq σ u.val) t) * (star (d v) * wexp (-(wfreq σ v.val)) t)
        = d u * star (d v) * (wexp (wfreq σ u.val) t * wexp (-(wfreq σ v.val)) t) by ring,
      h0]
  have hprod : ∀ t : ℝ,
      (∑ u : Fin R, d u * wexp (wfreq σ u.val) t) * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t)
        = ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t := by
    intro t
    rw [wsum_star (fun v : Fin R => d v * wexp (wfreq σ v.val) t), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [wstar_mul]
    exact hterm u v t
  have horth : ∀ u v : Fin R,
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (wfreq σ u.val - wfreq σ v.val) t)
        = if u = v then (1 : ℂ) else 0 := by
    intro u v
    rw [wexp_half (wfreq σ u.val - wfreq σ v.val) (wfreq_int σ hσ u.val v.val)]
    by_cases h : u = v
    · subst h
      simp
    · rw [if_neg h, if_neg (sub_ne_zero.mpr (fun he => h (by
        have h2 : u.val = v.val := wfreq_inj σ hσ he
        exact Fin.ext h2)))]
  have hin : ∀ u : Fin R, IntervalIntegrable
      (fun t : ℝ => ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
      MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) := by
    intro u
    refine (continuous_finsetSum Finset.univ (fun v _ => ?_)).intervalIntegrable _ _
    exact (wexp_cont _).const_mul _
  have hin2 : ∀ (u v : Fin R), IntervalIntegrable
      (fun t : ℝ => d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
      MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) := by
    intro u v
    exact ((wexp_cont _).const_mul _).intervalIntegrable _ _
  have hB : ∀ u : Fin R, (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
      = (∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (wfreq σ u.val - wfreq σ v.val) t)) := by
    intro u
    have hB1 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
        = (∑ v : Fin R, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t) :=
      intervalIntegral.integral_finsetSum (fun (v : Fin R) _ => hin2 u v)
    rw [hB1]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  have hexp : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
      = ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (wfreq σ u.val - wfreq σ v.val) t) := by
    have hA : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t)
      = (∑ u : Fin R, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          ∑ v : Fin R, d u * star (d v) * wexp (wfreq σ u.val - wfreq σ v.val) t) :=
      intervalIntegral.integral_finsetSum (fun (u : Fin R) _ => hin u)
    rw [hA]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact hB u
  have hsum : (∑ u : Fin R, ∑ v : Fin R,
        d u * star (d v) * (if u = v then (1 : ℂ) else 0))
      = ∑ u : Fin R, d u * star (d u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0)
        = if u = v then d u * star (d v) else 0 := by
      intro v
      by_cases h : u = v <;> simp [h]
    rw [show (∑ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0))
        = (∑ v : Fin R, if u = v then d u * star (d v) else 0) from
      Finset.sum_congr rfl (fun v _ => h1 v)]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      rw [if_neg (Ne.symm hv)]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hfin : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        (∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
          * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t))
      = ((∑ u : Fin R, ‖d u‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          (∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
            * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t))
        = (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            ∑ u : Fin R, ∑ v : Fin R, d u * star (d v)
              * wexp (wfreq σ u.val - wfreq σ v.val) t) from
      intervalIntegral.integral_congr (fun t _ => hprod t)]
    rw [hexp]
    rw [show (∑ u : Fin R, ∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (wfreq σ u.val - wfreq σ v.val) t))
        = (∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0)) from
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by rw [horth u v]))]
    rw [hsum]
    have h2 : ∀ u : Fin R, d u * star (d u) = ((‖d u‖ ^ 2 : ℝ) : ℂ) := fun u => wmul_star (d u)
    rw [Finset.sum_congr rfl (fun u _ => h2 u)]
    norm_cast
  have hre : ∀ t : ℝ,
      ‖∑ u : Fin R, d u * wexp (wfreq σ u.val) t‖ ^ 2
        = ((∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
            * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t)).re := fun t =>
    wnorm_sq_re (∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
  have hstep : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ((∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
          * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t)).re)
      = ((∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        (∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
          * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t)).re) := by
    have hI : IntervalIntegrable (fun t : ℝ =>
        (∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
          * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) :=
      ((hcont.mul (hcont.star)).intervalIntegrable _ _)
    exact intervalIntegral.intervalIntegral_re hI
  rw [show (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u * wexp (wfreq σ u.val) t‖ ^ 2)
      = (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          ((∑ u : Fin R, d u * wexp (wfreq σ u.val) t)
            * star (∑ v : Fin R, d v * wexp (wfreq σ v.val) t)).re) from
    intervalIntegral.integral_congr (fun t _ => hre t)]
  rw [hstep, hfin]
  exact Complex.ofReal_re _

lemma wstar_re (z : ℂ) : (star z).re = z.re := by
  rw [RCLike.star_def]
  exact RCLike.conj_re z

lemma wstar_im (z : ℂ) : (star z).im = -z.im := by
  rw [RCLike.star_def]
  exact RCLike.conj_im z

lemma wcomplex_ext {z w : ℂ} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  have e1 : RCLike.re z = RCLike.re w := hre
  have e2 : RCLike.im z = RCLike.im w := him
  rw [← RCLike.re_add_im z, ← RCLike.re_add_im w, e1, e2]

lemma wexp_split (k x y : ℝ) : wexp k x * star (wexp k y) = wexp k (x - y) := by
  rw [wexp_conj]
  simp only [wexp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wexp_Dd_term (σ : ℝ) (u : ℕ) (x y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) + 1 / 2) * (σ * (x - y)) : ℝ) : ℂ))
      = wexp (wfreq σ u) x * star (wexp (wfreq σ u) y) := by
  rw [wexp_split]
  simp only [wexp, wfreq]
  congr 1
  push_cast
  ring

lemma wint_star (a b k : ℝ) : (∫ x in a..b, star (wexp k x)) = star (∫ x in a..b, wexp k x) := by
  have hfi : IntervalIntegrable (wexp k) MeasureTheory.volume a b :=
    (wexp_cont k).intervalIntegrable a b
  have hsi : IntervalIntegrable (fun x => star (wexp k x)) MeasureTheory.volume a b :=
    ((wexp_cont k).star).intervalIntegrable a b
  have hA : (∫ x in a..b, (star (wexp k x)).re) = ((∫ x in a..b, star (wexp k x)).re) :=
    intervalIntegral.intervalIntegral_re hsi
  have hB : (∫ x in a..b, (wexp k x).re) = ((∫ x in a..b, wexp k x).re) :=
    intervalIntegral.intervalIntegral_re hfi
  have hC : (∫ x in a..b, (star (wexp k x)).im) = ((∫ x in a..b, star (wexp k x)).im) :=
    intervalIntegral.intervalIntegral_im hsi
  have hD : (∫ x in a..b, (wexp k x).im) = ((∫ x in a..b, wexp k x).im) :=
    intervalIntegral.intervalIntegral_im hfi
  have hre : (∫ x in a..b, star (wexp k x)).re = (star (∫ x in a..b, wexp k x)).re := by
    have hs : (star (∫ x in a..b, wexp k x)).re = (∫ x in a..b, wexp k x).re := wstar_re _
    rw [hs, ← hA, ← hB]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact wstar_re (wexp k x)
  have him : (∫ x in a..b, star (wexp k x)).im = (star (∫ x in a..b, wexp k x)).im := by
    have hs : (star (∫ x in a..b, wexp k x)).im = -((∫ x in a..b, wexp k x).im) := wstar_im _
    rw [hs, ← hC, ← hD]
    rw [show (∫ x in a..b, (star (wexp k x)).im) = (∫ x in a..b, -((wexp k x).im)) from
      intervalIntegral.integral_congr (fun x _ => wstar_im (wexp k x))]
    rw [intervalIntegral.integral_neg]
  exact wcomplex_ext hre him

noncomputable def wcellL (W : ℝ) (m : ℕ) (i : ℕ) : ℝ := -W + 2 * W * (i : ℝ) / m

lemma wcellL_succ (W : ℝ) (m : ℕ) (i : ℕ) : wcellL W m (i + 1) = wcellL W m i + 2 * W / m := by
  simp only [wcellL]
  push_cast
  ring

lemma wcellL_zero (W : ℝ) (m : ℕ) : wcellL W m 0 = -W := by
  simp only [wcellL]
  ring

lemma wcellL_val (W : ℝ) (m : ℕ) (i : ℕ) : wcellL W m i = -W + 2 * W * (i : ℝ) / m := rfl

lemma wcellL_succ_val (W : ℝ) (m : ℕ) (i : ℕ) :
    wcellL W m (i + 1) = -W + 2 * W * ((i : ℝ) + 1) / m := by
  simp only [wcellL]
  push_cast
  ring

lemma wcellL_self (W : ℝ) (m : ℕ) (hm : m ≠ 0) : wcellL W m m = W := by
  simp only [wcellL]
  field_simp [Nat.cast_ne_zero.mpr hm]
  ring

noncomputable def wp (W : ℝ) (m : ℕ) (σ : ℝ) (i u : ℕ) : ℂ :=
  ∫ x in wcellL W m i..wcellL W m (i + 1), wexp (wfreq σ u) x

lemma wDd_entry (W : ℝ) (m : ℕ) (σ : ℝ) (R : ℕ) (i j : ℕ) :
    (∫ x in wcellL W m i..wcellL W m (i + 1),
      ∫ y in wcellL W m j..wcellL W m (j + 1),
        (∑ u ∈ Finset.range R,
          Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) + 1 / 2) * (σ * (x - y)) : ℝ) : ℂ))))
      = ∑ u ∈ Finset.range R, wp W m σ i u * star (wp W m σ j u) := by
  have hcong : (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∑ u ∈ Finset.range R,
            Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) + 1 / 2) * (σ * (x - y)) : ℝ) : ℂ))))
      = (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1),
            (∑ u ∈ Finset.range R,
              wexp (wfreq σ u) x * star (wexp (wfreq σ u) y))) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact wexp_Dd_term σ u x y
  rw [hcong]
  have hinner : ∀ x : ℝ, (∫ y in wcellL W m j..wcellL W m (j + 1),
        (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wexp (wfreq σ u) y)))
      = (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wp W m σ j u)) := by
    intro x
    have h1 : (∫ y in wcellL W m j..wcellL W m (j + 1),
        (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wexp (wfreq σ u) y)))
        = (∑ u ∈ Finset.range R, ∫ y in wcellL W m j..wcellL W m (j + 1),
            wexp (wfreq σ u) x * star (wexp (wfreq σ u) y)) :=
      intervalIntegral.integral_finsetSum
        (fun (u : ℕ) _ => (continuous_const.mul ((wexp_cont _).star)).intervalIntegrable _ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [intervalIntegral.integral_const_mul, wint_star]
    rfl
  have houter : (∫ x in wcellL W m i..wcellL W m (i + 1),
        (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wp W m σ j u)))
      = (∑ u ∈ Finset.range R, wp W m σ i u * star (wp W m σ j u)) := by
    have h1 : (∫ x in wcellL W m i..wcellL W m (i + 1),
        (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wp W m σ j u)))
        = (∑ u ∈ Finset.range R, ∫ x in wcellL W m i..wcellL W m (i + 1),
            wexp (wfreq σ u) x * star (wp W m σ j u)) :=
      intervalIntegral.integral_finsetSum
        (fun (u : ℕ) _ => ((wexp_cont _).mul continuous_const).intervalIntegrable _ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [intervalIntegral.integral_mul_const]
    rfl
  rw [show (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wexp (wfreq σ u) y)))
      = (∫ x in wcellL W m i..wcellL W m (i + 1),
          (∑ u ∈ Finset.range R, wexp (wfreq σ u) x * star (wp W m σ j u))) from
    intervalIntegral.integral_congr (fun x _ => hinner x)]
  exact houter

lemma wconj_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact wmul_star z

lemma wdot {m : ℕ} (w : Fin m → ℂ) : (star w ⬝ᵥ w).re = ∑ i : Fin m, ‖w i‖ ^ 2 := by
  have h : (star w ⬝ᵥ w) = ((∑ i : Fin m, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    show (∑ i : Fin m, star (w i) * w i) = ((∑ i : Fin m, ‖w i‖ ^ 2 : ℝ) : ℂ)
    rw [show (∑ i : Fin m, star (w i) * w i) = (∑ i : Fin m, ((‖w i‖ ^ 2 : ℝ) : ℂ)) from
      Finset.sum_congr rfl (fun i _ => wconj_mul (w i))]
    norm_cast
  rw [h]
  exact Complex.ofReal_re _

lemma wsq_scalar (t : ℝ) (x : ℂ) : ‖((t : ℝ) : ℂ) * x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma wstar_star (z : ℂ) : star (star z) = z := star_star z

noncomputable def wq {m : ℕ} (z : Fin m → ℂ) (p : Fin m → ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ j : Fin m, z j * star (p j u)

noncomputable def wr {m : ℕ} (R : ℕ) (p : Fin m → ℕ → ℂ) (q : ℕ → ℂ) (i : Fin m) : ℂ :=
  ∑ u ∈ Finset.range R, p i u * q u

lemma wnorm_star (z : ℂ) : ‖star z‖ = ‖z‖ := by
  rw [RCLike.star_def]
  exact RCLike.norm_conj z

lemma wmulVec_eq {m R : ℕ} (c : ℝ) (p : Fin m → ℕ → ℂ) (z : Fin m → ℂ) (i : Fin m) :
    (((fun a b => ((c : ℝ) : ℂ) * ∑ u ∈ Finset.range R, p a u * star (p b u)) : Matrix (Fin m) (Fin m) ℂ)
        *ᵥ z) i = ((c : ℝ) : ℂ) * wr R p (wq z p) i := by
  show (∑ j : Fin m, (((c : ℝ) : ℂ) * ∑ u ∈ Finset.range R, p i u * star (p j u)) * z j)
    = ((c : ℝ) : ℂ) * wr R p (wq z p) i
  have s1 : (∑ j : Fin m, (((c : ℝ) : ℂ) * ∑ u ∈ Finset.range R, p i u * star (p j u)) * z j)
      = (∑ j : Fin m, ((c : ℝ) : ℂ) * ((∑ u ∈ Finset.range R, p i u * star (p j u)) * z j)) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [s1]
  have s2 : (∑ j : Fin m, ((c : ℝ) : ℂ) * ((∑ u ∈ Finset.range R, p i u * star (p j u)) * z j))
      = (∑ j : Fin m, ((c : ℝ) : ℂ) * (∑ u ∈ Finset.range R, (p i u * star (p j u)) * z j)) :=
    Finset.sum_congr rfl (fun j _ => congrArg (fun w : ℂ => ((c : ℝ) : ℂ) * w)
      (Finset.sum_mul (Finset.range R) (fun u => p i u * star (p j u)) (z j)))
  rw [s2]
  have s3 : (∑ j : Fin m, ((c : ℝ) : ℂ) * (∑ u ∈ Finset.range R, (p i u * star (p j u)) * z j))
      = ((c : ℝ) : ℂ) * (∑ j : Fin m, ∑ u ∈ Finset.range R, (p i u * star (p j u)) * z j) :=
    (Finset.mul_sum Finset.univ
      (fun j : Fin m => ∑ u ∈ Finset.range R, (p i u * star (p j u)) * z j) ((c : ℝ) : ℂ)).symm
  rw [s3]
  have s4 : (∑ j : Fin m, ∑ u ∈ Finset.range R, (p i u * star (p j u)) * z j)
      = (∑ u ∈ Finset.range R, ∑ j : Fin m, (p i u * star (p j u)) * z j) := Finset.sum_comm
  rw [s4]
  have s5 : (∑ u ∈ Finset.range R, ∑ j : Fin m, (p i u * star (p j u)) * z j)
      = (∑ u ∈ Finset.range R, p i u * ∑ j : Fin m, z j * star (p j u)) :=
    Finset.sum_congr rfl (fun u _ => by
      have t1 : (∑ j : Fin m, (p i u * star (p j u)) * z j)
          = (∑ j : Fin m, p i u * (star (p j u) * z j)) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [t1]
      rw [← Finset.mul_sum Finset.univ (fun j : Fin m => star (p j u) * z j) (p i u)]
      rw [show (p i u * ∑ j : Fin m, star (p j u) * z j)
          = p i u * ∑ j : Fin m, z j * star (p j u) from
        congrArg (fun w : ℂ => p i u * w)
          (Finset.sum_congr rfl (fun j _ => by ring))])
  rw [s5]
  rfl

lemma wq_identity {m R : ℕ} (z : Fin m → ℂ) (p : Fin m → ℕ → ℂ) :
    ((∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ wr R p (wq z p) := by
  have hsum : ∀ u : ℕ, (∑ j : Fin m, star (z j) * p j u) = star (wq z p u) := by
    intro u
    have h1 : star (wq z p u) = ∑ j : Fin m, star (z j * star (p j u)) :=
      wsum_star (fun j : Fin m => z j * star (p j u))
    rw [h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [wstar_mul, wstar_star]
  show ((∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2 : ℝ) : ℂ)
    = (∑ j : Fin m, star (z j) * wr R p (wq z p) j)
  have t1 : (∑ j : Fin m, star (z j) * wr R p (wq z p) j)
      = (∑ j : Fin m, star (z j) * ∑ u ∈ Finset.range R, p j u * wq z p u) :=
    Finset.sum_congr rfl (fun j _ => rfl)
  rw [t1]
  have t2 : (∑ j : Fin m, star (z j) * ∑ u ∈ Finset.range R, p j u * wq z p u)
      = (∑ j : Fin m, ∑ u ∈ Finset.range R, star (z j) * (p j u * wq z p u)) :=
    Finset.sum_congr rfl (fun j _ =>
      Finset.mul_sum (Finset.range R) (fun u => p j u * wq z p u) (star (z j)))
  rw [t2]
  have t3 : (∑ j : Fin m, ∑ u ∈ Finset.range R, star (z j) * (p j u * wq z p u))
      = (∑ u ∈ Finset.range R, ∑ j : Fin m, star (z j) * p j u * wq z p u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [t3]
  have t4 : (∑ u ∈ Finset.range R, ∑ j : Fin m, star (z j) * p j u * wq z p u)
      = (∑ u ∈ Finset.range R, star (wq z p u) * wq z p u) :=
    Finset.sum_congr rfl (fun u _ => by
      rw [← Finset.sum_mul Finset.univ (fun j : Fin m => star (z j) * p j u) (wq z p u), hsum])
  rw [t4]
  have t5 : (∑ u ∈ Finset.range R, star (wq z p u) * wq z p u)
      = (∑ u ∈ Finset.range R, ((‖wq z p u‖ ^ 2 : ℝ) : ℂ)) :=
    Finset.sum_congr rfl (fun u _ => wconj_mul (wq z p u))
  rw [t5]
  norm_cast

lemma wq_bound {m R : ℕ} (h : ℝ) (hpos : 0 < h) (p : Fin m → ℕ → ℂ) (z : Fin m → ℂ)
    (hsyn : ∀ d : ℕ → ℂ, (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * d u‖ ^ 2)
      ≤ h * (∑ u ∈ Finset.range R, ‖d u‖ ^ 2)) :
    (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) ≤ h * (∑ j : Fin m, ‖z j‖ ^ 2) := by
  have hD : (∑ j : Fin m, ‖wr R p (wq z p) j‖ ^ 2)
      ≤ h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) := by
    have h1 : (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * wq z p u‖ ^ 2)
        ≤ h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) := hsyn (wq z p)
    rw [show (∑ j : Fin m, ‖wr R p (wq z p) j‖ ^ 2)
        = (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * wq z p u‖ ^ 2) from
      Finset.sum_congr rfl (fun i _ => rfl)]
    exact h1
  have hC : (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
      ≤ (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖) := by
    have h1 : ((∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ wr R p (wq z p) :=
      wq_identity z p
    have h2 : (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
        = ‖((∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun u _ => sq_nonneg _))]
    have h4 : ‖star z ⬝ᵥ wr R p (wq z p)‖
        = ‖∑ j : Fin m, star (z j) * wr R p (wq z p) j‖ := rfl
    have h5 : ‖∑ j : Fin m, star (z j) * wr R p (wq z p) j‖
        ≤ ∑ j : Fin m, ‖star (z j) * wr R p (wq z p) j‖ := norm_sum_le Finset.univ _
    have h6 : (∑ j : Fin m, ‖star (z j) * wr R p (wq z p) j‖)
        = (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.norm_mul, wnorm_star]
    calc (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
        = ‖((∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2 : ℝ) : ℂ)‖ := h2
      _ = ‖star z ⬝ᵥ wr R p (wq z p)‖ := by rw [h1]
      _ = ‖∑ j : Fin m, star (z j) * wr R p (wq z p) j‖ := h4
      _ ≤ ∑ j : Fin m, ‖star (z j) * wr R p (wq z p) j‖ := h5
      _ = (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖) := h6
  have hgm : ∀ j : Fin m,
      2 * h * ‖z j‖ * ‖wr R p (wq z p) j‖ ≤ h ^ 2 * ‖z j‖ ^ 2 + ‖wr R p (wq z p) j‖ ^ 2 := by
    intro j
    nlinarith [sq_nonneg (h * ‖z j‖ - ‖wr R p (wq z p) j‖)]
  have hsum : 2 * h * (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖)
      ≤ h ^ 2 * (∑ j : Fin m, ‖z j‖ ^ 2) + (∑ j : Fin m, ‖wr R p (wq z p) j‖ ^ 2) := by
    have h1 : (∑ j : Fin m, 2 * h * ‖z j‖ * ‖wr R p (wq z p) j‖)
        ≤ (∑ j : Fin m, (h ^ 2 * ‖z j‖ ^ 2 + ‖wr R p (wq z p) j‖ ^ 2)) :=
      Finset.sum_le_sum (fun j _ => hgm j)
    rw [Finset.sum_add_distrib] at h1
    have h2 : (∑ j : Fin m, 2 * h * ‖z j‖ * ‖wr R p (wq z p) j‖)
        = 2 * h * (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖) := by
      rw [show (∑ j : Fin m, 2 * h * ‖z j‖ * ‖wr R p (wq z p) j‖)
          = (∑ j : Fin m, 2 * h * (‖z j‖ * ‖wr R p (wq z p) j‖)) from
        Finset.sum_congr rfl (fun j _ => by ring)]
      exact (Finset.mul_sum Finset.univ (fun j : Fin m => ‖z j‖ * ‖wr R p (wq z p) j‖) (2 * h)).symm
    have h3 : (∑ j : Fin m, h ^ 2 * ‖z j‖ ^ 2) = h ^ 2 * (∑ j : Fin m, ‖z j‖ ^ 2) :=
      (Finset.mul_sum Finset.univ (fun j : Fin m => ‖z j‖ ^ 2) (h ^ 2)).symm
    rw [h2, h3] at h1
    exact h1
  have hfin : 2 * h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
      ≤ h ^ 2 * (∑ j : Fin m, ‖z j‖ ^ 2) + h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) := by
    have h1 : 2 * h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
        ≤ 2 * h * (∑ j : Fin m, ‖z j‖ * ‖wr R p (wq z p) j‖) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    nlinarith [hsum, hD, hpos]
  nlinarith [hpos]

lemma wcontract {m R : ℕ} (h c : ℝ) (hc : c * h = 1) (hpos : 0 < h)
    (p : Fin m → ℕ → ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ i j, M i j = ((c : ℝ) : ℂ) * ∑ u ∈ Finset.range R, p i u * star (p j u))
    (hsyn : ∀ d : ℕ → ℂ, (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * d u‖ ^ 2)
      ≤ h * (∑ u ∈ Finset.range R, ‖d u‖ ^ 2))
    (z : Fin m → ℂ) :
    (star (M *ᵥ z) ⬝ᵥ (M *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  have hmv : ∀ i : Fin m, (M *ᵥ z) i = ((c : ℝ) : ℂ) * wr R p (wq z p) i := by
    intro i
    have h1 : (M *ᵥ z) i
        = (((fun a b => ((c : ℝ) : ℂ) * ∑ u ∈ Finset.range R, p a u * star (p b u))
            : Matrix (Fin m) (Fin m) ℂ) *ᵥ z) i := by
      refine congrFun (congrArg (fun N : Matrix (Fin m) (Fin m) ℂ => N *ᵥ z) ?_) i
      ext a b
      exact hM a b
    rw [h1]
    exact wmulVec_eq c p z i
  rw [wdot (M *ᵥ z), wdot z]
  rw [show (∑ i : Fin m, ‖(M *ᵥ z) i‖ ^ 2)
      = (∑ i : Fin m, ‖((c : ℝ) : ℂ) * wr R p (wq z p) i‖ ^ 2) from
    Finset.sum_congr rfl (fun i _ => by rw [hmv i])]
  rw [show (∑ i : Fin m, ‖((c : ℝ) : ℂ) * wr R p (wq z p) i‖ ^ 2)
      = (∑ i : Fin m, c ^ 2 * ‖wr R p (wq z p) i‖ ^ 2) from
    Finset.sum_congr rfl (fun i _ => wsq_scalar c _)]
  rw [← Finset.mul_sum Finset.univ (fun i : Fin m => ‖wr R p (wq z p) i‖ ^ 2) (c ^ 2)]
  have hD : (∑ i : Fin m, ‖wr R p (wq z p) i‖ ^ 2)
      ≤ h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) := by
    have h1 : (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * wq z p u‖ ^ 2)
        ≤ h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) := hsyn (wq z p)
    rw [show (∑ i : Fin m, ‖wr R p (wq z p) i‖ ^ 2)
        = (∑ i : Fin m, ‖∑ u ∈ Finset.range R, p i u * wq z p u‖ ^ 2) from
      Finset.sum_congr rfl (fun i _ => rfl)]
    exact h1
  have hq : (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2) ≤ h * (∑ j : Fin m, ‖z j‖ ^ 2) :=
    wq_bound h hpos p z hsyn
  have hch : c ^ 2 * h ^ 2 = (1 : ℝ) := by
    rw [show (c : ℝ) ^ 2 * h ^ 2 = (c * h) ^ 2 by ring, hc]
    ring
  have e1 : c ^ 2 * (∑ i : Fin m, ‖wr R p (wq z p) i‖ ^ 2)
      ≤ c ^ 2 * (h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hD (sq_nonneg c)
  have e2 : c ^ 2 * h * (∑ u ∈ Finset.range R, ‖wq z p u‖ ^ 2)
      ≤ c ^ 2 * h * (h * (∑ j : Fin m, ‖z j‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg c) (le_of_lt hpos))
  have e3 : c ^ 2 * h * (h * (∑ j : Fin m, ‖z j‖ ^ 2))
      = (∑ j : Fin m, ‖z j‖ ^ 2) := by
    rw [show (c : ℝ) ^ 2 * h * (h * (∑ j : Fin m, ‖z j‖ ^ 2))
        = c ^ 2 * h ^ 2 * (∑ j : Fin m, ‖z j‖ ^ 2) by ring, hch]
    ring
  linarith [e1, e2, e3]

lemma wparseval_gen {R : ℕ} (k : ℕ → ℝ) (hk : ∀ u v : ℕ, ∃ n : ℤ, k u - k v = (n : ℝ))
    (hk2 : ∀ u v : ℕ, k u = k v → u = v) (d : Fin R → ℂ) :
    (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u * wexp (k u.val) t‖ ^ 2)
      = ∑ u : Fin R, ‖d u‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ∑ u : Fin R, d u * wexp (k u.val) t) := by
    refine continuous_finsetSum Finset.univ (fun u _ => ?_)
    exact continuous_const.mul (wexp_cont (k u.val))
  have hterm : ∀ (u v : Fin R) (t : ℝ),
      (d u * wexp (k u.val) t) * (star (d v) * star (wexp (k v.val) t))
        = d u * star (d v) * wexp (k u.val - k v.val) t := by
    intro u v t
    have h0 : wexp (k u.val) t * wexp (-(k v.val)) t
        = wexp (k u.val - k v.val) t := by
      rw [wexp_add]
      ring
    rw [wexp_conj,
      show (d u * wexp (k u.val) t) * (star (d v) * wexp (-(k v.val)) t)
        = d u * star (d v) * (wexp (k u.val) t * wexp (-(k v.val)) t) by ring,
      h0]
  have hprod : ∀ t : ℝ,
      (∑ u : Fin R, d u * wexp (k u.val) t) * star (∑ v : Fin R, d v * wexp (k v.val) t)
        = ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t := by
    intro t
    rw [wsum_star (fun v : Fin R => d v * wexp (k v.val) t), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [wstar_mul]
    exact hterm u v t
  have horth : ∀ u v : Fin R,
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (k u.val - k v.val) t)
        = if u = v then (1 : ℂ) else 0 := by
    intro u v
    rw [wexp_half (k u.val - k v.val) (hk u.val v.val)]
    by_cases h : u = v
    · subst h
      simp
    · rw [if_neg h, if_neg (sub_ne_zero.mpr (fun he => h (by
        have h2 : u.val = v.val := hk2 u.val v.val he
        exact Fin.ext h2)))]
  have hin : ∀ u : Fin R, IntervalIntegrable
      (fun t : ℝ => ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t)
      MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) := by
    intro u
    refine (continuous_finsetSum Finset.univ (fun v _ => ?_)).intervalIntegrable _ _
    exact (wexp_cont _).const_mul _
  have hin2 : ∀ (u v : Fin R), IntervalIntegrable
      (fun t : ℝ => d u * star (d v) * wexp (k u.val - k v.val) t)
      MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) := by
    intro u v
    exact ((wexp_cont _).const_mul _).intervalIntegrable _ _
  have hB : ∀ u : Fin R, (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t)
      = (∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (k u.val - k v.val) t)) := by
    intro u
    have hB1 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t)
        = (∑ v : Fin R, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            d u * star (d v) * wexp (k u.val - k v.val) t) :=
      intervalIntegral.integral_finsetSum (fun (v : Fin R) _ => hin2 u v)
    rw [hB1]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  have hsum : (∑ u : Fin R, ∑ v : Fin R,
        d u * star (d v) * (if u = v then (1 : ℂ) else 0))
      = ∑ u : Fin R, d u * star (d u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0)
        = if u = v then d u * star (d v) else 0 := by
      intro v
      by_cases h : u = v <;> simp [h]
    rw [show (∑ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0))
        = (∑ v : Fin R, if u = v then d u * star (d v) else 0) from
      Finset.sum_congr rfl (fun v _ => h1 v)]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      rw [if_neg (Ne.symm hv)]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hexp : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t)
      = (∑ u : Fin R, ∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (k u.val - k v.val) t)) := by
    have hA : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t)
      = (∑ u : Fin R, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          ∑ v : Fin R, d u * star (d v) * wexp (k u.val - k v.val) t) :=
      intervalIntegral.integral_finsetSum (fun (u : Fin R) _ => hin u)
    rw [hA]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact hB u
  have hfin : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        (∑ u : Fin R, d u * wexp (k u.val) t)
          * star (∑ v : Fin R, d v * wexp (k v.val) t))
      = ((∑ u : Fin R, ‖d u‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          (∑ u : Fin R, d u * wexp (k u.val) t)
            * star (∑ v : Fin R, d v * wexp (k v.val) t))
        = (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            ∑ u : Fin R, ∑ v : Fin R, d u * star (d v)
              * wexp (k u.val - k v.val) t) from
      intervalIntegral.integral_congr (fun t _ => hprod t)]
    rw [hexp]
    rw [show (∑ u : Fin R, ∑ v : Fin R, d u * star (d v) *
          (∫ t in (-(1 / 2 : ℝ))..(1 / 2), wexp (k u.val - k v.val) t))
        = (∑ u : Fin R, ∑ v : Fin R, d u * star (d v) * (if u = v then (1 : ℂ) else 0)) from
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by rw [horth u v]))]
    rw [hsum]
    have h2 : ∀ u : Fin R, d u * star (d u) = ((‖d u‖ ^ 2 : ℝ) : ℂ) := fun u => wmul_star (d u)
    rw [Finset.sum_congr rfl (fun u _ => h2 u)]
    norm_cast
  have hre : ∀ t : ℝ,
      ‖∑ u : Fin R, d u * wexp (k u.val) t‖ ^ 2
        = ((∑ u : Fin R, d u * wexp (k u.val) t)
            * star (∑ v : Fin R, d v * wexp (k v.val) t)).re := fun t =>
    wnorm_sq_re (∑ u : Fin R, d u * wexp (k u.val) t)
  have hstep : (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        ((∑ u : Fin R, d u * wexp (k u.val) t)
          * star (∑ v : Fin R, d v * wexp (k v.val) t)).re)
      = ((∫ t in (-(1 / 2 : ℝ))..(1 / 2),
        (∑ u : Fin R, d u * wexp (k u.val) t)
          * star (∑ v : Fin R, d v * wexp (k v.val) t)).re) := by
    have hI : IntervalIntegrable (fun t : ℝ =>
        (∑ u : Fin R, d u * wexp (k u.val) t)
          * star (∑ v : Fin R, d v * wexp (k v.val) t))
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) :=
      ((hcont.mul (hcont.star)).intervalIntegrable _ _)
    exact intervalIntegral.intervalIntegral_re hI
  rw [show (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u * wexp (k u.val) t‖ ^ 2)
      = (∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          ((∑ u : Fin R, d u * wexp (k u.val) t)
            * star (∑ v : Fin R, d v * wexp (k v.val) t)).re) from
    intervalIntegral.integral_congr (fun t _ => hre t)]
  rw [hstep, hfin]
  exact Complex.ofReal_re _

lemma wcell_ge {W : ℝ} (hW : 0 < W) (m : ℕ) (hm : 0 < m) (i : ℕ) :
    wcellL W m i ≤ wcellL W m (i + 1) := by
  rw [wcellL_succ]
  have : (0 : ℝ) ≤ 2 * W / m := by positivity
  linarith

lemma wcell_len (W : ℝ) (m : ℕ) (i : ℕ) :
    wcellL W m (i + 1) - wcellL W m i = 2 * W / m := by
  rw [wcellL_succ]
  ring

lemma wpart {m : ℕ} (W : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ x in wcellL W m k..wcellL W m (k + 1), f x)
      = ∫ x in wcellL W m 0..wcellL W m n, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

lemma wband_le (W : ℝ) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2) (f : ℝ → ℝ) (hf : Continuous f)
    (hnn : ∀ x : ℝ, 0 ≤ f x) :
    (∫ x in (-W)..W, f x) ≤ (∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x) := by
  have ha : IntervalIntegrable f MeasureTheory.volume (-(1 / 2 : ℝ)) (-W) :=
    hf.intervalIntegrable _ _
  have hb : IntervalIntegrable f MeasureTheory.volume (-W) W := hf.intervalIntegrable _ _
  have hc : IntervalIntegrable f MeasureTheory.volume W (1 / 2 : ℝ) := hf.intervalIntegrable _ _
  have h1 : (∫ x in (-(1 / 2 : ℝ))..(-W), f x) + (∫ x in (-W)..W, f x) + (∫ x in W..(1 / 2 : ℝ), f x)
      = (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals ha hb]
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) hc
  have h2 : 0 ≤ ∫ x in (-(1 / 2 : ℝ))..(-W), f x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => hnn x)
  have h3 : 0 ≤ ∫ x in W..(1 / 2 : ℝ), f x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => hnn x)
  linarith

noncomputable def wgf (R : ℕ) (d : ℕ → ℂ) (k : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ u ∈ Finset.range R, d u * wexp (k u) t

lemma wgf_cont (R : ℕ) (d : ℕ → ℂ) (k : ℕ → ℝ) : Continuous (wgf R d k) := by
  show Continuous (fun t : ℝ => ∑ u ∈ Finset.range R, d u * wexp (k u) t)
  refine continuous_finsetSum (Finset.range R) (fun u _ => ?_)
  exact continuous_const.mul (wexp_cont (k u))

lemma wsynth_gen {m R : ℕ} (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) (hm : 0 < m)
    (k : ℕ → ℝ) (hk : ∀ u v : ℕ, ∃ n : ℤ, k u - k v = (n : ℝ))
    (hk2 : ∀ u v : ℕ, k u = k v → u = v) (d : ℕ → ℂ) :
    (∑ i : Fin m, ‖∑ u ∈ Finset.range R,
        (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wexp (k u) x) * d u‖ ^ 2)
      ≤ (2 * W / m) * (∑ u ∈ Finset.range R, ‖d u‖ ^ 2) := by
  have hcell : ∀ i : Fin m, (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wgf R d k x)
      = ∑ u ∈ Finset.range R, d u * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wexp (k u) x) := by
    intro i
    show (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ∑ u ∈ Finset.range R, d u * wexp (k u) x)
      = ∑ u ∈ Finset.range R, d u * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wexp (k u) x)
    have h1 : (∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
        ∑ u ∈ Finset.range R, d u * wexp (k u) x)
        = (∑ u ∈ Finset.range R, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
            d u * wexp (k u) x) :=
      intervalIntegral.integral_finsetSum (s := Finset.range R)
        (fun (u : ℕ) (_ : u ∈ Finset.range R) =>
          (((wexp_cont (k u)).const_mul (d u) : Continuous fun x : ℝ => d u * wexp (k u) x)
            |>.intervalIntegrable _ _))
    rw [h1]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  have hcellsum : (∑ i : Fin m, ‖∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wgf R d k x‖ ^ 2)
      ≤ (2 * W / m) * (∑ i : Fin m, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2) := by
    have hm1 : (2 * W / m) * (∑ i : Fin m, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
          ‖wgf R d k x‖ ^ 2)
        = (∑ i : Fin m, (2 * W / m) *
            ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2) :=
      Finset.mul_sum Finset.univ
        (fun i : Fin m => ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2)
        (2 * W / m)
    rw [hm1]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hcs := wcell_cs (wcellL W m i.val) (wcellL W m (i.val + 1))
      (wcell_ge hW0 m hm i.val) (wgf R d k) (wgf_cont R d k)
    rw [wcell_len] at hcs
    exact hcs
  have hpow : Continuous (fun x => ‖wgf R d k x‖ ^ 2) := (wgf_cont R d k).norm.pow 2
  have hpart : (∑ i : Fin m, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2)
      = ∫ x in (-W)..W, ‖wgf R d k x‖ ^ 2 := by
    have h3 : (∑ i : Fin m, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2)
        = (∑ n ∈ Finset.range m, ∫ x in wcellL W m n..wcellL W m (n + 1), ‖wgf R d k x‖ ^ 2) :=
      Fin.sum_univ_eq_sum_range (fun n => ∫ x in wcellL W m n..wcellL W m (n + 1), ‖wgf R d k x‖ ^ 2) m
    rw [h3]
    rw [wpart (m := m) W (fun x => ‖wgf R d k x‖ ^ 2) hpow m]
    rw [wcellL_zero, wcellL_self W m (ne_of_gt hm)]
  have hband : (∫ x in (-W)..W, ‖wgf R d k x‖ ^ 2)
      ≤ (∫ x in (-(1 / 2 : ℝ))..(1 / 2), ‖wgf R d k x‖ ^ 2) :=
    wband_le W (le_of_lt hW0) (le_of_lt hW1) (fun x => ‖wgf R d k x‖ ^ 2) hpow
      (fun x => sq_nonneg _)
  have hg : ∀ t : ℝ, (∑ u : Fin R, d u.val * wexp (k u.val) t) = wgf R d k t := fun t =>
    Fin.sum_univ_eq_sum_range (fun u => d u * wexp (k u) t) R
  have hpar : (∫ x in (-(1 / 2 : ℝ))..(1 / 2), ‖wgf R d k x‖ ^ 2)
      = (∑ u ∈ Finset.range R, ‖d u‖ ^ 2) := by
    have h6 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖wgf R d k t‖ ^ 2)
        = (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u.val * wexp (k u.val) t‖ ^ 2) :=
      intervalIntegral.integral_congr (fun t _ => by rw [hg t])
    rw [h6]
    have hp2 : (∫ t in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ u : Fin R, d u.val * wexp (k u.val) t‖ ^ 2)
        = (∑ u : Fin R, ‖d u.val‖ ^ 2) := wparseval_gen k hk hk2 (fun u => d u.val)
    rw [hp2]
    have h9 : (∑ u : Fin R, ‖d u.val‖ ^ 2) = (∑ u ∈ Finset.range R, ‖d u‖ ^ 2) :=
      Fin.sum_univ_eq_sum_range (fun u => ‖d u‖ ^ 2) R
    exact h9
  calc (∑ i : Fin m, ‖∑ u ∈ Finset.range R,
        (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wexp (k u) x) * d u‖ ^ 2)
      = (∑ i : Fin m, ‖∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wgf R d k x‖ ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : (∑ u ∈ Finset.range R,
            (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wexp (k u) x) * d u)
            = (∫ x in wcellL W m i.val..wcellL W m (i.val + 1), wgf R d k x) := by
          rw [hcell i]
          exact Finset.sum_congr rfl (fun u _ => mul_comm _ _)
        rw [hi]
    _ ≤ (2 * W / m) * (∑ i : Fin m, ∫ x in wcellL W m i.val..wcellL W m (i.val + 1), ‖wgf R d k x‖ ^ 2) :=
        hcellsum
    _ = (2 * W / m) * (∫ x in (-W)..W, ‖wgf R d k x‖ ^ 2) := by rw [hpart]
    _ ≤ (2 * W / m) * (∫ x in (-(1 / 2 : ℝ))..(1 / 2), ‖wgf R d k x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hband (by positivity)
    _ = (2 * W / m) * (∑ u ∈ Finset.range R, ‖d u‖ ^ 2) := by rw [hpar]

-- Bridge: interval integral equals integral over the closed interval.
lemma winter_int_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, f x) = (∫ x in Set.Icc a b, f x) := by
  rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_congr_set ?_
  filter_upwards [(MeasureTheory.ae_iff (p := fun x : ℝ => x ≠ a)).mpr
      (show MeasureTheory.volume {x : ℝ | ¬(x ≠ a)} = 0 by simp)] with x hx
  exact propext ⟨fun h => ⟨le_of_lt h.1, h.2⟩,
    fun h => ⟨lt_of_le_of_ne h.1 (fun he => hx he.symm), h.2⟩⟩

-- Continuity of a parameter-dependent set integral over a compact set.
lemma winter_param_cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (a b : ℝ) : Continuous (fun t : X => ∫ x in Set.Icc a b, F t x) :=
  continuous_parametric_integral_of_continuous
    (f := fun (t : X) (x : ℝ) => F t x) hF (isCompact_Icc)

-- Continuity of a parameter-dependent interval integral.
lemma winter_param_cont_int {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (a b : ℝ) (hab : a ≤ b) : Continuous (fun t : X => ∫ x in a..b, F t x) := by
  have h1 : (fun t : X => ∫ x in a..b, F t x) = (fun t : X => ∫ x in Set.Icc a b, F t x) :=
    funext (fun t => winter_int_Icc (F t) a b hab)
  rw [h1]
  exact winter_param_cont hF a b

-- Integrability of a jointly continuous function on a product of intervals.
lemma winter_prod2 {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) :
    MeasureTheory.IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

lemma winter_prod3 {G : ℝ → (ℝ × ℝ) → ℂ} (hG : Continuous (Function.uncurry G))
    (a b c d e f : ℝ) : MeasureTheory.Integrable (Function.uncurry G)
      ((MeasureTheory.volume.restrict (Set.uIoc e f)).prod
        ((MeasureTheory.volume.restrict (Set.uIoc a b)).prod
          (MeasureTheory.volume.restrict (Set.uIoc c d)))) := by
  have h : ((MeasureTheory.volume.restrict (Set.uIoc e f)).prod
        ((MeasureTheory.volume.restrict (Set.uIoc a b)).prod
          (MeasureTheory.volume.restrict (Set.uIoc c d))))
      = MeasureTheory.volume.restrict
          (Set.uIoc e f ×ˢ (Set.uIoc a b ×ˢ Set.uIoc c d)) := by
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.volume_eq_prod]
  rw [h]
  exact (hG.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc))).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

-- Shifted frequency family (for the continuous kernel).
noncomputable def wfreqS (s σ : ℝ) (u : ℕ) : ℝ := σ * ((u : ℝ) + 1 / 2 + s)

lemma wfreqS_sub (s σ : ℝ) (u v : ℕ) : wfreqS s σ u - wfreqS s σ v = wfreq σ u - wfreq σ v := by
  simp only [wfreqS, wfreq]
  ring

lemma wfreqS_int (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (s : ℝ) (u v : ℕ) :
    ∃ n : ℤ, wfreqS s σ u - wfreqS s σ v = (n : ℝ) := by
  rw [wfreqS_sub]
  exact wfreq_int σ hσ u v

lemma wfreqS_inj (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (s : ℝ) {u v : ℕ}
    (h : wfreqS s σ u = wfreqS s σ v) : u = v := by
  have h2 : wfreq σ u = wfreq σ v := by
    have e1 : wfreqS s σ u - wfreqS s σ v = 0 := by rw [h]; ring
    rw [wfreqS_sub] at e1
    exact sub_eq_zero.mp e1
  exact wfreq_inj σ hσ h2

lemma winter_wexp_pair {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun w : ℝ × ℝ => wexp (G w.1) w.2) := by
  show Continuous (fun w : ℝ × ℝ =>
    Complex.exp (2 * Real.pi * Complex.I * (((G w.1 * w.2 : ℝ) : ℂ))))
  fun_prop

-- Cell integrals with shifted frequency.
noncomputable def wpGS (W : ℝ) (m : ℕ) (s σ : ℝ) (i u : ℕ) : ℂ :=
  ∫ x in wcellL W m i..wcellL W m (i + 1), wexp (wfreqS s σ u) x

lemma wwpGS_cont {W : ℝ} {m : ℕ} (hW0 : 0 < W) (hm : 0 < m) (σ : ℝ) (i u : ℕ) :
    Continuous (fun s : ℝ => wpGS W m s σ i u) := by
  show Continuous (fun s : ℝ => ∫ x in wcellL W m i..wcellL W m (i + 1),
      wexp (σ * ((u : ℝ) + 1 / 2 + s)) x)
  exact winter_param_cont_int
    (F := fun s x => wexp (σ * ((u : ℝ) + 1 / 2 + s)) x)
    (winter_wexp_pair (G := fun s : ℝ => σ * ((u : ℝ) + 1 / 2 + s)) (by
      show Continuous (fun s : ℝ => σ * ((u : ℝ) + 1 / 2 + s))
      fun_prop))
    (wcellL W m i) (wcellL W m (i + 1)) (wcell_ge hW0 m hm i)

-- Cell integral as a function of a continuous frequency parameter.
noncomputable def pI (W : ℝ) (m : ℕ) (σ : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ∫ x in wcellL W m i..wcellL W m (i + 1), wexp (σ * t) x

lemma wpI_cont {W : ℝ} {m : ℕ} (hW0 : 0 < W) (hm : 0 < m) (σ : ℝ) (i : ℕ) :
    Continuous (pI W m σ i) := by
  show Continuous (fun t : ℝ => ∫ x in wcellL W m i..wcellL W m (i + 1),
      wexp (σ * t) x)
  exact winter_param_cont_int
    (F := fun t x => wexp (σ * t) x)
    (winter_wexp_pair (G := fun t : ℝ => σ * t) (by
      show Continuous (fun t : ℝ => σ * t)
      fun_prop))
    (wcellL W m i) (wcellL W m (i + 1)) (wcell_ge hW0 m hm i)

lemma wpGS_eq_pI (W : ℝ) (m : ℕ) (s σ : ℝ) (i u : ℕ) :
    wpGS W m s σ i u = pI W m σ i ((u : ℝ) + 1 / 2 + s) := rfl

-- Splitting the interval 0..R into unit cells.
lemma winter_split {f : ℝ → ℂ} (hf : Continuous f) (R : ℕ) :
    (∫ t in (0 : ℝ)..(R : ℝ), f t) = (∑ u ∈ Finset.range R, ∫ t in (u : ℝ)..((u : ℝ) + 1), f t) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h2 : (∫ t in (0 : ℝ)..((R : ℝ) + 1), f t)
        = (∫ t in (0 : ℝ)..(R : ℝ), f t) + (∫ t in (R : ℝ)..((R : ℝ) + 1), f t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
    rw [Finset.sum_range_succ, Nat.cast_add_one, h2, ih]

-- Change of variables on a unit cell: t = u + 1/2 + s.
lemma winter_cell {f : ℝ → ℂ} (u : ℕ) :
    (∫ t in (u : ℝ)..((u : ℝ) + 1), f t) = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), f ((u : ℝ) + 1 / 2 + s)) := by
  have h1 : (∫ s in (-(1 / 2 : ℝ))..(1 / 2), f ((u : ℝ) + 1 / 2 + s))
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), f (s + ((u : ℝ) + 1 / 2))) :=
    intervalIntegral.integral_congr (fun s _ => by rw [add_comm])
  rw [h1, intervalIntegral.integral_comp_add_right f ((u : ℝ) + 1 / 2)]
  have e1 : (-(1 / 2 : ℝ)) + ((u : ℝ) + 1 / 2) = (u : ℝ) := by ring
  have e2 : (1 / 2 : ℝ) + ((u : ℝ) + 1 / 2) = (u : ℝ) + 1 := by ring
  rw [e1, e2]

-- Moving a finite sum through an interval integral.
lemma winter_sum_int {R : ℕ} {g : ℕ → ℝ → ℂ}
    (hg : ∀ u : ℕ, u ∈ Finset.range R → Continuous (g u)) :
    (∑ u ∈ Finset.range R, ∫ s in (-(1 / 2 : ℝ))..(1 / 2), g u s)
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ u ∈ Finset.range R, g u s) := by
  refine (intervalIntegral.integral_finsetSum (s := Finset.range R)
      (fun (u : ℕ) (hu : u ∈ Finset.range R) =>
        ((hg u hu).intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2)))).symm

lemma winter_int_uIoc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) (hab : a ≤ b) : (∫ x in a..b, f x) = (∫ x in Set.uIoc a b, f x) := by
  rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]

-- Kernel term for the continuous kernel.
noncomputable def wG (σ : ℝ) (x y t : ℝ) : ℂ := wexp (σ * t) x * star (wexp (σ * t) y)

lemma winter_Dc_rep (R : ℕ) (σ x y : ℝ) :
    (∫ t in (0 : ℝ)..(R : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ)))
      = (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t) := by
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  show Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ))
    = wexp (σ * t) x * star (wexp (σ * t) y)
  rw [wexp_split]
  simp only [wexp]
  congr 1
  push_cast
  ring

lemma winter_wG_uncurry (σ : ℝ) :
    Continuous (Function.uncurry (fun (t : ℝ) (w : ℝ × ℝ) => wG σ w.1 w.2 t)) := by
  show Continuous (fun q : ℝ × (ℝ × ℝ) => wG σ q.2.1 q.2.2 q.1)
  show Continuous (fun q : ℝ × (ℝ × ℝ) => wexp (σ * q.1) q.2.1 * star (wexp (σ * q.1) q.2.2))
  have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) => wexp (σ * q.1) q.2.1) := by
    show Continuous (fun q : ℝ × (ℝ × ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * (((σ * q.1) * q.2.1 : ℝ) : ℂ)))
    fun_prop
  have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => wexp (σ * q.1) q.2.2) := by
    show Continuous (fun q : ℝ × (ℝ × ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * (((σ * q.1) * q.2.2 : ℝ) : ℂ)))
    fun_prop
  exact h1.mul h2.star

lemma winter_wG_prod2 (σ t : ℝ) :
    Continuous (fun w : ℝ × ℝ => wG σ w.1 w.2 t) := by
  show Continuous (fun w : ℝ × ℝ => wexp (σ * t) w.1 * star (wexp (σ * t) w.2))
  have h1 : Continuous (fun w : ℝ × ℝ => wexp (σ * t) w.1) := by
    show Continuous (fun w : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((((σ * t) * w.1 : ℝ) : ℂ))))
    fun_prop
  have h2 : Continuous (fun w : ℝ × ℝ => wexp (σ * t) w.2) := by
    show Continuous (fun w : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((((σ * t) * w.2 : ℝ) : ℂ))))
    fun_prop
  exact h1.mul h2.star

lemma winter_wG_uncurry2 (σ : ℝ) :
    Continuous (Function.uncurry (fun (w : ℝ × ℝ) (t : ℝ) => wG σ w.1 w.2 t)) := by
  show Continuous (fun q : (ℝ × ℝ) × ℝ => wG σ q.1.1 q.1.2 q.2)
  show Continuous (fun q : (ℝ × ℝ) × ℝ =>
    wexp (σ * q.2) q.1.1 * star (wexp (σ * q.2) q.1.2))
  have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ => wexp (σ * q.2) q.1.1) := by
    show Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((((σ * q.2) * q.1.1 : ℝ) : ℂ))))
    fun_prop
  have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ => wexp (σ * q.2) q.1.2) := by
    show Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((((σ * q.2) * q.1.2 : ℝ) : ℂ))))
    fun_prop
  exact h1.mul h2.star

-- Entry identity for the continuous kernel: the (x,y) double cell integral
-- equals an s-average of shifted-frequency cell products.
lemma wA_entry {W : ℝ} {m R : ℕ} (hW0 : 0 < W) (hm : 0 < m) (σ : ℝ) (i j : ℕ) :
    (∫ x in wcellL W m i..wcellL W m (i + 1),
      ∫ y in wcellL W m j..wcellL W m (j + 1),
        (∫ t in (0 : ℝ)..(R : ℝ),
          Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ))))
    = (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u ∈ Finset.range R, wpGS W m s σ i u * star (wpGS W m s σ j u)) := by
  have hab : wcellL W m i ≤ wcellL W m (i + 1) := wcell_ge hW0 m hm i
  have hcd : wcellL W m j ≤ wcellL W m (j + 1) := wcell_ge hW0 m hm j
  have hμ : ((MeasureTheory.volume.restrict (Set.uIoc (wcellL W m i) (wcellL W m (i + 1)))).prod
        (MeasureTheory.volume.restrict (Set.uIoc (wcellL W m j) (wcellL W m (j + 1)))))
      = MeasureTheory.volume.restrict
          (Set.uIoc (wcellL W m i) (wcellL W m (i + 1))
            ×ˢ Set.uIoc (wcellL W m j) (wcellL W m (j + 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
  set μXY : MeasureTheory.Measure (ℝ × ℝ) :=
    (MeasureTheory.volume.restrict (Set.uIoc (wcellL W m i) (wcellL W m (i + 1)))).prod
      (MeasureTheory.volume.restrict (Set.uIoc (wcellL W m j) (wcellL W m (j + 1))))
  have hker : ∀ x y : ℝ,
      (∫ t in (0 : ℝ)..(R : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ)))
      = (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t) := fun x y => winter_Dc_rep R σ x y
  have hL1 : (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∫ t in (0 : ℝ)..(R : ℝ),
            Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ))))
      = (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t)) :=
    intervalIntegral.integral_congr (fun x _ =>
      intervalIntegral.integral_congr (fun y _ => hker x y))
  have hInt1 : MeasureTheory.Integrable
      (fun w : ℝ × ℝ => ∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) μXY := by
    rw [hμ]
    have hcont : Continuous (fun w : ℝ × ℝ => ∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) :=
      winter_param_cont_int
        (X := ℝ × ℝ) (F := fun (w : ℝ × ℝ) (t : ℝ) => wG σ w.1 w.2 t)
        (winter_wG_uncurry2 σ) 0 R (Nat.cast_nonneg R)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hconv1 : (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1), (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t))
      = (∫ w : ℝ × ℝ, (∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) ∂μXY) := by
    have hin : ∀ x : ℝ, (∫ y in wcellL W m j..wcellL W m (j + 1),
          (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t))
        = (∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)),
          (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t)) :=
      fun x => winter_int_uIoc _ _ _ hcd
    have hstep1 : (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1), (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t))
        = (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)),
            (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t)) :=
      intervalIntegral.integral_congr (fun x _ => hin x)
    have hstep2 : (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)),
            (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t))
        = (∫ x in Set.uIoc (wcellL W m i) (wcellL W m (i + 1)),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)),
            (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t)) :=
      winter_int_uIoc _ _ _ hab
    rw [hstep1, hstep2]
    have h4 := MeasureTheory.integral_prod
      (fun w : ℝ × ℝ => ∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) hInt1
    exact h4.symm
  have hint3 : MeasureTheory.Integrable
      (Function.uncurry (fun (t : ℝ) (w : ℝ × ℝ) => wG σ w.1 w.2 t))
      ((MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) R)).prod μXY) :=
    winter_prod3 (winter_wG_uncurry σ)
      (wcellL W m i) (wcellL W m (i + 1)) (wcellL W m j) (wcellL W m (j + 1)) (0 : ℝ) R
  have hswap : (∫ t in (0 : ℝ)..(R : ℝ), ∫ w : ℝ × ℝ, wG σ w.1 w.2 t ∂μXY)
      = (∫ w : ℝ × ℝ, (∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) ∂μXY) :=
    MeasureTheory.intervalIntegral_integral_swap
      (f := fun (t : ℝ) (w : ℝ × ℝ) => wG σ w.1 w.2 t) hint3
  have hInt2 : ∀ t : ℝ, MeasureTheory.Integrable
      (fun w : ℝ × ℝ => wG σ w.1 w.2 t) μXY := by
    intro t
    rw [hμ]
    exact ((winter_wG_prod2 σ t).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hconv2 : (∫ t in (0 : ℝ)..(R : ℝ),
        ∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
      = (∫ t in (0 : ℝ)..(R : ℝ), ∫ w : ℝ × ℝ, wG σ w.1 w.2 t ∂μXY) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hin : ∀ x : ℝ, (∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
        = (∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)), wG σ x y t) :=
      fun x => winter_int_uIoc _ _ _ hcd
    have hstep1 : (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
        = (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)), wG σ x y t) :=
      intervalIntegral.integral_congr (fun x _ => hin x)
    have hstep2 : (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)), wG σ x y t)
        = (∫ x in Set.uIoc (wcellL W m i) (wcellL W m (i + 1)),
          ∫ y in Set.uIoc (wcellL W m j) (wcellL W m (j + 1)), wG σ x y t) :=
      winter_int_uIoc _ _ _ hab
    rw [hstep1, hstep2]
    exact (MeasureTheory.integral_prod (fun w : ℝ × ℝ => wG σ w.1 w.2 t) (hInt2 t)).symm
  have hfac : ∀ t : ℝ,
      (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
        = pI W m σ i t * star (pI W m σ j t) := by
    intro t
    have hinner : ∀ x : ℝ, (∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
        = wexp (σ * t) x * star (pI W m σ j t) := by
      intro x
      have h1 : (∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
          = (∫ y in wcellL W m j..wcellL W m (j + 1),
            wexp (σ * t) x * star (wexp (σ * t) y)) := rfl
      rw [h1, intervalIntegral.integral_const_mul]
      rw [wint_star (wcellL W m j) (wcellL W m (j + 1)) (σ * t)]
      rfl
    rw [show (∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t)
        = (∫ x in wcellL W m i..wcellL W m (i + 1),
          wexp (σ * t) x * star (pI W m σ j t)) from
      intervalIntegral.integral_congr (fun x _ => hinner x)]
    rw [intervalIntegral.integral_mul_const]
    rfl
  have hq : Continuous (fun t : ℝ => pI W m σ i t * star (pI W m σ j t)) :=
    (wpI_cont hW0 hm σ i).mul (wpI_cont hW0 hm σ j).star
  have hqp : ∀ (u : ℕ) (s : ℝ),
      pI W m σ i ((u : ℝ) + 1 / 2 + s) * star (pI W m σ j ((u : ℝ) + 1 / 2 + s))
        = wpGS W m s σ i u * star (wpGS W m s σ j u) := fun u s => rfl
  have hvar : (∑ u ∈ Finset.range R, ∫ t in (u : ℝ)..((u : ℝ) + 1),
        (fun t : ℝ => pI W m σ i t * star (pI W m σ j t)) t)
      = (∑ u ∈ Finset.range R, ∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        pI W m σ i ((u : ℝ) + 1 / 2 + s) * star (pI W m σ j ((u : ℝ) + 1 / 2 + s))) :=
    Finset.sum_congr rfl (fun u _ => winter_cell u)
  have hsum : (∑ u ∈ Finset.range R, ∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        pI W m σ i ((u : ℝ) + 1 / 2 + s) * star (pI W m σ j ((u : ℝ) + 1 / 2 + s)))
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u ∈ Finset.range R, wpGS W m s σ i u * star (wpGS W m s σ j u)) := by
    rw [winter_sum_int (g := fun u : ℕ => fun s : ℝ =>
        pI W m σ i ((u : ℝ) + 1 / 2 + s) * star (pI W m σ j ((u : ℝ) + 1 / 2 + s)))
      (fun u _ => hq.comp (by
        show Continuous (fun s : ℝ => (u : ℝ) + 1 / 2 + s)
        fun_prop))]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    refine Finset.sum_congr rfl (fun u _ => (hqp u s).symm)
  have hfin : (∫ t in (0 : ℝ)..(R : ℝ), pI W m σ i t * star (pI W m σ j t))
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u ∈ Finset.range R, wpGS W m s σ i u * star (wpGS W m s σ j u)) := by
    rw [winter_split hq R, hvar, hsum]
  calc (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∫ t in (0 : ℝ)..(R : ℝ),
            Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ))))
      = (∫ x in wcellL W m i..wcellL W m (i + 1),
        ∫ y in wcellL W m j..wcellL W m (j + 1),
          (∫ t in (0 : ℝ)..(R : ℝ), wG σ x y t)) := hL1
  _ = (∫ w : ℝ × ℝ, (∫ t in (0 : ℝ)..(R : ℝ), wG σ w.1 w.2 t) ∂μXY) := hconv1
  _ = (∫ t in (0 : ℝ)..(R : ℝ), ∫ w : ℝ × ℝ, wG σ w.1 w.2 t ∂μXY) := hswap.symm
  _ = (∫ t in (0 : ℝ)..(R : ℝ),
        ∫ x in wcellL W m i..wcellL W m (i + 1),
          ∫ y in wcellL W m j..wcellL W m (j + 1), wG σ x y t) := hconv2.symm
  _ = (∫ t in (0 : ℝ)..(R : ℝ), pI W m σ i t * star (pI W m σ j t)) :=
      intervalIntegral.integral_congr (fun t _ => hfac t)
  _ = (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        ∑ u ∈ Finset.range R, wpGS W m s σ i u * star (wpGS W m s σ j u)) := hfin

-- Matrix of shifted-frequency cell products at shift s.
noncomputable def MsM (W : ℝ) (m R : ℕ) (s σ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ((m / (2 * W) : ℝ) : ℂ) *
    ∑ u ∈ Finset.range R, wpGS W m s σ i.val u * star (wpGS W m s σ j.val u)

lemma wMsM_cont {W : ℝ} {m R : ℕ} (hW0 : 0 < W) (hm : 0 < m) (σ : ℝ) (i j : Fin m) :
    Continuous (fun s : ℝ => MsM W m R s σ i j) := by
  show Continuous (fun s : ℝ => ((m / (2 * W) : ℝ) : ℂ) *
      ∑ u ∈ Finset.range R, wpGS W m s σ i.val u * star (wpGS W m s σ j.val u))
  refine continuous_const.mul ?_
  refine continuous_finsetSum (Finset.range R) (fun u _ => ?_)
  exact (wwpGS_cont hW0 hm σ i.val u).mul (wwpGS_cont hW0 hm σ j.val u).star

lemma wMsM_vec_cont {W : ℝ} {m R : ℕ} (hW0 : 0 < W) (hm : 0 < m) (σ : ℝ)
    (z : Fin m → ℂ) (i : Fin m) :
    Continuous (fun s : ℝ => (MsM W m R s σ *ᵥ z) i) := by
  show Continuous (fun s : ℝ => ∑ j : Fin m, MsM W m R s σ i j * z j)
  refine continuous_finsetSum Finset.univ (fun j _ => ?_)
  exact (wMsM_cont hW0 hm σ i j).mul continuous_const

-- Assembly: an s-average of contractions is a contraction.
lemma wdc_assembly {m R : ℕ} (W : ℝ) (hW0 : 0 < W) (hW1 : W < 1 / 2) (hm : 0 < m)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ i j : Fin m, M i j = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), MsM W m R s σ i j))
    (z : Fin m → ℂ) :
    (star (M *ᵥ z) ⬝ᵥ (M *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  have hvec : ∀ i : Fin m, (M *ᵥ z) i
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), (MsM W m R s σ *ᵥ z) i) := by
    intro i
    show (∑ j : Fin m, M i j * z j)
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ j : Fin m, MsM W m R s σ i j * z j)
    have h1 : (∑ j : Fin m, M i j * z j)
        = (∑ j : Fin m, (∫ s in (-(1 / 2 : ℝ))..(1 / 2), MsM W m R s σ i j) * z j) :=
      Finset.sum_congr rfl (fun j _ => by rw [hM i j])
    rw [h1]
    have h2 : (∑ j : Fin m, (∫ s in (-(1 / 2 : ℝ))..(1 / 2), MsM W m R s σ i j) * z j)
        = (∑ j : Fin m, ∫ s in (-(1 / 2 : ℝ))..(1 / 2), MsM W m R s σ i j * z j) :=
      Finset.sum_congr rfl (fun j _ =>
        (intervalIntegral.integral_mul_const (z j) (fun s => MsM W m R s σ i j)).symm)
    rw [h2]
    refine (intervalIntegral.integral_finsetSum (s := Finset.univ) ?_).symm
    intro j _
    exact ((wMsM_cont hW0 hm σ i j).mul continuous_const).intervalIntegrable _ _
  have hcs : (∑ i : Fin m, ‖∫ s in (-(1 / 2 : ℝ))..(1 / 2), (MsM W m R s σ *ᵥ z) i‖ ^ 2)
      ≤ (∑ i : Fin m, (1 : ℝ) * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := wcell_cs (-(1 / 2 : ℝ)) (1 / 2) (by norm_num)
      (fun s => (MsM W m R s σ *ᵥ z) i) (wMsM_vec_cont hW0 hm σ z i)
    have h1 : ((1 / 2 : ℝ) - (-(1 / 2))) = 1 := by norm_num
    rw [h1] at h
    exact h
  have hsplit : (∑ i : Fin m, (1 : ℝ) * ∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2)
      = (∑ i : Fin m, ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) :=
    Finset.sum_congr rfl (fun i _ => one_mul _)
  have h4 : (∑ i : Fin m, ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2)
      = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) :=
    (intervalIntegral.integral_finsetSum (s := Finset.univ) (fun (i : Fin m) _ =>
      (((wMsM_vec_cont hW0 hm σ z i).norm.pow 2).intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2)))).symm
  have hpt : ∀ s : ℝ, (∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) ≤ (star z ⬝ᵥ z).re := by
    intro s
    rw [← wdot (MsM W m R s σ *ᵥ z)]
    refine wcontract (R := R) (2 * W / m) (m / (2 * W)) ?_ ?_
      (fun (i : Fin m) (u : ℕ) => wpGS W m s σ i.val u) (MsM W m R s σ) ?_ ?_ z
    · have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
      field_simp [hne, hW0.ne']
      try ring
    · positivity
    · intro i j
      rfl
    · intro d
      exact wsynth_gen W hW0 hW1 hm (wfreqS s σ) (wfreqS_int σ hσ s)
        (fun u v h => wfreqS_inj σ hσ s h) d
  have h5 : (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2)
      ≤ (∫ s in (-(1 / 2 : ℝ))..(1 / 2), (star z ⬝ᵥ z).re) := by
    have hsub : (0 : ℝ) ≤ (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        (star z ⬝ᵥ z).re - ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun s _ => sub_nonneg.mpr (hpt s))
    have hI1 : IntervalIntegrable (fun _ : ℝ => (star z ⬝ᵥ z).re)
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) := intervalIntegrable_const
    have hI2 : IntervalIntegrable (fun s : ℝ => ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2)
        MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2) :=
      (continuous_finsetSum Finset.univ
        (fun i _ => (wMsM_vec_cont hW0 hm σ z i).norm.pow 2)).intervalIntegrable _ _
    have hsplit2 : (∫ s in (-(1 / 2 : ℝ))..(1 / 2),
        (star z ⬝ᵥ z).re - ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2)
        = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), (star z ⬝ᵥ z).re)
          - (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) :=
      intervalIntegral.integral_sub hI1 hI2
    rw [hsplit2] at hsub
    linarith
  have h6 : (∫ s in (-(1 / 2 : ℝ))..(1 / 2), (star z ⬝ᵥ z).re) = (star z ⬝ᵥ z).re := by
    rw [intervalIntegral.integral_const]
    have h1 : ((1 / 2 : ℝ) - (-(1 / 2))) = 1 := by norm_num
    rw [h1]
    simp
  calc (star (M *ᵥ z) ⬝ᵥ (M *ᵥ z)).re
      = (∑ i : Fin m, ‖(M *ᵥ z) i‖ ^ 2) := wdot (M *ᵥ z)
  _ = (∑ i : Fin m, ‖∫ s in (-(1 / 2 : ℝ))..(1 / 2), (MsM W m R s σ *ᵥ z) i‖ ^ 2) :=
      Finset.sum_congr rfl (fun i _ => by rw [hvec i])
  _ ≤ (∑ i : Fin m, (1 : ℝ) * ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) := hcs
  _ = (∑ i : Fin m, ∫ s in (-(1 / 2 : ℝ))..(1 / 2), ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) := hsplit
  _ = (∫ s in (-(1 / 2 : ℝ))..(1 / 2), ∑ i : Fin m, ‖(MsM W m R s σ *ᵥ z) i‖ ^ 2) := h4
  _ ≤ (∫ s in (-(1 / 2 : ℝ))..(1 / 2), (star z ⬝ᵥ z).re) := h5
  _ = (star z ⬝ᵥ z).re := h6

theorem main : ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (m R : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let C : (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  let Dd : ℝ → ℂ := fun δ => ∑ u ∈ Finset.range R,
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℝ) + 1 / 2) * δ : ℝ))
  let Dc : ℝ → ℂ := fun δ => ∫ t in (0 : ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((t * δ : ℝ) : ℂ))
  ∀ z : Fin m → ℂ,
    (star (C (fun x y => Dd (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dd (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re ∧
    (star (C (fun x y => Dc (σ * (x - y))) *ᵥ z) ⬝ᵥ (C (fun x y => Dc (σ * (x - y))) *ᵥ z)).re ≤ (star z ⬝ᵥ z).re := by
  intro W hW0 hW1 m R σ hσ C Dd Dc z
  refine ⟨?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      rw [wdot (C (fun x y => Dd (σ * (x - y))) *ᵥ z), wdot z]
      simp
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      refine wcontract (R := R) (2 * W / m) (m / (2 * W)) ?_ ?_
        (fun (i : Fin m) (u : ℕ) => wp W m σ i.val u) (C (fun x y => Dd (σ * (x - y)))) ?_ ?_ z
      · have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        field_simp [hne, hW0.ne']
        try ring
      · positivity
      · intro i j
        have hE : (C (fun x y => Dd (σ * (x - y))) i j)
            = ((m / (2 * W) : ℝ) : ℂ) * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
                ∫ y in wcellL W m j.val..wcellL W m (j.val + 1),
                  ∑ u ∈ Finset.range R,
                    Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) + 1 / 2) * (σ * (x - y)) : ℝ) : ℂ))) := by
          show ((m / (2 * W) : ℝ) : ℂ) * (∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
              ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m),
                Dd (σ * (x - y)))
            = ((m / (2 * W) : ℝ) : ℂ) * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
                ∫ y in wcellL W m j.val..wcellL W m (j.val + 1),
                  ∑ u ∈ Finset.range R,
                    Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) + 1 / 2) * (σ * (x - y)) : ℝ) : ℂ)))
          rw [← wcellL_val W m i.val, ← wcellL_succ_val W m i.val,
            ← wcellL_val W m j.val, ← wcellL_succ_val W m j.val]
          try rfl
        rw [hE, wDd_entry W m σ R i.val j.val]
      · intro d
        exact wsynth_gen W hW0 hW1 hm0 (wfreq σ) (wfreq_int σ hσ)
          (fun u v h => wfreq_inj σ hσ h) d
  · by_cases hm : m = 0
    · subst hm
      rw [wdot (C (fun x y => Dc (σ * (x - y))) *ᵥ z), wdot z]
      simp
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      refine wdc_assembly (R := R) W hW0 hW1 hm0 σ hσ (C (fun x y => Dc (σ * (x - y)))) ?_ z
      intro i j
      have hE : (C (fun x y => Dc (σ * (x - y))) i j)
          = ((m / (2 * W) : ℝ) : ℂ) * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
              ∫ y in wcellL W m j.val..wcellL W m (j.val + 1),
                (∫ t in (0 : ℝ)..(R : ℝ),
                  Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ)))) := by
        show ((m / (2 * W) : ℝ) : ℂ) * (∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
            ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m),
              Dc (σ * (x - y)))
          = ((m / (2 * W) : ℝ) : ℂ) * (∫ x in wcellL W m i.val..wcellL W m (i.val + 1),
              ∫ y in wcellL W m j.val..wcellL W m (j.val + 1),
                (∫ t in (0 : ℝ)..(R : ℝ),
                  Complex.exp (2 * Real.pi * Complex.I * ((t * (σ * (x - y)) : ℝ) : ℂ))))
        rw [← wcellL_val W m i.val, ← wcellL_succ_val W m i.val,
          ← wcellL_val W m j.val, ← wcellL_succ_val W m j.val]
        try rfl
      rw [hE, wA_entry (R := R) hW0 hm0 σ i.val j.val]
      exact (intervalIntegral.integral_const_mul ((m / (2 * W) : ℝ) : ℂ)
        (fun s => ∑ u ∈ Finset.range R, wpGS W m s σ i.val u * star (wpGS W m s σ j.val u))).symm


end SphereLib.Internal.Interval.ExponentialCellContraction.ExponentialCellContractionProof
