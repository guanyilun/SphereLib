import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.Internal.AdditionTheorem.Proof
import SphereLib.Slepian.Internal.CapVariance.Proof
import SphereLib.Slepian.Internal.VarianceAsCrossing.Proof
import SphereLib.Slepian.Internal.KernelMoment.Proof
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SphereOperator.Proof
import SphereLib.Slepian.Internal.CapGram
import SphereLib.Slepian.Internal.TotalVariance
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.BandCoefs
import SphereLib.Slepian.Internal.TotalVariance.CosParseval
import SphereLib.Slepian.Internal.TotalVariance.PolyRecurrence
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues.Parity

/-! The proof of `Slepian.GeneralVariance` (goal GENVAR of the Lean service). -/

namespace SphereLib.Slepian.Internal.GeneralVariance.Proof

noncomputable def myχ (S : Set (ℝ × ℝ)) (θ φ : ℝ) : ℝ :=
  S.indicator (fun _ => (1 : ℝ)) (θ, φ)

noncomputable def myCosDist (θ φ θ' φ' : ℝ) : ℝ :=
  Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')

noncomputable def myK (L : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) *
    (SphereLib.Slepian.legendrePoly l).eval t

noncomputable def myY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def myG (L : ℕ) (S : Set (ℝ × ℝ)) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (myχ S θ φ : ℂ) * myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)

noncomputable def myCrossing (S : Set (ℝ × ℝ)) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
      myχ S θ φ * (1 - myχ S θ' φ') * g (myCosDist θ φ θ' φ') * Real.sin θ * Real.sin θ'

theorem my_uIcc (a b x : ℝ) (hab : a ≤ b) (hx : x ∈ Set.uIcc a b) : x ∈ Set.Icc a b := by
  rw [← Set.uIcc_of_le hab]
  exact hx

theorem my_chi_cap (Θ : ℝ) (θ φ : ℝ) :
    myχ {p : ℝ × ℝ | p.1 ≤ Θ} θ φ = if θ ≤ Θ then (1 : ℝ) else 0 := by
  show (if ((θ, φ) : ℝ × ℝ) ∈ ({p : ℝ × ℝ | p.1 ≤ Θ} : Set (ℝ × ℝ)) then (1 : ℝ) else 0)
      = if θ ≤ Θ then (1 : ℝ) else 0
  by_cases h : θ ≤ Θ
  · have hmem : ((θ, φ) : ℝ × ℝ) ∈ ({p : ℝ × ℝ | p.1 ≤ Θ} : Set (ℝ × ℝ)) := by
      show (θ, φ).1 ≤ Θ
      exact h
    simp [hmem, h]
  · have hmem : ¬ (((θ, φ) : ℝ × ℝ) ∈ ({p : ℝ × ℝ | p.1 ≤ Θ} : Set (ℝ × ℝ))) := by
      intro hh
      exact h hh
    simp [hmem, h]

theorem my_sum_norm (L : ℕ) (θ φ θ' φ' : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi)
    (hθ'0 : 0 ≤ θ') (hθ' : θ' ≤ Real.pi) :
    ‖∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), myY L a θ φ * star (myY L a θ' φ')‖ ^ 2
      = (myK L (myCosDist θ φ θ' φ')) ^ 2 := by
  have h := SphereLib.Slepian.Internal.AdditionTheorem.Proof.main L θ φ θ' φ' hθ0 hθ hθ'0 hθ'
  have hsum : (∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1), myY L a θ φ * star (myY L a θ' φ'))
      = ((myK L (myCosDist θ φ θ' φ') : ℝ) : ℂ) := h
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem my_clip (Θ : ℝ) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ Real.pi) (H : ℝ → ℂ) (hH : Continuous H) :
    ∫ θ in (0 : ℝ)..Real.pi, (if θ ≤ Θ then H θ else 0) = ∫ θ in (0 : ℝ)..Θ, H θ := by
  set F : ℝ → ℂ := fun θ => (if θ ≤ Θ then H θ else 0) with hF
  have hI1 : (∫ θ in (0 : ℝ)..Θ, F θ) = ∫ θ in (0 : ℝ)..Θ, H θ := by
    refine intervalIntegral.integral_congr_Ioo_of_le hΘ0 ?_
    intro θ hθ
    show F θ = H θ
    rw [hF]
    simp [le_of_lt hθ.2]
  have hI2 : (∫ θ in (Θ : ℝ)..Real.pi, F θ) = 0 := by
    refine (intervalIntegral.integral_congr_uIoo ?_).trans intervalIntegral.integral_zero
    intro θ hθ
    have hθ' : θ ∈ Set.Ioo Θ Real.pi := by
      rw [← Set.uIoo_of_le hΘ]
      exact hθ
    show F θ = 0
    rw [hF]
    simp [not_le.mpr hθ'.1]
  have hFc : IntervalIntegrable F MeasureTheory.volume (0 : ℝ) Θ := by
    rw [hF]
    refine (intervalIntegrable_congr_uIoo ?_).mpr (hH.intervalIntegrable 0 Θ)
    intro θ hθ
    have hθ' : θ ∈ Set.Ioo (0 : ℝ) Θ := by
      rw [← Set.uIoo_of_le hΘ0]
      exact hθ
    simp [le_of_lt hθ'.2]
  have hFd : IntervalIntegrable F MeasureTheory.volume (Θ : ℝ) Real.pi := by
    rw [hF]
    refine (intervalIntegrable_congr ?_).mpr IntervalIntegrable.zero
    intro θ hθ
    have hθ' : θ ∈ Set.Ioc Θ Real.pi := by
      rw [← Set.uIoc_of_le hΘ]
      exact hθ
    simp [not_le.mpr hθ'.1]
  calc ∫ θ in (0 : ℝ)..Real.pi, F θ
      = (∫ θ in (0 : ℝ)..Θ, F θ) + ∫ θ in (Θ : ℝ)..Real.pi, F θ :=
        (intervalIntegral.integral_add_adjacent_intervals hFc hFd).symm
    _ = (∫ θ in (0 : ℝ)..Θ, H θ) + 0 := by rw [hI1, hI2]
    _ = ∫ θ in (0 : ℝ)..Θ, H θ := add_zero _

theorem myY_uncurry_cont (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Continuous (fun w : ℝ × ℝ => myY L a w.1 w.2) := by
  simp only [myY]
  refine Continuous.div_const ?_ _
  refine Continuous.mul ?_ ?_
  · exact Complex.continuous_ofReal.comp
      ((SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous _ _).comp
        (Real.continuous_cos.comp continuous_fst))
  · exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))

theorem my_inner_cont (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)) := by
  have hK : Continuous (Function.uncurry
      (fun (θ φ : ℝ) => myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ))) :=
    ((myY_uncurry_cont L a).mul ((continuous_star).comp (myY_uncurry_cont L b))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have heq : (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ))
      = fun θ : ℝ => ∫ φ in Set.Icc 0 (2 * Real.pi),
        myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ) := by
    funext θ
    rw [intervalIntegral.integral_of_le h2pi]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc' (MeasureTheory.measure_singleton (0:ℝ))).symm
  rw [heq]
  exact continuous_parametric_integral_of_continuous hK isCompact_Icc

theorem my_cap_eq (L : ℕ) (Θ : ℝ) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ Real.pi) :
    myG L {p : ℝ × ℝ | p.1 ≤ Θ} = SphereLib.Slepian.Internal.CapVariance.Proof.capvarG Θ L := by
  ext a b
  have hinner : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (myχ {p : ℝ × ℝ | p.1 ≤ Θ} θ φ : ℂ) * myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)
      = (if θ ≤ Θ then
          (∫ φ in (0 : ℝ)..(2 * Real.pi), myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ))
        else 0) := by
    intro θ
    have hmul : ∀ φ : ℝ,
        (myχ {p : ℝ × ℝ | p.1 ≤ Θ} θ φ : ℂ) * myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)
          = ((if θ ≤ Θ then (1 : ℝ) else 0) : ℂ) *
            (myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)) := by
      intro φ
      rw [my_chi_cap Θ θ φ]
      by_cases h : θ ≤ Θ <;> simp [h]
    rw [intervalIntegral.integral_congr (fun φ _ => hmul φ)]
    rw [intervalIntegral.integral_const_mul]
    by_cases h : θ ≤ Θ
    · simp [h, Complex.ofReal_one]
    · simp [h, Complex.ofReal_zero]
  have hclip : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (myχ {p : ℝ × ℝ | p.1 ≤ Θ} θ φ : ℂ) * myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ))
      = ∫ θ in (0 : ℝ)..Θ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ) := by
    rw [intervalIntegral.integral_congr (fun θ _ => hinner θ)]
    exact my_clip Θ hΘ0 hΘ
      (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        myY L a θ φ * star (myY L b θ φ) * (Real.sin θ : ℂ)) (my_inner_cont L a b)
  exact hclip

theorem my_gram_crossing (L : ℕ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (myG L S - myG L S * myG L S).trace.re = myCrossing S (fun t => (myK L t) ^ 2) := by
  have pg := SphereLib.Slepian.Internal.VarianceAsCrossing.Proof.main L S hS
  have pg' : (myG L S - myG L S * myG L S).trace
      = ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            myχ S θ φ * (1 - myχ S θ' φ') *
              ‖∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
                myY L a θ φ * star (myY L a θ' φ')‖ ^ 2 *
              Real.sin θ * Real.sin θ' : ℝ) : ℂ) := pg
  have hre : (myG L S - myG L S * myG L S).trace.re
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            myχ S θ φ * (1 - myχ S θ' φ') *
              ‖∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
                myY L a θ φ * star (myY L a θ' φ')‖ ^ 2 *
              Real.sin θ * Real.sin θ') := by
    rw [pg']
    exact Complex.ofReal_re _
  rw [hre]
  apply intervalIntegral.integral_congr
  intro θ hθ
  apply intervalIntegral.integral_congr
  intro φ hφ
  apply intervalIntegral.integral_congr
  intro θ' hθ'
  apply intervalIntegral.integral_congr
  intro φ' hφ'
  have hθb := my_uIcc 0 Real.pi θ (le_of_lt Real.pi_pos) hθ
  have hθ'b := my_uIcc 0 Real.pi θ' (le_of_lt Real.pi_pos) hθ'
  show myχ S θ φ * (1 - myχ S θ' φ') * ‖∑ a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1),
        myY L a θ φ * star (myY L a θ' φ')‖ ^ 2 * Real.sin θ * Real.sin θ'
      = myχ S θ φ * (1 - myχ S θ' φ') * (myK L (myCosDist θ φ θ' φ')) ^ 2
        * Real.sin θ * Real.sin θ'
  rw [my_sum_norm L θ φ θ' φ' (Set.mem_Icc.mp hθb).1 (Set.mem_Icc.mp hθb).2
    (Set.mem_Icc.mp hθ'b).1 (Set.mem_Icc.mp hθ'b).2]

theorem my_cap_crossing (L : ℕ) (Θ : ℝ) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ Real.pi) :
    myCrossing {p : ℝ × ℝ | p.1 ≤ Θ} (fun t => (myK L t) ^ 2)
      = SphereLib.Slepian.totalVariance Θ L := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ Θ} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  have h1 := my_gram_crossing L {p : ℝ × ℝ | p.1 ≤ Θ} hS
  have h2 : myG L {p : ℝ × ℝ | p.1 ≤ Θ} = SphereLib.Slepian.Internal.CapVariance.Proof.capvarG Θ L :=
    my_cap_eq L Θ hΘ0 hΘ
  have h3 : (myG L {p : ℝ × ℝ | p.1 ≤ Θ} - myG L {p : ℝ × ℝ | p.1 ≤ Θ}
      * myG L {p : ℝ × ℝ | p.1 ≤ Θ}).trace.re = SphereLib.Slepian.totalVariance Θ L := by
    rw [h2]
    exact SphereLib.Slepian.Internal.CapVariance.Proof.capvar_trace Θ L
  exact h1.symm.trans h3

theorem my_cont_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem my_k_cont (L : ℕ) : Continuous (fun t : ℝ => (myK L t) ^ 2) := by
  have h : Continuous (fun t : ℝ => myK L t) := by
    show Continuous (fun t : ℝ => ∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval t)
    exact my_cont_sum (Finset.range (L + 1))
      (fun l t => (2 * (l : ℝ) + 1) / (4 * Real.pi) * (SphereLib.Slepian.legendrePoly l).eval t)
      (fun l _ => continuous_const.mul (Polynomial.continuous (SphereLib.Slepian.legendrePoly l)))
  exact h.pow 2

theorem my_k_nonneg (L : ℕ) (t : ℝ) : 0 ≤ (myK L t) ^ 2 := sq_nonneg _

theorem my_den_nonneg (L : ℕ) : 0 ≤ (L : ℝ) * Real.log (L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp [Real.log_zero]
  · exact mul_nonneg (Nat.cast_nonneg L) (Real.log_nonneg (by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))))

theorem my_log_nonneg (L : ℕ) : 0 ≤ Real.log (L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp [Real.log_zero]
  · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega)))

theorem my_log_inv_tendsto : Filter.Tendsto (fun L : ℕ => (Real.log (L : ℝ))⁻¹)
    Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem my_squeeze (u b : ℕ → ℝ) (hb : ∀ L, |u L| ≤ b L)
    (h : Filter.Tendsto b Filter.atTop (nhds 0)) : Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun L => norm_nonneg _) ?_)
  intro L
  show ‖u L‖ ≤ b L
  rw [Real.norm_eq_abs]
  exact hb L

theorem my_err_tendsto (M : ℝ) (u : ℕ → ℝ)
    (hu : ∀ L, |u L| ≤ |M| * (((L : ℝ) + 1) / (8 * Real.pi ^ 2))) :
    Filter.Tendsto (fun L : ℕ => u L / (L * Real.log L)) Filter.atTop (nhds 0) := by
  refine my_squeeze (fun L => u L / (L * Real.log L))
    (fun L => (|M| * 2 / (8 * Real.pi ^ 2)) * (Real.log (L : ℝ))⁻¹) ?_ ?_
  · intro L
    have hbound := hu L
    rcases le_or_gt L 1 with hsmall | hbig
    · interval_cases L
      · simp [Real.log_zero]
      · simp [Real.log_one]
    · have h2L : (2:ℕ) ≤ L := by omega
      have hn : (0:ℝ) < (L : ℝ) := by exact_mod_cast (by omega : (0:ℕ) < L)
      have hlog : 0 < Real.log (L : ℝ) := by
        refine Real.log_pos ?_
        have : (1:ℝ) < (L : ℝ) := by exact_mod_cast (by omega : (1:ℕ) < L)
        exact this
      have hdenpos : 0 < (L : ℝ) * Real.log (L : ℝ) := mul_pos hn hlog
      have hle : |u L| / ((L : ℝ) * Real.log (L : ℝ))
          ≤ (|M| * (((L : ℝ) + 1) / (8 * Real.pi ^ 2))) / ((L : ℝ) * Real.log (L : ℝ)) :=
        div_le_div_of_nonneg_right hbound (le_of_lt hdenpos)
      have habs : |u L / ((L : ℝ) * Real.log (L : ℝ))|
          = |u L| / ((L : ℝ) * Real.log (L : ℝ)) := by
        rw [abs_div, abs_of_nonneg (my_den_nonneg L)]
      rw [habs]
      refine le_trans hle ?_
      rw [div_le_iff₀ hdenpos]
      rw [mul_assoc, mul_left_comm (Real.log (L : ℝ))⁻¹, inv_mul_cancel₀ hlog.ne', mul_one]
      have hL : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
        have : (1:ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : (1:ℕ) ≤ L)
        linarith
      have hdiv : ((L : ℝ) + 1) / (8 * Real.pi ^ 2) ≤ 2 * (L : ℝ) / (8 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right hL (by positivity)
      have hmul : |M| * (((L : ℝ) + 1) / (8 * Real.pi ^ 2))
          ≤ |M| * (2 * (L : ℝ) / (8 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (abs_nonneg M)
      refine le_trans hmul ?_
      have heq : |M| * (2 * (L : ℝ) / (8 * Real.pi ^ 2))
          = (|M| * 2 / (8 * Real.pi ^ 2)) * (L : ℝ) := by
        field_simp
      rw [heq]
  · have h := my_log_inv_tendsto.const_mul (|M| * 2 / (8 * Real.pi ^ 2))
    have h2 : (|M| * 2 / (8 * Real.pi ^ 2)) * (0:ℝ) = 0 := mul_zero _
    rwa [h2] at h

theorem main : ∀ (Ω : Set (ℝ × ℝ)), MeasurableSet Ω → ∀ (Θ c M : ℝ), 0 < Θ → Θ ≤ Real.pi / 2 →
  let χ : Set (ℝ × ℝ) → ℝ → ℝ → ℝ := fun S θ φ => S.indicator (fun _ => (1 : ℝ)) (θ, φ)
  let cosDist : ℝ → ℝ → ℝ → ℝ → ℝ := fun θ φ θ' φ' =>
    Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ')
  let crossing : Set (ℝ × ℝ) → (ℝ → ℝ) → ℝ := fun S g =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        χ S θ φ * (1 - χ S θ' φ') * g (cosDist θ φ θ' φ') * Real.sin θ * Real.sin θ'
  let cap : Set (ℝ × ℝ) := {p | p.1 ≤ Θ}
  (∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
      |crossing Ω g - c * crossing cap g| ≤ M * ∫ t in (-1 : ℝ)..1, g t * (1 - t)) →
  let V : ℕ → ℝ := fun L =>
    let ι := Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)
    let Y : ι → ℝ → ℝ → ℂ := fun a θ φ =>
      let l : ℕ := a.1
      let m : ℤ := (a.2 : ℤ) - (l : ℤ)
      (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
    let G : Matrix ι ι ℂ := fun a b =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (χ Ω θ φ : ℂ) * Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
    (G - G * G).trace.re
  Filter.Tendsto (fun L : ℕ => V L / (L * Real.log L)) Filter.atTop (nhds (c * Real.sin Θ / Real.pi ^ 2)) := by
  intro Ω hΩ Θ c M hΘpos hΘle
  intro χ cosDist crossing cap hyp V
  have hcross : crossing = myCrossing := rfl
  have hcapdef : cap = {p : ℝ × ℝ | p.1 ≤ Θ} := rfl
  have hV : ∀ L : ℕ, V L = myCrossing Ω (fun t => (myK L t) ^ 2) := by
    intro L
    have h1 : V L = (myG L Ω - myG L Ω * myG L Ω).trace.re := rfl
    rw [h1]
    exact my_gram_crossing L Ω hΩ
  have hbound : ∀ L : ℕ, |V L - c * SphereLib.Slepian.totalVariance Θ L|
      ≤ M * (((L : ℝ) + 1) / (8 * Real.pi ^ 2)) := by
    intro L
    have hg := hyp (fun t => (myK L t) ^ 2) (my_k_cont L) (my_k_nonneg L)
    have hΩg : crossing Ω (fun t => (myK L t) ^ 2) = V L := by
      rw [hcross]
      exact (hV L).symm
    have hcapg : crossing cap (fun t => (myK L t) ^ 2) = SphereLib.Slepian.totalVariance Θ L := by
      rw [hcross, hcapdef]
      exact my_cap_crossing L Θ (le_of_lt hΘpos)
        (le_trans hΘle (div_le_self Real.pi_nonneg (by norm_num)))
    have hMOM : ∫ t in (-1 : ℝ)..1, (fun t => (myK L t) ^ 2) t * (1 - t)
        = ((L : ℝ) + 1) / (8 * Real.pi ^ 2) :=
      SphereLib.Slepian.Internal.KernelMoment.Proof.main L
    rw [hΩg, hcapg, hMOM] at hg
    exact hg
  have htv : Filter.Tendsto
      (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / (L * Real.log L))
      Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2)) :=
    SphereLib.Slepian.totalVarianceLaw Θ hΘpos hΘle
  have herr := my_err_tendsto M (fun L => V L - c * SphereLib.Slepian.totalVariance Θ L)
    (fun L => le_trans (hbound L)
      (mul_le_mul_of_nonneg_right (le_abs_self M) (by
        positivity)))
  have hcmul := htv.const_mul c
  have hsum := herr.add hcmul
  have hpoint : ∀ L : ℕ,
      (V L - c * SphereLib.Slepian.totalVariance Θ L) / (L * Real.log L)
        + c * (SphereLib.Slepian.totalVariance Θ L / (L * Real.log L))
      = V L / (L * Real.log L) := by
    intro L
    rw [← mul_div_assoc, ← add_div, sub_add_cancel]
  have hfinal := Filter.Tendsto.congr hpoint hsum
  have hlim : (0:ℝ) + c * (Real.sin Θ / Real.pi ^ 2) = c * Real.sin Θ / Real.pi ^ 2 := by
    rw [zero_add, ← mul_div_assoc]
  rw [hlim] at hfinal
  exact hfinal


end SphereLib.Slepian.Internal.GeneralVariance.Proof
