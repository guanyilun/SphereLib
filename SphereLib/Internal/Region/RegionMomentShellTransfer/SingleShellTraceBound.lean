import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity
import SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
import SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.Crossing.ShellMomentMassBound
import SphereLib.Internal.Crossing.SubshellMomentMassBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs

/-! leaf SHELLTRANS3_st_decouple_sd1_assemble of blueprint SHELLTRANS3_st_decouple -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound

theorem telesc (f : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Finset.range N, (f a - f (a + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem stM_pos (L : ℕ) : 0 < SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM
  have h : 0 < stB L := lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (le_max_left 1 _)
  positivity

theorem stQ_pos (L : ℕ) : 1 ≤ stQ L := by
  unfold stQ
  have hM : 0 < stM L := stM_pos L
  have h1 : 1 ≤ SphereLib.Slepian.shellCount L := by
    unfold SphereLib.Slepian.shellCount; omega
  have h2 : 1 * stM L ≤ SphereLib.Slepian.shellCount L + stM L - 1 := by omega
  exact (Nat.le_div_iff_mul_le hM).2 h2

theorem h01 (L j : ℕ) : stH L 0 j = 1 := by
  simp [stH]

theorem h02 (L a j : ℕ) (h : stQ L ≤ a) : stH L a j = 0 := by
  have ha : a ≠ 0 := by
    have := stQ_pos L; omega
  simp [stH, ha, h]

theorem h03 (L a j : ℕ) : 0 ≤ stH L a j := by
  unfold stH
  split_ifs
  · norm_num
  · norm_num
  · exact le_max_left _ _

theorem h04 (L a j : ℕ) : stH L a j ≤ 1 := by
  unfold stH
  split_ifs
  · norm_num
  · norm_num
  · exact max_le (by norm_num) (min_le_left 1 _)

theorem h05 (L a j : ℕ) : stH L (a + 1) j ≤ stH L a j := by
  by_cases ha : a = 0
  · subst ha; exact h04 L 1 j
  · by_cases hq : stQ L ≤ a
    · have hq' : stQ L ≤ a + 1 := by omega
      rw [h02 L a j hq, h02 L (a + 1) j hq']
    · by_cases hqa : stQ L ≤ a + 1
      · rw [h02 L (a + 1) j hqa]; exact h03 L a j
      · have e1 : stH L (a + 1) j =
            max 0 (min 1 (((j : ℝ) - (((a + 1) * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L))) := by
          simp [stH, ha, hqa]
        have e2 : stH L a j =
            max 0 (min 1 (((j : ℝ) - ((a * stM L : ℕ) - (stB L : ℝ))) / (2 * stB L))) := by
          simp [stH, ha, hq]
        rw [e1, e2]
        apply max_le_max
        · exact le_rfl
        · apply min_le_min
          · exact le_rfl
          · have hM : (a * stM L : ℕ) ≤ (a + 1) * stM L :=
              Nat.mul_le_mul_right _ (by omega)
            have hM' : ((a * stM L : ℕ) : ℝ) ≤ (((a + 1) * stM L : ℕ) : ℝ) := by exact_mod_cast hM
            have hnum : ((a * stM L : ℕ) - (stB L : ℝ))
                ≤ (((a + 1) * stM L : ℕ) - (stB L : ℝ)) := by
              linarith
            have hden : (0 : ℝ) ≤ 2 * stB L := by positivity
            exact div_le_div_of_nonneg_right (sub_le_sub_left hnum _) hden

theorem h06 (L j : ℕ) :
    ∑ a ∈ Finset.range (stQ L), (stH L a j - stH L (a + 1) j) = 1 := by
  rw [telesc, h01, h02 L (stQ L) j le_rfl]
  ring

theorem shellw_nonneg (L j l : ℕ) : 0 ≤ SphereLib.Slepian.shellWeight L j l := by
  by_cases h : l ≤ L
  · exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l h).2 j |>.1
  · have h' : L < l := by omega
    rw [SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.shellw_zero_of_lt L j l h']

theorem h07 (L a l : ℕ) : 0 ≤ stRamp L a l := by
  unfold stRamp
  apply Finset.sum_nonneg
  intro j hj
  have h1 : 0 ≤ stH L a j - stH L (a + 1) j := by
    have := h05 L a j; linarith
  have h2 : 0 ≤ SphereLib.Slepian.shellWeight L j l := shellw_nonneg L j l
  exact mul_nonneg h1 h2

theorem h08 (L l : ℕ) (hl : l ≤ L) :
    ∑ a ∈ Finset.range (stQ L), stRamp L a l = 1 := by
  unfold stRamp
  rw [Finset.sum_comm]
  have hstep : ∀ y ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ x ∈ Finset.range (stQ L), (stH L x y - stH L (x + 1) y)
          * SphereLib.Slepian.shellWeight L y l
        = SphereLib.Slepian.shellWeight L y l := by
    intro y hy
    rw [← Finset.sum_mul, h06 L y, one_mul]
  rw [Finset.sum_congr rfl hstep]
  exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l hl).1

/-! ### asymptotic toolkit -/

theorem stB_ge_sq (L : ℕ) :
    (Real.logb 2 (Real.log (L:ℝ))) ^ 2 ≤ (stB L : ℝ) := by
  unfold stB
  have h1 : (Real.logb 2 (Real.log (L:ℝ))) ^ 2
      ≤ (⌈(Real.logb 2 (Real.log (L:ℝ))) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : ((⌈(Real.logb 2 (Real.log (L:ℝ))) ^ 2⌉₊ : ℕ) : ℝ)
      ≤ ((max 1 ⌈(Real.logb 2 (Real.log (L:ℝ))) ^ 2⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.2 (le_max_right _ _)
  exact le_trans h1 h3

theorem stB_le_sq (L : ℕ) :
    (stB L : ℝ) ≤ 1 + (Real.logb 2 (Real.log (L:ℝ))) ^ 2 := by
  unfold stB
  set x : ℝ := (Real.logb 2 (Real.log (L:ℝ))) ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg _
  have h1n : ⌈x⌉₊ ≤ Nat.floor x + 1 := Nat.ceil_le.2 (by
    push_cast
    have := Nat.lt_floor_add_one x; linarith)
  have h1 : (⌈x⌉₊ : ℝ) ≤ (Nat.floor x : ℝ) + 1 := by exact_mod_cast h1n
  have h3 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  by_cases h : 1 ≤ ⌈x⌉₊
  · have hmax : max 1 ⌈x⌉₊ = ⌈x⌉₊ := Nat.max_eq_right h
    rw [hmax]; push_cast; linarith
  · have hmax : max 1 ⌈x⌉₊ = 1 := Nat.max_eq_left (by omega)
    rw [hmax]; push_cast; linarith

theorem two_pow_logb_log (L : ℕ) (h : 2 ≤ L) :
    (2:ℝ) ^ (Real.logb 2 (Real.log (L:ℝ))) = Real.log (L:ℝ) :=
  Real.rpow_logb (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≠ 1)
    (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast h)))

theorem tendsto_pow_div_exp_two (k : ℕ) :
    Filter.Tendsto (fun u : ℝ => u ^ k / Real.exp (u * Real.log 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun v : ℝ => v ^ k / Real.exp v) Filter.atTop (nhds 0) := by
    have h := Polynomial.tendsto_div_exp_atTop (Polynomial.X ^ k : Polynomial ℝ)
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using h
  have h2 : Filter.Tendsto (fun u : ℝ => u * Real.log 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const' (Real.log_pos (by norm_num)) Filter.tendsto_id
  have h3 : Filter.Tendsto
      (fun u : ℝ => (u * Real.log 2) ^ k / Real.exp (u * Real.log 2)) Filter.atTop (nhds 0) :=
    h1.comp h2
  have h4 : Filter.Tendsto
      (fun u : ℝ => ((Real.log 2)⁻¹ ^ k) * ((u * Real.log 2) ^ k / Real.exp (u * Real.log 2)))
      Filter.atTop (nhds 0) := by
    simpa using h3.const_mul ((Real.log 2)⁻¹ ^ k)
  have h5 : (fun u : ℝ => ((Real.log 2)⁻¹ ^ k) * ((u * Real.log 2) ^ k / Real.exp (u * Real.log 2)))
      = fun u : ℝ => u ^ k / Real.exp (u * Real.log 2) := by
    funext u
    have hpow : (u * Real.log 2) ^ k = u ^ k * Real.log 2 ^ k := by ring
    have h2p : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hscal : ((Real.log 2)⁻¹ ^ k) * ((u * Real.log 2) ^ k) = u ^ k := by
      have e2 : ((Real.log 2)⁻¹ ^ k) * (Real.log 2 ^ k) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h2p, one_pow]
      calc ((Real.log 2)⁻¹ ^ k) * ((u * Real.log 2) ^ k)
          = ((Real.log 2)⁻¹ ^ k) * (u ^ k * Real.log 2 ^ k) := by rw [hpow]
        _ = (((Real.log 2)⁻¹ ^ k) * (Real.log 2 ^ k)) * u ^ k := by ring
        _ = 1 * u ^ k := by rw [e2]
        _ = u ^ k := by ring
    rw [mul_div_assoc', hscal]
  rw [h5] at h4
  exact h4

theorem poly_le_two_pow (k : ℕ) : ∃ U : ℝ, ∀ u : ℝ, U ≤ u → (1 + u) ^ k ≤ (2:ℝ) ^ u := by
  have ht := tendsto_pow_div_exp_two k
  have hpos : 0 < ((2:ℝ) ^ k)⁻¹ := by positivity
  have hev : ∀ᶠ u in Filter.atTop, u ^ k / Real.exp (u * Real.log 2) < ((2:ℝ) ^ k)⁻¹ :=
    ht.eventually (Iio_mem_nhds hpos)
  obtain ⟨U0, hU0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max 1 U0, ?_⟩
  intro u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : U0 ≤ u := le_trans (le_max_right _ _) hu
  have hlt : u ^ k / Real.exp (u * Real.log 2) < ((2:ℝ) ^ k)⁻¹ := hU0 u hu0
  have hexp : 0 < Real.exp (u * Real.log 2) := Real.exp_pos _
  have huk : u ^ k < ((2:ℝ) ^ k)⁻¹ * Real.exp (u * Real.log 2) := (div_lt_iff₀ hexp).1 hlt
  have h1u : (1 + u) ^ k ≤ (2 * u) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2u : (2 * u) ^ k = (2:ℝ) ^ k * u ^ k := by ring
  have hb : (2:ℝ) ^ u = Real.exp (u * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]; ring_nf
  rw [hb]
  calc (1 + u) ^ k ≤ (2 * u) ^ k := h1u
    _ = (2:ℝ) ^ k * u ^ k := h2u
    _ ≤ (2:ℝ) ^ k * (((2:ℝ) ^ k)⁻¹ * Real.exp (u * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (le_of_lt huk) (by positivity)
    _ = Real.exp (u * Real.log 2) := by field_simp

theorem squeeze_ev {u b : ℕ → ℝ} (hu : ∀ᶠ L in Filter.atTop, |u L| ≤ b L)
    (h : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hu
  set b' : ℕ → ℝ := fun L => if L0 ≤ L then b L else |u L|
  have hall : ∀ L, |u L| ≤ b' L := by
    intro L
    by_cases hL : L0 ≤ L
    · have : b' L = b L := ite_eq_left hL
      rw [this]; exact hL0 L hL
    · have : b' L = |u L| := ite_eq_right hL
      rw [this]
  have hb' : Filter.Tendsto b' Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ L in Filter.atTop, b L = b' L := by
      filter_upwards [Filter.eventually_ge_atTop L0] with L hL
      simp [b', hL]
    exact Filter.Tendsto.congr' hev h
  exact SphereLib.Slepian.Internal.GeneralVariance.Proof.my_squeeze u b' hall hb'

theorem tendsto_log_log_inv :
    Filter.Tendsto (fun L : ℕ => (Real.log (Real.log (L:ℝ)))⁻¹) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x)⁻¹) Filter.atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h2 : Filter.Tendsto (fun L : ℕ => Real.log (L:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp h2

theorem logb_two_nonneg (L : ℕ) (h : 3 ≤ L) : 0 ≤ Real.logb 2 (Real.log (L:ℝ)) := by
  have h1 : 1 ≤ Real.log (L:ℝ) := by
    have h2 : Real.exp 1 ≤ (L:ℝ) := by
      have h3 : Real.exp 1 ≤ (3:ℝ) := by
        have := Real.exp_one_lt_d9; linarith
      exact le_trans h3 (by exact_mod_cast h)
    exact (Real.le_log_iff_exp_le (hy := by exact_mod_cast (by omega : (0:ℕ) < L))).2 h2
  exact Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1

theorem logb_two_le_sqrt_stB (L : ℕ) (h : 3 ≤ L) :
    Real.logb 2 (Real.log (L:ℝ)) ≤ Real.sqrt (stB L) := by
  have hu : 0 ≤ Real.logb 2 (Real.log (L:ℝ)) := logb_two_nonneg L h
  have hsq : (Real.logb 2 (Real.log (L:ℝ))) ^ 2 ≤ (stB L : ℝ) := stB_ge_sq L
  exact (Real.le_sqrt hu (by positivity)).2 hsq

theorem stB_pow_le_log (m : ℕ) :
    ∀ᶠ (L : ℕ) in Filter.atTop, (stB L : ℝ) ^ m ≤ Real.log (L:ℝ) := by
  obtain ⟨U, hU⟩ := poly_le_two_pow (2 * m)
  refine Filter.eventually_atTop.2
    ⟨max 3 (⌈Real.exp ((2:ℝ) ^ U)⌉₊ + 1), ?_⟩
  intro L hL
  have h3L : 3 ≤ L := le_trans (le_max_left 3 _) hL
  have hLb : 2 ≤ L := by omega
  have hceil : (⌈Real.exp ((2:ℝ) ^ U)⌉₊ + 1 : ℕ) ≤ L := le_trans (le_max_right 3 _) hL
  have hexp : Real.exp ((2:ℝ) ^ U) < (L:ℝ) := by
    have h1 : Real.exp ((2:ℝ) ^ U) ≤ (⌈Real.exp ((2:ℝ) ^ U)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp ((2:ℝ) ^ U)⌉₊ + 1 : ℕ) : ℝ) = (⌈Real.exp ((2:ℝ) ^ U)⌉₊ : ℝ) + 1 :=
      Nat.cast_add_one _
    have h3 : ((⌈Real.exp ((2:ℝ) ^ U)⌉₊ + 1 : ℕ) : ℝ) ≤ (L:ℝ) := by exact_mod_cast hceil
    have h4 : (⌈Real.exp ((2:ℝ) ^ U)⌉₊ : ℝ) < (⌈Real.exp ((2:ℝ) ^ U)⌉₊ : ℝ) + 1 := by linarith
    linarith
  have hlt : (2:ℝ) ^ U < Real.log (L:ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : (0:ℕ) < L))).2 hexp
  have hUle : U ≤ Real.logb 2 (Real.log (L:ℝ)) := by
    by_contra hc
    have hgt : Real.logb 2 (Real.log (L:ℝ)) < U := lt_of_not_ge hc
    have hpos : 0 < Real.log (L:ℝ) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hLb))
    have hle : Real.log (L:ℝ) ≤ (2:ℝ) ^ U :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).1 (le_of_lt hgt)
    linarith
  have hbl : (stB L : ℝ) ≤ 1 + (Real.logb 2 (Real.log (L:ℝ))) ^ 2 := stB_le_sq L
  have hu : 0 ≤ Real.logb 2 (Real.log (L:ℝ)) := logb_two_nonneg L h3L
  have hbig : 1 + (Real.logb 2 (Real.log (L:ℝ))) ^ 2
      ≤ (1 + Real.logb 2 (Real.log (L:ℝ))) ^ 2 := by nlinarith
  have hle2 : (stB L : ℝ) ^ m ≤ ((1 + Real.logb 2 (Real.log (L:ℝ))) ^ 2) ^ m :=
    pow_le_pow_left₀ (by positivity) (le_trans hbl hbig) m
  have hconv : ((1 + Real.logb 2 (Real.log (L:ℝ))) ^ 2) ^ m
      = (1 + Real.logb 2 (Real.log (L:ℝ))) ^ (2 * m) := (pow_mul _ 2 m).symm
  have hpow : (1 + Real.logb 2 (Real.log (L:ℝ))) ^ (2 * m)
      ≤ (2:ℝ) ^ (Real.logb 2 (Real.log (L:ℝ))) := hU _ hUle
  have h2u : (2:ℝ) ^ (Real.logb 2 (Real.log (L:ℝ))) = Real.log (L:ℝ) :=
    two_pow_logb_log L hLb
  rw [← h2u]
  exact le_trans (le_trans hle2 (le_of_eq hconv)) hpow

theorem log_pow_le_two_pow_stB (k : ℕ) :
    ∀ᶠ (L : ℕ) in Filter.atTop, (Real.log (L:ℝ)) ^ (k + 1) ≤ (2:ℝ) ^ (stB L) := by
  have hu0 : ∀ L : ℕ, 3 ≤ L → 0 ≤ Real.logb 2 (Real.log (L:ℝ)) := logb_two_nonneg
  refine Filter.eventually_atTop.2
    ⟨max 3 (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ + 1), ?_⟩
  intro L hL
  have h3L : 3 ≤ L := le_trans (le_max_left 3 _) hL
  have hLb : 2 ≤ L := by omega
  have hceil : (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ + 1 : ℕ) ≤ L :=
    le_trans (le_max_right 3 _) hL
  have hexp : Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ)) < (L:ℝ) := by
    have h1 : Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))
        ≤ (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ((⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℝ)
        = (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ : ℝ) + 1 := Nat.cast_add_one _
    have h3 : ((⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ (L:ℝ) :=
      by exact_mod_cast hceil
    have h4 : (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ : ℝ)
        < (⌈Real.exp ((2:ℝ) ^ ((k + 1 : ℕ) : ℝ))⌉₊ : ℝ) + 1 := by linarith
    linarith
  have hlt : (2:ℝ) ^ ((k + 1 : ℕ) : ℝ) < Real.log (L:ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : (0:ℕ) < L))).2 hexp
  have hcast : ((k + 1 : ℕ) : ℝ) = (k:ℝ) + 1 := Nat.cast_add_one k
  have huk : ((k : ℝ) + 1) ≤ Real.logb 2 (Real.log (L:ℝ)) := by
    rw [hcast] at hlt
    by_contra hc
    have hgt : Real.logb 2 (Real.log (L:ℝ)) < (k:ℝ) + 1 := lt_of_not_ge hc
    have hpos : 0 < Real.log (L:ℝ) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hLb))
    have hle : Real.log (L:ℝ) ≤ (2:ℝ) ^ ((k:ℝ) + 1) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).1 (le_of_lt hgt)
    linarith
  have hu : 0 ≤ Real.logb 2 (Real.log (L:ℝ)) := hu0 L h3L
  have h2u : (2:ℝ) ^ (Real.logb 2 (Real.log (L:ℝ))) = Real.log (L:ℝ) :=
    two_pow_logb_log L hLb
  set u : ℝ := Real.logb 2 (Real.log (L:ℝ)) with hudef
  have e1 : (Real.log (L:ℝ)) ^ (k + 1) = ((2:ℝ) ^ u) ^ (k + 1) := by rw [← h2u]
  have e2 : ((2:ℝ) ^ u) ^ (k + 1) = (((2:ℝ) ^ u) ^ ((k + 1 : ℕ) : ℝ)) :=
    (Real.rpow_natCast ((2:ℝ) ^ u) (k + 1)).symm
  have e3 : (((2:ℝ) ^ u) ^ ((k + 1 : ℕ) : ℝ)) = (2:ℝ) ^ (u * ((k + 1 : ℕ) : ℝ)) :=
    (Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)) u ((k + 1 : ℕ) : ℝ)).symm
  have hstep2 : u * ((k + 1 : ℕ) : ℝ) ≤ u * u := by
    have h1 : ((k + 1 : ℕ) : ℝ) = (k:ℝ) + 1 := Nat.cast_add_one k
    rw [h1]; exact mul_le_mul_of_nonneg_left huk hu
  have hstep3 : (Real.log (L:ℝ)) ^ (k + 1) ≤ (2:ℝ) ^ (u * u) := by
    rw [e1, e2, e3]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hstep2
  have hstep5 : u * u ≤ (stB L : ℝ) := by
    rw [← pow_two]
    rw [hudef]
    exact stB_ge_sq L
  have hfinal : (2:ℝ) ^ (u * u) ≤ (2:ℝ) ^ (stB L) := by
    rw [← Real.rpow_natCast (2:ℝ) (stB L)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hstep5
  exact le_trans hstep3 hfinal

theorem log_pow_mul_inv_two_pow_stB (k : ℕ) :
    ∀ᶠ (L : ℕ) in Filter.atTop,
      (Real.log (L : ℝ)) ^ k * ((2:ℝ) ^ (stB L))⁻¹ ≤ (Real.log (L : ℝ))⁻¹ := by
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (log_pow_le_two_pow_stB k)
  refine Filter.eventually_atTop.2 ⟨max N1 3, ?_⟩
  intro L hL
  have h3L : 3 ≤ L := le_trans (le_max_right _ _) hL
  have h1 : (Real.log (L:ℝ)) ^ (k + 1) ≤ (2:ℝ) ^ (stB L) :=
    hN1 L (le_trans (le_max_left _ _) hL)
  have hlog : 0 < Real.log (L:ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
  have hinv : ((2:ℝ) ^ (stB L))⁻¹ ≤ ((Real.log (L:ℝ)) ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hlog (k + 1)) h1
  have hx : (Real.log (L:ℝ)) ^ k ≠ 0 := pow_ne_zero k hlog.ne'
  have h3 : (Real.log (L:ℝ)) ^ k * ((2:ℝ) ^ (stB L))⁻¹
      ≤ (Real.log (L:ℝ)) ^ k * ((Real.log (L:ℝ)) ^ (k + 1))⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (pow_nonneg hlog.le k)
  refine le_trans h3 ?_
  have key : (Real.log (L:ℝ)) ^ k * ((Real.log (L:ℝ)) ^ (k + 1))⁻¹ = (Real.log (L:ℝ))⁻¹ := by
    rw [pow_succ]; field_simp [hx, hlog.ne']; try ring
  exact le_of_eq key

theorem one_le_log_of_three_le (L : ℕ) (h : 3 ≤ L) : 1 ≤ Real.log (L:ℝ) := by
  have h2 : Real.exp 1 ≤ (L:ℝ) := by
    have h3 : Real.exp 1 ≤ (3:ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    exact le_trans h3 (by exact_mod_cast h)
  exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : (0:ℕ) < L))).2 h2

theorem budget_tendsto (k m : ℕ) :
    Filter.Tendsto (fun L : ℕ => (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m
        * ((2:ℝ) ^ (stB L))⁻¹ / Real.log (L:ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (stB_pow_le_log m)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (log_pow_mul_inv_two_pow_stB (k + 1))
  have hkey : ∀ᶠ (L : ℕ) in Filter.atTop,
      (0:ℝ) ≤ (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m * ((2:ℝ) ^ (stB L))⁻¹ / Real.log (L:ℝ) ∧
      (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m * ((2:ℝ) ^ (stB L))⁻¹ / Real.log (L:ℝ)
        ≤ (Real.log (L:ℝ))⁻¹ := by
    refine Filter.eventually_atTop.2 ⟨max 3 (max N1 N2), ?_⟩
    intro L hL
    have h3L : 3 ≤ L := le_trans (le_max_left 3 _) hL
    have hmid : max N1 N2 ≤ L := le_trans (le_max_right 3 _) hL
    have hN1L : N1 ≤ L := le_trans (le_max_left N1 N2) hmid
    have hN2L : N2 ≤ L := le_trans (le_max_right N1 N2) hmid
    have hlog : 0 < Real.log (L:ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
    have hone : 1 ≤ Real.log (L:ℝ) := one_le_log_of_three_le L h3L
    have hbl : (stB L : ℝ) ^ m ≤ Real.log (L:ℝ) := hN1 L hN1L
    have hdl : (Real.log (L:ℝ)) ^ (k + 1) * ((2:ℝ) ^ (stB L))⁻¹ ≤ (Real.log (L:ℝ))⁻¹ :=
      hN2 L hN2L
    have h8 : (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m * ((2:ℝ) ^ (stB L))⁻¹
        ≤ (Real.log (L:ℝ)) ^ (k + 1) * ((2:ℝ) ^ (stB L))⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h9 : (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m
          ≤ (Real.log (L:ℝ)) ^ k * (Real.log (L:ℝ)) :=
        mul_le_mul_of_nonneg_left hbl (pow_nonneg hlog.le _)
      convert h9 using 2 <;> rw [pow_succ]
    have h12 : (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m * ((2:ℝ) ^ (stB L))⁻¹
        ≤ (Real.log (L:ℝ))⁻¹ := le_trans h8 hdl
    have h13 : 0 ≤ (Real.log (L:ℝ)) ^ k * (stB L : ℝ) ^ m * ((2:ℝ) ^ (stB L))⁻¹ :=
      mul_nonneg (mul_nonneg (pow_nonneg hlog.le _) (pow_nonneg (by positivity) _))
        (by positivity)
    refine ⟨div_nonneg h13 hlog.le, ?_⟩
    refine (div_le_iff₀ hlog).2 ?_
    rw [inv_mul_cancel₀ hlog.ne']
    exact le_trans h12 (by
      have h14 := inv_anti₀ (by norm_num : (0:ℝ) < 1) hone
      rwa [inv_one] at h14)
  have hzero : Filter.Tendsto (fun L : ℕ => (Real.log (L:ℝ))⁻¹) Filter.atTop (nhds 0) :=
    SphereLib.Slepian.Internal.GeneralVariance.Proof.my_log_inv_tendsto
  refine squeeze_ev ?_ hzero
  filter_upwards [hkey] with L hk
  rw [abs_of_nonneg hk.1]
  exact hk.2

theorem dm_partition (L : ℕ) :
    SphereLib.Slepian.degreeMultiplier L (fun l => ∑ a ∈ Finset.range (stQ L), stRamp L a l)
      = SphereLib.Slepian.degreeMultiplier L (fun _ => 1) := by
  unfold SphereLib.Slepian.degreeMultiplier
  congr
  funext a
  have ha : (a.1 : ℕ) ≤ L := by
    have := a.1.isLt
    omega
  simp [h08 L (a.1 : ℕ) ha]

/-! ### increment 1: defect vanishes when stQ L = 1; sign/decay of the shell-pair coupling κ -/

theorem dm_congr {L : ℕ} {f g : ℕ → ℝ} (h : ∀ l : ℕ, l ≤ L → f l = g l) :
    SphereLib.Slepian.degreeMultiplier L f = SphereLib.Slepian.degreeMultiplier L g := by
  unfold SphereLib.Slepian.degreeMultiplier
  congr
  funext a
  have ha : (a.1 : ℕ) ≤ L := by
    have := a.1.isLt
    omega
  exact congrArg (((↑·) : ℝ → ℂ)) (h (a.1 : ℕ) ha)

theorem stRamp_one_of_stQ_eq_one (L l : ℕ) (hl : l ≤ L) (hq : stQ L = 1) : stRamp L 0 l = 1 := by
  unfold stRamp
  have hstep : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (stH L 0 j - stH L 1 j) * SphereLib.Slepian.shellWeight L j l
        = SphereLib.Slepian.shellWeight L j l := by
    intro j hj
    rw [h01, h02 L 1 j (by omega : stQ L ≤ 1)]
    ring
  rw [Finset.sum_congr rfl hstep]
  exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l hl).1

theorem dm_stRamp_zero (L : ℕ) (hq : stQ L = 1) :
    SphereLib.Slepian.degreeMultiplier L (stRamp L 0)
      = SphereLib.Slepian.degreeMultiplier L (fun _ => 1) := by
  apply dm_congr
  intro l hl
  rw [stRamp_one_of_stQ_eq_one L l hl hq]

theorem stMom_dm_congr {Ω : Set (ℝ × ℝ)} {L n : ℕ} {f g : ℕ → ℝ}
    (h : SphereLib.Slepian.degreeMultiplier L f = SphereLib.Slepian.degreeMultiplier L g) :
    stMom Ω L n f = stMom Ω L n g := by
  unfold stMom
  rw [h]

theorem defect_zero_of_stQ_eq_one (Ω : Set (ℝ × ℝ)) (L n : ℕ) (hq : stQ L = 1) :
    stMom Ω L n (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a) = 0 := by
  rw [hq, Finset.sum_range_one]
  have h := stMom_dm_congr (Ω := Ω) (L := L) (n := n) (dm_stRamp_zero L hq)
  rw [h]
  ring

/-! shell-pair coupling: `kap Ω L j k = tr(W_j G_{Ωᶜ} W_k G_Ω).re` with `W_j` the shell
degree-multiplier. -/


theorem kap_eq (Ω : Set (ℝ × ℝ)) (L j k : ℕ) :
    kap Ω L j k = (SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L (SphereLib.Slepian.shellWeight L k) *
        SphereLib.Slepian.regionGram Ω L).trace.re :=
  rfl

/-- Disjoint shell supports force the cross coupling to be non-positive (SCALARSIGN). -/
theorem kap_nonpos_of_disj (Ω : Set (ℝ × ℝ)) (L j k : ℕ) (hΩ : MeasurableSet Ω)
    (h : ∀ l : ℕ, SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0) :
    kap Ω L j k ≤ 0 := by
  have hsc := SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.main Ω L
      (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) hΩ
      (fun l => shellw_nonneg L j l) (fun l => shellw_nonneg L k l) h
  have hre := congrArg Complex.re hsc
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  have hnn : (0 : ℝ) ≤ ∑ a : SphereLib.Slepian.HarmonicIndex L,
      ∑ b : SphereLib.Slepian.HarmonicIndex L,
        ‖(SphereLib.Slepian.degreeMultiplier L
            (fun l => Real.sqrt (SphereLib.Slepian.shellWeight L j l)) *
            SphereLib.Slepian.regionGram Ω L *
            SphereLib.Slepian.degreeMultiplier L
              (fun l => Real.sqrt (SphereLib.Slepian.shellWeight L k l))) a b‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  rw [kap_eq]
  linarith

/-- In particular, shells at index distance ≥ 2 have non-positive coupling (SHELLDISJ). -/
theorem kap_nonpos_of_le (Ω : Set (ℝ × ℝ)) (L j k : ℕ) (hΩ : MeasurableSet Ω) (hjk : j + 2 ≤ k) :
    kap Ω L j k ≤ 0 :=
  kap_nonpos_of_disj Ω L j k hΩ
    (fun l => SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation.main L j k l hjk)

/-- COUPLE: for separated shells the coupling decays like `2^(j-k)`. -/
theorem couple_kap : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → j + 2 ≤ k →
    (2 : ℝ) ^ k ≤ ((L : ℝ) + 1) / 4 →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ k := by
  obtain ⟨C, hC⟩ := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.main
  refine ⟨C, ?_⟩
  intro Ω P L j k hΩ hP hcb hjk hk
  have h := (hC Ω P L j k hΩ hP hcb hjk hk).1
  rw [kap_eq]
  exact le_trans (Complex.abs_re_le_norm _) h

theorem shellmass_kap : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    kap Ω L j j ≤ C * P * ((L : ℝ) + 1) :=
  SphereLib.Internal.Crossing.ShellMomentMassBound.main

/-- SHELLMASS + mixed Cauchy-Schwarz: every shell-pair coupling is `O(P (L+1))`. -/
theorem shellmass_kap_abs : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    |kap Ω L j k| ≤ C * P * ((L : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := shellmass_kap
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro Ω P L j k hΩ hP hcb
  have h1 : kap Ω L j j ≤ C * P * ((L : ℝ) + 1) := hC Ω P L j hΩ hP hcb
  have h2 : kap Ω L k k ≤ C * P * ((L : ℝ) + 1) := hC Ω P L k hΩ hP hcb
  have hmK : 2 * kap Ω L j k ≤ kap Ω L j j + kap Ω L k k :=
    SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
      (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) hΩ
  have hmK' : 2 * (-kap Ω L j k) ≤ kap Ω L j j + kap Ω L k k := by
    have h := SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
      (SphereLib.Slepian.shellWeight L j) (fun l => -SphereLib.Slepian.shellWeight L k l) hΩ
    have hneg : (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (fun l => -SphereLib.Slepian.shellWeight L k l)
          (fun l => -SphereLib.Slepian.shellWeight L k l)).re = kap Ω L k k := by
      have hts := SphereLib.Internal.Crossing.SubshellMomentMassBound.tval_scale L (-1) (-1)
          (SphereLib.Slepian.shellWeight L k) (SphereLib.Slepian.shellWeight L k) Ω
      have heq : (fun l => (-1 : ℝ) * SphereLib.Slepian.shellWeight L k l)
          = (fun l => -SphereLib.Slepian.shellWeight L k l) := by
        funext l
        ring
      rw [heq] at hts
      have hkey : ((-1 : ℝ) * -1) = 1 := by ring
      rw [hkey, one_mul] at hts
      exact hts
    have hcross : (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
          (SphereLib.Slepian.shellWeight L j)
          (fun l => -SphereLib.Slepian.shellWeight L k l)).re = -kap Ω L j k := by
      have hts := SphereLib.Internal.Crossing.SubshellMomentMassBound.tval_scale L 1 (-1)
          (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) Ω
      have heq1 : (fun l => (1 : ℝ) * SphereLib.Slepian.shellWeight L j l)
          = SphereLib.Slepian.shellWeight L j := by
        funext l
        ring
      have heq2 : (fun l => (-1 : ℝ) * SphereLib.Slepian.shellWeight L k l)
          = (fun l => -SphereLib.Slepian.shellWeight L k l) := by
        funext l
        ring
      rw [heq1, heq2] at hts
      have hkey : ((1 : ℝ) * -1) = -1 := by ring
      rw [hkey, neg_one_mul] at hts
      exact hts
    rw [hcross, hneg] at h
    exact h
  have hCle : C ≤ max C 0 := le_max_left _ _
  have hp : (0 : ℝ) ≤ P * ((L : ℝ) + 1) := by positivity
  have hmul1 : C * P * ((L : ℝ) + 1) ≤ (max C 0) * P * ((L : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_right hCle hp
    have h1a : C * P * ((L : ℝ) + 1) = C * (P * ((L : ℝ) + 1)) := by ring
    have h2a : (max C 0) * P * ((L : ℝ) + 1) = (max C 0) * (P * ((L : ℝ) + 1)) := by ring
    rw [h1a, h2a]
    exact h
  have hmul2 : -((max C 0) * P * ((L : ℝ) + 1)) ≤ -(C * P * ((L : ℝ) + 1)) := neg_le_neg hmul1
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith
/-! ### increment 2: exact cross-term identity (n = 1) and the reduction `main_of_est` -/


theorem stRamp_eq_tOf (L a l : ℕ) :
    stRamp L a l = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      tOf L a j * SphereLib.Slepian.shellWeight L j l :=
  rfl

theorem tOf_sum_one (L j : ℕ) : ∑ a ∈ Finset.range (stQ L), tOf L a j = 1 :=
  h06 L j

theorem tOf_nonneg (L a j : ℕ) : 0 ≤ tOf L a j := by
  unfold tOf
  linarith [h05 L a j]

theorem tOf_le_one (L a j : ℕ) : tOf L a j ≤ 1 := by
  unfold tOf
  linarith [h04 L a j, h03 L (a + 1) j]

noncomputable def dmT (L : ℕ) (t : ℕ → ℝ) :
    Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
  ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), (((t j : ℝ) : ℂ)) • dmW L j

theorem re_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

theorem ofReal_mul_re (x : ℝ) (z : ℂ) : (((x : ℝ) : ℂ) * z).re = x * z.re := by
  simp [Complex.mul_re]

theorem trace_two_sum {m : Type} [Fintype m] [DecidableEq m] {S : Finset ℕ}
    {u v : ℕ → Matrix m m ℂ} {B C : Matrix m m ℂ} :
    ((∑ j ∈ S, u j) * B * (∑ k ∈ S, v k) * C).trace
      = ∑ j ∈ S, ∑ k ∈ S, (u j * B * v k * C).trace := by
  have h1 : (∑ j ∈ S, u j) * B * (∑ k ∈ S, v k) * C
      = (∑ j ∈ S, u j) * (B * ((∑ k ∈ S, v k) * C)) := by
    simp only [mul_assoc]
  have h2 : (∑ j ∈ S, u j) * (B * ((∑ k ∈ S, v k) * C))
      = ∑ j ∈ S, u j * (B * ((∑ k ∈ S, v k) * C)) := by
    rw [Finset.sum_mul]
  have h3 : ∀ j : ℕ, u j * (B * ((∑ k ∈ S, v k) * C))
      = ∑ k ∈ S, u j * (B * (v k * C)) := by
    intro j
    have e1 : (∑ k ∈ S, v k) * C = ∑ k ∈ S, v k * C := by rw [Finset.sum_mul]
    have e2 : B * ((∑ k ∈ S, v k) * C) = ∑ k ∈ S, B * (v k * C) := by
      rw [e1, Finset.mul_sum]
    rw [e2, Finset.mul_sum]
  rw [h1, h2]
  simp only [h3]
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_assoc]

theorem dmT_stRamp (L a : ℕ) :
    SphereLib.Slepian.degreeMultiplier L (stRamp L a) = dmT L (tOf L a) := by
  change SphereLib.Slepian.degreeMultiplier L
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l) = _
  rw [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_sum L
      (Finset.range (SphereLib.Slepian.shellCount L))
      (fun j l => (stH L a j - stH L (a + 1) j) * SphereLib.Slepian.shellWeight L j l)]
  simp only [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_scale]
  rfl

theorem sum_dmW (L : ℕ) : ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), dmW L j = 1 := by
  have h1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), dmW L j)
      = SphereLib.Slepian.degreeMultiplier L
          (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            SphereLib.Slepian.shellWeight L j l) := by
    symm
    exact SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_sum L
      (Finset.range (SphereLib.Slepian.shellCount L))
      (fun j l => SphereLib.Slepian.shellWeight L j l)
  rw [h1]
  have h2 : SphereLib.Slepian.degreeMultiplier L
        (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          SphereLib.Slepian.shellWeight L j l)
      = SphereLib.Slepian.degreeMultiplier L (fun _ => 1) := by
    apply dm_congr
    intro l hl
    exact (SphereLib.Internal.Crossing.ShellWeightPartition.ShellWeightPartitionIdentity.main L l hl).1
  rw [h2]
  exact SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.hF_one L

theorem dmT_one (L : ℕ) : dmT L (fun _ => 1) = 1 := by
  have h : (fun j : ℕ => ((((1 : ℝ) : ℂ))) • dmW L j) = fun j : ℕ => dmW L j := by
    funext j
    simp
  unfold dmT
  rw [h, sum_dmW]

theorem stMom_eq_trace (Ω : Set (ℝ × ℝ)) (L : ℕ) (f : ℕ → ℝ) :
    stMom Ω L 1 f =
      (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ω L).trace.re := by
  unfold stMom
  rw [pow_one]

theorem trace_expand (Ω : Set (ℝ × ℝ)) (L : ℕ) (t s : ℕ → ℝ) :
    (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s * SphereLib.Slepian.regionGram Ω L).trace
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((((t j * s k : ℝ) : ℂ))) *
              ((dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
                SphereLib.Slepian.regionGram Ω L)).trace := by
  have h := trace_two_sum (S := Finset.range (SphereLib.Slepian.shellCount L))
    (u := fun j : ℕ => ((((t j : ℝ) : ℂ))) • dmW L j)
    (v := fun k : ℕ => ((((s k : ℝ) : ℂ))) • dmW L k)
    (B := SphereLib.Slepian.regionGram Ωᶜ L) (C := SphereLib.Slepian.regionGram Ω L)
  have hL : ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ((((t j : ℝ) : ℂ))) • dmW L j) *
        SphereLib.Slepian.regionGram Ωᶜ L *
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), ((((s k : ℝ) : ℂ))) • dmW L k) *
        SphereLib.Slepian.regionGram Ω L).trace
      = (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s *
          SphereLib.Slepian.regionGram Ω L).trace :=
    rfl
  rw [← hL, h]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hs : (((((t j : ℝ) : ℂ))) • dmW L j) * SphereLib.Slepian.regionGram Ωᶜ L *
        (((((s k : ℝ) : ℂ))) • dmW L k) * SphereLib.Slepian.regionGram Ω L
      = ((((t j * s k : ℝ) : ℂ))) • (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L *
          dmW L k * SphereLib.Slepian.regionGram Ω L) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm (((s k : ℝ) : ℂ)) (((t j : ℝ) : ℂ))]
    rw [← Complex.ofReal_mul]
  rw [hs, Matrix.trace_smul, smul_eq_mul]

theorem trace_expand_re (Ω : Set (ℝ × ℝ)) (L : ℕ) (t s : ℕ → ℝ) :
    (dmT L t * SphereLib.Slepian.regionGram Ωᶜ L * dmT L s *
        SphereLib.Slepian.regionGram Ω L).trace.re
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (t j * s k) * kap Ω L j k := by
  have h := congrArg Complex.re (trace_expand Ω L t s)
  simp only [re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [ofReal_mul_re]
  rfl

theorem stMom_one_eq (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    stMom Ω L 1 (fun _ => 1) =
      (dmT L (fun _ => 1) * SphereLib.Slepian.regionGram Ωᶜ L *
        dmT L (fun _ => 1) * SphereLib.Slepian.regionGram Ω L).trace.re := by
  rw [stMom_eq_trace, SphereLib.Internal.Region.RegionMomentShellTransfer.UnitWeightMomentIdentity.hF_one L, dmT_one]

theorem stMom_ramp_eq (Ω : Set (ℝ × ℝ)) (L a : ℕ) :
    stMom Ω L 1 (stRamp L a) =
      (dmT L (tOf L a) * SphereLib.Slepian.regionGram Ωᶜ L *
        dmT L (tOf L a) * SphereLib.Slepian.regionGram Ω L).trace.re := by
  rw [stMom_eq_trace, dmT_stRamp]

/-- Exact defect identity for `n = 1`: the defect is the sum of cross block couplings. -/
theorem defect_one (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    stMom Ω L 1 (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a)
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (1 - ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k) * kap Ω L j k := by
  have h1 : stMom Ω L 1 (fun _ => 1) =
      ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), kap Ω L j k := by
    rw [stMom_one_eq, trace_expand_re Ω L (fun _ => 1) (fun _ => 1)]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h2 : (∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a))
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k) * kap Ω L j k := by
    have h2a : ∀ a : ℕ, stMom Ω L 1 (stRamp L a) =
        ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (tOf L a j * tOf L a k) * kap Ω L j k := by
      intro a
      rw [stMom_ramp_eq, trace_expand_re Ω L (tOf L a) (tOf L a)]
    rw [Finset.sum_congr rfl (fun a _ => h2a a)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.sum_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem ramp_cross (L j k : ℕ) :
    1 - ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k
      = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
          if a = c then (0 : ℝ) else tOf L a j * tOf L c k := by
  have hj := tOf_sum_one L j
  have hk := tOf_sum_one L k
  have hprod : (∑ a ∈ Finset.range (stQ L), tOf L a j) * (∑ c ∈ Finset.range (stQ L), tOf L c k)
      = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k :=
    Finset.sum_mul_sum _ _ _ _
  rw [hj, hk] at hprod
  have hprod' : (1 : ℝ) = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
      tOf L a j * tOf L c k := by
    rw [← hprod]
    ring
  rw [hprod', ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hB : (∑ c ∈ Finset.range (stQ L), (if a = c then tOf L a j * tOf L a k else 0))
      = tOf L a j * tOf L a k := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      have hne : a ≠ b := Ne.symm hba
      simp [hne]
    · intro ha'
      exact absurd ha ha'
  have hkey : (∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k)
        - (∑ c ∈ Finset.range (stQ L), if a = c then tOf L a j * tOf L a k else 0)
      = ∑ c ∈ Finset.range (stQ L),
          (tOf L a j * tOf L c k - (if a = c then tOf L a j * tOf L a k else 0)) := by
    rw [Finset.sum_sub_distrib]
  have hA : (∑ c ∈ Finset.range (stQ L), tOf L a j * tOf L c k) - tOf L a j * tOf L a k
      = ∑ c ∈ Finset.range (stQ L), if a = c then (0 : ℝ) else tOf L a j * tOf L c k := by
    rw [← hB, hkey]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hac : a = c
    · subst hac
      simp
    · have h1 : (if a = c then (0 : ℝ) else tOf L a j * tOf L c k) = tOf L a j * tOf L c k := by
        simp [hac]
      have h2 : (tOf L a j * tOf L c k - if a = c then tOf L a j * tOf L a k else 0)
          = tOf L a j * tOf L c k := by
        simp [hac]
      rw [h1, h2]
  rw [hA]

/-- Reduction: an explicit `o(L log L)` bound on the defect implies the leaf. -/
theorem main_of_est (Ω : Set (ℝ × ℝ)) (n : ℕ)
    (E : ℕ → ℝ) (hE : Filter.Tendsto (fun L : ℕ => E L / (L * Real.log L)) Filter.atTop (nhds 0))
    (hb : ∀ L : ℕ, |stMom Ω L n (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
      ≤ E L) :
    Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
        ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L))
      Filter.atTop (nhds 0) := by
  refine squeeze_ev ?_ hE
  filter_upwards [] with L
  have hne : (0 : ℝ) ≤ L * Real.log L := by
    by_cases h : (1 : ℝ) ≤ (L : ℝ)
    · have h1 : (0 : ℝ) ≤ Real.log (L : ℝ) := Real.log_nonneg h
      have h2 : (0 : ℝ) ≤ (L : ℝ) := by positivity
      positivity
    · have hlt : (L : ℝ) ≤ 1 := le_of_lt (lt_of_not_ge h)
      have hL : L = 0 ∨ L = 1 := by
        have : L ≤ 1 := by exact_mod_cast hlt
        omega
      rcases hL with rfl | rfl <;> simp
  have hden : |(L : ℝ) * Real.log L| = L * Real.log L := abs_of_nonneg hne
  rw [abs_div, hden]
  by_cases hz : (L : ℝ) * Real.log L = 0
  · rw [hz, div_zero, div_zero]
  · exact div_le_div_of_nonneg_right (hb L) hne
/-! ### increment 3: closure of the trimming budget `stB L * stQ L / log L → 0` -/

theorem stQ_le (L : ℕ) :
    (stQ L : ℝ) ≤ (SphereLib.Slepian.shellCount L : ℝ) / (stM L : ℝ) + 1 := by
  have hM : 0 < stM L := stM_pos L
  have hM0 : (0:ℝ) < (stM L : ℝ) := by exact_mod_cast hM
  have hM1 : (1:ℝ) ≤ (stM L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hM)
  have hsum : 1 ≤ SphereLib.Slepian.shellCount L + stM L := by omega
  have hcast : (((SphereLib.Slepian.shellCount L + stM L - 1 : ℕ) : ℕ) : ℝ)
      = (SphereLib.Slepian.shellCount L : ℝ) + (stM L : ℝ) - 1 := by
    have h2 : ((SphereLib.Slepian.shellCount L + stM L - 1 : ℕ) : ℝ)
        = (((SphereLib.Slepian.shellCount L + stM L : ℕ) : ℝ) - 1) := by
      conv_lhs => rw [show (SphereLib.Slepian.shellCount L + stM L - 1 : ℕ)
          = (SphereLib.Slepian.shellCount L + stM L) - 1 from rfl]
      rw [Nat.cast_sub hsum, Nat.cast_one]
    rw [h2, Nat.cast_add]
  have hle1 : (((SphereLib.Slepian.shellCount L + stM L - 1) / stM L : ℕ) : ℝ)
      ≤ ((SphereLib.Slepian.shellCount L + stM L - 1 : ℕ) : ℝ) / (stM L : ℝ) := Nat.cast_div_le
  have hle2 : ((SphereLib.Slepian.shellCount L + stM L - 1 : ℕ) : ℝ) / (stM L : ℝ)
      ≤ (SphereLib.Slepian.shellCount L : ℝ) / (stM L : ℝ) + 1 := by
    rw [hcast]
    have h1 : ((SphereLib.Slepian.shellCount L : ℝ) + (stM L : ℝ) - 1)
        = (SphereLib.Slepian.shellCount L : ℝ) + ((stM L : ℝ) - 1) := by ring
    rw [h1, add_div]
    have h2 : ((stM L : ℝ) - 1) / (stM L : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hM0]
      linarith
    linarith
  have hle5 : (stQ L : ℝ) = (((SphereLib.Slepian.shellCount L + stM L - 1) / stM L : ℕ) : ℝ) :=
    rfl
  rw [hle5]
  linarith

theorem logb_two_pos (L : ℕ) (h : 4 ≤ L) : 0 < Real.logb 2 (Real.log (L:ℝ)) := by
  have h1 : (1:ℝ) < Real.log 4 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have h3 := Real.log_two_gt_d9
    linarith
  have h4 : (1:ℝ) < Real.log (L:ℝ) := by
    have h5 : (4:ℝ) ≤ (L:ℝ) := by exact_mod_cast h
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) h5)
  have h5 : Real.logb 2 (Real.log (L:ℝ)) = Real.log (Real.log (L:ℝ)) / Real.log 2 := rfl
  rw [h5]
  have h6 : 0 < Real.log (Real.log (L:ℝ)) := Real.log_pos h4
  have h7 : 0 < Real.log 2 := by
    have := Real.log_two_gt_d9
    positivity
  positivity

theorem inv_logb_tendsto :
    Filter.Tendsto (fun L : ℕ => (Real.logb 2 (Real.log (L:ℝ)))⁻¹) Filter.atTop (nhds 0) := by
  have heq : (fun L : ℕ => (Real.logb 2 (Real.log (L:ℝ)))⁻¹)
      = fun L : ℕ => (Real.log 2) * (Real.log (Real.log (L:ℝ)))⁻¹ := by
    funext L
    have h1 : Real.logb 2 (Real.log (L:ℝ)) = Real.log (Real.log (L:ℝ)) / Real.log 2 := rfl
    rw [h1]
    by_cases h : Real.log (Real.log (L:ℝ)) = 0
    · rw [h]
      simp
    · have h2 : Real.log 2 ≠ 0 := by
        have := Real.log_two_gt_d9
        positivity
      field_simp [h, h2]
  rw [heq]
  have h : Filter.Tendsto (fun _ : ℕ => Real.log 2) Filter.atTop (nhds (Real.log 2)) :=
    tendsto_const_nhds
  have h7 := h.mul tendsto_log_log_inv
  simpa using h7

theorem inv_stB_tendsto :
    Filter.Tendsto (fun L : ℕ => ((stB L : ℝ))⁻¹) Filter.atTop (nhds 0) := by
  have h : ∀ᶠ (L : ℕ) in Filter.atTop,
      |((stB L : ℝ))⁻¹| ≤ ((Real.logb 2 (Real.log (L:ℝ)))⁻¹) ^ 2 := by
    refine Filter.eventually_atTop.2 ⟨4, ?_⟩
    intro L hL
    have hpos : 0 < Real.logb 2 (Real.log (L:ℝ)) := logb_two_pos L hL
    have hsq : (Real.logb 2 (Real.log (L:ℝ))) ^ 2 ≤ (stB L : ℝ) := stB_ge_sq L
    have hpos2 : 0 < (Real.logb 2 (Real.log (L:ℝ))) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hpos)
    have hposB : 0 < (stB L : ℝ) := lt_of_lt_of_le hpos2 hsq
    have hinv : ((stB L : ℝ))⁻¹ ≤ ((Real.logb 2 (Real.log (L:ℝ))) ^ 2)⁻¹ :=
      (inv_le_inv₀ hposB hpos2).2 hsq
    have hsqinv : ((Real.logb 2 (Real.log (L:ℝ))) ^ 2)⁻¹
        = ((Real.logb 2 (Real.log (L:ℝ)))⁻¹) ^ 2 := by
      rw [inv_pow]
    rw [abs_of_nonneg (inv_nonneg.2 (le_of_lt hposB))]
    rw [hsqinv] at hinv
    exact hinv
  refine squeeze_ev h ?_
  have h1 := inv_logb_tendsto
  have h2 := h1.pow 2
  simpa using h2

theorem stM_eq (L : ℕ) : (SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM L : ℝ)
    = (stB L : ℝ) ^ 2 := by
  unfold SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs.stM
  push_cast
  rfl

theorem stB_sq_mul_stQ_le (L : ℕ) (h : 4 ≤ L) (hb : (stB L : ℝ) ^ 2 ≤ Real.log (L : ℝ)) :
    (stB L : ℝ) ^ 2 * (stQ L : ℝ) ≤ 5 * Real.log (L:ℝ) := by
  have hB1 : (1:ℝ) ≤ (stB L : ℝ) := by
    exact_mod_cast SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_stB_ge_one L
  have hz : (stB L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (by norm_num) hB1))
  have hq := stQ_le L
  have hM := stM_eq L
  have hsh := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_bound L (by omega)
  have hJ : (SphereLib.Slepian.shellCount L : ℝ) ≤ 2 + Real.log (L:ℝ) / Real.log 2 := by
    have := hsh
    have h4 : (0:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      positivity
    linarith
  have hlog2 : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h3 := Real.log_two_gt_d9
    have h4 : (0:ℝ) < Real.log 2 := by linarith
    linarith
  have hq' : (stQ L : ℝ) ≤ (SphereLib.Slepian.shellCount L : ℝ) / (stB L : ℝ) ^ 2 + 1 := by
    rw [← hM]
    exact hq
  have hmul : (stB L : ℝ) ^ 2 * (stQ L : ℝ)
      ≤ (SphereLib.Slepian.shellCount L : ℝ) + (stB L : ℝ) ^ 2 := by
    have h2 : (stB L : ℝ) ^ 2 * ((SphereLib.Slepian.shellCount L : ℝ) / (stB L : ℝ) ^ 2 + 1)
        = (SphereLib.Slepian.shellCount L : ℝ) + (stB L : ℝ) ^ 2 := by
      rw [mul_add, mul_one]
      rw [mul_comm ((stB L : ℝ) ^ 2) ((SphereLib.Slepian.shellCount L : ℝ) / (stB L : ℝ) ^ 2)]
      rw [div_mul_cancel₀ _ hz]
    calc (stB L : ℝ) ^ 2 * (stQ L : ℝ)
        ≤ (stB L : ℝ) ^ 2 * ((SphereLib.Slepian.shellCount L : ℝ) / (stB L : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = (SphereLib.Slepian.shellCount L : ℝ) + (stB L : ℝ) ^ 2 := h2
  have hlog1 : (1:ℝ) ≤ Real.log (L:ℝ) := one_le_log_of_three_le L (by omega)
  have hstep : Real.log (L:ℝ) / Real.log 2 ≤ 2 * Real.log (L:ℝ) := by
    have h4 : (0:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      positivity
    rw [div_le_iff₀ h4]
    nlinarith [hlog2, hlog1]
  calc (stB L : ℝ) ^ 2 * (stQ L : ℝ)
      ≤ (SphereLib.Slepian.shellCount L : ℝ) + (stB L : ℝ) ^ 2 := hmul
    _ ≤ (2 + Real.log (L:ℝ) / Real.log 2) + Real.log (L:ℝ) := add_le_add hJ hb
    _ ≤ 2 + 2 * Real.log (L:ℝ) + Real.log (L:ℝ) := by linarith
    _ = 2 + 3 * Real.log (L:ℝ) := by ring
    _ ≤ 5 * Real.log (L:ℝ) := by linarith

/-- The trimming term of the plan's error budget: `stB L * stQ L = o(log L)`. -/
theorem budget_tendsto_trim :
    Filter.Tendsto (fun L : ℕ => ((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ (L : ℕ) in Filter.atTop,
      |((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)| ≤ 5 * ((stB L : ℝ))⁻¹ := by
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (stB_pow_le_log 2)
    refine Filter.eventually_atTop.2 ⟨max 4 N1, ?_⟩
    intro L hL
    have h4 : 4 ≤ L := le_of_max_le_left hL
    have hN : (stB L : ℝ) ^ 2 ≤ Real.log (L:ℝ) := hN1 L (le_of_max_le_right hL)
    have hB1 : (1:ℝ) ≤ (stB L : ℝ) := by
      exact_mod_cast SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_stB_ge_one L
    have hB : 0 < (stB L : ℝ) := lt_of_lt_of_le (by norm_num) hB1
    have hlog : 0 < Real.log (L:ℝ) :=
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (one_le_log_of_three_le L (by omega))
    have h1 := stB_sq_mul_stQ_le L h4 hN
    have hBne : (stB L : ℝ) ≠ 0 := ne_of_gt hB
    have hLne : Real.log (L:ℝ) ≠ 0 := ne_of_gt hlog
    have h2 : ((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)
        ≤ 5 * ((stB L : ℝ))⁻¹ := by
      have h3 : ((stB L : ℝ) ^ 2 * (stQ L : ℝ)) / ((stB L : ℝ) * Real.log (L:ℝ))
          = ((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ) := by
        field_simp [hBne]
      rw [← h3]
      have hden : (0:ℝ) < (stB L : ℝ) * Real.log (L:ℝ) := mul_pos hB hlog
      have h4' : ((stB L : ℝ) ^ 2 * (stQ L : ℝ)) / ((stB L : ℝ) * Real.log (L:ℝ))
          ≤ (5 * Real.log (L:ℝ)) / ((stB L : ℝ) * Real.log (L:ℝ)) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hden)
      have h5 : (5 * Real.log (L:ℝ)) / ((stB L : ℝ) * Real.log (L:ℝ))
          = 5 * ((stB L : ℝ))⁻¹ := by
        field_simp [hBne, hLne]
      rw [h5] at h4'
      exact h4'
    have hnn : 0 ≤ ((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ) :=
      div_nonneg (mul_nonneg (le_of_lt hB) (by positivity)) (le_of_lt hlog)
    rw [abs_of_nonneg hnn]
    exact h2
  refine squeeze_ev hbound ?_
  have h0 := inv_stB_tendsto
  have h5 : Filter.Tendsto (fun L : ℕ => 5 * ((stB L : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h6 : Filter.Tendsto (fun _ : ℕ => (5:ℝ)) Filter.atTop (nhds 5) := tendsto_const_nhds
    have h7 := h6.mul h0
    simpa using h7
  exact h5
/-! ### increment 5: shape of `stH`; pure/impure analysis of `tOf` -/

theorem stB_pos' (L : ℕ) : 0 < stB L :=
  lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) (le_max_left 1 _)

theorem two_stB_pos (L : ℕ) : (0:ℝ) < 2 * (stB L : ℝ) :=
  mul_pos (by norm_num) (by exact_mod_cast stB_pos' L)

theorem two_stB_nonneg (L : ℕ) : (0:ℝ) ≤ 2 * (stB L : ℝ) :=
  le_of_lt (two_stB_pos L)

noncomputable def stR (L a j : ℕ) : ℝ :=
  (((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) / (2 * (stB L : ℝ)))

theorem stR_eq (L a j : ℕ) :
    stR L a j = (((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) / (2 * (stB L : ℝ))) :=
  rfl

theorem stH_clamp (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L) :
    stH L a j = max 0 (min 1 (stR L a j)) := by
  have hle : ¬ stQ L ≤ a := Nat.not_le.mpr hq
  rw [stH, ite_eq_right ha, ite_eq_right hle]
  have hnum : ((j : ℝ) - (((a * stM L : ℕ) : ℝ) - (stB L : ℝ)))
      = ((j : ℝ) + (stB L : ℝ) - ((a * stM L : ℕ) : ℝ)) := by ring
  rw [hnum, stR_eq]

theorem stR_nonpos (L a j : ℕ) (h : j + stB L ≤ a * stM L) : stR L a j ≤ 0 := by
  have h1 : ((j : ℝ) + (stB L : ℝ)) ≤ ((a * stM L : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) ≤ 0 := by linarith
  rw [stR_eq]
  exact div_nonpos_of_nonpos_of_nonneg h2 (two_stB_nonneg L)

theorem stR_one_le (L a j : ℕ) (h : a * stM L + 2 * stB L ≤ j + stB L) :
    (1:ℝ) ≤ stR L a j := by
  have h1 : ((a * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) ≤ ((j : ℝ) + (stB L : ℝ)) := by
    exact_mod_cast h
  have h2 : (2 * (stB L : ℝ)) ≤ ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) := by
    linarith
  rw [stR_eq, le_div_iff₀ (two_stB_pos L)]
  linarith

theorem stR_pos (L a j : ℕ) (h : a * stM L < j + stB L) : 0 < stR L a j := by
  have h1 : ((a * stM L : ℕ) : ℝ) < ((j : ℝ) + (stB L : ℝ)) := by exact_mod_cast h
  have h2 : (0:ℝ) < ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) := by linarith
  rw [stR_eq]
  exact div_pos h2 (two_stB_pos L)

theorem stR_lt_one (L a j : ℕ) (h : j + stB L < a * stM L + 2 * stB L) :
    stR L a j < 1 := by
  have h1 : ((j : ℝ) + (stB L : ℝ)) < ((a * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) := by
    exact_mod_cast h
  have h2 : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) < 2 * (stB L : ℝ) := by
    linarith
  rw [stR_eq, div_lt_iff₀ (two_stB_pos L)]
  linarith

theorem stH_eq_zero (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : j + stB L ≤ a * stM L) : stH L a j = 0 := by
  rw [stH_clamp L a j ha hq]
  have h1 : stR L a j ≤ 0 := stR_nonpos L a j h
  have h2 : min (1:ℝ) (stR L a j) ≤ 0 :=
    le_trans (min_le_right 1 (stR L a j)) h1
  exact max_eq_left h2

theorem stH_eq_one (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : a * stM L + 2 * stB L ≤ j + stB L) : stH L a j = 1 := by
  rw [stH_clamp L a j ha hq]
  have h1 : (1:ℝ) ≤ stR L a j := stR_one_le L a j h
  have h2 : min (1:ℝ) (stR L a j) = 1 := min_eq_left h1
  rw [h2]
  exact max_eq_right (by norm_num : (0:ℝ) ≤ 1)

theorem stH_eq_one_imp (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : stH L a j = 1) : a * stM L + 2 * stB L ≤ j + stB L := by
  rw [stH_clamp L a j ha hq] at h
  have h1 : min (1:ℝ) (stR L a j) = 1 := by
    rcases max_eq_iff.1 h with ⟨h2a, _⟩ | ⟨h2a, _⟩
    · exact absurd h2a (by norm_num)
    · exact h2a
  have h3 : (1:ℝ) ≤ stR L a j := min_eq_left_iff.1 h1
  rw [stR_eq] at h3
  have hnum : (2 * (stB L : ℝ)) ≤ ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) := by
    have := (le_div_iff₀ (two_stB_pos L)).1 h3
    linarith
  have h4 : (((a * stM L + 2 * stB L : ℕ) : ℕ) : ℝ) ≤ ((j + stB L : ℕ) : ℝ) := by
    exact_mod_cast (by linarith : ((a * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) ≤ ((j : ℝ) + (stB L : ℝ)))
  exact Nat.cast_le.1 h4

theorem stH_eq_zero_imp (L a j : ℕ) (ha : a ≠ 0) (hq : a < stQ L)
    (h : stH L a j = 0) : j + stB L ≤ a * stM L := by
  rw [stH_clamp L a j ha hq] at h
  have h1 : min (1:ℝ) (stR L a j) ≤ 0 := by
    rcases max_eq_iff.1 h with ⟨_, hmin⟩ | ⟨hmin, _⟩
    · exact hmin
    · exact le_of_eq hmin
  have h2 : stR L a j ≤ 0 := by
    by_contra hn
    have hpos : (0:ℝ) < stR L a j := lt_of_not_ge hn
    have hmn : (0:ℝ) < min 1 (stR L a j) := lt_min (by norm_num) hpos
    linarith
  have h3 : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ) ≤ 0 := by
    rw [stR_eq] at h2
    have h2' := (div_le_iff₀ (two_stB_pos L)).1 h2
    have : ((j : ℝ) + (stB L : ℝ)) - ((a * stM L : ℕ) : ℝ)
        ≤ (0:ℝ) * (2 * (stB L : ℝ)) := h2'
    linarith
  have h4 : ((j : ℝ) + (stB L : ℝ)) ≤ ((a * stM L : ℕ) : ℝ) := by linarith
  have h5 : ((j + stB L : ℕ) : ℝ) ≤ ((a * stM L : ℕ) : ℝ) := by exact_mod_cast h4
  exact Nat.cast_le.1 h5

theorem tOf_eq_one_imp (L a j : ℕ) (h : tOf L a j = 1) :
    stH L a j = 1 ∧ stH L (a + 1) j = 0 := by
  have h1 : 0 ≤ stH L (a + 1) j := h03 L (a + 1) j
  have h2 : stH L a j ≤ 1 := h04 L a j
  have h3 : stH L a j = 1 + stH L (a + 1) j := by
    unfold tOf at h
    linarith
  have h4 : stH L (a + 1) j ≤ 0 := by linarith
  have h5 : stH L (a + 1) j = 0 := le_antisymm h4 h1
  have h6 : stH L a j = 1 := by linarith
  exact ⟨h6, h5⟩

theorem tOf_one_ge (L a j : ℕ) (h : tOf L a j = 1) (ha : 0 < a) :
    a * stM L + 2 * stB L ≤ j + stB L := by
  have h1 := (tOf_eq_one_imp L a j h).1
  have hne : a ≠ 0 := by omega
  by_cases hq : a < stQ L
  · exact stH_eq_one_imp L a j hne hq h1
  · have hzz := h02 L a j (Nat.not_lt.mp hq)
    rw [hzz] at h1
    exact absurd h1 (by norm_num)

theorem tOf_one_le' (L a j : ℕ) (h : tOf L a j = 1) (hq' : a + 1 < stQ L) :
    j + stB L ≤ (a + 1) * stM L := by
  have h1 := (tOf_eq_one_imp L a j h).2
  have hne : a + 1 ≠ 0 := by omega
  exact stH_eq_zero_imp L (a + 1) j hne hq' h1

/-- Window predicate: shell `j` sits in the ramp window of the seam at `m * stM L`. -/
abbrev stWin (L m j : ℕ) : Prop :=
  m * stM L ≤ j + stB L + 1 ∧ j + stB L + 1 < m * stM L + 2 * stB L + 1

noncomputable def wsum (L j : ℕ) : ℕ := ∑ m ∈ Finset.range (stQ L),
  (if m * stM L ≤ j + stB L + 1 ∧ j + stB L + 1 < m * stM L + 2 * stB L + 1 then 1 else 0)

abbrev stWinAny (L j : ℕ) : Prop := 0 < wsum L j

theorem wsum_eq (L j : ℕ) :
    wsum L j = ∑ m ∈ Finset.range (stQ L), (if stWin L m j then 1 else 0) :=
  rfl

theorem wsum_pos_of_win {L m j : ℕ} (hm : m < stQ L) (hw : stWin L m j) : 0 < wsum L j := by
  have hmem : m ∈ Finset.range (stQ L) := by simp only [Finset.mem_range]; exact hm
  have hnn : ∀ k ∈ Finset.range (stQ L),
      (0:ℕ) ≤ (if k * stM L ≤ j + stB L + 1 ∧ j + stB L + 1 < k * stM L + 2 * stB L + 1
        then 1 else 0) := by
    intro k _; split_ifs <;> omega
  have h0 := Finset.single_le_sum hnn hmem
  have hw' : (m * stM L ≤ j + stB L + 1 ∧ j + stB L + 1 < m * stM L + 2 * stB L + 1) := hw
  rw [ite_eq_left hw'] at h0
  have hle : (1:ℕ) ≤ wsum L j := h0
  omega

theorem stH_frac_win (L c j : ℕ) (hc : 0 < stH L c j) (hc2 : stH L c j < 1) :
    stWinAny L j := by
  have hc0 : c ≠ 0 := by
    intro hz
    subst hz
    rw [h01 L j] at hc2
    exact absurd hc2 (by norm_num)
  have hcq : c < stQ L := by
    by_contra hn
    have := h02 L c j (Nat.not_lt.mp hn)
    rw [this] at hc
    exact absurd hc (by norm_num)
  rw [stH_clamp L c j hc0 hcq] at hc hc2
  have hmin : (0:ℝ) < min 1 (stR L c j) := by
    rcases lt_max_iff.1 hc with h | h
    · exact absurd h (by norm_num)
    · exact h
  have hmin2 : min (1:ℝ) (stR L c j) < 1 := by
    rcases max_lt_iff.1 hc2 with ⟨_, h⟩
    · exact h
  have hsr : 0 < stR L c j := by
    rcases lt_min_iff.1 hmin with ⟨_, h⟩
    · exact h
  have hsr2 : stR L c j < 1 := by
    rcases min_lt_iff.1 hmin2 with h | h
    · exact absurd h (by norm_num)
    · exact h
  rw [stR_eq] at hsr hsr2
  have hpos : (0:ℝ) < ((j : ℝ) + (stB L : ℝ)) - ((c * stM L : ℕ) : ℝ) :=
    (div_pos_iff_of_pos_right (two_stB_pos L)).1 hsr
  have hlt : ((j : ℝ) + (stB L : ℝ)) - ((c * stM L : ℕ) : ℝ) < 2 * (stB L : ℝ) := by
    have := (div_lt_iff₀ (two_stB_pos L)).1 hsr2
    linarith
  have h1a : ((c * stM L : ℕ) : ℝ) < ((j : ℝ) + (stB L : ℝ)) := by linarith
  have h1b : ((j : ℝ) + (stB L : ℝ)) = ((j + stB L : ℕ) : ℝ) := by norm_cast
  have h1c : ((c * stM L : ℕ) : ℝ) < ((j + stB L : ℕ) : ℝ) := by rw [← h1b]; exact h1a
  have h1d : c * stM L < j + stB L + 1 := by
    have := Nat.cast_lt.1 h1c
    omega
  have h2a : ((j : ℝ) + (stB L : ℝ)) < ((c * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) := by
    linarith
  have h2c : ((j + stB L : ℕ) : ℝ) < ((c * stM L + 2 * stB L : ℕ) : ℝ) := by
    have e : ((c * stM L + 2 * stB L : ℕ) : ℝ)
        = ((c * stM L : ℕ) : ℝ) + 2 * (stB L : ℝ) := by norm_cast
    rw [← h1b, e]
    exact h2a
  have h2d : j + stB L < c * stM L + 2 * stB L := Nat.cast_lt.1 h2c
  exact wsum_pos_of_win hcq ⟨by omega, by omega⟩

theorem sub_in_Ioo {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : 0 < x - y) (h' : x - y < 1) : (0 < x ∧ x < 1) ∨ (0 < y ∧ y < 1) := by
  by_cases h1 : 0 < x ∧ x < 1
  · exact Or.inl h1
  · by_cases h2 : x < 1
    · have : x ≤ 0 := by
        by_contra hn
        have : 0 < x := lt_of_not_ge hn
        exact h1 ⟨this, h2⟩
      exact absurd h (by linarith)
    · have hxe : x = 1 := by linarith
      have hye : 0 < y ∧ y < 1 := by
        constructor
        · by_contra hn
          have : y ≤ 0 := le_of_not_gt hn
          exact absurd h (by linarith)
        · by_contra hn
          have : 1 ≤ y := le_of_not_gt hn
          exact absurd h' (by linarith)
      exact Or.inr hye

theorem tOf_pos_imp_win (L a j : ℕ) (ha : a < stQ L)
    (h1 : 0 < tOf L a j) (h2 : tOf L a j < 1) : stWinAny L j := by
  have hx : 0 ≤ stH L a j := h03 L a j
  have hx1 : stH L a j ≤ 1 := h04 L a j
  have hy : 0 ≤ stH L (a + 1) j := h03 L (a + 1) j
  have hy1 : stH L (a + 1) j ≤ 1 := h04 L (a + 1) j
  have hsub : 0 < stH L a j - stH L (a + 1) j := by
    unfold tOf at h1; exact h1
  have hsub2 : stH L a j - stH L (a + 1) j < 1 := by
    unfold tOf at h2; exact h2
  rcases sub_in_Ioo hx hx1 hy hy1 hsub hsub2 with ⟨hp, hpl⟩ | ⟨hp, hpl⟩
  · exact stH_frac_win L a j hp hpl
  · exact stH_frac_win L (a + 1) j hp hpl

theorem win_card (L N : ℕ) :
    ((Finset.range N).filter (fun j => stWinAny L j)).card ≤ (2 * stB L + 1) * stQ L := by
  classical
  have hstep : ∀ m : ℕ, (∑ j ∈ Finset.range N, (if stWin L m j then (1:ℕ) else 0)) ≤ 2 * stB L + 1 := by
    intro m
    have hss : ((Finset.range N).filter (fun j => stWin L m j))
        ⊆ Finset.Ico (m * stM L - (stB L + 1)) (m * stM L + stB L) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨_, hw⟩ := hj
      have h1 : m * stM L ≤ j + stB L + 1 := hw.1
      have h2 : j + stB L + 1 < m * stM L + 2 * stB L + 1 := hw.2
      simp only [Finset.mem_Ico]
      constructor
      · omega
      · omega
    have hcardf : ((Finset.range N).filter (fun j => stWin L m j)).card
        = ∑ j ∈ Finset.range N, (if stWin L m j then (1:ℕ) else 0) :=
      Finset.card_filter _ _
    have hIco : (Finset.Ico (m * stM L - (stB L + 1)) (m * stM L + stB L)).card
        = (m * stM L + stB L) - (m * stM L - (stB L + 1)) := Nat.card_Ico _ _
    have hIco2 : (m * stM L + stB L) - (m * stM L - (stB L + 1)) ≤ 2 * stB L + 1 := by
      omega
    have hcl := Finset.card_le_card hss
    rw [hcardf, hIco] at hcl
    exact le_trans hcl hIco2
  have h1 : ((Finset.range N).filter (fun j => stWinAny L j)).card
      = ∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0) :=
    Finset.card_filter _ _
  rw [h1]
  have h2 : ∀ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0) ≤ wsum L j := by
    intro j hj
    by_cases hp : stWinAny L j
    · simp only [ite_eq_left hp]
      exact Nat.succ_le_of_lt hp
    · simp only [ite_eq_right hp]
      exact Nat.zero_le _
  calc (∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0))
      ≤ ∑ j ∈ Finset.range N, wsum L j := Finset.sum_le_sum h2
    _ = ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (stQ L),
          (if stWin L m j then (1:ℕ) else 0) :=
        Finset.sum_congr rfl (fun j _ => wsum_eq L j)
    _ = ∑ m ∈ Finset.range (stQ L), ∑ j ∈ Finset.range N,
          (if stWin L m j then (1:ℕ) else 0) := Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.range (stQ L), (2 * stB L + 1) := Finset.sum_le_sum (fun m _ => hstep m)
    _ = (2 * stB L + 1) * stQ L := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
/-! ### increment 6: the cross factor `Ff` and its window structure -/


theorem Ff_eq_cross (L j k : ℕ) :
    Ff L j k = ∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
        (if a = c then (0:ℝ) else tOf L a j * tOf L c k) := by
  unfold Ff
  exact ramp_cross L j k

theorem Ff_nonneg (L j k : ℕ) : 0 ≤ Ff L j k := by
  rw [Ff_eq_cross]
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun c _ => by
    by_cases hac : a = c
    · simp [hac]
    · simp [hac]
      exact mul_nonneg (tOf_nonneg L a j) (tOf_nonneg L c k)))

theorem Ff_le_one (L j k : ℕ) : Ff L j k ≤ 1 := by
  unfold Ff
  have hnn : (0:ℝ) ≤ ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (tOf_nonneg L a j) (tOf_nonneg L a k))
  linarith

theorem Ff_pos_pair (L j k : ℕ) (h : 0 < Ff L j k) :
    ∃ a c, a < stQ L ∧ c < stQ L ∧ a ≠ c ∧ 0 < tOf L a j ∧ 0 < tOf L c k := by
  by_contra hn
  have hsum : (∑ a ∈ Finset.range (stQ L), ∑ c ∈ Finset.range (stQ L),
      (if a = c then (0:ℝ) else tOf L a j * tOf L c k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a ha
    apply Finset.sum_nonpos
    intro c hc
    simp only [Finset.mem_range] at ha hc
    by_cases hac : a = c
    · simp [hac]
    · by_cases hj : 0 < tOf L a j
      · by_cases hk : 0 < tOf L c k
        · exact (hn ⟨a, c, ha, hc, hac, hj, hk⟩).elim
        · have hc0 : tOf L c k ≤ 0 := le_of_not_gt hk
          have hprod : tOf L a j * tOf L c k ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (tOf_nonneg L a j) hc0
          simp [hac]
          exact hprod
      · have ha0 : tOf L a j ≤ 0 := le_of_not_gt hj
        have hprod : tOf L a j * tOf L c k ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ha0 (tOf_nonneg L c k)
        simp [hac]
        exact hprod
  rw [Ff_eq_cross] at h
  linarith

theorem tOf_zero_or_one_of_not_win (L a j : ℕ) (hn : ¬ stWinAny L j) :
    tOf L a j = 0 ∨ tOf L a j = 1 := by
  by_contra h
  have hne : ¬ (tOf L a j = 0 ∨ tOf L a j = 1) := h
  have h1 : 0 < tOf L a j ∧ tOf L a j < 1 := by
    constructor
    · by_contra hz
      have hz' : tOf L a j ≤ 0 := not_lt.1 hz
      exact hne (Or.inl (le_antisymm hz' (tOf_nonneg L a j)))
    · by_contra hge
      have hge' : (1:ℝ) ≤ tOf L a j := not_lt.1 hge
      exact hne (Or.inr (le_antisymm (tOf_le_one L a j) hge'))
  by_cases ha : a < stQ L
  · exact hn (tOf_pos_imp_win L a j ha h1.1 h1.2)
  · have hzz : tOf L a j = 0 := by
      unfold tOf
      rw [h02 L a j (Nat.not_lt.mp ha), h02 L (a + 1) j (Nat.not_lt.mp (by omega))]
      ring
    exact hne (Or.inl hzz)

theorem exists_tOf_one (L j : ℕ) (h01 : ∀ a : ℕ, tOf L a j = 0 ∨ tOf L a j = 1) :
    ∃ a, a < stQ L ∧ tOf L a j = 1 := by
  by_contra hn
  have hne : ∀ a : ℕ, a < stQ L → tOf L a j ≠ 1 := by
    intro a ha h1
    exact hn ⟨a, ha, h1⟩
  have hz : ∀ a ∈ Finset.range (stQ L), tOf L a j = 0 := by
    intro a ha
    rcases h01 a with h | h
    · exact h
    · exact absurd h (hne a (Finset.mem_range.mp ha))
  have := Finset.sum_eq_zero hz
  have hsum := tOf_sum_one L j
  linarith

theorem pure_sep (L a c j k : ℕ) (hj : tOf L a j = 1) (hk : tOf L c k = 1)
    (hac : a < c) (haq : a + 1 < stQ L) (hc : 0 < c) : j + 2 * stB L ≤ k := by
  have h1 : j + stB L ≤ (a + 1) * stM L := tOf_one_le' L a j hj haq
  have h2 : c * stM L + 2 * stB L ≤ k + stB L := tOf_one_ge L c k hk hc
  have h3 : (a + 1) * stM L ≤ c * stM L := Nat.mul_le_mul_right (stM L) (by omega)
  omega

theorem Ff_near_imp_win (L j k : ℕ) (hF : 0 < Ff L j k) (hd : Nat.dist j k < 2 * stB L) :
    stWinAny L j ∨ stWinAny L k := by
  by_cases hj : stWinAny L j
  · exact Or.inl hj
  · by_cases hk : stWinAny L k
    · exact Or.inr hk
    · exfalso
      have h01j : ∀ a : ℕ, tOf L a j = 0 ∨ tOf L a j = 1 :=
        fun a => tOf_zero_or_one_of_not_win L a j hj
      have h01k : ∀ a : ℕ, tOf L a k = 0 ∨ tOf L a k = 1 :=
        fun a => tOf_zero_or_one_of_not_win L a k hk
      obtain ⟨a, ha, haj⟩ := exists_tOf_one L j h01j
      obtain ⟨c, hc, hck⟩ := exists_tOf_one L k h01k
      have hsumj : ∀ b ∈ Finset.range (stQ L), 0 ≤ tOf L b j := fun b _ => tOf_nonneg L b j
      by_cases hac : a = c
      · subst hac
        have hbig : (1:ℝ) ≤ ∑ b ∈ Finset.range (stQ L), tOf L b j * tOf L b k := by
          have hmem : a ∈ Finset.range (stQ L) := by
            simp only [Finset.mem_range]; exact ha
          have hle := Finset.single_le_sum (fun b hb => mul_nonneg (tOf_nonneg L b j)
            (tOf_nonneg L b k)) hmem
          rw [haj, hck, mul_one] at hle
          exact hle
        unfold Ff at hF
        linarith
      · have hlt : a < c ∨ c < a := by omega
        rcases hlt with hlt | hlt
        · have haq : a + 1 < stQ L := by omega
          have hcz : 0 < c := by omega
          have hsep : j + 2 * stB L ≤ k := pure_sep L a c j k haj hck hlt haq hcz
          have hdist : 2 * stB L ≤ Nat.dist j k := by
            have hle : j ≤ k := by omega
            have := Nat.dist_eq_sub_of_le hle
            rw [this]
            omega
          omega
        · have hcq : c + 1 < stQ L := by omega
          have haz : 0 < a := by omega
          have hsep : k + 2 * stB L ≤ j := pure_sep L c a k j hck haj hlt hcq haz
          have hdist : 2 * stB L ≤ Nat.dist j k := by
            have hle : k ≤ j := by omega
            rw [Nat.dist_comm]
            have := Nat.dist_eq_sub_of_le hle
            rw [this]
            omega
          omega
/-! ### increment 7: the bilinear form `tval`, SUBMASS bound, Cauchy-Schwarz -/

noncomputable def tval (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (dmT L u * SphereLib.Slepian.regionGram Ωᶜ L * dmT L v *
    SphereLib.Slepian.regionGram Ω L).trace.re

theorem dmT_add (L : ℕ) (u v : ℕ → ℝ) :
    dmT L (fun j => u j + v j) = dmT L u + dmT L v := by
  unfold dmT
  simp only [Complex.ofReal_add, add_smul]
  rw [Finset.sum_add_distrib]

theorem dmT_smul (L : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    dmT L (fun j => c * u j) = ((c : ℝ) : ℂ) • dmT L u := by
  unfold dmT
  simp only [Complex.ofReal_mul, mul_smul]
  rw [← Finset.smul_sum]

theorem tval_add_left (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v w : ℕ → ℝ) :
    tval Ω L (fun j => u j + v j) w = tval Ω L u w + tval Ω L v w := by
  unfold tval
  rw [dmT_add]
  simp only [add_mul, Matrix.trace_add, Complex.add_re]

theorem tval_add_right (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v w : ℕ → ℝ) :
    tval Ω L u (fun j => v j + w j) = tval Ω L u v + tval Ω L u w := by
  unfold tval
  rw [dmT_add]
  simp only [mul_add, add_mul, Matrix.trace_add, Complex.add_re]

theorem tval_smul_left (Ω : Set (ℝ × ℝ)) (L : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    tval Ω L (fun j => c * u j) v = c * tval Ω L u v := by
  unfold tval
  rw [dmT_smul]
  simp only [smul_mul_assoc, Matrix.trace_smul]
  rw [smul_eq_mul]
  exact ofReal_mul_re c _

theorem tval_smul_right (Ω : Set (ℝ × ℝ)) (L : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    tval Ω L u (fun j => c * v j) = c * tval Ω L u v := by
  unfold tval
  rw [dmT_smul]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul]
  rw [smul_eq_mul]
  exact ofReal_mul_re c _

theorem dmW_herm (L j : ℕ) : (dmW L j)ᴴ = dmW L j :=
  SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_star_dmul L
    (SphereLib.Slepian.shellWeight L j)

theorem gram_herm (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (SphereLib.Slepian.regionGram Ω L)ᴴ = SphereLib.Slepian.regionGram Ω L :=
  SphereLib.Internal.Crossing.DisjointMultiplierTraceBound.sc_gram_herm Ω L

theorem re_star (z : ℂ) : Complex.re (star z) = Complex.re z := by simp

theorem kap_symm (Ω : Set (ℝ × ℝ)) (L j k : ℕ) : kap Ω L j k = kap Ω L k j := by
  have hcyc : (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
      SphereLib.Slepian.regionGram Ω L).trace
      = (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j).trace := by
    have e1 : (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
        SphereLib.Slepian.regionGram Ω L)
        = (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j) *
          SphereLib.Slepian.regionGram Ω L := by
      simp only [mul_assoc]
    have e2 : (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j)
        = SphereLib.Slepian.regionGram Ω L *
          (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j) := by
      simp only [mul_assoc]
    rw [e1, e2]
    exact Matrix.trace_mul_comm _ _
  have hA : (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
      SphereLib.Slepian.regionGram Ω L)ᴴ
      = (SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ωᶜ L *
        dmW L j) := by
    simp only [Matrix.conjTranspose_mul, gram_herm, dmW_herm, mul_assoc]
  have htr := congrArg Matrix.trace hA
  rw [Matrix.trace_conjTranspose] at htr
  have hre := congrArg Complex.re htr
  simp only [re_star] at hre
  have key : (dmW L j * SphereLib.Slepian.regionGram Ωᶜ L * dmW L k *
      SphereLib.Slepian.regionGram Ω L).trace.re
      = (dmW L k * SphereLib.Slepian.regionGram Ωᶜ L * dmW L j *
        SphereLib.Slepian.regionGram Ω L).trace.re := by
    rw [hre, hcyc]
  rw [kap_eq, kap_eq]
  exact key

theorem tval_symm (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) :
    tval Ω L u v = tval Ω L v u := by
  have e1 : tval Ω L u v = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (u j * v k) * kap Ω L j k :=
    trace_expand_re Ω L u v
  have e2 : tval Ω L v u = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (v j * u k) * kap Ω L j k :=
    trace_expand_re Ω L v u
  rw [e1, e2]
  have hswap : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (v j * u k) * kap Ω L j k)
      = (∑ a ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ b ∈ Finset.range (SphereLib.Slepian.shellCount L), (v b * u a) * kap Ω L b a) :=
    Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [mul_comm (v b) (u a), kap_symm Ω L b a]

theorem dmT_eq (L : ℕ) (u : ℕ → ℝ) :
    dmT L u = SphereLib.Slepian.degreeMultiplier L
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        u j * SphereLib.Slepian.shellWeight L j l) := by
  rw [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_sum L
      (Finset.range (SphereLib.Slepian.shellCount L))
      (fun j l => u j * SphereLib.Slepian.shellWeight L j l)]
  simp only [SphereLib.Internal.Crossing.SubshellMomentMassBound.dm_scale]
  rfl

theorem tval_eq_trace (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) :
    tval Ω L u v = (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqT Ω L
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        u j * SphereLib.Slepian.shellWeight L j l)
      (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        v j * SphereLib.Slepian.shellWeight L j l)).re := by
  unfold tval
  rw [dmT_eq, dmT_eq]
  rfl

theorem tval_mixed (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    2 * tval Ω L u v ≤ tval Ω L u u + tval Ω L v v := by
  rw [tval_eq_trace, tval_eq_trace, tval_eq_trace]
  exact SphereLib.Internal.Crossing.SubshellMomentMassBound.submass_mixed Ω L
    (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      u j * SphereLib.Slepian.shellWeight L j l)
    (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      v j * SphereLib.Slepian.shellWeight L j l) hΩ

theorem tval_self_nonneg (Ω : Set (ℝ × ℝ)) (L : ℕ) (u : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    0 ≤ tval Ω L u u := by
  have h1 := tval_mixed Ω L u (fun j => - u j) hΩ
  have h2 : tval Ω L u (fun j => - u j) = - tval Ω L u u := by
    have h := tval_smul_right Ω L (-1) u u
    rw [neg_one_mul] at h
    have h' : (fun j => (-1 : ℝ) * u j) = (fun j => - u j) := by funext j; ring
    rw [h'] at h
    exact h
  have h3 : tval Ω L (fun j => - u j) (fun j => - u j) = tval Ω L u u := by
    have h := tval_smul_left Ω L (-1) (fun j => - u j) u
    have h' : tval Ω L (fun j => (-1 : ℝ) * - u j) u = tval Ω L u u := by
      have h'' : (fun j => (-1 : ℝ) * - u j) = u := by funext j; ring
      rw [h'']
    rw [← h']
    have h4 := tval_smul_right Ω L (-1) (fun j => - u j) u
    rw [neg_one_mul] at h4
    have h5 : (fun j => (-1 : ℝ) * u j) = (fun j => - u j) := by funext j; ring
    rw [h5] at h4
    rw [h, h4]
    ring
  rw [h2, h3] at h1
  linarith

theorem tval_abs_le (Ω : Set (ℝ × ℝ)) (L : ℕ) (u v : ℕ → ℝ) (hΩ : MeasurableSet Ω) :
    |tval Ω L u v| ≤ Real.sqrt (tval Ω L u u) * Real.sqrt (tval Ω L v v) := by
  have hau : 0 ≤ tval Ω L u u := tval_self_nonneg Ω L u hΩ
  have hav : 0 ≤ tval Ω L v v := tval_self_nonneg Ω L v hΩ
  have hquad : ∀ t : ℝ, 0 ≤ tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j) := by
    intro t
    exact tval_self_nonneg Ω L (fun j => t * u j + v j) hΩ
  have hexp : ∀ t : ℝ, tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j)
      = t * t * tval Ω L u u + 2 * t * tval Ω L u v + tval Ω L v v := by
    intro t
    have h1 : tval Ω L (fun j => t * u j + v j) (fun j => t * u j + v j)
        = tval Ω L (fun j => t * u j) (fun j => t * u j)
          + tval Ω L (fun j => t * u j) v
          + tval Ω L v (fun j => t * u j)
          + tval Ω L v v := by
      rw [tval_add_left, tval_add_right, tval_add_right]
      ring
    have h2 : tval Ω L (fun j => t * u j) (fun j => t * u j) = t * t * tval Ω L u u := by
      rw [tval_smul_left, tval_smul_right]
      ring
    have h3 : tval Ω L (fun j => t * u j) v = t * tval Ω L u v := tval_smul_left Ω L t u v
    have h4 : tval Ω L v (fun j => t * u j) = t * tval Ω L u v := by
      rw [tval_smul_right, tval_symm]
    rw [h1, h2, h3, h4]
    ring
  by_cases haz : tval Ω L u u = 0
  · by_contra hn
    set c := tval Ω L u v
    set b := tval Ω L v v
    by_cases hcz : c = 0
    · rw [haz, hcz, Real.sqrt_zero, zero_mul, abs_zero] at hn
      exact absurd hn (by norm_num)
    · have hb1 := hquad (-(b + 1) / c)
      rw [hexp, haz, mul_zero, zero_add] at hb1
      have hcalc : (2 * (-(b + 1) / c) * c + b) = -(2 * (b + 1)) + b := by
        field_simp [hcz]
        try ring
      rw [hcalc] at hb1
      exact absurd hb1 (by nlinarith [hav])
  · have hpos : 0 < tval Ω L u u := lt_of_not_ge (fun h => haz (le_antisymm h hau))
    have hdisc : (tval Ω L u v) ^ 2 ≤ tval Ω L u u * tval Ω L v v := by
      set a := tval Ω L u u
      set b := tval Ω L v v
      set c := tval Ω L u v
      have hpoly : ∀ t : ℝ, 0 ≤ t * t * a + 2 * t * c + b := by
        intro t
        have := hquad t
        rw [hexp t] at this
        exact this
      have h1 := hpoly (- c / a)
      have h2 : (- c / a) * (- c / a) * a + 2 * (- c / a) * c + b = b - c * c / a := by
        field_simp [hpos.ne']
        try ring
      rw [h2] at h1
      have h3 : c ^ 2 ≤ a * b := by
        have : c * c / a ≤ b := by linarith
        have ha : 0 < a := hpos
        rw [div_le_iff₀ ha] at this
        nlinarith
      exact h3
    have hsq := Real.sqrt_le_sqrt hdisc
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hau] at hsq
    exact hsq

theorem dmT_eq' (L : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hsub : S ⊆ Finset.range (SphereLib.Slepian.shellCount L))
    (heq : ∀ j ∈ S, u j = t j) (hz : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      j ∉ S → u j = 0) :
    dmT L u = SphereLib.Slepian.degreeMultiplier L
      (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) := by
  rw [dmT_eq]
  congr 1
  funext l
  have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      u j * SphereLib.Slepian.shellWeight L j l)
      = ∑ j ∈ S, u j * SphereLib.Slepian.shellWeight L j l := by
    have hz' : ∀ x ∈ Finset.range (SphereLib.Slepian.shellCount L), x ∉ S →
        u x * SphereLib.Slepian.shellWeight L x l = 0 := by
      intro x hx hxs
      rw [hz x hx hxs, zero_mul]
    exact (Finset.sum_subset hsub hz').symm
  rw [hsum]
  exact Finset.sum_congr rfl (fun j hj => by rw [heq j hj])

theorem tval_self_le : ∃ C : ℝ, ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ) (S : Finset ℕ)
    (t : ℕ → ℝ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    S ⊆ Finset.range (SphereLib.Slepian.shellCount L) →
    (∀ j ∈ S, 0 ≤ t j ∧ t j ≤ 1) →
    tval Ω L (fun j => if j ∈ S then t j else 0)
        (fun j => if j ∈ S then t j else 0)
      ≤ C * P * ((L : ℝ) + 1) * S.card := by
  obtain ⟨C, hC⟩ := SphereLib.Internal.Crossing.SubshellMomentMassBound.main
  refine ⟨C, ?_⟩
  intro Ω P L S t hΩ hP hcb hsub hbd
  classical
  have h1 := hC Ω P L S t hΩ hP hcb hbd
  have hdm : dmT L (fun j => if j ∈ S then t j else 0)
      = SphereLib.Slepian.degreeMultiplier L
        (fun l => ∑ j ∈ S, t j * SphereLib.Slepian.shellWeight L j l) := by
    refine dmT_eq' L (fun j => if j ∈ S then t j else 0) S t hsub (fun j hj => ?_)
      (fun j hj hns => ?_)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hns]
  unfold tval
  rw [hdm]
  exact h1
/-! ### increment 8: top-shell set, supports, and counts
Reworked (2026-12-04): all `omega` calls avoid variable-times-variable products by
eliminating the products with explicit `Nat` rewrites before the final step. -/

theorem shellCount_le_stQ_mul (L : ℕ) :
    SphereLib.Slepian.shellCount L ≤ stQ L * stM L := by
  have hM : 0 < stM L := stM_pos L
  have hM1 : 1 ≤ stM L := Nat.succ_le_of_lt hM
  have hq : stQ L = (SphereLib.Slepian.shellCount L + stM L - 1) / stM L := rfl
  rw [hq]
  have hsub : SphereLib.Slepian.shellCount L + stM L - 1
      = SphereLib.Slepian.shellCount L + (stM L - 1) := by omega
  rw [hsub]
  have hlt : SphereLib.Slepian.shellCount L + stM L - 1
      < stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L + 1) :=
    Nat.lt_mul_div_succ (SphereLib.Slepian.shellCount L + stM L - 1) hM
  have hmul : stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L + 1)
      = stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + stM L := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hmul] at hlt
  have hadd : stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + stM L
      = stM L * ((SphereLib.Slepian.shellCount L + stM L - 1) / stM L) + (stM L - 1) + 1 := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hM1]
  rw [hadd, hsub] at hlt
  have hle : SphereLib.Slepian.shellCount L + (stM L - 1)
      ≤ stM L * ((SphereLib.Slepian.shellCount L + (stM L - 1)) / stM L) + (stM L - 1) :=
    Nat.le_of_lt_add_one hlt
  have hfin : SphereLib.Slepian.shellCount L
      ≤ stM L * ((SphereLib.Slepian.shellCount L + (stM L - 1)) / stM L) :=
    Nat.add_le_add_iff_right.1 hle
  rw [Nat.mul_comm]
  exact hfin

theorem tOf_eq_zero_of_left (L a j : ℕ) (h : j + stB L ≤ a * stM L) : tOf L a j = 0 := by
  unfold tOf
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul] at h
    have hb := stB_pos' L
    omega
  · have ha' : a + 1 ≠ 0 := by omega
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have h2 : j + stB L ≤ (a + 1) * stM L := le_trans h hstep
    by_cases hq : a < stQ L
    · by_cases hq' : a + 1 < stQ L
      · rw [stH_eq_zero L a j ha hq h, stH_eq_zero L (a + 1) j ha' hq' h2, sub_self]
      · rw [stH_eq_zero L a j ha hq h, h02 L (a + 1) j (Nat.not_lt.mp hq'), sub_zero]
    · rw [h02 L a j (Nat.not_lt.mp hq)]
      by_cases hq' : a + 1 < stQ L
      · rw [stH_eq_zero L (a + 1) j ha' hq' h2, sub_zero]
      · rw [h02 L (a + 1) j (Nat.not_lt.mp hq'), sub_zero]

theorem tOf_eq_zero_of_right (L a j : ℕ) (h : a + 1 < stQ L)
    (h2 : (a + 1) * stM L + 2 * stB L ≤ j + stB L) : tOf L a j = 0 := by
  unfold tOf
  have ha' : a + 1 ≠ 0 := by omega
  have hsa : stH L (a + 1) j = 1 := stH_eq_one L (a + 1) j ha' h h2
  by_cases ha : a = 0
  · subst ha
    rw [hsa, h01 L j, sub_self]
  · have hq : a < stQ L := by omega
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have h1 : a * stM L + 2 * stB L ≤ j + stB L :=
      le_trans (Nat.add_le_add_right hstep (2 * stB L)) h2
    rw [hsa, stH_eq_one L a j ha hq h1, sub_self]

theorem tOf_supp_left (L a j : ℕ) (h : 0 < tOf L a j) : a * stM L < j + stB L := by
  by_contra hn
  have hle : j + stB L ≤ a * stM L := le_of_not_gt hn
  have := tOf_eq_zero_of_left L a j hle
  exact absurd this (ne_of_gt h)

theorem tOf_supp_right (L a j : ℕ) (hj : j < SphereLib.Slepian.shellCount L) (ha : a < stQ L)
    (h : 0 < tOf L a j) : j + stB L < (a + 1) * stM L + 2 * stB L := by
  by_contra hn
  have hle : (a + 1) * stM L + 2 * stB L ≤ j + stB L := le_of_not_gt hn
  by_cases hq : a + 1 < stQ L
  · have := tOf_eq_zero_of_right L a j hq hle
    exact absurd this (ne_of_gt h)
  · have heq : a + 1 = stQ L := by omega
    have h2 : stQ L * stM L + 2 * stB L ≤ j + stB L := by
      rw [← heq]
      exact hle
    have h2b : (2 : ℕ) * stB L = stB L + stB L := Nat.two_mul _
    rw [h2b, ← Nat.add_assoc] at h2
    have h3 : stQ L * stM L + stB L ≤ j := Nat.add_le_add_iff_right.1 h2
    have h4 : stQ L * stM L ≤ j := le_trans (Nat.le_add_right _ _) h3
    have hcount := shellCount_le_stQ_mul L
    have h5 : SphereLib.Slepian.shellCount L ≤ j := le_trans hcount h4
    exact absurd hj (not_lt.mpr h5)


theorem stTopSet_mem (L j : ℕ) (h : j ∈ stTopSet L) :
    j < SphereLib.Slepian.shellCount L ∧ ¬ (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4 := by
  simpa [stTopSet] using h

theorem stTopSet_card (L : ℕ) : (stTopSet L).card ≤ 2 := by
  have hss : stTopSet L ⊆ Finset.Ico (SphereLib.Slepian.shellCount L - 2)
      (SphereLib.Slepian.shellCount L) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := stTopSet_mem L j hj
    have hcast : ((L:ℝ) + 1) < (2:ℝ) ^ j * 4 := by
      have : ((L:ℝ) + 1) / 4 < (2:ℝ) ^ j := lt_of_not_ge hj2
      rw [div_lt_iff₀ (by norm_num)] at this
      simpa using this
    have hcast2 : ((2:ℝ) ^ (j + 2)) = (2:ℝ) ^ j * 4 := by
      rw [pow_add, pow_two]
      norm_num
    have h3 : (L:ℝ) + 1 < (2:ℝ) ^ (j + 2) := by
      rw [hcast2]
      exact hcast
    have hnat : L + 1 < 2 ^ (j + 2) := by exact_mod_cast h3
    have hlog : Nat.log 2 (L + 1) < j + 2 :=
      Nat.log_lt_of_lt_pow (by omega : L + 1 ≠ 0) hnat
    have hcount : SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) :=
      SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L
    simp only [Finset.mem_Ico]
    omega
  have hIco : (Finset.Ico (SphereLib.Slepian.shellCount L - 2)
      (SphereLib.Slepian.shellCount L)).card ≤ 2 := by
    rw [Nat.card_Ico]
    omega
  exact le_trans (Finset.card_le_card hss) hIco

theorem tOf_supp_card (L a : ℕ) :
    ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0)).card
      ≤ stM L + 2 * stB L + 2 := by
  classical
  by_cases ha : a < stQ L
  · have hss : ((Finset.range (SphereLib.Slepian.shellCount L)).filter (fun j => tOf L a j ≠ 0))
      ⊆ Finset.Ico (a * stM L + 1 - stB L) ((a + 1) * stM L + stB L) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hpos : 0 < tOf L a j := lt_of_not_ge (fun h => hj2 (le_antisymm h (tOf_nonneg L a j)))
      have h1 : a * stM L < j + stB L := tOf_supp_left L a j hpos
      have h2 : j + stB L < (a + 1) * stM L + 2 * stB L :=
        tOf_supp_right L a j hj1 ha hpos
      simp only [Finset.mem_Ico]
      constructor
      · omega
      · omega
    have hIco : (Finset.Ico (a * stM L + 1 - stB L) ((a + 1) * stM L + stB L)).card
        = ((a + 1) * stM L + stB L) - (a * stM L + 1 - stB L) := Nat.card_Ico _ _
    have hstep : a * stM L ≤ (a + 1) * stM L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right _ _
    have hIco2 : ((a + 1) * stM L + stB L) - (a * stM L + 1 - stB L) ≤ stM L + 2 * stB L + 2 := by
      generalize hg : a * stM L = u
      have hy : (a + 1) * stM L = u + stM L := by
        rw [Nat.add_mul, Nat.one_mul, hg]
      rw [hy]
      omega
    have := Finset.card_le_card hss
    rw [hIco] at this
    omega
  · have hz : ∀ j : ℕ, tOf L a j = 0 := by
      intro j
      unfold tOf
      have h1 : stH L a j = 0 := h02 L a j (Nat.not_lt.mp ha)
      have h2 : stH L (a + 1) j = 0 := by
        have : stQ L ≤ a + 1 := le_trans (Nat.not_lt.mp ha) (Nat.le_succ a)
        exact h02 L (a + 1) j this
      rw [h1, h2, sub_zero]
    have hempty : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun j => tOf L a j ≠ 0)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro j hj
      simp only [Finset.mem_filter] at hj
      exact absurd (hz j) hj.2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

theorem win_sum_le (L N : ℕ) :
    (∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℝ) else 0)) ≤ ((2 * stB L + 1) * stQ L) := by
  classical
  have h1 : ((Finset.range N).filter (fun j => stWinAny L j)).card
      = ∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0) :=
    Finset.card_filter _ _
  have h2 := win_card L N
  have h3 : (∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0))
      ≤ (2 * stB L + 1) * stQ L := by
    rw [← h1]
    exact h2
  have h5 : (∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℝ) else 0))
      = ((∑ j ∈ Finset.range N, (if stWinAny L j then (1:ℕ) else 0)) : ℝ) := by
    push_cast
    rfl
  rw [h5]
  exact_mod_cast h3

theorem near_count (L j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0)) ≤ 3 := by
  classical
  have hss : (Finset.range (SphereLib.Slepian.shellCount L)).filter
        (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j)
      ⊆ Finset.Ico (j - 1) (j + 2) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨_, hh⟩ := hk
    simp only [Finset.mem_Ico]
    omega
  have hIco : (Finset.Ico (j - 1) (j + 2)).card ≤ 3 := by rw [Nat.card_Ico]; omega
  have hcard : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j)).card ≤ 3 :=
    le_trans (Finset.card_le_card hss) hIco
  have hsum : ((Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j)).card
      = ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℕ) else 0) :=
    Finset.card_filter _ _
  rw [hsum] at hcard
  have hre : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0))
      = ((∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℕ) else 0)) : ℝ) := by
    push_cast
    rfl
  rw [hre]
  exact_mod_cast hcard
/-! ### increment 8b (rewritten 2026-12-04): per-shell geometric sums and window counts
The four `*_right` / `*_left` lemmas are the per-shell geometric sums; `win_pull_gen`
factors a window indicator out of a sum; the last three lemmas are the near / band / far
double-sum counts used by the `n = 1` estimate. -/

theorem geom_sum_inv_two (n : ℕ) : (∑ k ∈ Finset.range n, ((2:ℝ) ^ k)⁻¹) ≤ 2 := by
  have hpow : ∀ k : ℕ, ((2:ℝ) ^ k)⁻¹ = ((2:ℝ)⁻¹) ^ k := fun k => (inv_pow (2:ℝ) k).symm
  have hsum : (∑ k ∈ Finset.range n, ((2:ℝ) ^ k)⁻¹) = ∑ k ∈ Finset.range n, ((2:ℝ)⁻¹) ^ k :=
    Finset.sum_congr rfl (fun k _ => hpow k)
  rw [hsum, geom_sum_eq (by norm_num : ((2:ℝ)⁻¹) ≠ 1) n]
  have a1 : ((2:ℝ)⁻¹) ^ n - 1 = -(1 - ((2:ℝ)⁻¹) ^ n) := by ring
  have a2 : ((2:ℝ)⁻¹) - 1 = -(1 - (2:ℝ)⁻¹) := by ring
  rw [a1, a2, neg_div_neg_eq]
  have hq0 : (0:ℝ) ≤ 1 - (2:ℝ)⁻¹ ^ n := by
    have h1 : ((2:ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h4 : (1 - ((2:ℝ)⁻¹) ^ n) / (1 - (2:ℝ)⁻¹) ≤ 1 / (1 - (2:ℝ)⁻¹) :=
    div_le_div_of_nonneg_right
      (by have := pow_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) n; linarith)
      (by norm_num)
  have h5 : (1:ℝ) / (1 - (2:ℝ)⁻¹) = 2 := by norm_num
  linarith

/-- Sum of `2^{-(k-j)}` over `k` with `2 ≤ k - j < 2b`: at most `2`. -/
theorem band_right (L j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0)) ≤ 2 := by
  classical
  have hsum : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      = ∑ k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun k => 2 ≤ k - j ∧ k - j < 2 * stB L), ((2:ℝ) ^ (k - j))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  set s : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => 2 ≤ k - j ∧ k - j < 2 * stB L) with hs
  have hinj : Set.InjOn (fun k => k - j) (s : Set ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ s := by simpa using ha
    have hb' : b ∈ s := by simpa using hb
    rw [hs] at ha' hb'
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : a - j = b - j := h
    omega
  have himg : (∑ k ∈ s, ((2:ℝ) ^ (k - j))⁻¹)
      = ∑ d ∈ Finset.image (fun k => k - j) s, ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => k - j) s ⊆ Finset.range (2 * stB L) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.2 hk.2.2
  have hle : (∑ d ∈ Finset.image (fun k => k - j) s, ((2:ℝ) ^ d)⁻¹)
      ≤ ∑ d ∈ Finset.range (2 * stB L), ((2:ℝ) ^ d)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  exact le_trans hle (geom_sum_inv_two (2 * stB L))

/-- Mirror of `band_right`: `2 ≤ j - k < 2b`. -/
theorem band_left (L j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 ≤ j - k ∧ j - k < 2 * stB L then ((2:ℝ) ^ (j - k))⁻¹ else 0)) ≤ 2 := by
  classical
  have hsum : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 ≤ j - k ∧ j - k < 2 * stB L then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      = ∑ k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun k => 2 ≤ j - k ∧ j - k < 2 * stB L), ((2:ℝ) ^ (j - k))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  set s : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => 2 ≤ j - k ∧ j - k < 2 * stB L) with hs
  have hinj : Set.InjOn (fun k => j - k) (s : Set ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ s := by simpa using ha
    have hb' : b ∈ s := by simpa using hb
    rw [hs] at ha' hb'
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : j - a = j - b := h
    omega
  have himg : (∑ k ∈ s, ((2:ℝ) ^ (j - k))⁻¹)
      = ∑ d ∈ Finset.image (fun k => j - k) s, ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => j - k) s ⊆ Finset.range (2 * stB L) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range.2 hk.2.2
  have hle : (∑ d ∈ Finset.image (fun k => j - k) s, ((2:ℝ) ^ d)⁻¹)
      ≤ ∑ d ∈ Finset.range (2 * stB L), ((2:ℝ) ^ d)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  exact le_trans hle (geom_sum_inv_two (2 * stB L))

/-- Sum of `2^{-(k-j)}` over `k` with `2b ≤ k - j`: at most `2 * 2^{-2b}`. -/
theorem far_right (L j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
  classical
  have hsum : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      = ∑ k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun k => 2 * stB L ≤ k - j), ((2:ℝ) ^ (k - j))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  set s : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => 2 * stB L ≤ k - j) with hs
  have hsplit : ∀ k ∈ s, ((2:ℝ) ^ (k - j))⁻¹
      = ((2:ℝ) ^ (2 * stB L))⁻¹ * ((2:ℝ) ^ (k - j - 2 * stB L))⁻¹ := by
    intro k hk
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    have hpp : k - j = 2 * stB L + (k - j - 2 * stB L) := by
      rw [Nat.add_comm]
      exact (Nat.sub_add_cancel hk.2).symm
    have hpow : (2:ℝ) ^ (k - j) = (2:ℝ) ^ (2 * stB L) * (2:ℝ) ^ (k - j - 2 * stB L) := by
      conv_lhs => rw [hpp]
      rw [pow_add]
    rw [hpow, mul_inv]
  have hfactor : (∑ k ∈ s, ((2:ℝ) ^ (k - j))⁻¹)
      = ((2:ℝ) ^ (2 * stB L))⁻¹ * (∑ k ∈ s, ((2:ℝ) ^ (k - j - 2 * stB L))⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => hsplit k hk)
  rw [hfactor]
  have hinj : Set.InjOn (fun k => k - j - 2 * stB L) (s : Set ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ s := by simpa using ha
    have hb' : b ∈ s := by simpa using hb
    rw [hs] at ha' hb'
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : a - j - 2 * stB L = b - j - 2 * stB L := h
    have hbpos : 0 < stB L := stB_pos' L
    omega
  have himg : (∑ k ∈ s, ((2:ℝ) ^ (k - j - 2 * stB L))⁻¹)
      = ∑ d ∈ Finset.image (fun k => k - j - 2 * stB L) s, ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => k - j - 2 * stB L) s
      ⊆ Finset.range (SphereLib.Slepian.shellCount L) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    have h1 : k - j - 2 * stB L ≤ k :=
      le_trans (Nat.sub_le (k - j) (2 * stB L)) (Nat.sub_le k j)
    exact Finset.mem_range.2 (lt_of_le_of_lt h1 hk.1)
  have hle : (∑ d ∈ Finset.image (fun k => k - j - 2 * stB L) s, ((2:ℝ) ^ d)⁻¹)
      ≤ ∑ d ∈ Finset.range (SphereLib.Slepian.shellCount L), ((2:ℝ) ^ d)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have h2 := geom_sum_inv_two (SphereLib.Slepian.shellCount L)
  have h4 : ((2:ℝ) ^ (2 * stB L))⁻¹
      * (∑ d ∈ Finset.range (SphereLib.Slepian.shellCount L), ((2:ℝ) ^ d)⁻¹)
      ≤ ((2:ℝ) ^ (2 * stB L))⁻¹ * 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : ((2:ℝ) ^ (2 * stB L))⁻¹ * 2 = 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := by ring
  rw [h5] at h4
  exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) h4

/-- Mirror of `far_right`: `2b ≤ j - k`. -/
theorem far_left (L j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      ≤ 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
  classical
  have hsum : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      = ∑ k ∈ (Finset.range (SphereLib.Slepian.shellCount L)).filter
          (fun k => 2 * stB L ≤ j - k), ((2:ℝ) ^ (j - k))⁻¹ :=
    (Finset.sum_filter _ _).symm
  rw [hsum]
  set s : Finset ℕ := (Finset.range (SphereLib.Slepian.shellCount L)).filter
      (fun k => 2 * stB L ≤ j - k) with hs
  have hsplit : ∀ k ∈ s, ((2:ℝ) ^ (j - k))⁻¹
      = ((2:ℝ) ^ (2 * stB L))⁻¹ * ((2:ℝ) ^ (j - k - 2 * stB L))⁻¹ := by
    intro k hk
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    have hpp : j - k = 2 * stB L + (j - k - 2 * stB L) := by
      rw [Nat.add_comm]
      exact (Nat.sub_add_cancel hk.2).symm
    have hpow : (2:ℝ) ^ (j - k) = (2:ℝ) ^ (2 * stB L) * (2:ℝ) ^ (j - k - 2 * stB L) := by
      conv_lhs => rw [hpp]
      rw [pow_add]
    rw [hpow, mul_inv]
  have hfactor : (∑ k ∈ s, ((2:ℝ) ^ (j - k))⁻¹)
      = ((2:ℝ) ^ (2 * stB L))⁻¹ * (∑ k ∈ s, ((2:ℝ) ^ (j - k - 2 * stB L))⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => hsplit k hk)
  rw [hfactor]
  have hinj : Set.InjOn (fun k => j - k - 2 * stB L) (s : Set ℕ) := by
    intro a ha b hb h
    have ha' : a ∈ s := by simpa using ha
    have hb' : b ∈ s := by simpa using hb
    rw [hs] at ha' hb'
    simp only [Finset.mem_filter, Finset.mem_range] at ha' hb'
    have h' : j - a - 2 * stB L = j - b - 2 * stB L := h
    have hbpos : 0 < stB L := stB_pos' L
    omega
  have himg : (∑ k ∈ s, ((2:ℝ) ^ (j - k - 2 * stB L))⁻¹)
      = ∑ d ∈ Finset.image (fun k => j - k - 2 * stB L) s, ((2:ℝ) ^ d)⁻¹ :=
    (Finset.sum_image (f := fun d => ((2:ℝ) ^ d)⁻¹) hinj).symm
  rw [himg]
  have hsub : Finset.image (fun k => j - k - 2 * stB L) s
      ⊆ Finset.range (j + 1) := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hk
    have h1 : j - k - 2 * stB L ≤ j - k := Nat.sub_le (j - k) (2 * stB L)
    have h2 : j - k ≤ j := Nat.sub_le j k
    exact Finset.mem_range.2 (lt_of_le_of_lt (le_trans h1 h2) (Nat.lt_succ_self j))
  have hle : (∑ d ∈ Finset.image (fun k => j - k - 2 * stB L) s, ((2:ℝ) ^ d)⁻¹)
      ≤ ∑ d ∈ Finset.range (j + 1), ((2:ℝ) ^ d)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have h2 := geom_sum_inv_two (j + 1)
  have h4 : ((2:ℝ) ^ (2 * stB L))⁻¹
      * (∑ d ∈ Finset.range (j + 1), ((2:ℝ) ^ d)⁻¹)
      ≤ ((2:ℝ) ^ (2 * stB L))⁻¹ * 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : ((2:ℝ) ^ (2 * stB L))⁻¹ * 2 = 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := by ring
  rw [h5] at h4
  exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) h4

/-- A window indicator of the outer variable pulls out of the inner sum. -/
theorem win_pull_gen (L : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (if P k ∧ stWinAny L j then f k else 0))
    = (if stWinAny L j then (1:ℝ) else 0) *
      (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), (if P k then f k else 0)) := by
  classical
  by_cases hp : stWinAny L j
  · have h1 : (if stWinAny L j then (1:ℝ) else 0) = 1 := ite_eq_left hp
    rw [h1, one_mul]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hq : P k
    · rw [ite_eq_left ⟨hq, hp⟩, ite_eq_left hq]
    · rw [ite_eq_right (fun h => hq h.1), ite_eq_right hq]
  · have h1 : (if stWinAny L j then (1:ℝ) else 0) = 0 := ite_eq_right hp
    rw [h1, zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hq : P k
    · rw [ite_eq_right (fun h => hp h.2)]
    · rw [ite_eq_right (fun h => hq h.1)]

/-- The near pair count with the window condition: at most `6W`. -/
theorem near_win_sum (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k)
         then (1:ℝ) else 0)) ≤ 6 * ((2 * stB L + 1) * stQ L) := by
  classical
  have hsplit : ∀ j k : ℕ,
      (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0)
      ≤ (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0)
        + (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0) := by
    intro j k
    by_cases hp : (j = k ∨ j + 1 = k ∨ k + 1 = j)
    · by_cases hq : stWinAny L j
      · by_cases hr : stWinAny L k
        · rw [ite_eq_left ⟨hp, Or.inl hq⟩, ite_eq_left ⟨hp, hq⟩, ite_eq_left ⟨hp, hr⟩]; norm_num
        · rw [ite_eq_left ⟨hp, Or.inl hq⟩, ite_eq_left ⟨hp, hq⟩, ite_eq_right (fun h => hr h.2)]; norm_num
      · by_cases hr : stWinAny L k
        · rw [ite_eq_left ⟨hp, Or.inr hr⟩, ite_eq_right (fun h => hq h.2), ite_eq_left ⟨hp, hr⟩]; norm_num
        · rw [ite_eq_right (fun h => (h.2).elim (fun x => hq x) (fun x => hr x)),
            ite_eq_right (fun h => hq h.2), ite_eq_right (fun h => hr h.2)]
          norm_num
    · have hnn : ∀ (z : ℕ), ¬ ((j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L z) := by
        intro z hz
        exact hp hz.1
      rw [ite_eq_right (fun h => hp h.1), ite_eq_right (hnn j), ite_eq_right (hnn k)]
      norm_num
  have hB : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ((if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0)
          + (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0)))
      = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0)) := by
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  have hA' : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0))
      ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0)
            + (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0)) :=
    Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hsplit j k))
  have hA := le_trans hA' (le_of_eq hB)
  have hB1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0))
      ≤ 3 * ((2 * stB L + 1) * stQ L) := by
    have hi : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0))
        = (if stWinAny L j then (1:ℝ) else 0) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0)) :=
      fun j _ => win_pull_gen L (fun k => j = k ∨ j + 1 = k ∨ k + 1 = j) (fun _ => (1:ℝ)) j
    have hi' := Finset.sum_congr rfl hi
    rw [hi']
    have h3 : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0))
          ≤ (if stWinAny L j then (1:ℝ) else 0) * 3 := by
      intro j hj
      exact mul_le_mul_of_nonneg_left (near_count L j)
        (by by_cases h : stWinAny L j <;> simp [h])
    have h4 := Finset.sum_le_sum h3
    have h5 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0) * 3)
        = 3 * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if stWinAny L j then (1:ℝ) else 0)) := by
      rw [← Finset.sum_mul, mul_comm]
    rw [h5] at h4
    have h6 := win_sum_le L (SphereLib.Slepian.shellCount L)
    have h7 : (3:ℝ) * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0)) ≤ 3 * ((2 * stB L + 1) * stQ L) :=
      mul_le_mul_of_nonneg_left h6 (by norm_num)
    exact le_trans h4 h7
  have hB2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0))
      ≤ 3 * ((2 * stB L + 1) * stQ L) := by
    have hsw : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0))
        = (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0)) :=
      Finset.sum_comm
    rw [hsw]
    have hs : ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0))
        = (if stWinAny L k then (1:ℝ) else 0) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0)) :=
      fun k _ => win_pull_gen L (fun j => j = k ∨ j + 1 = k ∨ k + 1 = j) (fun _ => (1:ℝ)) k
    have hi' := Finset.sum_congr rfl hs
    rw [hi']
    have hnc : ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0)) ≤ 3 := by
      intro k hk
      have heq : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0))
          = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if k = j ∨ k + 1 = j ∨ j + 1 = k then (1:ℝ) else 0)) :=
        Finset.sum_congr rfl (fun j _ => if_congr
          ⟨fun h => by rcases h with h | h | h <;> omega,
           fun h => by rcases h with h | h | h <;> omega⟩ rfl rfl)
      rw [heq]
      exact near_count L k
    have h3 : ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j = k ∨ j + 1 = k ∨ k + 1 = j then (1:ℝ) else 0))
          ≤ (if stWinAny L k then (1:ℝ) else 0) * 3 := by
      intro k hk
      exact mul_le_mul_of_nonneg_left (hnc k hk)
        (by by_cases h : stWinAny L k <;> simp [h])
    have h4 := Finset.sum_le_sum h3
    have h5 : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0) * 3)
        = 3 * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if stWinAny L k then (1:ℝ) else 0)) := by
      rw [← Finset.sum_mul, mul_comm]
    rw [h5] at h4
    have h6 := win_sum_le L (SphereLib.Slepian.shellCount L)
    have h7 : (3:ℝ) * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0)) ≤ 3 * ((2 * stB L + 1) * stQ L) :=
      mul_le_mul_of_nonneg_left h6 (by norm_num)
    exact le_trans h4 h7
  calc (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k)
         then (1:ℝ) else 0))
      ≤ (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L j then (1:ℝ) else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ stWinAny L k then (1:ℝ) else 0)) := hA
    _ ≤ 3 * ((2 * stB L + 1) * stQ L) + 3 * ((2 * stB L + 1) * stQ L) := add_le_add hB1 hB2
    _ = 6 * ((2 * stB L + 1) * stQ L) := by ring

/-- The band pair count with the window condition and decay: at most `4W`. -/
theorem band_win_sum (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
         then ((2:ℝ) ^ (k - j))⁻¹ else 0)) ≤ 4 * ((2 * stB L + 1) * stQ L) := by
  classical
  have hsplit : ∀ j k : ℕ,
      (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
        then ((2:ℝ) ^ (k - j))⁻¹ else 0)
      ≤ (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0)
        + (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0) := by
    intro j k
    by_cases hp : 2 ≤ k - j ∧ k - j < 2 * stB L
    · by_cases hq : stWinAny L j
      · by_cases hr : stWinAny L k
        · rw [ite_eq_left ⟨hp, Or.inl hq⟩, ite_eq_left ⟨hp, hq⟩, ite_eq_left ⟨hp, hr⟩]
          have : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
          linarith
        · rw [ite_eq_left ⟨hp, Or.inl hq⟩, ite_eq_left ⟨hp, hq⟩,
            ite_eq_right (fun h => hr h.2)]
          have : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
          linarith
      · by_cases hr : stWinAny L k
        · rw [ite_eq_left ⟨hp, Or.inr hr⟩, ite_eq_right (fun h => hq h.2),
            ite_eq_left ⟨hp, hr⟩]
          have : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
          linarith
        · rw [ite_eq_right (fun h => (h.2).elim (fun x => hq x) (fun x => hr x)),
            ite_eq_right (fun h => hq h.2), ite_eq_right (fun h => hr h.2)]
          norm_num
    · have hnn : ∀ z : ℕ, ¬ ((2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L z) := by
        intro z hz
        exact hp hz.1
      rw [ite_eq_right (fun h => hp h.1), ite_eq_right (hnn j), ite_eq_right (hnn k)]
      norm_num
  have hB : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ((if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0)
          + (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0)))
      = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0)) := by
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  have hA' : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
         then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ((if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0)
            + (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0)) :=
    Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hsplit j k))
  have hA := le_trans hA' (le_of_eq hB)
  have hB1 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ 2 * ((2 * stB L + 1) * stQ L) := by
    have hi : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        = (if stWinAny L j then (1:ℝ) else 0) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0)) :=
      fun j _ => win_pull_gen L (fun k => 2 ≤ k - j ∧ k - j < 2 * stB L)
        (fun k => ((2:ℝ) ^ (k - j))⁻¹) j
    have hi' := Finset.sum_congr rfl hi
    rw [hi']
    have h3 : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0) *
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0))
          ≤ (if stWinAny L j then (1:ℝ) else 0) * 2 := by
      intro j hj
      exact mul_le_mul_of_nonneg_left (band_right L j)
        (by by_cases h : stWinAny L j <;> simp [h])
    have h4 := Finset.sum_le_sum h3
    have h5 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0) * 2)
        = 2 * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if stWinAny L j then (1:ℝ) else 0)) := by
      rw [← Finset.sum_mul, mul_comm]
    rw [h5] at h4
    have h6 := win_sum_le L (SphereLib.Slepian.shellCount L)
    have h7 : (2:ℝ) * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L j then (1:ℝ) else 0)) ≤ 2 * ((2 * stB L + 1) * stQ L) :=
      mul_le_mul_of_nonneg_left h6 (by norm_num)
    exact le_trans h4 h7
  have hB2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ 2 * ((2 * stB L + 1) * stQ L) := by
    have hsw : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        = (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0)) :=
      Finset.sum_comm
    rw [hsw]
    have hs : ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        = (if stWinAny L k then (1:ℝ) else 0) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0)) :=
      fun k _ => win_pull_gen L (fun j => 2 ≤ k - j ∧ k - j < 2 * stB L)
        (fun j => ((2:ℝ) ^ (k - j))⁻¹) k
    have hi' := Finset.sum_congr rfl hs
    rw [hi']
    have h3 : ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0) *
          (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 ≤ k - j ∧ k - j < 2 * stB L then ((2:ℝ) ^ (k - j))⁻¹ else 0))
          ≤ (if stWinAny L k then (1:ℝ) else 0) * 2 := by
      intro k hk
      exact mul_le_mul_of_nonneg_left (band_left L k)
        (by by_cases h : stWinAny L k <;> simp [h])
    have h4 := Finset.sum_le_sum h3
    have h5 : (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0) * 2)
        = 2 * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if stWinAny L k then (1:ℝ) else 0)) := by
      rw [← Finset.sum_mul, mul_comm]
    rw [h5] at h4
    have h6 := win_sum_le L (SphereLib.Slepian.shellCount L)
    have h7 : (2:ℝ) * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if stWinAny L k then (1:ℝ) else 0)) ≤ 2 * ((2 * stB L + 1) * stQ L) :=
      mul_le_mul_of_nonneg_left h6 (by norm_num)
    exact le_trans h4 h7
  calc (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
         then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ stWinAny L k then ((2:ℝ) ^ (k - j))⁻¹ else 0)) := hA
    _ ≤ 2 * ((2 * stB L + 1) * stQ L) + 2 * ((2 * stB L + 1) * stQ L) := add_le_add hB1 hB2
    _ = 4 * ((2 * stB L + 1) * stQ L) := by ring

/-- The far pair count with decay: at most `2 J 2^{-2b}`. -/
theorem far_sum_le (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ 2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
  classical
  have hi : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
      ≤ 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := fun j _ => far_right L j
  have h1 := Finset.sum_le_sum hi
  have h2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      2 * ((2:ℝ) ^ (2 * stB L))⁻¹)
      = ((SphereLib.Slepian.shellCount L : ℝ)) * (2 * ((2:ℝ) ^ (2 * stB L))⁻¹) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h2] at h1
  have h3 : ((SphereLib.Slepian.shellCount L : ℝ)) * (2 * ((2:ℝ) ^ (2 * stB L))⁻¹)
      = 2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
    ring
  rw [h3] at h1
  exact h1

/-- Mirror of `far_sum_le`: `2b ≤ j - k`. -/
theorem far_sum_le_left (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      ≤ 2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
  classical
  have hi : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      ≤ 2 * ((2:ℝ) ^ (2 * stB L))⁻¹ := fun j _ => far_left L j
  have h1 := Finset.sum_le_sum hi
  have h2 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      2 * ((2:ℝ) ^ (2 * stB L))⁻¹)
      = ((SphereLib.Slepian.shellCount L : ℝ)) * (2 * ((2:ℝ) ^ (2 * stB L))⁻¹) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h2] at h1
  have h3 : ((SphereLib.Slepian.shellCount L : ℝ)) * (2 * ((2:ℝ) ^ (2 * stB L))⁻¹)
      = 2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
    ring
  rw [h3] at h1
  exact h1
/-! ### increment 9a: the mirror of `band_win_sum` (j > k side) -/

theorem band_win_sum_left (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
         then ((2:ℝ) ^ (j - k))⁻¹ else 0)) ≤ 4 * ((2 * stB L + 1) * stQ L) := by
  classical
  have hterm : ∀ j k : ℕ,
      (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
        then ((2:ℝ) ^ (k - j))⁻¹ else 0)
      = (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L k ∨ stWinAny L j)
        then ((2:ℝ) ^ (k - j))⁻¹ else 0) := by
    intro j k
    refine if_congr ⟨fun h => ⟨h.1, Or.comm.1 h.2⟩, fun h => ⟨h.1, Or.comm.2 h.2⟩⟩ rfl rfl
  have key : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
         then ((2:ℝ) ^ (j - k))⁻¹ else 0))
      = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k)
           then ((2:ℝ) ^ (k - j))⁻¹ else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    exact (hterm k j).symm
  rw [key]
  exact band_win_sum L
/-! ### increment 9b: the good-shell coupling bound `|kap| ≤ C P (L+1) · w(j,k)`,
packaging `couple_kap` (both diagonal sides via `kap_symm`) and `shellmass_kap_abs`. -/

theorem kap_two_pow (j k : ℕ) (hjk : j ≤ k) :
    (2:ℝ) ^ j / (2:ℝ) ^ k = ((2:ℝ) ^ (k - j))⁻¹ := by
  have hsplit : (k:ℕ) = j + (k - j) := (Nat.add_sub_of_le hjk).symm
  have h2 : (2:ℝ) ^ k = (2:ℝ) ^ j * (2:ℝ) ^ (k - j) := by
    conv_lhs => rw [hsplit]
    rw [pow_add]
  rw [div_eq_mul_inv, h2, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2:ℝ) ^ j ≠ 0), one_mul]

theorem kap_good_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ),
    MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
    (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4 → (2:ℝ) ^ k ≤ ((L:ℝ) + 1) / 4 →
    |kap Ω L j k| ≤ C * P * ((L:ℝ) + 1) *
      (if j + 2 ≤ k then ((2:ℝ) ^ (k - j))⁻¹
       else if k + 2 ≤ j then ((2:ℝ) ^ (j - k))⁻¹ else 1) := by
  obtain ⟨C1, hC1⟩ := couple_kap
  obtain ⟨C2, hC2, hC2'⟩ := shellmass_kap_abs
  refine ⟨max C1 C2, le_trans hC2 (le_max_right C1 C2), ?_⟩
  intro Ω P L j k hΩ hP hG hbj hbk
  by_cases hj : j + 2 ≤ k
  · rw [ite_eq_left hj]
    have hjk : j ≤ k := by omega
    have h1 := hC1 Ω P L j k hΩ hP hG hj hbk
    have hconv : (max C1 C2) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (k - j))⁻¹
        = (C1 * P * ((L:ℝ) + 1) * (2:ℝ) ^ j / (2:ℝ) ^ k)
          + ((max C1 C2 - C1) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (k - j))⁻¹) := by
      rw [mul_div_assoc, kap_two_pow j k hjk]
      ring
    have hnonneg : (0:ℝ) ≤ (max C1 C2 - C1) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (k - j))⁻¹ := by
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ hP) ?_) ?_
      · linarith [le_max_left C1 C2]
      · exact le_of_lt (by positivity : (0:ℝ) < (L:ℝ) + 1)
      · positivity
    have hle : C1 * P * ((L:ℝ) + 1) * (2:ℝ) ^ j / (2:ℝ) ^ k
        ≤ (max C1 C2) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (k - j))⁻¹ := by
      rw [hconv]
      linarith
    exact le_trans h1 hle
  · by_cases hk : k + 2 ≤ j
    · have hj' : ¬ j + 2 ≤ k := hj
      rw [ite_eq_right hj', ite_eq_left hk]
      have hkj : k ≤ j := by omega
      have h1 := hC1 Ω P L k j hΩ hP hG hk hbj
      rw [kap_symm Ω L j k]
      have hconv : (max C1 C2) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (j - k))⁻¹
          = (C1 * P * ((L:ℝ) + 1) * (2:ℝ) ^ k / (2:ℝ) ^ j)
            + ((max C1 C2 - C1) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (j - k))⁻¹) := by
        rw [mul_div_assoc, kap_two_pow k j hkj]
        ring
      have hnonneg : (0:ℝ) ≤ (max C1 C2 - C1) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (j - k))⁻¹ := by
        refine mul_nonneg (mul_nonneg (mul_nonneg ?_ hP) ?_) ?_
        · linarith [le_max_left C1 C2]
        · exact le_of_lt (by positivity : (0:ℝ) < (L:ℝ) + 1)
        · positivity
      have hle : C1 * P * ((L:ℝ) + 1) * (2:ℝ) ^ k / (2:ℝ) ^ j
          ≤ (max C1 C2) * P * ((L:ℝ) + 1) * ((2:ℝ) ^ (j - k))⁻¹ := by
        rw [hconv]
        linarith
      exact le_trans h1 hle
    · rw [ite_eq_right hj, ite_eq_right hk, mul_one]
      have h1 := hC2' Ω P L j k hΩ hP hG
      have hconv : (max C1 C2) * P * ((L:ℝ) + 1)
          = C2 * P * ((L:ℝ) + 1) + (max C1 C2 - C2) * P * ((L:ℝ) + 1) := by
        ring
      have hnonneg : (0:ℝ) ≤ (max C1 C2 - C2) * P * ((L:ℝ) + 1) := by
        refine mul_nonneg (mul_nonneg ?_ hP) ?_
        · linarith [le_max_right C1 C2]
        · exact le_of_lt (by positivity : (0:ℝ) < (L:ℝ) + 1)
      have hle : C2 * P * ((L:ℝ) + 1) ≤ (max C1 C2) * P * ((L:ℝ) + 1) := by
        rw [hconv]
        linarith
      exact le_trans h1 hle

/-! ### assembly increment 1: pointwise majorant `Ff * qwg` and the good-shell sum. -/

theorem stB_ge_one (L : ℕ) : 1 ≤ stB L := Nat.succ_le_of_lt (stB_pos' L)

noncomputable def qwg (j k : ℕ) : ℝ :=
  if j + 2 ≤ k then ((2:ℝ) ^ (k - j))⁻¹
  else if k + 2 ≤ j then ((2:ℝ) ^ (j - k))⁻¹ else 1

theorem two_le_two_stB (L : ℕ) : (2:ℕ) ≤ 2 * stB L := by
  have := stB_ge_one L
  omega

theorem Ff_le_win (L j k : ℕ) (hd : Nat.dist j k < 2 * stB L) :
    Ff L j k ≤ (if (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0) := by
  by_cases hw : stWinAny L j ∨ stWinAny L k
  · rw [if_pos hw]
    exact Ff_le_one L j k
  · rw [if_neg hw]
    have hnn := Ff_nonneg L j k
    have hcontr : ¬ (0 < Ff L j k) := by
      intro h
      exact hw (Ff_near_imp_win L j k h hd)
    have hz : Ff L j k ≤ 0 := le_of_not_gt hcontr
    linarith

theorem sum_add5 {s : Finset ℕ} (A B C D E : ℕ → ℝ) :
    (∑ j ∈ s, (A j + B j + C j + D j + E j))
      = (∑ j ∈ s, A j) + (∑ j ∈ s, B j)
        + ((∑ j ∈ s, C j) + ((∑ j ∈ s, D j) + (∑ j ∈ s, E j))) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

theorem ff_wg_le (L j k : ℕ) :
    Ff L j k * qwg j k
      ≤ (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0)
        + (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (k - j))⁻¹ else 0)
        + (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (j - k))⁻¹ else 0)
        + (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0)
        + (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0) := by
  by_cases hnear : j = k ∨ j + 1 = k ∨ k + 1 = j
  · -- near
    have hq : qwg j k = 1 := by
      unfold qwg
      have h1 : ¬ j + 2 ≤ k := by omega
      have h2 : ¬ k + 2 ≤ j := by omega
      rw [if_neg h1, if_neg h2]
    have hz : (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (k - j))⁻¹ else 0) = 0 := by
      have : ¬ (2 ≤ k - j ∧ k - j < 2 * stB L) := by omega
      exact if_neg (fun h => this h.1)
    have hz2 : (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (j - k))⁻¹ else 0) = 0 := by
      have : ¬ (2 ≤ j - k ∧ j - k < 2 * stB L) := by omega
      exact if_neg (fun h => this h.1)
    have hz3 : (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0) = 0 :=
      if_neg (by { have := two_le_two_stB L; omega })
    have hz4 : (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0) = 0 :=
      if_neg (by { have := two_le_two_stB L; omega })
    rw [hq, mul_one, hz, hz2, hz3, hz4]
    have hfw : Ff L j k ≤ (if (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0) :=
      Ff_le_win L j k (by { show (j - k) + (k - j) < 2 * stB L; have := two_le_two_stB L; omega })
    by_cases hw : stWinAny L j ∨ stWinAny L k
    · rw [if_pos hw] at hfw
      rw [if_pos (And.intro hnear hw)]
      linarith
    · rw [if_neg hw] at hfw
      rw [if_neg (fun h => hw h.2)]
      have := Ff_nonneg L j k
      linarith
  · -- not near
    have hge : 2 ≤ k - j ∨ 2 ≤ j - k := by
      have : ¬ (j = k ∨ j + 1 = k ∨ k + 1 = j) := hnear
      omega
    have hnear0 : (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0) = 0 :=
      if_neg (fun h => hnear h.1)
    rcases hge with hkr | hjr
    · -- 2 ≤ k - j (right side)
      have hjk : j ≤ k := by omega
      have hq : qwg j k = ((2:ℝ) ^ (k - j))⁻¹ := by
        unfold qwg
        exact if_pos (by omega : j + 2 ≤ k)
      have hzL : (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (j - k))⁻¹ else 0) = 0 := by
        have : ¬ (2 ≤ j - k ∧ j - k < 2 * stB L) := by omega
        exact if_neg (fun h => this h.1)
      have hzL2 : (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0) = 0 :=
        if_neg (by { have := two_le_two_stB L; omega })
      rw [hq, hnear0, hzL, hzL2]
      simp only [zero_add, add_zero]
      by_cases hfar : 2 * stB L ≤ k - j
      · -- far right
        have hbf : ¬ (2 ≤ k - j ∧ k - j < 2 * stB L) := by omega
        rw [if_neg (fun h => hbf h.1), if_pos hfar, zero_add]
        have h1 : Ff L j k ≤ 1 := Ff_le_one L j k
        have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
        nlinarith
      · -- band right
        have hkj2 : k - j < 2 * stB L := by omega
        rw [if_neg hfar, add_zero]
        have hfw : Ff L j k ≤ (if (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0) :=
          Ff_le_win L j k (by { show (j - k) + (k - j) < 2 * stB L; have := two_le_two_stB L; omega })
        by_cases hw : stWinAny L j ∨ stWinAny L k
        · rw [if_pos hw] at hfw
          rw [if_pos (And.intro ⟨hkr, hkj2⟩ hw)]
          have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
          nlinarith
        · rw [if_neg hw] at hfw
          rw [if_neg (fun h => hw h.2)]
          have := Ff_nonneg L j k
          have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (k - j))⁻¹ := by positivity
          nlinarith
    · -- 2 ≤ j - k (left side)
      have hkj : k ≤ j := by omega
      have hq : qwg j k = ((2:ℝ) ^ (j - k))⁻¹ := by
        unfold qwg
        have h1 : ¬ j + 2 ≤ k := by omega
        rw [if_neg h1, if_pos (by omega : k + 2 ≤ j)]
      have hzR : (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (k - j))⁻¹ else 0) = 0 := by
        have : ¬ (2 ≤ k - j ∧ k - j < 2 * stB L) := by omega
        exact if_neg (fun h => this h.1)
      have hzR2 : (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0) = 0 :=
        if_neg (by { have := two_le_two_stB L; omega })
      rw [hq, hnear0, hzR, hzR2]
      simp only [zero_add, add_zero]
      by_cases hfar : 2 * stB L ≤ j - k
      · -- far left
        have hbf : ¬ (2 ≤ j - k ∧ j - k < 2 * stB L) := by omega
        rw [if_neg (fun h => hbf h.1), if_pos hfar, zero_add]
        have h1 : Ff L j k ≤ 1 := Ff_le_one L j k
        have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (j - k))⁻¹ := by positivity
        nlinarith
      · -- band left
        have hjk2 : j - k < 2 * stB L := by omega
        rw [if_neg hfar, add_zero]
        have hfw : Ff L j k ≤ (if (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0) :=
          Ff_le_win L j k (by { show (j - k) + (k - j) < 2 * stB L; have := two_le_two_stB L; omega })
        by_cases hw : stWinAny L j ∨ stWinAny L k
        · rw [if_pos hw] at hfw
          rw [if_pos (And.intro ⟨hjr, hjk2⟩ hw)]
          have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (j - k))⁻¹ := by positivity
          nlinarith
        · rw [if_neg hw] at hfw
          rw [if_neg (fun h => hw h.2)]
          have := Ff_nonneg L j k
          have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (j - k))⁻¹ := by positivity
          nlinarith

theorem sum2_add5 {s : Finset ℕ} (X Y Z U V : ℕ → ℕ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, (X j k + Y j k + Z j k + U j k + V j k))
      = (∑ j ∈ s, ∑ k ∈ s, X j k) + (∑ j ∈ s, ∑ k ∈ s, Y j k)
        + ((∑ j ∈ s, ∑ k ∈ s, Z j k) + ((∑ j ∈ s, ∑ k ∈ s, U j k)
        + (∑ j ∈ s, ∑ k ∈ s, V j k))) := by
  have hinner : ∀ j ∈ s, (∑ k ∈ s, (X j k + Y j k + Z j k + U j k + V j k))
      = (∑ k ∈ s, X j k) + (∑ k ∈ s, Y j k) + (∑ k ∈ s, Z j k)
        + (∑ k ∈ s, U j k) + (∑ k ∈ s, V j k) := by
    intro j hj
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

theorem good_wg_sum (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * qwg j k)
      ≤ 14 * ((2 * stB L + 1) * stQ L)
        + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
  classical
  have hpt : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        Ff L j k * qwg j k
          ≤ (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0)
            + (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (k - j))⁻¹ else 0)
            + (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (j - k))⁻¹ else 0)
            + (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0)
            + (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0) := by
    intro j _ k _
    exact ff_wg_le L j k
  have hsum : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * qwg j k)
      ≤ (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if (j = k ∨ j + 1 = k ∨ k + 1 = j) ∧ (stWinAny L j ∨ stWinAny L k) then (1:ℝ) else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (2 ≤ k - j ∧ k - j < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        + ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if (2 ≤ j - k ∧ j - k < 2 * stB L) ∧ (stWinAny L j ∨ stWinAny L k) then ((2:ℝ) ^ (j - k))⁻¹ else 0))
        + ((∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 * stB L ≤ k - j then ((2:ℝ) ^ (k - j))⁻¹ else 0))
        + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if 2 * stB L ≤ j - k then ((2:ℝ) ^ (j - k))⁻¹ else 0)))) := by
    have h := Finset.sum_le_sum (fun (j : ℕ) (hj : j ∈ Finset.range (SphereLib.Slepian.shellCount L)) =>
      Finset.sum_le_sum (fun (k : ℕ) (hk : k ∈ Finset.range (SphereLib.Slepian.shellCount L)) => hpt j hj k hk))
    rw [sum2_add5] at h
    exact h
  have hn := near_win_sum L
  have hb := band_win_sum L
  have hbl := band_win_sum_left L
  have hf := far_sum_le L
  have hfl := far_sum_le_left L
  have htot : 6 * ((2 * stB L + 1) * stQ L) + 4 * ((2 * stB L + 1) * stQ L)
      + (4 * ((2 * stB L + 1) * stQ L)
        + (2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹
          + 2 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹))
      = 14 * ((2 * stB L + 1) * stQ L)
        + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by ring
  have hadd := add_le_add (add_le_add hn hb) (add_le_add hbl (add_le_add hf hfl))
  rw [htot] at hadd
  exact le_trans hsum hadd

/-! ### sd1_assemble: close the n = 1 leaf from the good-shell bound plus the
top-shell budget hypothesis.  All definitions (`tOf`, `Ff`, `dmW`, `kap`, `stTopSet`)
come from `SHELLTRANS3_st_decoupleDefs`; the lemma library above is the machine-checked
`sd_one` library with those definitions dropped. -/

theorem qwg_nonneg (j k : ℕ) : 0 ≤ qwg j k := by
  unfold qwg
  split_ifs <;> positivity

theorem sum2_add2 {s : Finset ℕ} (X Y : ℕ → ℕ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, (X j k + Y j k))
      = (∑ j ∈ s, ∑ k ∈ s, X j k) + (∑ j ∈ s, ∑ k ∈ s, Y j k) := by
  have hinner : ∀ j ∈ s, (∑ k ∈ s, (X j k + Y j k))
      = (∑ k ∈ s, X j k) + (∑ k ∈ s, Y j k) := by
    intro j hj
    exact Finset.sum_add_distrib
  rw [Finset.sum_congr rfl hinner]
  exact Finset.sum_add_distrib

theorem if_split {c : Prop} [Decidable c] (x : ℝ) :
    x = (if c then x else 0) + (if ¬ c then x else 0) := by
  by_cases h : c
  · rw [if_pos h, if_neg (fun hn : ¬ c => hn h), add_zero]
  · rw [if_neg h, if_pos h, zero_add]

/-- Split the double shell sum into the top part (touching `stTopSet L`) and the rest. -/
theorem top_good_split (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
    = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0))
      + (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)) := by
  have hpt : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      ∀ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        Ff L j k * kap Ω L j k
          = (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)
            + (if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0) := by
    intro j _ k _
    exact if_split _
  have hall : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
      (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k)
        = (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ((if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)
            + (if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0))) := by
    intro j hj
    exact Finset.sum_congr rfl (hpt j hj)
  rw [Finset.sum_congr rfl hall]
  exact sum2_add2 _ _

/-- On a good pair the coupling is `O(P (L+1) qwg)`; on a top pair the bound is trivial. -/
theorem term_bound (Cg : ℝ) (hCg0 : 0 ≤ Cg) (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j k : ℕ)
    (hΩ : MeasurableSet Ω) (hP : 0 ≤ P) (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hkap : ∀ (Ω' : Set (ℝ × ℝ)) (P' : ℝ) (L' j' k' : ℕ),
        MeasurableSet Ω' → 0 ≤ P' → SphereLib.Slepian.crossingBound Ω' P' →
        (2:ℝ) ^ j' ≤ ((L':ℝ) + 1) / 4 → (2:ℝ) ^ k' ≤ ((L':ℝ) + 1) / 4 →
        |kap Ω' L' j' k'| ≤ Cg * P' * ((L':ℝ) + 1) *
          (if j' + 2 ≤ k' then ((2:ℝ) ^ (k' - j'))⁻¹
           else if k' + 2 ≤ j' then ((2:ℝ) ^ (j' - k'))⁻¹ else 1))
    (hj : j ∈ Finset.range (SphereLib.Slepian.shellCount L))
    (hk : k ∈ Finset.range (SphereLib.Slepian.shellCount L)) :
    |(if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)|
      ≤ Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k) := by
  have hFf : 0 ≤ Ff L j k := Ff_nonneg L j k
  have hq : 0 ≤ qwg j k := qwg_nonneg j k
  by_cases hχ : (j ∈ stTopSet L ∨ k ∈ stTopSet L)
  · rw [if_neg (fun hn : ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) => hn hχ)]
    have hR : (0:ℝ) ≤ Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg hCg0 hP) ?_) (mul_nonneg hFf hq)
      exact add_nonneg (Nat.cast_nonneg L) (by norm_num : (0:ℝ) ≤ 1)
    simpa using hR
  · rw [if_pos hχ]
    have hjg : (2:ℝ) ^ j ≤ ((L:ℝ) + 1) / 4 := by
      apply of_not_not
      intro hn
      exact hχ (Or.inl (Finset.mem_filter.mpr ⟨hj, hn⟩))
    have hkg : (2:ℝ) ^ k ≤ ((L:ℝ) + 1) / 4 := by
      apply of_not_not
      intro hn
      exact hχ (Or.inr (Finset.mem_filter.mpr ⟨hk, hn⟩))
    have hkb := hkap Ω P L j k hΩ hP hcb hjg hkg
    have hqq : (if j + 2 ≤ k then ((2:ℝ) ^ (k - j))⁻¹
        else if k + 2 ≤ j then ((2:ℝ) ^ (j - k))⁻¹ else 1) = qwg j k := rfl
    rw [hqq] at hkb
    have h1 : |Ff L j k * kap Ω L j k| = Ff L j k * |kap Ω L j k| := by
      rw [abs_mul, abs_of_nonneg hFf]
    rw [h1]
    have h2 : Ff L j k * |kap Ω L j k| ≤ Ff L j k * (Cg * P * ((L:ℝ) + 1) * qwg j k) :=
      mul_le_mul_of_nonneg_left hkb hFf
    have h3 : Ff L j k * (Cg * P * ((L:ℝ) + 1) * qwg j k)
        = Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k) := by ring
    exact le_trans h2 (le_of_eq h3)

/-- The error budget: good shells give the `qwg` mass, top shells are charged to `K`. -/
noncomputable def Eb (K Cg P : ℝ) (L : ℕ) : ℝ :=
  K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
    + Cg * P * ((L : ℝ) + 1) *
      (14 * ((2 * stB L + 1) * stQ L) + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹)

theorem Eb_nonneg (K Cg P : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ Cg) (hP : 0 ≤ P) (L : ℕ) :
    0 ≤ Eb K Cg P L := by
  unfold Eb
  have hL1 : (0:ℝ) ≤ (L:ℝ) + 1 := add_nonneg (Nat.cast_nonneg L) (by norm_num)
  have hst : (0:ℝ) ≤ (stQ L : ℝ) * ((stB L : ℝ) + 2) :=
    mul_nonneg (Nat.cast_nonneg (stQ L)) (add_nonneg (Nat.cast_nonneg (stB L)) (by norm_num))
  have hst2 : (0:ℝ) ≤ 14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ)) + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ := by
    refine add_nonneg ?_ ?_
    · refine mul_nonneg (by norm_num : (0:ℝ) ≤ 14) ?_
      refine mul_nonneg ?_ (Nat.cast_nonneg (stQ L))
      exact add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg (stB L))) (by norm_num : (0:ℝ) ≤ 1)
    · refine mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg (SphereLib.Slepian.shellCount L))) ?_
      exact inv_nonneg.2 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg hK hP) hL1) hst
  · exact mul_nonneg (mul_nonneg (mul_nonneg hC hP) hL1) hst2

/-- The n = 1 defect is at most the budget `Eb K Cg P L`. -/
theorem defect_bound (K Cg : ℝ) (hK0 : 0 ≤ K) (hCg0 : 0 ≤ Cg)
    (Ω : Set (ℝ × ℝ)) (P : ℝ) (hΩ : MeasurableSet Ω) (hP : 0 ≤ P)
    (hcb : SphereLib.Slepian.crossingBound Ω P)
    (hkap : ∀ (Ω' : Set (ℝ × ℝ)) (P' : ℝ) (L' j' k' : ℕ),
        MeasurableSet Ω' → 0 ≤ P' → SphereLib.Slepian.crossingBound Ω' P' →
        (2:ℝ) ^ j' ≤ ((L':ℝ) + 1) / 4 → (2:ℝ) ^ k' ≤ ((L':ℝ) + 1) / 4 →
        |kap Ω' L' j' k'| ≤ Cg * P' * ((L':ℝ) + 1) *
          (if j' + 2 ≤ k' then ((2:ℝ) ^ (k' - j'))⁻¹
           else if k' + 2 ≤ j' then ((2:ℝ) ^ (j' - k'))⁻¹ else 1))
    (hKbound : ∀ (L : ℕ),
      |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
        ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) :
    ∀ (L : ℕ),
      |stMom Ω L 1 (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a)|
        ≤ Eb K Cg P L := by
  intro L
  have hdef := defect_one Ω L
  have hconv : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (1 - ∑ a ∈ Finset.range (stQ L), tOf L a j * tOf L a k) * kap Ω L j k)
      = (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * kap Ω L j k) := rfl
  rw [hconv] at hdef
  rw [hdef, top_good_split Ω L]
  have hT : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
      ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2)) := hKbound L
  have hG : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)|
      ≤ Cg * P * ((L:ℝ) + 1) *
          (14 * ((2 * stB L + 1) * stQ L) + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹) := by
    have h1 : |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            (if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)|
        ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
              |(if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      exact Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    have h2 : ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            |(if ¬ (j ∈ stTopSet L ∨ k ∈ stTopSet L) then Ff L j k * kap Ω L j k else 0)|
        ≤ ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
              Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k) :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk =>
        term_bound Cg hCg0 Ω P L j k hΩ hP hcb hkap hj hk))
    have h3 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k))
        = Cg * P * ((L:ℝ) + 1) * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
            ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * qwg j k) := by
      have hinner : ∀ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
            Cg * P * ((L:ℝ) + 1) * (Ff L j k * qwg j k))
            = Cg * P * ((L:ℝ) + 1) * (∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
                Ff L j k * qwg j k) := by
        intro j hj
        exact (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hinner]
      exact (Finset.mul_sum _ _ _).symm
    have h4 : (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
        ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * qwg j k)
        ≤ 14 * ((2 * stB L + 1) * stQ L)
            + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹ :=
      good_wg_sum L
    have h5 : (0:ℝ) ≤ Cg * P * ((L:ℝ) + 1) :=
      mul_nonneg (mul_nonneg hCg0 hP) (add_nonneg (Nat.cast_nonneg L) (by norm_num : (0:ℝ) ≤ 1))
    have h6 : Cg * P * ((L:ℝ) + 1) * (∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L), Ff L j k * qwg j k)
        ≤ Cg * P * ((L:ℝ) + 1) *
            (14 * ((2 * stB L + 1) * stQ L)
              + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹) :=
      mul_le_mul_of_nonneg_left h4 h5
    exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) h6))
  refine le_trans (abs_add_le _ _) (add_le_add hT hG)

/-- The budget divided by `L log L` vanishes: `stB L * stQ L = o(log L)` and
`2 ^ (-2 stB L)` beats every power of `log L`. -/
theorem budget_final (K Cg P : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ Cg) (hP : 0 ≤ P) :
    Filter.Tendsto (fun L : ℕ => Eb K Cg P L / (L * Real.log L)) Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ (L : ℕ) in Filter.atTop,
      |Eb K Cg P L / (L * Real.log L)|
        ≤ (6 * K * P + 84 * Cg * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ))
            + (32 * Cg * P) * (((2:ℝ) ^ (2 * stB L))⁻¹) := by
    refine Filter.eventually_atTop.2 ⟨3, ?_⟩
    intro L hL3
    have h3L : (3:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL3
    have hlog : 0 < Real.log (L:ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
    have hlog1 : 1 ≤ Real.log (L:ℝ) := one_le_log_of_three_le L (by omega)
    have hLne : (L:ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) h3L)
    have hlogne : Real.log (L:ℝ) ≠ 0 := ne_of_gt hlog
    have hLL : (L:ℝ) + 1 ≤ 2 * (L:ℝ) := by nlinarith [h3L]
    have hb1 : (1:ℝ) ≤ (stB L : ℝ) := by exact_mod_cast (stB_ge_one L)
    have hq0 : (0:ℝ) ≤ (stQ L : ℝ) := Nat.cast_nonneg (stQ L)
    have hL0 : (0:ℝ) ≤ (L:ℝ) := Nat.cast_nonneg L
    have hx0 : (0:ℝ) ≤ ((2:ℝ) ^ (2 * stB L))⁻¹ := by positivity
    have hxne : ((2:ℝ) ^ (2 * stB L)) ≠ 0 := by positivity
    have hq3 : (stQ L : ℝ) * ((stB L : ℝ) + 2) ≤ 3 * ((stB L : ℝ) * (stQ L : ℝ)) := by
      nlinarith [hb1, hq0]
    have hq4 : (2 * (stB L : ℝ) + 1) * (stQ L : ℝ) ≤ 3 * ((stB L : ℝ) * (stQ L : ℝ)) := by
      nlinarith [hb1, hq0]
    have hlog2pos : (0:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog2 : (1:ℝ) ≤ 2 * Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hJb : (SphereLib.Slepian.shellCount L : ℝ) ≤ 2 + Real.log (L:ℝ) / Real.log 2 := by
      have hsh := SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_bound L
        (by omega : 2 ≤ L)
      linarith
    have hJ4 : (SphereLib.Slepian.shellCount L : ℝ) ≤ 4 * Real.log (L:ℝ) := by
      have hA : Real.log (L:ℝ) / Real.log 2 ≤ 2 * Real.log (L:ℝ) := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith [hlog2, hlog1]
      nlinarith [hJb, hA, hlog1]
    have hA1 : ((L:ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
        ≤ 6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ))) := by
      have hnn : (0:ℝ) ≤ (stQ L : ℝ) * ((stB L : ℝ) + 2) :=
        mul_nonneg hq0 (add_nonneg (le_trans (by norm_num) hb1) (by norm_num))
      have h2L : (0:ℝ) ≤ 2 * (L:ℝ) := mul_nonneg (by norm_num) hL0
      have hstep := mul_le_mul hLL hq3 hnn h2L
      have hcalc : (2 * (L:ℝ)) * (3 * ((stB L : ℝ) * (stQ L : ℝ)))
          = 6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ))) := by ring
      rw [hcalc] at hstep
      exact hstep
    have hB0 : 14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
          + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
        ≤ 42 * ((stB L : ℝ) * (stQ L : ℝ))
            + 16 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * Real.log (L:ℝ)) := by
      have h1 : 14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
          ≤ 14 * (3 * ((stB L : ℝ) * (stQ L : ℝ))) :=
        mul_le_mul_of_nonneg_left hq4 (by norm_num)
      have h1' : 14 * (3 * ((stB L : ℝ) * (stQ L : ℝ)))
          = 42 * ((stB L : ℝ) * (stQ L : ℝ)) := by ring
      have h2a : ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
          ≤ (4 * Real.log (L:ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹) :=
        mul_le_mul_of_nonneg_right hJ4 hx0
      have h2 : 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
          ≤ 4 * (4 * Real.log (L:ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹) := by
        have h2b : 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
            = 4 * (((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)) := by ring
        have h2c : 4 * (4 * Real.log (L:ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
            = 4 * ((4 * Real.log (L:ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)) := by ring
        rw [h2b, h2c]
        exact mul_le_mul_of_nonneg_left h2a (by norm_num)
      have h2' : 4 * (4 * Real.log (L:ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹)
          = 16 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * Real.log (L:ℝ)) := by ring
      linarith [h1, h1', h2, h2']
    have hB : ((L:ℝ) + 1) * (14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
          + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹))
        ≤ 84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))) := by
      have hnn : (0:ℝ) ≤ 14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
          + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹) := by
        refine add_nonneg ?_ ?_
        · refine mul_nonneg (by norm_num : (0:ℝ) ≤ 14) ?_
          exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_trans (by norm_num : (0:ℝ) ≤ 1) hb1)) (by norm_num : (0:ℝ) ≤ 1)) hq0
        · exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg (SphereLib.Slepian.shellCount L))) hx0
      have h2L : (0:ℝ) ≤ 2 * (L:ℝ) := mul_nonneg (by norm_num) hL0
      have hstep := mul_le_mul hLL hB0 hnn h2L
      have hcalc : (2 * (L:ℝ)) * (42 * ((stB L : ℝ) * (stQ L : ℝ))
          + 16 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * Real.log (L:ℝ)))
          = 84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
              + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))) := by ring
      rw [hcalc] at hstep
      exact hstep
    have hEb : Eb K Cg P L
        ≤ (6 * K * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (84 * Cg * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (32 * Cg * P) * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))) := by
      show (K * P * ((L:ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
          + Cg * P * ((L:ℝ) + 1) *
            (14 * ((2 * stB L + 1) * stQ L)
              + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * ((2:ℝ) ^ (2 * stB L))⁻¹))
        ≤ _
      push_cast
      have hKP : (0:ℝ) ≤ K * P := mul_nonneg hK hP
      have hCP : (0:ℝ) ≤ Cg * P := mul_nonneg hC hP
      have hg1 : K * P * ((L:ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
          = (K * P) * (((L:ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) := by ring
      have h1 : K * P * ((L:ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))
          ≤ K * P * (6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))) := by
        rw [hg1]
        have hg2 : K * P * (6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ))))
            = (K * P) * (6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))) := by ring
        rw [hg2]
        exact mul_le_mul_of_nonneg_left hA1 hKP
      have hg3 : Cg * P * ((L:ℝ) + 1) * (14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
            + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹))
          = (Cg * P) * (((L:ℝ) + 1) * (14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
            + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹))) := by ring
      have h2 : Cg * P * ((L:ℝ) + 1) * (14 * ((2 * (stB L : ℝ) + 1) * (stQ L : ℝ))
            + 4 * ((SphereLib.Slepian.shellCount L : ℝ)) * (((2:ℝ) ^ (2 * stB L))⁻¹))
          ≤ Cg * P * (84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ)))) := by
        rw [hg3]
        have hg4 : Cg * P * (84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))))
            = (Cg * P) * (84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ)))) := by ring
        rw [hg4]
        exact mul_le_mul_of_nonneg_left hB hCP
      have hsum : K * P * (6 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ))))
            + Cg * P * (84 * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
              + 32 * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))))
          = (6 * K * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (84 * Cg * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (32 * Cg * P) * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))) := by ring
      linarith [h1, h2, hsum]
    have hEb0 : (0:ℝ) ≤ Eb K Cg P L := Eb_nonneg K Cg P hK hC hP L
    have hden : (0:ℝ) < (L:ℝ) * Real.log (L:ℝ) :=
      mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) h3L) hlog
    have habs : |Eb K Cg P L / (L * Real.log L)| = Eb K Cg P L / (L * Real.log L) :=
      abs_of_nonneg (div_nonneg hEb0 (le_of_lt hden))
    rw [habs]
    have hdiv : Eb K Cg P L / (L * Real.log L)
        ≤ ((6 * K * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (84 * Cg * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (32 * Cg * P) * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))))
            / (L * Real.log L) :=
      div_le_div_of_nonneg_right hEb (le_of_lt hden)
    have hsplit : ((6 * K * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (84 * Cg * P) * ((L:ℝ) * ((stB L : ℝ) * (stQ L : ℝ)))
            + (32 * Cg * P) * ((((2:ℝ) ^ (2 * stB L))⁻¹) * ((L:ℝ) * Real.log (L:ℝ))))
            / (L * Real.log L)
        = (6 * K * P + 84 * Cg * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ))
            + (32 * Cg * P) * (((2:ℝ) ^ (2 * stB L))⁻¹) := by
      field_simp [hLne, hlogne, hxne]
      try ring
    rw [hsplit] at hdiv
    exact hdiv
  refine squeeze_ev hbound ?_
  have ht1 : Filter.Tendsto (fun L : ℕ => ((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ))
      Filter.atTop (nhds 0) := budget_tendsto_trim
  have hx : Filter.Tendsto (fun L : ℕ => ((2:ℝ) ^ (stB L))⁻¹) Filter.atTop (nhds 0) := by
    have hboundx : ∀ᶠ (L : ℕ) in Filter.atTop, |((2:ℝ) ^ (stB L))⁻¹| ≤ (Real.log (L:ℝ))⁻¹ := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (log_pow_mul_inv_two_pow_stB 0)
      refine Filter.eventually_atTop.2 ⟨max N 3, ?_⟩
      intro L hL
      have h := hN L (le_of_max_le_left hL)
      rw [pow_zero, one_mul] at h
      have hnn : (0:ℝ) ≤ ((2:ℝ) ^ (stB L))⁻¹ := by positivity
      rw [abs_of_nonneg hnn]
      exact h
    exact squeeze_ev hboundx SphereLib.Slepian.Internal.GeneralVariance.Proof.my_log_inv_tendsto
  have hx2 : Filter.Tendsto (fun L : ℕ => ((2:ℝ) ^ (2 * stB L))⁻¹) Filter.atTop (nhds 0) := by
    have heq : ∀ (L : ℕ), ((2:ℝ) ^ (2 * stB L))⁻¹ = (((2:ℝ) ^ (stB L))⁻¹) ^ 2 := by
      intro L
      have h1 : (2:ℝ) ^ (2 * stB L) = ((2:ℝ) ^ (stB L)) ^ 2 := by
        conv_lhs => rw [Nat.mul_comm 2 (stB L)]
        rw [pow_mul]
      rw [h1, inv_pow]
    have h2 : Filter.Tendsto (fun L : ℕ => (((2:ℝ) ^ (stB L))⁻¹) ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
      hx.pow 2
    have h3 : Filter.Tendsto (fun L : ℕ => (((2:ℝ) ^ (stB L))⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      simpa using h2
    have hev : ∀ᶠ (L : ℕ) in Filter.atTop,
        (((2:ℝ) ^ (stB L))⁻¹) ^ 2 = ((2:ℝ) ^ (2 * stB L))⁻¹ := by
      filter_upwards [] with L
      exact (heq L).symm
    exact Filter.Tendsto.congr' hev h3
  have h2 : Filter.Tendsto
      (fun L : ℕ => (6 * K * P + 84 * Cg * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ)))
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun _ : ℕ => 6 * K * P + 84 * Cg * P) Filter.atTop
        (nhds (6 * K * P + 84 * Cg * P)) := tendsto_const_nhds
    have h := hc.mul ht1
    simpa using h
  have h3 : Filter.Tendsto
      (fun L : ℕ => (32 * Cg * P) * (((2:ℝ) ^ (2 * stB L))⁻¹))
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun _ : ℕ => 32 * Cg * P) Filter.atTop
        (nhds (32 * Cg * P)) := tendsto_const_nhds
    have h := hc.mul hx2
    simpa using h
  have hall : Filter.Tendsto
      (fun L : ℕ => (6 * K * P + 84 * Cg * P) * (((stB L : ℝ) * (stQ L : ℝ)) / Real.log (L:ℝ))
        + (32 * Cg * P) * (((2:ℝ) ^ (2 * stB L))⁻¹))
      Filter.atTop (nhds (0 + 0)) := h2.add h3
  simpa using hall

theorem main :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L : ℕ), MeasurableSet Ω → 0 ≤ P →
    SphereLib.Slepian.crossingBound Ω P →
    |∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
        (if j ∈ stTopSet L ∨ k ∈ stTopSet L then Ff L j k * kap Ω L j k else 0)|
      ≤ K * P * ((L : ℝ) + 1) * ((stQ L : ℝ) * ((stB L : ℝ) + 2))) →
∀ (Ω : Set (ℝ × ℝ)) (P : ℝ), MeasurableSet Ω → 0 ≤ P →
SphereLib.Slepian.crossingBound Ω P →
Filter.Tendsto (fun L : ℕ => (stMom Ω L 1 (fun _ => 1) -
    ∑ a ∈ Finset.range (stQ L), stMom Ω L 1 (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  intro hyp Ω P hΩ hP hcb
  obtain ⟨K, hK0, hKbound⟩ := hyp
  obtain ⟨Cg, hCg0, hCg⟩ := kap_good_bound
  refine main_of_est Ω 1 (fun L => Eb K Cg P L) (budget_final K Cg P hK0 hCg0 hP) ?_
  intro L
  exact defect_bound K Cg hK0 hCg0 Ω P hΩ hP hcb hCg (fun L => hKbound Ω P L hΩ hP hcb) L


end SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
