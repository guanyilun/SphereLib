import Mathlib
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.VarianceCount

/-!
# The fixed-cap plunge law from its analytic inputs

`SphereLib.Slepian.CapPlungeLaw.capPlunge_law_of_hypotheses`: for a polar cap of radius `0 < Θ ≤ π/2` and
`0 < ε < 1/2`, if every cap block has spectrum in `[0, 1]` (`SpectrumInUnit`), the bulk blocks obey the count and
variance laws (`BulkCountLaw`, `BulkVarianceLaw`) and the total variance obeys `TotalVarianceLaw`, then

  `plungeCount Θ L ε / (L log L) → (2/π²) sin Θ log((1-ε)/ε)`.

This is the gluing step of the claimed proof: the bulk orders give the main term, and the plunge/variance inequality
(`VarianceCount`) bounds the edge orders by the variance left over from the total.  Proved by the agent team
(job slepian_lean_1, 2026-11-30, Luna) and checked by the Lean judge; the four hypotheses are proved or open
separately (H0 = `SpectrumInUnit`).
-/

namespace SphereLib.Slepian.CapPlungeLaw

theorem floor_nat_le (x : ℝ) (hx : 0 ≤ x) : (Nat.floor x : ℝ) ≤ x := by
  exact Nat.floor_le hx

theorem floor_nat_lt_add_one (x : ℝ) : x < (Nat.floor x : ℝ) + 1 := by
  exact Nat.lt_floor_add_one x

theorem floor_mul_nat_div_tendsto (a : ℝ) (ha : 0 ≤ a) :
    Filter.Tendsto (fun n : ℕ => (Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ)) Filter.atTop (nhds a) := by
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hi : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  rcases Metric.tendsto_atTop.1 hi r hr with ⟨N, hN⟩
  refine ⟨max N 1, ?_⟩
  intro n hnN
  have hn : N ≤ n := le_trans (le_max_left N 1) hnN
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hnN
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsmall : 1 / (n : ℝ) < r := by
    have hx := hN n hn
    have hx' : |1 / (n : ℝ)| < r := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hx
    exact lt_of_le_of_lt (le_abs_self _) hx'
  have hlow : a * (n : ℝ) - 1 < (Nat.floor (a * (n : ℝ)) : ℝ) := by
    have h := Nat.lt_floor_add_one (a * (n : ℝ))
    linarith
  have hhigh : (Nat.floor (a * (n : ℝ)) : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  have hbound : |(Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ) - a| ≤ 1 / (n : ℝ) := by
    rw [abs_le]
    constructor
    · field_simp [ne_of_gt hpos]
      have hmul : a * (n : ℝ) = (n : ℝ) * a := by ring
      have hlow' : (n : ℝ) * a - 1 < (Nat.floor ((n : ℝ) * a) : ℝ) := by
        rw [← hmul]
        exact hlow
      nlinarith [hlow']
    · field_simp [ne_of_gt hpos]
      have hmul : a * (n : ℝ) = (n : ℝ) * a := by ring
      have hhigh' : (Nat.floor ((n : ℝ) * a) : ℝ) ≤ (n : ℝ) * a := by
        rw [← hmul]
        exact hhigh
      nlinarith [hhigh']
  have hdist : dist ((Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ)) a < r := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hbound hsmall
  simpa only [Real.dist_eq] using hdist

theorem floor_weight_tendsto (a : ℝ) (ha : 0 ≤ a) :
    Filter.Tendsto (fun n : ℕ => (1 + 2 * (Nat.floor (a * (n : ℝ)) : ℝ)) / (n : ℝ)) Filter.atTop (nhds (2 * a)) := by
  have hInv : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hFloor := floor_mul_nat_div_tendsto a ha
  have hsum := hInv.add (hFloor.const_mul 2)
  have hEq : (fun n : ℕ => (1 + 2 * (Nat.floor (a * (n : ℝ)) : ℝ)) / (n : ℝ)) =
      (fun n : ℕ => 1 / (n : ℝ) + 2 * ((Nat.floor (a * (n : ℝ)) : ℝ) / (n : ℝ))) := by
    funext n
    ring
  rw [hEq]
  simpa using hsum

theorem card_Icc_one (M : ℕ) : (Finset.Icc 1 M).card = M := by
  simp

theorem sum_const_Icc_one (M : ℕ) (c : ℝ) :
    (∑ m ∈ Finset.Icc 1 M, c) = (M : ℝ) * c := by
  simp [Finset.sum_const]

theorem finite_weighted_bounds {M : ℕ} {a L c η : ℝ} (f : ℕ → ℝ)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hM : (M : ℝ) ≤ a * L)
    (hlaw : ∀ m : ℕ, (m : ℝ) ≤ a * L → |f m / Real.log L - c| ≤ η) :
    (1 + 2 * (M : ℝ)) * (c - η) ≤ f 0 / Real.log L +
        2 * ∑ m ∈ Finset.Icc 1 M, f m / Real.log L ∧
      f 0 / Real.log L + 2 * ∑ m ∈ Finset.Icc 1 M, f m / Real.log L ≤
        (1 + 2 * (M : ℝ)) * (c + η) := by
  have hzeroCond : (0 : ℝ) ≤ a * L := mul_nonneg ha hL
  have hzero : |f 0 / Real.log L - c| ≤ η := hlaw 0 (by simpa using hzeroCond)
  have hzlo : c - η ≤ f 0 / Real.log L := by
    have hh := abs_le.mp hzero
    linarith
  have hzhi : f 0 / Real.log L ≤ c + η := by
    have hh := abs_le.mp hzero
    linarith
  have hslo : (M : ℝ) * (c - η) ≤ ∑ m ∈ Finset.Icc 1 M, f m / Real.log L := by
    calc
      (M : ℝ) * (c - η) = ∑ m ∈ Finset.Icc 1 M, (c - η) := (sum_const_Icc_one M (c - η)).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, f m / Real.log L := by
        apply Finset.sum_le_sum
        intro m hm
        have hmM : (m : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hm).2
        have hmlaw := hlaw m (le_trans hmM hM)
        have hh := abs_le.mp hmlaw
        linarith
  have hshi : ∑ m ∈ Finset.Icc 1 M, f m / Real.log L ≤ (M : ℝ) * (c + η) := by
    calc
      ∑ m ∈ Finset.Icc 1 M, f m / Real.log L ≤ ∑ m ∈ Finset.Icc 1 M, (c + η) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmM : (m : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hm).2
        have hmlaw := hlaw m (le_trans hmM hM)
        have hh := abs_le.mp hmlaw
        linarith
      _ = (M : ℝ) * (c + η) := sum_const_Icc_one M (c + η)
  constructor
  · calc
      (1 + 2 * (M : ℝ)) * (c - η) = (c - η) + 2 * ((M : ℝ) * (c - η)) := by ring
      _ ≤ f 0 / Real.log L + 2 * ∑ m ∈ Finset.Icc 1 M, f m / Real.log L := by nlinarith
  · calc
      f 0 / Real.log L + 2 * ∑ m ∈ Finset.Icc 1 M, f m / Real.log L ≤
          (c + η) + 2 * ((M : ℝ) * (c + η)) := by nlinarith
      _ = (1 + 2 * (M : ℝ)) * (c + η) := by ring

theorem weighted_bulk_tendsto (a c : ℝ) (ha : 0 ≤ a) (f : ℕ → ℕ → ℝ)
    (hlaw : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |f L m / Real.log (L : ℝ) - c| ≤ η) :
    Filter.Tendsto (fun L : ℕ => (f L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), f L m) /
      ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds (2 * a * c)) := by
  have hW := floor_weight_tendsto a ha
  have hWC := hW.mul_const c
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  have heta : 0 < r / (4 * (2 * a + 1)) := by positivity
  rcases Metric.tendsto_atTop.1 hW 1 (by norm_num) with ⟨Nw, hNw⟩
  rcases Metric.tendsto_atTop.1 hWC (r / 2) (by positivity) with ⟨Nwc, hNwc⟩
  rcases Filter.eventually_atTop.1 (hlaw (r / (4 * (2 * a + 1))) heta) with ⟨Nl, hNl⟩
  refine ⟨max Nw (max Nwc (max Nl 2)), ?_⟩
  intro L hLN
  have hLw : Nw ≤ L := le_trans (le_max_left _ _) hLN
  have hLwc : Nwc ≤ L := by
    exact le_trans (le_trans (le_max_left Nwc (max Nl 2)) (le_max_right Nw (max Nwc (max Nl 2)))) hLN
  have hLinner : max Nl 2 ≤ max Nwc (max Nl 2) := le_max_right Nwc (max Nl 2)
  have hLmiddle : max Nwc (max Nl 2) ≤ max Nw (max Nwc (max Nl 2)) := le_max_right Nw (max Nwc (max Nl 2))
  have hLl : Nl ≤ L := le_trans (le_trans (le_trans (le_max_left Nl 2) hLinner) hLmiddle) hLN
  have hL2 : 2 ≤ L := le_trans (le_trans (le_trans (le_max_right Nl 2) hLinner) hLmiddle) hLN
  let M : ℕ := Nat.floor (a * (L : ℝ))
  let q : ℝ := (1 + 2 * (M : ℝ)) / (L : ℝ)
  have hqForm : q = (1 + 2 * (Nat.floor (a * (L : ℝ)) : ℝ)) / (L : ℝ) := by rfl
  have hqdist : dist q (2 * a) < 1 := by
    rw [hqForm]
    exact hNw L hLw
  have hqpos : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL2)
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hM : (M : ℝ) ≤ a * (L : ℝ) := by
    dsimp [M]
    exact Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg L))
  have hlocal : ∀ m : ℕ, (m : ℝ) ≤ a * (L : ℝ) → |f L m / Real.log (L : ℝ) - c| ≤ r / (4 * (2 * a + 1)) := by
    exact hNl L hLl
  have hbounds := finite_weighted_bounds (f L) ha (Nat.cast_nonneg L) hM hlocal
  have hqsmall : q < 2 * a + 1 := by
    rw [Real.dist_eq] at hqdist
    have hh := abs_lt.mp hqdist
    dsimp [q] at hh ⊢
    linarith
  have hBclose : |(f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
       ((L : ℝ) * Real.log (L : ℝ)) - q * c| ≤ q * (r / (4 * (2 * a + 1))) := by
    rcases hbounds with ⟨hlo, hhi⟩
    have hSlo : ((1 + 2 * (M : ℝ)) * (c - r / (4 * (2 * a + 1)))) / (L : ℝ) ≤
        (f L 0 / Real.log (L : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) / (L : ℝ) :=
      (div_le_div_iff₀ hqpos hqpos).2 (mul_le_mul_of_nonneg_right hlo (le_of_lt hqpos))
    have hShi : (f L 0 / Real.log (L : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) / (L : ℝ) ≤
        ((1 + 2 * (M : ℝ)) * (c + r / (4 * (2 * a + 1)))) / (L : ℝ) :=
      (div_le_div_iff₀ hqpos hqpos).2 (mul_le_mul_of_nonneg_right hhi (le_of_lt hqpos))
    have hsumdiv : (∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) =
        (∑ m ∈ Finset.Icc 1 M, f L m) / Real.log (L : ℝ) := by
      rw [Finset.sum_div]
    have hEq : (f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
        ((L : ℝ) * Real.log (L : ℝ)) =
        (f L 0 / Real.log (L : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) / (L : ℝ) := by
      rw [hsumdiv]
      field_simp [ne_of_gt hqpos, ne_of_gt hlog]
    have hSlo' : q * (c - r / (4 * (2 * a + 1))) ≤
        (f L 0 / Real.log (L : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) / (L : ℝ) := by
      calc
        q * (c - r / (4 * (2 * a + 1))) = ((1 + 2 * (M : ℝ)) * (c - r / (4 * (2 * a + 1)))) / (L : ℝ) := by
          dsimp [q]
          ring
        _ ≤ _ := hSlo
    have hShi' : (f L 0 / Real.log (L : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 M, f L m / Real.log (L : ℝ)) / (L : ℝ) ≤
        q * (c + r / (4 * (2 * a + 1))) := by
      calc
        _ ≤ ((1 + 2 * (M : ℝ)) * (c + r / (4 * (2 * a + 1)))) / (L : ℝ) := hShi
        _ = q * (c + r / (4 * (2 * a + 1))) := by
          dsimp [q]
          ring
    rw [hEq, abs_le]
    constructor
    · nlinarith [hSlo']
    · nlinarith [hShi']
  have hBclose' : dist ((f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
       ((L : ℝ) * Real.log (L : ℝ))) (q * c) < r / 2 := by
    rw [Real.dist_eq]
    have hη : 0 < r / (4 * (2 * a + 1)) := heta
    have hqη : q * (r / (4 * (2 * a + 1))) ≤ r / 4 := by
      calc
        q * (r / (4 * (2 * a + 1))) ≤ (2 * a + 1) * (r / (4 * (2 * a + 1))) :=
          mul_le_mul_of_nonneg_right (le_of_lt hqsmall) (le_of_lt hη)
        _ = r / 4 := by field_simp
    have hr4 : r / 4 < r / 2 := by linarith
    exact lt_of_le_of_lt (hBclose) (lt_of_le_of_lt hqη hr4)
  have hWc : dist (q * c) (2 * a * c) < r / 2 := by
    rw [hqForm]
    exact hNwc L hLwc
  have htotal : dist ((f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
      ((L : ℝ) * Real.log (L : ℝ))) (2 * a * c) < r := by
    calc
      dist ((f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
          ((L : ℝ) * Real.log (L : ℝ))) (2 * a * c) ≤
          dist ((f L 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f L m) /
              ((L : ℝ) * Real.log (L : ℝ))) (q * c) + dist (q * c) (2 * a * c) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hBclose' hWc
      _ = r := by ring
  simpa only [Real.dist_eq] using htotal

theorem cap_block_variance_nonneg {Θ : ℝ} (hspec : SphereLib.Slepian.SpectrumInUnit Θ) (L m : ℕ) :
    0 ≤ SphereLib.Slepian.blockVariance Θ L m := by
  have htrace := SphereLib.Slepian.re_trace_sub_mul_self_eq_sum
    (Fin (L + 1 - m)) (SphereLib.Slepian.capBlock Θ L m) (SphereLib.Slepian.capBlock_isHermitian Θ L m)
  rw [SphereLib.Slepian.blockVariance, htrace]
  apply Finset.sum_nonneg
  intro i hi
  have he := hspec L m i
  exact mul_nonneg he.1 (sub_nonneg.mpr he.2)

theorem cap_block_plunge_mul_variance {Θ ε : ℝ} (hspec : SphereLib.Slepian.SpectrumInUnit Θ)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (L m : ℕ) :
    (SphereLib.Slepian.blockPlunge Θ L m ε : ℝ) * (ε * (1 - ε)) ≤ SphereLib.Slepian.blockVariance Θ L m := by
  have h := SphereLib.Slepian.plunge_card_mul_le_variance
    (SphereLib.Slepian.capBlock Θ L m) (SphereLib.Slepian.capBlock_isHermitian Θ L m)
    ε hε hεhalf (fun i => hspec L m i)
  simpa [SphereLib.Slepian.blockPlunge, SphereLib.Slepian.blockVariance] using h

theorem sum_Icc_split {L M : ℕ} (hML : M ≤ L) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 L, f m) =
      (∑ m ∈ Finset.Icc 1 M, f m) + (∑ m ∈ Finset.Icc (M + 1) L, f m) := by
  have hUnion : Finset.Icc 1 L = Finset.Icc 1 M ∪ Finset.Icc (M + 1) L := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hDisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) L) := by
    apply Finset.disjoint_left.2
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega
  rw [hUnion, Finset.sum_union hDisj]

theorem plunge_split {Θ ε : ℝ} (L M : ℕ) (hML : M ≤ L) :
    (SphereLib.Slepian.plungeCount Θ L ε : ℝ) =
      (SphereLib.Slepian.blockPlunge Θ L 0 ε : ℝ) +
        2 * ∑ m ∈ Finset.Icc 1 M, (SphereLib.Slepian.blockPlunge Θ L m ε : ℝ) +
        2 * ∑ m ∈ Finset.Icc (M + 1) L, (SphereLib.Slepian.blockPlunge Θ L m ε : ℝ) := by
  unfold SphereLib.Slepian.plungeCount
  push_cast
  rw [sum_Icc_split hML]
  ring

theorem variance_split {Θ : ℝ} (L M : ℕ) (hML : M ≤ L) :
    SphereLib.Slepian.totalVariance Θ L =
      SphereLib.Slepian.blockVariance Θ L 0 +
        2 * ∑ m ∈ Finset.Icc 1 M, SphereLib.Slepian.blockVariance Θ L m +
        2 * ∑ m ∈ Finset.Icc (M + 1) L, SphereLib.Slepian.blockVariance Θ L m := by
  unfold SphereLib.Slepian.totalVariance
  rw [sum_Icc_split hML]
  ring

theorem capPlunge_law_of_hypotheses : ∀ (Θ ε : ℝ), 0 < Θ → Θ ≤ Real.pi / 2 → 0 < ε → ε < 1 / 2 →
  SphereLib.Slepian.SpectrumInUnit Θ → SphereLib.Slepian.BulkCountLaw Θ ε →
  SphereLib.Slepian.TotalVarianceLaw Θ → SphereLib.Slepian.BulkVarianceLaw Θ →
  Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
    (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := by
  intro Θ ε hΘ hΘpi hε hεhalf hspec hcount htotal hvar
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΘlt : Θ < Real.pi := by
    calc
      Θ ≤ Real.pi / 2 := hΘpi
      _ < Real.pi := by nlinarith [Real.pi_pos]
  have hsPos : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘlt
  have hsLe : Real.sin Θ ≤ 1 := Real.sin_le_one Θ
  have hratio : 1 < (1 - ε) / ε := by
    apply (lt_div_iff₀ hε).2
    linarith
  have hlogPos : 0 < Real.log ((1 - ε) / ε) := Real.log_pos hratio
  have hCpos : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
  let s : ℝ := Real.sin Θ
  let g : ℝ := Real.log ((1 - ε) / ε) / Real.pi ^ 2
  let v : ℝ := 1 / (2 * Real.pi ^ 2)
  let C : ℝ := ε * (1 - ε)
  let A : ℝ := 2 * s * g
  have hs : 0 < s := by exact hsPos
  have hg : 0 < g := by
    dsimp [g]
    exact div_pos hlogPos (sq_pos_of_pos hpi)
  have hC : 0 < C := by exact hCpos
  have hAim : 2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε) = A := by
    dsimp [A, g, s]
    ring
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  let K : ℝ := 2 * s * g + s / (Real.pi ^ 2 * C)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let δ : ℝ := r / (8 * (1 + r + K))
  have hden : 0 < 1 + r + K := by linarith
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδlt : δ < 1 := by
    dsimp [δ]
    have hden8 : 0 < 8 * (1 + r + K) := by positivity
    rw [div_lt_iff₀ hden8]
    nlinarith [hr, hK]
  have hfrac : K / (1 + r + K) ≤ 1 :=
    (div_le_iff₀ hden).2 (by linarith)
  have hδK : δ * K ≤ r / 8 := by
    have heq : δ * K = (r / 8) * (K / (1 + r + K)) := by
      dsimp [δ]
      field_simp [ne_of_gt hden]
    calc
      δ * K = (r / 8) * (K / (1 + r + K)) := heq
      _ ≤ (r / 8) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = r / 8 := by ring
  have hfacPos : 0 < 1 - δ := by linarith
  have hfacLt : 1 - δ < 1 := by linarith
  let a : ℝ := (1 - δ) * s
  have haPos : 0 < a := by
    dsimp [a]
    exact mul_pos hfacPos hs
  have ha : 0 ≤ a := haPos.le
  have haLtS : a < s := by
    dsimp [a]
    simpa only [one_mul] using (mul_lt_mul_of_pos_right hfacLt hs)
  have haLt : a < 1 := lt_of_lt_of_le haLtS hsLe
  let p : ℕ → ℕ → ℝ := fun L m => (SphereLib.Slepian.blockPlunge Θ L m ε : ℝ)
  let w : ℕ → ℕ → ℝ := fun L m => SphereLib.Slepian.blockVariance Θ L m
  let D : ℕ → ℝ := fun L => (L : ℝ) * Real.log (L : ℝ)
  let bp : ℕ → ℝ := fun L => p L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), p L m
  let ep : ℕ → ℝ := fun L => 2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m
  let bv : ℕ → ℝ := fun L => w L 0 + 2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), w L m
  let ev : ℕ → ℝ := fun L => 2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, w L m
  let z : ℕ → ℝ := fun L => (SphereLib.Slepian.totalVariance Θ L / D L - bv L / D L) / C
  have hpLaw : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |p L m / Real.log (L : ℝ) - g| ≤ η := by
    intro η hη
    filter_upwards [hcount δ hδpos η hη] with L hL
    intro m hm
    simpa [p, a, s, g] using hL m hm
  have hwLaw : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |w L m / Real.log (L : ℝ) - v| ≤ η := by
    intro η hη
    filter_upwards [hvar δ hδpos η hη] with L hL
    intro m hm
    simpa [w, a, s, v] using hL m hm
  have hbp0 := weighted_bulk_tendsto a g ha p hpLaw
  have hbp : Filter.Tendsto (fun L : ℕ => bp L / D L) Filter.atTop (nhds (2 * a * g)) := by
    simpa [bp, D, p] using hbp0
  have hsort0 := weighted_bulk_tendsto a v ha w hwLaw
  have hsort : Filter.Tendsto (fun L : ℕ => bv L / D L) Filter.atTop (nhds (2 * a * v)) := by
    simpa [bv, D, w] using hsort0
  have htotal : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / D L) Filter.atTop
      (nhds (s / Real.pi ^ 2)) := by
    simpa only [SphereLib.Slepian.TotalVarianceLaw, D, s] using htotal
  have hdiff := htotal.sub hsort
  have hdiffEq : (s / Real.pi ^ 2 - 2 * a * v) / C = δ * s / (Real.pi ^ 2 * C) := by
    dsimp [a, v]
    ring
  have hz : Filter.Tendsto z Filter.atTop (nhds (δ * s / (Real.pi ^ 2 * C))) := by
    simpa only [z, hdiffEq] using hdiff.div_const C
  have hK1 : 2 * s * g ≤ K := by
    dsimp [K]
    have hnonneg : 0 ≤ s / (Real.pi ^ 2 * C) := by positivity
    linarith
  have hK2 : s / (Real.pi ^ 2 * C) ≤ K := by
    dsimp [K]
    have hnonneg : 0 ≤ 2 * s * g := by positivity
    linarith
  have hgap : 2 * a * g + δ * (2 * s * g) = A := by
    dsimp [A, a]
    ring
  have hgapSmall : δ * (2 * s * g) ≤ r / 8 := by
    calc
      δ * (2 * s * g) ≤ δ * K := mul_le_mul_of_nonneg_left hK1 (le_of_lt hδpos)
      _ ≤ r / 8 := hδK
  have hgapNonneg : 0 ≤ δ * (2 * s * g) := by positivity
  have hedgeEq : δ * s / (Real.pi ^ 2 * C) = δ * (s / (Real.pi ^ 2 * C)) := by ring
  have hedgeSmall : δ * s / (Real.pi ^ 2 * C) ≤ r / 8 := by
    rw [hedgeEq]
    calc
      δ * (s / (Real.pi ^ 2 * C)) ≤ δ * K := mul_le_mul_of_nonneg_left hK2 (le_of_lt hδpos)
      _ ≤ r / 8 := hδK
  have hML : ∀ L : ℕ, Nat.floor (a * (L : ℝ)) ≤ L := by
    intro L
    have hf : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ a * (L : ℝ) :=
      Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg L))
    have hle : a * (L : ℝ) ≤ (L : ℝ) := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_of_lt haLt) (Nat.cast_nonneg L))
    have hreal : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ (L : ℝ) := hf.trans hle
    exact_mod_cast hreal
  have hpSplit (L : ℕ) : (SphereLib.Slepian.plungeCount Θ L ε : ℝ) = bp L + ep L := by
    rw [plunge_split L (Nat.floor (a * (L : ℝ))) (hML L)]
  have hwSplit (L : ℕ) : SphereLib.Slepian.totalVariance Θ L = bv L + ev L := by
    rw [variance_split L (Nat.floor (a * (L : ℝ))) (hML L)]
  have hbudget (L : ℕ) : ep L * C ≤ ev L := by
    change (2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m) * C ≤
      2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, w L m
    have hsums : (∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m) * C ≤
        ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, w L m := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m hm
      exact cap_block_plunge_mul_variance hspec hε hεhalf L m
    calc
      (2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m) * C =
          2 * ((∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m) * C) := by ring
      _ ≤ 2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, w L m :=
        mul_le_mul_of_nonneg_left hsums (by norm_num)
  have hepNonneg (L : ℕ) : 0 ≤ ep L := by
    change 0 ≤ 2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, p L m
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro m hm
    simp [p]
  have hDpos {L : ℕ} (hL : 2 ≤ L) : 0 < D L := by
    dsimp [D]
    apply mul_pos
    · exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hpNorm (L : ℕ) : (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L = bp L / D L + ep L / D L := by
    rw [hpSplit L, add_div]
  have hwNorm (L : ℕ) : z L = (ev L / D L) / C := by
    dsimp [z]
    rw [hwSplit L]
    ring
  have hEdgeNorm {L : ℕ} (hL : 2 ≤ L) : ep L / D L ≤ z L := by
    have hD := hDpos hL
    have hcross : ep L * (D L * C) ≤ ev L * D L := by
      calc
        ep L * (D L * C) = (ep L * C) * D L := by ring
        _ ≤ ev L * D L := mul_le_mul_of_nonneg_right (hbudget L) (le_of_lt hD)
    have hdiv : ep L / D L ≤ ev L / (D L * C) :=
      (div_le_div_iff₀ hD (mul_pos hD hC)).2 hcross
    have heq : ev L / (D L * C) = (ev L / D L) / C := by
      field_simp [ne_of_gt hD, ne_of_gt hC]
    calc
      ep L / D L ≤ ev L / (D L * C) := hdiv
      _ = (ev L / D L) / C := heq
      _ = z L := (hwNorm L).symm
  rcases Metric.tendsto_atTop.1 hbp (r / 4) (by positivity) with ⟨Nb, hNb⟩
  rcases Metric.tendsto_atTop.1 hz (r / 4) (by positivity) with ⟨Nz, hNz⟩
  refine ⟨max Nb (max Nz 2), ?_⟩
  intro L hLN
  have hLb : Nb ≤ L := le_trans (le_max_left _ _) hLN
  have hLz : Nz ≤ L := le_trans (le_max_left Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hLN)
  have hL2 : 2 ≤ L := le_trans (le_max_right Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hLN)
  have hD := hDpos hL2
  have hBabs : |bp L / D L - 2 * a * g| < r / 4 := by
    simpa only [Real.dist_eq] using hNb L hLb
  have hBbounds := abs_lt.mp hBabs
  have hZdist : dist (z L) (δ * s / (Real.pi ^ 2 * C)) < r / 4 := hNz L hLz
  have hZupper : z L < δ * s / (Real.pi ^ 2 * C) + r / 4 := by
    rw [Real.dist_eq] at hZdist
    have hh := abs_lt.mp hZdist
    linarith
  have hPge : bp L / D L ≤ (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L := by
    rw [hpNorm L]
    exact le_add_of_nonneg_right (div_nonneg (hepNonneg L) (le_of_lt hD))
  have hEupper : ep L / D L < 3 * r / 8 := by
    have hENorm := hEdgeNorm hL2
    have hsmall := hedgeSmall
    linarith
  have hPupper : (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L < A + r := by
    rw [hpNorm L]
    have hBupper : bp L / D L < 2 * a * g + r / 4 := by linarith [hBbounds.2]
    linarith [hgap]
  have hPlower : A - r < (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L := by
    have hBlower : 2 * a * g - r / 4 < bp L / D L := by linarith [hBbounds.1]
    linarith [hPge, hgap, hgapSmall]
  have hAbs : |(SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L - A| < r := by
    rw [abs_lt]
    constructor <;> linarith
  have hDist : dist ((SphereLib.Slepian.plungeCount Θ L ε : ℝ) / D L)
      (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε)) < r := by
    rw [hAim, Real.dist_eq]
    exact hAbs
  simpa [D] using hDist

end SphereLib.Slepian.CapPlungeLaw
