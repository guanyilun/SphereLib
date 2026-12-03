import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.Zones.Reflection

/-! Machine-found proof (Lean service goal CAPTOTMOM_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof

-- CAPTOTMOM_whole: the total symmetric-moment law for the cap blocks.
-- Write s_{m,n} = symMoment Θ L m n and T_n(L) = s_{0,n} + 2 * ∑ m ∈ Icc 1 L, s_{m,n}.  With
-- M = floor((1-δ) sin Θ L), the bulk part T_n^{bulk} = s_{0,n} + 2 * ∑ m ∈ Icc 1 M, s_{m,n} tends to
-- 2 (1-δ) sin Θ c_n by BulkSymMomentLaw (via weighted_bulk_tendsto).  The edge part
-- E_n = 2 * ∑ m ∈ Icc (M+1) L, s_{m,n} satisfies 0 ≤ E_n ≤ E_1 (each (λ(1-λ))^n ≤ λ(1-λ) because the
-- eigenvalues lie in [0,1]) and E_1 = totalVariance Θ L - T_1^{bulk}, whose normalized limit is
-- sin Θ/π² - 2(1-δ) sin Θ/(2π²) = δ sin Θ/π².  Squeeze and let δ → 0.  ZREFL supplies the three laws.

theorem sym_nonneg (Θ : ℝ) (L m n : ℕ) : 0 ≤ SphereLib.Slepian.symMoment Θ L m n := by
  have hspec := SphereLib.Slepian.spectrumInUnit Θ
  unfold SphereLib.Slepian.symMoment
  refine Finset.sum_nonneg (fun i _ => pow_nonneg ?_ n)
  exact mul_nonneg (hspec L m i).1 (sub_nonneg.mpr (hspec L m i).2)

theorem sym_le_var (Θ : ℝ) (L m n : ℕ) (hn : 1 ≤ n) :
    SphereLib.Slepian.symMoment Θ L m n ≤ SphereLib.Slepian.blockVariance Θ L m := by
  have hspec := SphereLib.Slepian.spectrumInUnit Θ
  have hsym : SphereLib.Slepian.symMoment Θ L m 1 = SphereLib.Slepian.blockVariance Θ L m :=
    SphereLib.Slepian.Internal.CapComparison.Proof.capcmp_sym_one Θ L m
  rw [← hsym]
  unfold SphereLib.Slepian.symMoment
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hx0 : 0 ≤ (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i := (hspec L m i).1
  have hx1 : (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i ≤ 1 := (hspec L m i).2
  have hbase : 0 ≤ (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) :=
    mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hbase1 : (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) ≤ 1 :=
    le_trans (mul_le_of_le_one_right hx0 (sub_le_self 1 hx0)) hx1
  have hstep : ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) ^ n ≤
        ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) ^ (1 : ℕ) :=
    pow_le_pow_of_le_one hbase hbase1 hn
  exact hstep

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
    Filter.Tendsto
      (fun L : ℕ => (SphereLib.Slepian.symMoment Θ L 0 n +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / (L * Real.log L))
      Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n)) := by
  intro Θ hΘ hΘπ n hn
  have hZ := SphereLib.Slepian.Internal.Zones.Reflection.main Θ hΘ hΘπ
  have hbulk : SphereLib.Slepian.BulkSymMomentLaw Θ := hZ.1
  have hvar : SphereLib.Slepian.BulkVarianceLaw Θ := hZ.2.1
  have htot : SphereLib.Slepian.TotalVarianceLaw Θ := hZ.2.2.1
  have hsPos : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘπ
  have hsLe : Real.sin Θ ≤ 1 := Real.sin_le_one Θ
  let s : ℝ := Real.sin Θ
  let c : ℝ := SphereLib.Slepian.symMomentConstant n
  let v : ℝ := 1 / (2 * Real.pi ^ 2)
  let D : ℕ → ℝ := fun L => (L : ℝ) * Real.log (L : ℝ)
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  let K : ℝ := 2 * s * |c| + s / Real.pi ^ 2
  have hs0 : 0 ≤ s := le_of_lt hsPos
  have hcabs0 : 0 ≤ 2 * s * |c| := mul_nonneg (mul_nonneg (by norm_num) hs0) (abs_nonneg c)
  have hsπ0 : 0 ≤ s / Real.pi ^ 2 := div_nonneg hs0 (sq_nonneg _)
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [hcabs0, hsπ0]
  let δ : ℝ := r / (8 * (1 + r + K))
  have hden : 0 < 1 + r + K := by linarith
  have hden8 : 0 < 8 * (1 + r + K) := by positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact div_pos hr hden8
  have hδlt : δ < 1 := by
    dsimp [δ]
    rw [div_lt_iff₀ hden8]
    nlinarith [hr, hK]
  have hδK : δ * K ≤ r / 8 := by
    have heq : δ * K = (r / 8) * (K / (1 + r + K)) := by
      dsimp [δ]
      field_simp [ne_of_gt hden]
    have hfrac : K / (1 + r + K) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
    calc
      δ * K = (r / 8) * (K / (1 + r + K)) := heq
      _ ≤ (r / 8) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = r / 8 := by ring
  have hfacPos : 0 < 1 - δ := by linarith [hδlt]
  let a : ℝ := (1 - δ) * s
  have haPos : 0 < a := by
    dsimp [a]
    exact mul_pos hfacPos hsPos
  have ha : 0 ≤ a := le_of_lt haPos
  have haLe : a ≤ 1 := by
    dsimp [a]
    have h1 : (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ :=
      mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) - δ ≤ 1) hs0
    have h2 : (1:ℝ) * Real.sin Θ = Real.sin Θ := one_mul _
    linarith [h1, h2, hsLe]
  have hML : ∀ L : ℕ, Nat.floor (a * (L : ℝ)) ≤ L := by
    intro L
    have hf : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ a * (L : ℝ) :=
      Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg L))
    have hle : a * (L : ℝ) ≤ (L : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right haLe (Nat.cast_nonneg L)
      simpa using h2
    have hreal : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ (L : ℝ) := hf.trans hle
    exact_mod_cast hreal
  have hpLaw : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |SphereLib.Slepian.symMoment Θ L m n / Real.log (L : ℝ) - c| ≤ η := by
    intro η hη
    filter_upwards [hbulk n hn δ hδpos η hη] with L hL
    intro m hm
    simpa [a, s, c] using hL m hm
  have hwLaw : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |SphereLib.Slepian.blockVariance Θ L m / Real.log (L : ℝ) - v| ≤ η := by
    intro η hη
    filter_upwards [hvar δ hδpos η hη] with L hL
    intro m hm
    simpa [a, s, v] using hL m hm
  have hbp0 := SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a c ha
    (fun L m => SphereLib.Slepian.symMoment Θ L m n) hpLaw
  have hbp1 := SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a v ha
    (fun L m => SphereLib.Slepian.blockVariance Θ L m) hwLaw
  let bp : ℕ → ℝ := fun L => SphereLib.Slepian.symMoment Θ L 0 n +
    2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.symMoment Θ L m n
  let ep : ℕ → ℝ := fun L =>
    2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, SphereLib.Slepian.symMoment Θ L m n
  let bv : ℕ → ℝ := fun L => SphereLib.Slepian.blockVariance Θ L 0 +
    2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m
  let ev : ℕ → ℝ := fun L =>
    2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, SphereLib.Slepian.blockVariance Θ L m
  have hbp : Filter.Tendsto (fun L : ℕ => bp L / D L) Filter.atTop (nhds (2 * a * c)) := by
    simpa [bp, D] using hbp0
  have hbv : Filter.Tendsto (fun L : ℕ => bv L / D L) Filter.atTop (nhds (2 * a * v)) := by
    simpa [bv, D] using hbp1
  have htotal : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / D L) Filter.atTop
      (nhds (Real.sin Θ / Real.pi ^ 2)) := by
    simpa only [SphereLib.Slepian.TotalVarianceLaw, D] using htot
  have hpSplit (L : ℕ) :
      (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) = bp L + ep L := by
    dsimp [bp, ep]
    rw [SphereLib.Slepian.CapPlungeLaw.sum_Icc_split (hML L)]
    ring
  have hvSplit (L : ℕ) : SphereLib.Slepian.totalVariance Θ L = bv L + ev L := by
    simpa [bv, ev] using
      SphereLib.Slepian.CapPlungeLaw.variance_split L (Nat.floor (a * (L : ℝ))) (hML L)
  have hbudget (L : ℕ) : ep L ≤ ev L := by
    dsimp [ep, ev]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum (fun m _ => ?_)
    exact sym_le_var Θ L m n hn
  have hepNonneg (L : ℕ) : 0 ≤ ep L := by
    dsimp [ep]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun m _ => sym_nonneg Θ L m n)
  have hDpos {L : ℕ} (hL : 2 ≤ L) : 0 < D L := by
    dsimp [D]
    apply mul_pos
    · exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hpNorm (L : ℕ) :
      (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L =
        bp L / D L + ep L / D L := by
    rw [hpSplit L, add_div]
  have hevEq (L : ℕ) : ev L = SphereLib.Slepian.totalVariance Θ L - bv L := by
    rw [hvSplit L]
    ring
  let z : ℕ → ℝ := fun L => (SphereLib.Slepian.totalVariance Θ L - bv L) / D L
  have hEdgeNorm {L : ℕ} (hL : 2 ≤ L) : ep L / D L ≤ z L := by
    have hD := hDpos hL
    have hle : ep L ≤ SphereLib.Slepian.totalVariance Θ L - bv L := by
      rw [← hevEq L]
      exact hbudget L
    exact div_le_div_of_nonneg_right hle (le_of_lt hD)
  have hdiff := htotal.sub hbv
  have hdiffEq : Real.sin Θ / Real.pi ^ 2 - 2 * a * v = δ * s / Real.pi ^ 2 := by
    dsimp [a, v, s]
    field_simp [Real.pi_ne_zero]
    ring
  have hz : Filter.Tendsto z Filter.atTop (nhds (δ * s / Real.pi ^ 2)) := by
    simpa [z, sub_div, hdiffEq, s] using hdiff
  let A : ℝ := 2 * s * c
  have hAim : 2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n = A := by
    simp [A, s, c]
  have hgapEq : 2 * a * c + 2 * δ * s * c = A := by
    dsimp [A, a]
    ring
  have hgap2 : 2 * a * c = A - 2 * δ * s * c := by linarith [hgapEq]
  have h2δs : 0 ≤ 2 * δ * s := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hδpos)) hs0
  have hgapUp : 2 * a * c ≤ A + 2 * δ * s * |c| := by
    have h1 : (2 * δ * s) * (-c) ≤ (2 * δ * s) * |c| :=
      mul_le_mul_of_nonneg_left (neg_le_abs c) h2δs
    have h2 : (2 * δ * s) * (-c) = -((2 * δ * s) * c) := by ring
    have h3 : 2 * δ * s * c = (2 * δ * s) * c := by ring
    linarith [hgap2]
  have hgapLo : A - 2 * δ * s * |c| ≤ 2 * a * c := by
    have h1 : (2 * δ * s) * c ≤ (2 * δ * s) * |c| :=
      mul_le_mul_of_nonneg_left (le_abs_self c) h2δs
    have h3 : 2 * δ * s * c = (2 * δ * s) * c := by ring
    linarith [hgap2]
  have hgapSmall : 2 * δ * s * |c| ≤ r / 8 := by
    have h1 : 2 * s * |c| ≤ K := by
      dsimp [K]
      linarith [hsπ0]
    calc
      2 * δ * s * |c| = δ * (2 * s * |c|) := by ring
      _ ≤ δ * K := mul_le_mul_of_nonneg_left h1 (le_of_lt hδpos)
      _ ≤ r / 8 := hδK
  have hedgeSmall : δ * s / Real.pi ^ 2 ≤ r / 8 := by
    have h1 : s / Real.pi ^ 2 ≤ K := by
      dsimp [K]
      linarith [hcabs0]
    calc
      δ * s / Real.pi ^ 2 = δ * (s / Real.pi ^ 2) := by rw [mul_div_assoc]
      _ ≤ δ * K := mul_le_mul_of_nonneg_left h1 (le_of_lt hδpos)
      _ ≤ r / 8 := hδK
  rcases Metric.tendsto_atTop.1 hbp (r / 4) (by positivity) with ⟨Nb, hNb⟩
  rcases Metric.tendsto_atTop.1 hz (r / 4) (by positivity) with ⟨Nz, hNz⟩
  refine ⟨max Nb (max Nz 2), ?_⟩
  intro L hLN
  have hLb : Nb ≤ L := le_trans (le_max_left _ _) hLN
  have hLz : Nz ≤ L := le_trans (le_trans (le_max_left Nz 2) (le_max_right Nb (max Nz 2))) hLN
  have hL2 : 2 ≤ L := le_trans (le_max_right Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hLN)
  have hD := hDpos hL2
  have hBabs : |bp L / D L - 2 * a * c| < r / 4 := by
    simpa only [Real.dist_eq] using hNb L hLb
  have hBbounds := abs_lt.mp hBabs
  have hZdist : dist (z L) (δ * s / Real.pi ^ 2) < r / 4 := hNz L hLz
  have hZupper : z L < δ * s / Real.pi ^ 2 + r / 4 := by
    rw [Real.dist_eq] at hZdist
    have hh := abs_lt.mp hZdist
    linarith
  have hPge : bp L / D L ≤
      (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L := by
    rw [hpNorm L]
    exact le_add_of_nonneg_right (div_nonneg (hepNonneg L) (le_of_lt hD))
  have hEupper : ep L / D L < 3 * r / 8 := by
    have hENorm := hEdgeNorm hL2
    linarith
  have hPupper :
      (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L < A + r := by
    rw [hpNorm L]
    have hBupper : bp L / D L < 2 * a * c + r / 4 := by linarith [hBbounds.2]
    linarith [hgapUp, hgapSmall]
  have hPlower : A - r <
      (SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L := by
    rw [hpNorm L]
    have hBlower : 2 * a * c - r / 4 < bp L / D L := by linarith [hBbounds.1]
    have hepD : 0 ≤ ep L / D L := div_nonneg (hepNonneg L) (le_of_lt hD)
    linarith [hgapLo, hgapSmall]
  have hAbs : |(SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L - A| < r := by
    rw [abs_lt]
    constructor <;> linarith
  have hDist : dist ((SphereLib.Slepian.symMoment Θ L 0 n +
        2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ L m n) / D L)
      (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n) < r := by
    rw [hAim, Real.dist_eq]
    exact hAbs
  simpa [D] using hDist


end SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof
