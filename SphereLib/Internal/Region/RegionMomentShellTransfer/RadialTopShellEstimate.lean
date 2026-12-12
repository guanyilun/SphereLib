import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit
import SphereLib.Internal.Crossing.CrossingMatrixCouplingBound
import SphereLib.Internal.CapLaw.CapTraceFormula
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_assemble of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.RadialTopShellEstimate

-- SHELLTRANS3_st_decouple_sd_ge2_sg_top_st_radial_sr_assemble
-- Assemble leaf: the four radial sub-results (sr_trace, sr_profile, sr_lap, sr_radial)
-- imply the top-shell pair decoupling bound |kap| <= C P (L+1) 2^j / 2^(J-2) with C = 4 K.
-- Notation: J := shellCount L, W := (2:ℝ)^(J-2), N := (L:ℝ)+1,
-- V l := shellWeight L (J-2) l + shellWeight L (J-1) l.

/- 12 * N * W * (M / W^2)^2 = 12 * M^2 * N / W^3 for W > 0. -/
theorem my_energy_arith (N M W : ℝ) (hW : 0 < W) :
    (12:ℝ) * N * W * (M / W ^ 2) ^ 2 = (12 * M ^ 2) * N / W ^ 3 := by
  have hne : W ≠ 0 := ne_of_gt hW
  field_simp [hne]

/- 4 * 2 ^ j = 2 ^ (j + 2) in ℕ. -/
theorem my_pow4 (j : ℕ) : (4:ℕ) * 2 ^ j = 2 ^ (j + 2) := by
  have h : (4:ℕ) = 2 ^ 2 := by norm_num
  rw [h, ← Nat.pow_add]
  congr 1
  omega

/- Geometric bookkeeping from the identity shellCount L = 1 + Nat.log 2 (L+1). -/
theorem my_shell (L j : ℕ) (hj : j + 4 ≤ SphereLib.Slepian.shellCount L) :
    4 * (2:ℕ) ^ j ≤ L + 1 ∧
    (L:ℝ) + 1 ≤ 4 * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) ∧
    (1:ℝ) ≤ (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
  have hJ : SphereLib.Slepian.shellCount L = 1 + Nat.log 2 (L + 1) :=
    SphereLib.Internal.Region.RegionMomentShellTransfer.RetainedCellSumLimit.sh3_shellCount_val L
  have hlog : j + 3 ≤ Nat.log 2 (L + 1) := by
    rw [hJ] at hj
    omega
  have hpow : (2:ℕ) ^ (j + 3) ≤ L + 1 :=
    (Nat.le_log_iff_pow_le (show (1:ℕ) < 2 by norm_num) (show L + 1 ≠ 0 by omega)).mp hlog
  have h4 : 4 * (2:ℕ) ^ j ≤ L + 1 := by
    rw [my_pow4 j]
    exact (Nat.pow_le_pow_right (show (2:ℕ) > 0 by norm_num) (show j + 2 ≤ j + 3 by omega)).trans hpow
  have hlt : L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) :=
    Nat.lt_pow_succ_log_self (show (1:ℕ) < 2 by norm_num) (L + 1)
  have h2 : (2:ℕ) ^ (Nat.log 2 (L + 1) + 1) = 2 ^ SphereLib.Slepian.shellCount L := by
    rw [hJ, Nat.add_comm]
  have hL : L + 1 ≤ 2 ^ SphereLib.Slepian.shellCount L := by
    rw [← h2]
    exact Nat.le_of_lt hlt
  have h4n : (4:ℕ) * 2 ^ (SphereLib.Slepian.shellCount L - 2) = 2 ^ SphereLib.Slepian.shellCount L := by
    calc (4:ℕ) * 2 ^ (SphereLib.Slepian.shellCount L - 2)
        = 2 ^ 2 * 2 ^ (SphereLib.Slepian.shellCount L - 2) := by norm_num
      _ = (2:ℕ) ^ (2 + (SphereLib.Slepian.shellCount L - 2)) := (Nat.pow_add 2 2 _).symm
      _ = 2 ^ SphereLib.Slepian.shellCount L := by
          rw [show (2:ℕ) + (SphereLib.Slepian.shellCount L - 2) = SphereLib.Slepian.shellCount L by omega]
  have hbig : (L:ℝ) + 1 ≤ 4 * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
    have hL' : L + 1 ≤ 4 * (2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2) := by
      rw [h4n]
      exact hL
    exact_mod_cast hL'
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
    exact_mod_cast (Nat.one_le_two_pow (n := SphereLib.Slepian.shellCount L - 2))
  exact ⟨h4, hbig, h1⟩

/- S <= N * W * c when S <= N^2, N <= 4 W and 4 <= c. -/
theorem my_geom (S N W c : ℝ) (hS : S ≤ N ^ 2) (hw : N ≤ 4 * W) (hN : 0 ≤ N) (hW : 0 ≤ W)
    (hc : (4:ℝ) ≤ c) : S ≤ N * W * c := by
  have hNW : 0 ≤ N * W := mul_nonneg hN hW
  have ha : N * N ≤ N * (4 * W) := mul_le_mul_of_nonneg_left hw hN
  have hb : (4:ℝ) * (N * W) ≤ c * (N * W) := mul_le_mul_of_nonneg_right hc hNW
  have hc1 : N * N = N ^ 2 := by ring
  have hc2 : N * (4 * W) = (4:ℝ) * (N * W) := by ring
  have hc3 : c * (N * W) = N * W * c := by ring
  nlinarith [ha, hb, hc1, hc2, hc3]

/- (1 - cos u) * cqZ L V u = cqZ (L+1) (cqLap V) u when V (L+1) = V (L+2) = 0. -/
theorem my_rel (L : ℕ) (V : ℕ → ℝ) (h1 : V (L + 1) = 0) (h2 : V (L + 2) = 0) (u : ℝ) :
    (1 - Real.cos u) * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L V u
      = SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ (L + 1)
          (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V) u := by
  change (1 - Real.cos u) *
      SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqK L V (Real.cos u)
      = SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqK (L + 1)
          (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V) (Real.cos u)
  exact SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_lap_kernel L V h1 h2 (Real.cos u)

/- Energy of the top pair profile: ∫ cqZ L V ^ 2 sin <= N * W. -/
theorem my_energy_b (L : ℕ) (V : ℕ → ℝ) (hV : ∀ l, 0 ≤ V l ∧ V l ≤ 1)
    (hw : (L:ℝ) + 1 ≤ 4 * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) :
    (∫ u in (0:ℝ)..Real.pi,
        SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L V u ^ 2 * Real.sin u) ≤
      (1:ℝ) * ((L:ℝ) + 1) * (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by
  set W : ℝ := (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)
  set N : ℝ := (L:ℝ) + 1
  have hsum : (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * V l ^ 2) ≤ N ^ 2 := by
    have hterm : ∀ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * V l ^ 2 ≤ (2 * (l:ℝ) + 1) := by
      intro l hl
      have h1 := hV l
      have h2 : V l ^ 2 ≤ 1 := by nlinarith [sq_nonneg (V l - 1)]
      have h3 : (0:ℝ) ≤ 2 * (l:ℝ) + 1 := by positivity
      nlinarith
    have hS := Finset.sum_le_sum hterm
    have h3 : (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1)) = N ^ 2 := by
      have h := SphereLib.Internal.CapLaw.CapTraceFormula.t1_sum_odd L
      rw [← Finset.sum_div] at h
      simp only [N] at h ⊢
      linarith
    exact hS.trans (le_of_eq h3)
  have hI : (∫ u in (0:ℝ)..Real.pi,
        SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L V u ^ 2 * Real.sin u)
      = (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * V l ^ 2) / (8 * Real.pi ^ 2) := by
    rw [SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_z_sq_subst L V]
    have hrowe := SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_rowe0 L V
    have hI2 : (∫ t in (-1:ℝ)..1,
          SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmK L V t ^ 2)
        = SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L V / (2 * Real.pi) := by
      rw [eq_div_iff (by positivity)]
      rw [mul_comm (2 * Real.pi)] at hrowe
      exact hrowe
    rw [hI2]
    show SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L V / (2 * Real.pi) = _
    rw [show SphereLib.Internal.Crossing.CrossingWeightedMassBound.cmE0 L V
          = (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * V l ^ 2) / (4 * Real.pi) from rfl]
    field_simp
    ring
  have hc : (4:ℝ) ≤ 4 * Real.pi * (2 * Real.pi) := by
    have h := Real.pi_gt_three
    nlinarith [Real.pi_pos]
  rw [hI]
  have hWpos : 0 < W := by positivity
  have hNpos : 0 ≤ N := by positivity
  have hWle : 0 ≤ W := le_of_lt hWpos
  have hbase : (∑ l ∈ Finset.range (L + 1), (2 * (l:ℝ) + 1) * V l ^ 2)
      ≤ N * W * (4 * Real.pi * (2 * Real.pi)) :=
    my_geom _ N W (4 * Real.pi * (2 * Real.pi)) hsum hw hNpos hWle hc
  rw [show (8:ℝ) * Real.pi ^ 2 = 4 * Real.pi * (2 * Real.pi) by ring]
  refine (div_le_iff₀ (by positivity)).2 ?_
  rw [one_mul]
  exact hbase

/- Energy of the Laplacian of the top pair profile: ∫ cqZ (L+1) (cqLap V) ^ 2 sin <= 12 M^2 N / W^3. -/
theorem my_energy_e (L : ℕ) (V : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hz : ∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 →
        SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V l = 0)
    (hb : ∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V l| ≤
        M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) :
    (∫ u in (0:ℝ)..Real.pi, SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ (L + 1)
          (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V) u ^ 2 * Real.sin u) ≤
      (12 * M ^ 2) * ((L:ℝ) + 1) / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 3 := by
  have hWn : (1:ℕ) ≤ 2 ^ (SphereLib.Slepian.shellCount L - 2) := Nat.one_le_two_pow
  have hce := SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_energy L
      ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) (L + 1) (by omega) hWn
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap V)
      (M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) hz hb
  have hcast : (((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2) : ℕ) : ℝ)
      = (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by exact_mod_cast rfl
  have hWpos : (0:ℝ) < (2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2) := by positivity
  rw [hcast] at hce
  refine hce.trans ?_
  exact le_of_eq
    (my_energy_arith ((L:ℝ) + 1) M ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) hWpos)

/- Final rescaling: 4 P (K N X / W) = (4 K) P N X / W. -/
theorem my_final (P K N X W : ℝ) (hW : W ≠ 0) :
    4 * P * (K * N * X / W) = (4 * K) * P * N * X / W := by
  field_simp [hW]

theorem main :
(∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
      j + 4 ≤ SphereLib.Slepian.shellCount L →
      |SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j (SphereLib.Slepian.shellCount L - 2) + SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤
        4 * P * ∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) u| * u * Real.sin u) →
    (∀ (L : ℕ), 2 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ≤ 1) ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 1) = 0 ∧ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 2) = 0) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ), 4 ≤ SphereLib.Slepian.shellCount L →
      (∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l| ≤ M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2) ∧ (∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 → SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l + SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0)) →
    (∀ (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → ∃ K : ℝ, 0 ≤ K ∧ ∀ (L j : ℕ) (b e : ℝ → ℝ) (w : ℝ), 0 < w →
      4 * (2:ℕ) ^ j ≤ L + 1 → Continuous b → Continuous e → (∀ u, (1 - Real.cos u) * b u = e u) →
      (∫ u in (0:ℝ)..Real.pi, b u ^ 2 * Real.sin u) ≤ C₁ * ((L:ℝ) + 1) * w →
      (∫ u in (0:ℝ)..Real.pi, e u ^ 2 * Real.sin u) ≤ C₂ * ((L:ℝ) + 1) / w ^ 3 →
      (∫ u in (0:ℝ)..Real.pi, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L (SphereLib.Slepian.shellWeight L j) u * b u| * u * Real.sin u) ≤ K * ((L:ℝ) + 1) * 2 ^ j / w) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L j : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P →
j + 4 ≤ SphereLib.Slepian.shellCount L →
|SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j (SphereLib.Slepian.shellCount L - 2) + SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs.kap Ω L j (SphereLib.Slepian.shellCount L - 1)| ≤ C * P * ((L : ℝ) + 1) * 2 ^ j / 2 ^ (SphereLib.Slepian.shellCount L - 2)
  := by
  intro htrace hprofile hlap hradial
  obtain ⟨M, hM0, hlapb⟩ := hlap
  obtain ⟨K, hK0, hKall⟩ := hradial 1 (12 * M ^ 2) (by norm_num) (by positivity)
  refine ⟨4 * K, by positivity, ?_⟩
  intro Ω P L j hΩ hP hcb hj
  obtain ⟨h4j, hbig, _h1w⟩ := my_shell L j hj
  have hJ2 : 2 ≤ SphereLib.Slepian.shellCount L := by omega
  have hJ4 : 4 ≤ SphereLib.Slepian.shellCount L := by omega
  have hpro := hprofile L hJ2
  have hlapf := hlapb L hJ4
  have hv : ∀ l, 0 ≤ (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
        SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ∧
      (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
        SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l ≤ 1 := hpro.1
  have h1v : (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 1) = 0 := hpro.2.1
  have h2v : (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
      SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) (L + 2) = 0 := hpro.2.2
  have hzl : ∀ l, l < L + 1 - 2 * ((2:ℕ) ^ (SphereLib.Slepian.shellCount L - 2)) - 1 →
      SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap
        (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
          SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l = 0 := hlapf.2
  have hbl : ∀ l, |SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap
        (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
          SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l) l| ≤
      M / ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2)) ^ 2 := hlapf.1
  have hrad := hKall L j
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ L
        (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
          SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l))
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqZ (L + 1)
        (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cqLap
          (fun l => SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 2) l +
            SphereLib.Slepian.shellWeight L (SphereLib.Slepian.shellCount L - 1) l)))
      ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2))
      (by positivity) h4j
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_cont L _)
      (SphereLib.Internal.Crossing.CrossingMatrixCouplingBound.cq_Z_cont (L + 1) _)
      (my_rel L _ h1v h2v)
      (my_energy_b L _ hv hbig)
      (my_energy_e L _ M hM0 hzl hbl)
  refine (htrace Ω P L j hΩ hP hcb hj).trans ?_
  have h4P : (0:ℝ) ≤ 4 * P := by positivity
  exact (mul_le_mul_of_nonneg_left hrad h4P).trans
    (le_of_eq (my_final P K ((L:ℝ) + 1) ((2:ℝ) ^ j) ((2:ℝ) ^ (SphereLib.Slepian.shellCount L - 2))
      (by positivity)))


end SphereLib.Internal.Region.RegionMomentShellTransfer.RadialTopShellEstimate
