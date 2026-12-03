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
import SphereLib.Slepian.ZonePlungeLaw
import SphereLib.Slepian.Internal.SpinBlocks.SpinZero.Proof

/-! Machine-found proof (Lean service goal SPINLAWC_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.Proof

theorem fold_natAbs (L : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.Icc (-(L : ℤ)) L, f m.natAbs) = f 0 + 2 * ∑ m ∈ Finset.Icc 1 L, f m := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    show (∑ m ∈ Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ), f m.natAbs) =
      f 0 + 2 * ∑ m ∈ Finset.Icc 1 (L + 1), f m
    have hset : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ)
        = insert ((L + 1 : ℕ) : ℤ)
          (insert (-((L + 1 : ℕ) : ℤ)) (Finset.Icc (-((L : ℕ) : ℤ)) ((L : ℕ) : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotin : ((L + 1 : ℕ) : ℤ) ∉ insert (-((L + 1 : ℕ) : ℤ))
        (Finset.Icc (-((L : ℕ) : ℤ)) ((L : ℕ) : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or]
      omega
    have hnotin2 : (-((L + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-((L : ℕ) : ℤ)) ((L : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotin, Finset.sum_insert hnotin2]
    rw [Finset.sum_Icc_succ_top (show 1 ≤ L + 1 by omega)]
    rw [ih]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

theorem spin0_count (Θ : ℝ) (L : ℕ) (ε : ℝ) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) :
    SphereLib.Slepian.spinPlungeCount 0 Θ L ε = SphereLib.Slepian.plungeCount Θ L ε := by
  have hblock : ∀ m : ℤ,
      SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε = SphereLib.Slepian.blockPlunge Θ L m.natAbs ε :=
    fun m => SphereLib.Slepian.Internal.SpinBlocks.SpinZero.Proof.main Θ L m ε hΘ0 hΘpi
  unfold SphereLib.Slepian.spinPlungeCount SphereLib.Slepian.plungeCount
  simp_rw [hblock]
  exact fold_natAbs L (fun k => SphereLib.Slepian.blockPlunge Θ L k ε)

theorem telescope_le (s : ℕ) (G : ℕ → ℝ) (hg : ∀ k : ℕ, 1 ≤ k → k ≤ s → |G k - G (k - 1)| ≤ 2) :
    |G s - G 0| ≤ 2 * s := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have hg' : ∀ k : ℕ, 1 ≤ k → k ≤ s → |G k - G (k - 1)| ≤ 2 := fun k hk hk' => hg k hk (by omega)
    have hstep : |G (s + 1) - G s| ≤ 2 := hg (s + 1) (by omega) (by omega)
    have hind : |G s - G 0| ≤ 2 * s := ih hg'
    have htri : |G (s + 1) - G 0| ≤ |G (s + 1) - G s| + |G s - G 0| := by
      conv_lhs => rw [← sub_add_sub_cancel (G (s + 1)) (G s) (G 0)]
      exact abs_add_le _ _
    have hcast : (((s : ℕ) + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

theorem spin_telescope (s : ℕ) (Θ ε : ℝ) (L : ℕ) (m : ℤ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ (L' : ℕ) (m : ℤ),
      |((SphereLib.Slepian.spinBlockPlunge k Θ L' m ε : ℕ) : ℤ)
          - ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L' m ε : ℕ) : ℤ)| ≤ 2) :
    |((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
        - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)| ≤ 2 * s := by
  refine telescope_le s (fun k => ((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℝ)) ?_
  intro k hk hk'
  exact_mod_cast hyp k hk hk' L m

theorem spin_diff_le (s : ℕ) (Θ ε : ℝ) (L : ℕ)
    (hyp : ∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ (L' : ℕ) (m : ℤ),
      |((SphereLib.Slepian.spinBlockPlunge k Θ L' m ε : ℕ) : ℤ)
          - ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L' m ε : ℕ) : ℤ)| ≤ 2) :
    |((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
        - ((SphereLib.Slepian.spinPlungeCount 0 Θ L ε : ℕ) : ℝ)| ≤ 2 * s * (2 * L + 1) := by
  have hs : ((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
      = ∑ m ∈ Finset.Icc (-(L : ℤ)) L, ((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ) := by
    unfold SphereLib.Slepian.spinPlungeCount
    exact Nat.cast_sum _ _
  have h0 : ((SphereLib.Slepian.spinPlungeCount 0 Θ L ε : ℕ) : ℝ)
      = ∑ m ∈ Finset.Icc (-(L : ℤ)) L, ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ) := by
    unfold SphereLib.Slepian.spinPlungeCount
    exact Nat.cast_sum _ _
  rw [hs, h0]
  have hsum : (∑ m ∈ Finset.Icc (-(L : ℤ)) L,
          ((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ))
        - ∑ m ∈ Finset.Icc (-(L : ℤ)) L,
          ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)
      = ∑ m ∈ Finset.Icc (-(L : ℤ)) L,
          (((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
            - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)) :=
    (Finset.sum_sub_distrib _ _).symm
  rw [hsum]
  have habs : |∑ m ∈ Finset.Icc (-(L : ℤ)) L,
        (((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
          - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ))|
      ≤ ∑ m ∈ Finset.Icc (-(L : ℤ)) L,
          |((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
            - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hpoint : ∀ m : ℤ,
      |((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
        - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)| ≤ 2 * s := fun m =>
    spin_telescope s Θ ε L m hyp
  have hcard : Finset.card (Finset.Icc (-(L : ℤ)) L) = 2 * L + 1 := by
    have hz : ((L : ℤ) + 1 - (-(L : ℤ))) = ((2 * L + 1 : ℕ) : ℤ) := by omega
    rw [Int.card_Icc, hz]
    rfl
  have hconst : (∑ m ∈ Finset.Icc (-(L : ℤ)) L, (2 * s : ℝ)) = 2 * s * (2 * L + 1) := by
    have h1 : (∑ m ∈ Finset.Icc (-(L : ℤ)) L, (2 * s : ℝ)) = (2 * L + 1) * (2 * s) := by
      simp [Finset.sum_const, hcard]
    rw [h1]
    ring
  calc
    |∑ m ∈ Finset.Icc (-(L : ℤ)) L,
        (((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
          - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ))|
        ≤ ∑ m ∈ Finset.Icc (-(L : ℤ)) L,
            |((SphereLib.Slepian.spinBlockPlunge s Θ L m ε : ℕ) : ℝ)
              - ((SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε : ℕ) : ℝ)| := habs
    _ ≤ ∑ m ∈ Finset.Icc (-(L : ℤ)) L, (2 * s : ℝ) :=
      Finset.sum_le_sum (fun m _ => hpoint m)
    _ = 2 * s * (2 * L + 1) := hconst

theorem err_vanish (s : ℕ) (u : ℕ → ℝ)
    (hu : ∀ L : ℕ, |u L| ≤ (2 * s * (2 * L + 1) : ℝ) / (L * Real.log L)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hv : Filter.Tendsto
      (fun L : ℕ => (2 * s * (2 * L + 1) : ℝ) / (L * Real.log L)) Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbb : Filter.Tendsto
        (fun L : ℕ => (2 * s * (2 * L + 1) / L : ℝ) / Real.log (L : ℝ)) Filter.atTop (nhds 0) := by
      refine tendsto_bdd_div_atTop_nhds_zero (b := (0 : ℝ)) (B := 6 * s) ?_ ?_ hlog
      · apply Filter.Eventually.of_forall
        intro L
        exact div_nonneg (by positivity) (Nat.cast_nonneg L)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with L hL
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        have hLpos : (0 : ℝ) < L := by linarith
        have hkey : (2 * s * (2 * L + 1) : ℝ) ≤ 6 * s * L := by
          have h2L : (2 * (L : ℝ) + 1) ≤ 3 * L := by linarith
          have hstep : (2 * (s : ℝ)) * (2 * L + 1) ≤ (2 * (s : ℝ)) * (3 * L) :=
            mul_le_mul_of_nonneg_left h2L (by positivity)
          have hre : (2 * (s : ℝ)) * (3 * L) = 6 * s * L := by ring
          rw [hre] at hstep
          exact hstep
        exact (div_le_iff₀ hLpos).2 hkey
    exact hbb.congr (fun L => div_div _ _ _)
  refine (tendsto_zero_iff_abs_tendsto_zero u).2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · exact Filter.Eventually.of_forall (fun L => abs_nonneg (u L))
  · exact Filter.Eventually.of_forall (fun L => hu L)

theorem main (s : ℕ) (Θ ε : ℝ) (hΘ : 0 < Θ) (hΘpi : Θ < Real.pi) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hyp : ∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ (L : ℕ) (m : ℤ),
      |((SphereLib.Slepian.spinBlockPlunge k Θ L m ε : ℕ) : ℤ)
          - ((SphereLib.Slepian.spinBlockPlunge (k - 1) Θ L m ε : ℕ) : ℤ)| ≤ 2) :
    Filter.Tendsto (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L))
      Filter.atTop (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) := by
  have hΘ0 : 0 ≤ Θ := le_of_lt hΘ
  have hΘpi' : Θ ≤ Real.pi := le_of_lt hΘpi
  have hplunge : Filter.Tendsto
      (fun L : ℕ => (SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L)) Filter.atTop
      (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε))) :=
    SphereLib.Slepian.capPlunge_law Θ ε hΘ hΘpi hε hε'
  have hbound : ∀ L : ℕ,
      |(((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
          - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) / (L * Real.log L)|
        ≤ (2 * s * (2 * L + 1) : ℝ) / (L * Real.log L) := by
    intro L
    have hnum : |((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
        - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)| ≤ 2 * s * (2 * L + 1) := by
      have h0 : ((SphereLib.Slepian.spinPlungeCount 0 Θ L ε : ℕ) : ℝ)
          = ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ) := by
        rw [spin0_count Θ L ε hΘ0 hΘpi']
      rw [← h0]
      exact spin_diff_le s Θ ε L hyp
    have hden : (0 : ℝ) ≤ (L : ℝ) * Real.log L := by
      rcases Nat.eq_zero_or_pos L with hL | hL
      · subst hL
        simp
      · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        exact mul_nonneg (Nat.cast_nonneg L) (Real.log_nonneg h1)
    have hform : |(((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
            - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) / ((L : ℝ) * Real.log L)|
        = |((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
            - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)| / ((L : ℝ) * Real.log L) := by
      rw [abs_div, abs_of_nonneg hden]
    rw [hform]
    exact div_le_div_of_nonneg_right hnum hden
  have herr : Filter.Tendsto
      (fun L : ℕ => (((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
        - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) / (L * Real.log L)) Filter.atTop
      (nhds 0) :=
    err_vanish s _ hbound
  have hsplit : (fun L : ℕ => (SphereLib.Slepian.spinPlungeCount s Θ L ε : ℝ) / (L * Real.log L))
      = fun L : ℕ => ((SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L))
          + (((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
              - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) / (L * Real.log L) := by
    funext L
    have hadd : ((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
        = ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)
          + (((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
              - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) := by
      ring
    rw [hadd, add_div]
    ring
  have htot : Filter.Tendsto
      (fun L : ℕ => ((SphereLib.Slepian.plungeCount Θ L ε : ℝ) / (L * Real.log L))
        + (((SphereLib.Slepian.spinPlungeCount s Θ L ε : ℕ) : ℝ)
            - ((SphereLib.Slepian.plungeCount Θ L ε : ℕ) : ℝ)) / (L * Real.log L))
      Filter.atTop (nhds (2 / Real.pi ^ 2 * Real.sin Θ * Real.log ((1 - ε) / ε) + 0)) :=
    hplunge.add herr
  rw [add_zero] at htot
  rw [hsplit]
  exact htot


end SphereLib.Slepian.Internal.SpinBlocks.ConditionalLaw.Proof
