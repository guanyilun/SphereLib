import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_glue3 of blueprint SHELLTRANS3_st_decouple_sd_ge2 -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.MomentDecouplingCombination

-- Helper: replace the leading factor of a 6-fold product (right side re-associated).
theorem glue_prod {c c' u v w s t : ℝ} (hcc : c ≤ c') (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    c * u * v * w * s * t ≤ c' * (u * v * w * s * t) := by
  have hp : 0 ≤ u * v * w * s * t := by positivity
  calc c * u * v * w * s * t = c * (u * v * w * s * t) := by ring
    _ ≤ c' * (u * v * w * s * t) := mul_le_mul_of_nonneg_right hcc hp

-- Helper: replace the leading factor and keep the product left-associated on the right.
theorem glue_prodL {c c' u v w s t : ℝ} (hcc : c ≤ c') (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    c * u * v * w * s * t ≤ c' * u * v * w * s * t := by
  have hp : 0 ≤ u * v * w * s * t := by positivity
  have h1 : c * (u * v * w * s * t) ≤ c' * (u * v * w * s * t) := mul_le_mul_of_nonneg_right hcc hp
  calc c * u * v * w * s * t = c * (u * v * w * s * t) := by ring
    _ ≤ c' * (u * v * w * s * t) := h1
    _ = c' * u * v * w * s * t := by ring

-- Helper: replace the leading factor and insert a factor 2 at the head of the product.
theorem glue_two {c c' u v w s t : ℝ} (hcc : c ≤ c') (hc' : 0 ≤ c') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    c * u * v * w * s * t ≤ c' * (2 * u * v * w * s * t) := by
  have hp : 0 ≤ u * v * w * s * t := by positivity
  have h1 : c * (u * v * w * s * t) ≤ c' * (u * v * w * s * t) := mul_le_mul_of_nonneg_right hcc hp
  have h2 : c' * (u * v * w * s * t) ≤ c' * (2 * (u * v * w * s * t)) :=
    mul_le_mul_of_nonneg_left
      (by linarith [hp] : (u * v * w * s * t) ≤ 2 * (u * v * w * s * t)) hc'
  calc c * u * v * w * s * t = c * (u * v * w * s * t) := by ring
    _ ≤ c' * (u * v * w * s * t) := h1
    _ ≤ c' * (2 * (u * v * w * s * t)) := h2
    _ = c' * (2 * u * v * w * s * t) := by ring


theorem main :
(∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
    |stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
        - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
      ≤ C * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹) →
(∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
      ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)) →
(∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (L n : ℕ), MeasurableSet Ω → 0 ≤ P → SphereLib.Slepian.crossingBound Ω P → 1 ≤ n →
    |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
      ≤ C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) →
(∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P → 2 ≤ n →
    Filter.Tendsto (fun L : ℕ => C * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
        / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0)) →
(∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P →
    Filter.Tendsto (fun L : ℕ => C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0)) →
∀ (Ω : Set (ℝ × ℝ)) (P : ℝ) (n : ℕ), MeasurableSet Ω → 0 ≤ P →
SphereLib.Slepian.crossingBound Ω P → 2 ≤ n →
Filter.Tendsto (fun L : ℕ => (stMom Ω L n (fun _ => 1) -
    ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)) / (L * Real.log L)) Filter.atTop (nhds 0) := by
  intro hA hB hC hD1 hD2
  obtain ⟨C1, hC1, h1⟩ := hA
  obtain ⟨C2, hC2, h2⟩ := hB
  obtain ⟨C3, hC3, h3⟩ := hC
  intro Ω P n hΩ hP hcb hn
  have hn1 : 1 ≤ n := by omega
  have hCs : 0 ≤ C1 + C2 + C3 := by positivity
  have h1le : C1 ≤ C1 + C2 + C3 := by linarith [hC2, hC3]
  have h2le : C2 ≤ C1 + C2 + C3 := by linarith [hC1, hC3]
  have h3le : C3 ≤ C1 + C2 + C3 := by linarith [hC1, hC2]
  -- the two budget limits, instantiated at the common constant
  have e1 : Filter.Tendsto (fun L : ℕ => (C1 + C2 + C3) *
      ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
      / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) :=
    hD1 (C1 + C2 + C3) P n hCs hP hn
  have e2 : Filter.Tendsto (fun L : ℕ => (C1 + C2 + C3) * (n : ℝ) * P * ((L : ℝ) + 1)
      * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
      / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) :=
    hD2 (C1 + C2 + C3) P n hCs hP
  refine SphereLib.Internal.Region.RegionMomentShellTransfer.SingleShellTraceBound.main_of_est Ω n
    (fun L : ℕ => (C1 + C2 + C3) *
      ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
        * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
      + (C1 + C2 + C3) * (n : ℝ) * P * ((L : ℝ) + 1)
        * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ))
    ?_ ?_
  · -- budget: the two limits add up
    have h12 := e1.add e2
    rw [add_zero] at h12
    refine Filter.Tendsto.congr (fun L : ℕ => ?_) h12
    exact (add_div _ _ _).symm
  · intro L
    have h1L := h1 Ω P L n hΩ hP hcb hn
    have h2L := h2 Ω P L n hΩ hP hcb hn1
    have h3L := h3 Ω P L n hΩ hP hcb hn1
    have htri : |stMom Ω L n (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
        ≤ |stMom Ω L n (fun _ => 1) - stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)|
          + (|stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l)
              - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)|
            + |∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a)
              - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|) :=
      le_trans (abs_sub_le (stMom Ω L n (fun _ => 1))
          (stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l))
          (∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)))
        (add_le_add le_rfl (abs_sub_le
          (stMom Ω L n (fun l => ∑ a ∈ Finset.range (stQ L), stTrim L a l))
          (∑ a ∈ Finset.range (stQ L), stMom Ω L n (stTrim L a))
          (∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a))))
    have hsum : |stMom Ω L n (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
        ≤ C2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)
          + (C1 * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
            + C3 * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) :=
      le_trans htri (add_le_add h2L (add_le_add h1L h3L))
    have t1 : C1 * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
        ≤ (C1 + C2 + C3) * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
          * ((2 : ℝ) ^ stB L)⁻¹) := by
      refine glue_prod h1le ?_ ?_ ?_ ?_ ?_
      · exact pow_nonneg (Nat.cast_nonneg _) _
      · exact hP
      · positivity
      · exact Nat.cast_nonneg _
      · positivity
    have t2 : C2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)
        ≤ (C1 + C2 + C3) * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)) := by
      refine glue_two h2le hCs ?_ ?_ ?_ ?_ ?_
      · exact Nat.cast_nonneg _
      · exact hP
      · positivity
      · exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _
    have t3 : C3 * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        ≤ (C1 + C2 + C3) * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
      refine glue_prodL h3le ?_ ?_ ?_ ?_ ?_
      · exact Nat.cast_nonneg _
      · exact hP
      · positivity
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      · exact Nat.cast_nonneg _
    calc |stMom Ω L n (fun _ => 1) - ∑ a ∈ Finset.range (stQ L), stMom Ω L n (stRamp L a)|
        ≤ C2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ)
          + (C1 * (stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ) * ((2 : ℝ) ^ stB L)⁻¹
            + C3 * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) := hsum
      _ ≤ (C1 + C2 + C3) * (2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
          + ((C1 + C2 + C3) * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
            * ((2 : ℝ) ^ stB L)⁻¹)
          + (C1 + C2 + C3) * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) :=
        add_le_add t2 (add_le_add t1 t3)
      _ = (C1 + C2 + C3) * ((stQ L : ℝ) ^ (2 * n) * P * ((L : ℝ) + 1) * (stM L : ℝ)
          * ((2 : ℝ) ^ stB L)⁻¹ + 2 * (n : ℝ) * P * ((L : ℝ) + 1) * (stB L : ℝ) * (stQ L : ℝ))
          + (C1 + C2 + C3) * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
        ring


end SphereLib.Internal.Region.RegionMomentShellTransfer.MomentDecouplingCombination
