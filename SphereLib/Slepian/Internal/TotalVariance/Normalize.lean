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
import SphereLib.Slepian.Internal.TotalVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs

/-! The proof of `TotalVariance.Normalize`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.Normalize

lemma t2_normalize_n_over_l_tendsto :
    Filter.Tendsto
      (fun L : ℕ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L / (L : ℝ))
      Filter.atTop (nhds 1) := by
  have hcast : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun L : ℕ => ((L : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    hcast.inv_tendsto_atTop
  have hsum : Filter.Tendsto (fun L : ℕ => 1 + (L : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add hinv)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun L hL => hL⟩] with L hL
  have hne : (L : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < L by omega))
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
  field_simp
  <;> ring

lemma t2_normalize_log_ratio_tendsto :
    Filter.Tendsto
      (fun L : ℕ => Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L) /
        Real.log (L : ℝ))
      Filter.atTop (nhds 1) := by
  have hcast : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hdiff : Filter.Tendsto
      (fun L : ℕ => Real.log ((L : ℝ) + 1) - Real.log (L : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add] using Real.tendsto_log_nat_add_one_sub_log
  have hinv : Filter.Tendsto (fun L : ℕ => (Real.log (L : ℝ))⁻¹)
      Filter.atTop (nhds 0) := hlog.inv_tendsto_atTop
  have hprod : Filter.Tendsto
      (fun L : ℕ => (Real.log ((L : ℝ) + 1) - Real.log (L : ℝ)) *
        (Real.log (L : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hdiff.mul hinv
  have hsum : Filter.Tendsto
      (fun L : ℕ => 1 + (Real.log ((L : ℝ) + 1) - Real.log (L : ℝ)) *
        (Real.log (L : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hprod
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨2, fun L hL => hL⟩] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hlogpos : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
  field_simp
  <;> ring

lemma t2_normalize_leading_tendsto :
    Filter.Tendsto
      (fun L : ℕ =>
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
          Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)) /
          ((L : ℝ) * Real.log (L : ℝ)))
      Filter.atTop (nhds 1) := by
  have hratio := t2_normalize_n_over_l_tendsto
  have hlogratio := t2_normalize_log_ratio_tendsto
  have hbase : Filter.Tendsto
      (fun L : ℕ =>
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L / (L : ℝ)) *
          (Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L) /
            Real.log (L : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using hratio.mul hlogratio
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨2, fun L hL => hL⟩] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hlogpos : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
  field_simp
  <;> ring

lemma t2_normalize_n_over_l_log_tendsto_zero :
    Filter.Tendsto
      (fun L : ℕ =>
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L /
          ((L : ℝ) * Real.log (L : ℝ)))
      Filter.atTop (nhds 0) := by
  have hratio := t2_normalize_n_over_l_tendsto
  have hcast : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hinv : Filter.Tendsto (fun L : ℕ => (Real.log (L : ℝ))⁻¹)
      Filter.atTop (nhds 0) := hlog.inv_tendsto_atTop
  have hbase : Filter.Tendsto
      (fun L : ℕ =>
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L / (L : ℝ)) *
          (Real.log (L : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hratio.mul hinv
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨2, fun L hL => hL⟩] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hlogpos : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
  field_simp
  <;> ring

theorem main (V : ℕ → ℝ) (a C k : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hV : ∀ L : ℕ, 1 / SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L ≤ a →
      |V L - k * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
        Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)| ≤
        C * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L) :
    Filter.Tendsto (fun L : ℕ => V L / ((L : ℝ) * Real.log L))
      Filter.atTop (nhds k) := by
  have hcast : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hnTop : Filter.Tendsto
      (fun L : ℕ => SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun L => ?_) hcast
    simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2N]
  have hninv : Filter.Tendsto
      (fun L : ℕ => (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)⁻¹)
      Filter.atTop (nhds 0) := hnTop.inv_tendsto_atTop
  have hcond : ∀ᶠ L : ℕ in Filter.atTop,
      1 / SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L ≤ a := by
    have hsmall : ∀ᶠ L : ℕ in Filter.atTop,
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)⁻¹ < a :=
      hninv.eventually (Iio_mem_nhds ha)
    filter_upwards [hsmall] with L hL
    exact le_of_lt (by simpa [one_div] using hL)
  have hq := t2_normalize_n_over_l_log_tendsto_zero
  have hqC : Filter.Tendsto
      (fun L : ℕ => C * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L /
        ((L : ℝ) * Real.log (L : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hq
  have herrAbs : Filter.Tendsto
      (fun L : ℕ =>
        |(V L - k * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
          Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)) /
          ((L : ℝ) * Real.log (L : ℝ))|)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero' (g := fun L => C * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L /
      ((L : ℝ) * Real.log (L : ℝ))))
      (Filter.Eventually.of_forall (fun L => abs_nonneg _))
    · filter_upwards [hcond, Filter.eventually_atTop.2 ⟨2, fun L hL => hL⟩]
        with L hcondL hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by
        exact_mod_cast (show 0 < L by omega)
      have hlogpos : 0 < Real.log (L : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < L by omega))
      have hdenpos : 0 < (L : ℝ) * Real.log (L : ℝ) := mul_pos hLpos hlogpos
      have hbound := hV L hcondL
      rw [abs_div, abs_of_pos hdenpos]
      calc
        |V L - k * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
            Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)| /
            ((L : ℝ) * Real.log (L : ℝ))
            ≤ (C * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L) /
              ((L : ℝ) * Real.log (L : ℝ)) :=
                div_le_div_of_nonneg_right hbound hdenpos.le
        _ = C * (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L /
              ((L : ℝ) * Real.log (L : ℝ))) := by
              field_simp [ne_of_gt hdenpos]
              <;> ring
    · exact hqC
  have herr : Filter.Tendsto
      (fun L : ℕ =>
        (V L - k * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
          Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)) /
          ((L : ℝ) * Real.log (L : ℝ)))
      Filter.atTop (nhds 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    simpa only [Real.norm_eq_abs] using herrAbs
  have hlead := t2_normalize_leading_tendsto
  have hsum : Filter.Tendsto
      (fun L : ℕ =>
        (V L - k * SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
          Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)) /
          ((L : ℝ) * Real.log (L : ℝ)) +
        k * ((SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L *
          Real.log (SphereLib.Slepian.Internal.TotalVariance.Defs.t2N L)) /
          ((L : ℝ) * Real.log (L : ℝ))))
      Filter.atTop (nhds k) := by
    convert herr.add (tendsto_const_nhds.mul hlead) using 1 <;> simp
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨2, fun L hL => hL⟩] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hlogpos : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hdenpos : 0 < (L : ℝ) * Real.log (L : ℝ) := mul_pos hLpos hlogpos
  field_simp [ne_of_gt hdenpos]
  <;> ring


end SphereLib.Slepian.Internal.TotalVariance.Normalize
