import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_budget2 of blueprint SHELLTRANS3_st_decouple_sd_ge2 -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget2

/-! Budget for the leaf `SHELLTRANS3_st_decouple_sd_ge2_sg_budget2`.

The sequence is the constant `C * (n:ℝ) * P >= 0` times

    (L + 1) * (b * sqrt b) * q / (L * log L),   b = stB L,  q = stQ L.

For all large `L` (those with `b ^ 2 <= log L`) the library bound
`stB_sq_mul_stQ_le : b ^ 2 * q <= 5 * log L` gives

    b * sqrt b * q = (b ^ 2 * q) / sqrt b <= 5 * log L / sqrt b,

and `logb_two_le_sqrt_stB` gives `sqrt b >= logb 2 (log L) > 0`, so with
`L + 1 <= 2 L`,

    (L + 1) * (b * sqrt b) * q / (L * log L)
      <= 2 L * 5 * log L * (logb 2 (log L))⁻¹ / (L * log L)
      = 10 * (logb 2 (log L))⁻¹  ->  0

by `inv_logb_tendsto`; `squeeze_ev` finishes.  All constants are absorbed in
`10 * C * (n:ℝ) * P`.

No imports here: the judge supplies Mathlib, SphereLib and the opened
definitions; all library names below are written fully qualified. -/

theorem piece_main (C P : ℝ) (n : ℕ) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    Filter.Tendsto (fun L : ℕ => C * (n : ℝ) * P * ((L : ℝ) + 1)
        * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ (L : ℕ) in Filter.atTop,
      |C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        / ((L : ℝ) * Real.log (L : ℝ))|
      ≤ (10 * C * (n:ℝ) * P) * ((Real.logb 2 (Real.log (L:ℝ)))⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 4,
      SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.stB_pow_le_log 2]
      with L h4L hb
    have h4 : (4:ℕ) ≤ L := h4L
    have h3L : (3:ℕ) ≤ L := by omega
    have hbpos : 0 < (stB L : ℝ) := by
      exact_mod_cast
        SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.stB_pos' L
    have hspos : 0 < Real.sqrt (stB L : ℝ) := Real.sqrt_pos.mpr hbpos
    have hsne : Real.sqrt (stB L : ℝ) ≠ 0 := ne_of_gt hspos
    have hLpos : 0 < (L:ℝ) := by
      exact_mod_cast (by omega : (0:ℕ) < L)
    have hℓpos : 0 < Real.log (L:ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : (1:ℕ) < L))
    have hlampos : 0 < Real.logb 2 (Real.log (L:ℝ)) :=
      SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.logb_two_pos L h4
    have hsq : Real.sqrt (stB L : ℝ) * Real.sqrt (stB L : ℝ) = (stB L : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hbpos)
    have hkey : (stB L : ℝ) ^ 2 * (stQ L : ℝ) ≤ 5 * Real.log (L:ℝ) :=
      SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.stB_sq_mul_stQ_le L
        h4 hb
    have hprod : ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) * Real.sqrt (stB L : ℝ)
        = (stB L : ℝ) ^ 2 * (stQ L : ℝ) := by
      have h2 : ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) * Real.sqrt (stB L : ℝ)
          = (stB L : ℝ) * (Real.sqrt (stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
        ring
      rw [h2, hsq]
      ring
    have hcore : ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        ≤ 5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹ := by
      have hdiv : ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
          = ((stB L : ℝ) ^ 2 * (stQ L : ℝ)) / Real.sqrt (stB L : ℝ) :=
        (eq_div_iff_mul_eq hsne).2 hprod
      rw [hdiv]
      have h1 : ((stB L : ℝ) ^ 2 * (stQ L : ℝ)) / Real.sqrt (stB L : ℝ)
          ≤ (5 * Real.log (L:ℝ)) / Real.sqrt (stB L : ℝ) :=
        div_le_div_of_nonneg_right hkey (Real.sqrt_nonneg (stB L : ℝ))
      have h2 : (5 * Real.log (L:ℝ)) / Real.sqrt (stB L : ℝ)
          = 5 * Real.log (L:ℝ) * (Real.sqrt (stB L : ℝ))⁻¹ :=
        div_eq_mul_inv (5 * Real.log (L:ℝ)) (Real.sqrt (stB L : ℝ))
      have h3 : (Real.sqrt (stB L : ℝ))⁻¹ ≤ (Real.logb 2 (Real.log (L:ℝ)))⁻¹ :=
        (inv_le_inv₀ hspos hlampos).2
          (SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.logb_two_le_sqrt_stB
            L h3L)
      have h5nn : 0 ≤ 5 * Real.log (L:ℝ) := mul_nonneg (by norm_num) (le_of_lt hℓpos)
      have h4' : 5 * Real.log (L:ℝ) * (Real.sqrt (stB L : ℝ))⁻¹
          ≤ 5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left h3 h5nn
      calc ((stB L : ℝ) ^ 2 * (stQ L : ℝ)) / Real.sqrt (stB L : ℝ)
          ≤ (5 * Real.log (L:ℝ)) / Real.sqrt (stB L : ℝ) := h1
        _ = 5 * Real.log (L:ℝ) * (Real.sqrt (stB L : ℝ))⁻¹ := h2
        _ ≤ 5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹ := h4'
    have hnum : C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))
          * (stQ L : ℝ)
        ≤ (10 * C * (n:ℝ) * P) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹
            * ((L:ℝ) * Real.log (L:ℝ)) := by
      have hre : C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))
            * (stQ L : ℝ)
          = C * (n : ℝ) * P * ((L : ℝ) + 1)
              * (((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)) := by
        ring
      rw [hre]
      have h1L : (1:ℝ) ≤ (L:ℝ) := by
        exact_mod_cast (by omega : (1:ℕ) ≤ L)
      have hL1 : (L:ℝ) + 1 ≤ 2 * (L:ℝ) := by linarith
      have h1 : C * (n:ℝ) * P * ((L:ℝ) + 1) ≤ C * (n:ℝ) * P * (2 * (L:ℝ)) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      have h2 : C * (n:ℝ) * P * ((L:ℝ) + 1)
            * (((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ))
          ≤ C * (n:ℝ) * P * (2 * (L:ℝ))
              * (5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹) :=
        mul_le_mul h1 hcore (by positivity) (by positivity)
      have h3 : C * (n:ℝ) * P * (2 * (L:ℝ))
            * (5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹)
          = (10 * C * (n:ℝ) * P) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹
              * ((L:ℝ) * Real.log (L:ℝ)) := by
        ring
      calc C * (n:ℝ) * P * ((L:ℝ) + 1) * (((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ))
          ≤ C * (n:ℝ) * P * (2 * (L:ℝ))
              * (5 * Real.log (L:ℝ) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹) := h2
        _ = (10 * C * (n:ℝ) * P) * (Real.logb 2 (Real.log (L:ℝ)))⁻¹
              * ((L:ℝ) * Real.log (L:ℝ)) := h3
    have hnn : 0 ≤ C * (n : ℝ) * P * ((L : ℝ) + 1)
        * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ) := by
      positivity
    have hden : 0 ≤ (L:ℝ) * Real.log (L:ℝ) := by positivity
    have habs : |C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))
          * (stQ L : ℝ) / ((L : ℝ) * Real.log (L : ℝ))|
        = C * (n : ℝ) * P * ((L : ℝ) + 1) * ((stB L : ℝ) * Real.sqrt (stB L : ℝ))
          * (stQ L : ℝ) / ((L : ℝ) * Real.log (L : ℝ)) :=
      abs_of_nonneg (div_nonneg hnn hden)
    rw [habs]
    rw [div_le_iff₀ (mul_pos hLpos hℓpos)]
    exact hnum
  refine
    SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.squeeze_ev hbound ?_
  have h1 := SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_assemble.inv_logb_tendsto
  have h2 : Filter.Tendsto
      (fun L : ℕ => (10 * C * (n:ℝ) * P) * ((Real.logb 2 (Real.log (L:ℝ)))⁻¹))
      Filter.atTop (nhds 0) := by
    have h3 := h1.const_mul (10 * C * (n:ℝ) * P)
    rwa [mul_zero] at h3
  exact h2

theorem main : ∀ (C P : ℝ) (n : ℕ), 0 ≤ C → 0 ≤ P →
    Filter.Tendsto (fun L : ℕ => C * (n : ℝ) * P * ((L : ℝ) + 1)
        * ((stB L : ℝ) * Real.sqrt (stB L : ℝ)) * (stQ L : ℝ)
        / ((L : ℝ) * Real.log (L : ℝ))) Filter.atTop (nhds 0) := by
  intro C P n hC hP
  exact piece_main C P n hC hP


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_budget2
