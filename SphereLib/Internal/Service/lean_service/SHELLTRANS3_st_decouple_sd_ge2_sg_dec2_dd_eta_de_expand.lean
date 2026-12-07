import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SUBMASS_whole
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand

theorem trim_dm (L a : ℕ) :
    SphereLib.Slepian.degreeMultiplier L (stTrim L a)
      = ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0)
              * tOf L a j : ℝ) : ℂ)
            • SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs.dmW L j := by
  classical
  have hfun : stTrim L a
      = (fun l => ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L),
          (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j
            * SphereLib.Slepian.shellWeight L j l) := rfl
  rw [hfun]
  rw [SphereLib.Internal.Service.lean_service.SUBMASS_whole.dm_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [SphereLib.Internal.Service.lean_service.SUBMASS_whole.dm_scale]
  rfl

theorem trace_expand2 {m : Type} [Fintype m] [DecidableEq m] (S : Finset ℕ)
    (c d : ℕ → ℝ) (U V : ℕ → Matrix m m ℂ) (B C : Matrix m m ℂ) :
    ((∑ j ∈ S, (((c j : ℝ) : ℂ)) • U j) * B * (∑ k ∈ S, (((d k : ℝ) : ℂ)) • V k) * C).trace.re
      = ∑ j ∈ S, ∑ k ∈ S, (c j * d k) * (U j * B * V k * C).trace.re := by
  have h := SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top.trace_two_sum
      (S := S) (u := fun j : ℕ => (((c j : ℝ) : ℂ)) • U j)
      (v := fun k : ℕ => (((d k : ℝ) : ℂ)) • V k) (B := B) (C := C)
  have h2 := congrArg Complex.re h
  simp only [SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top.re_sum] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hs : (((((c j : ℝ) : ℂ)) • U j) * B * (((((d k : ℝ) : ℂ)) • V k)) * C).trace
      = (((((c j * d k : ℝ) : ℂ)) • (U j * B * V k * C))).trace := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm (((d k : ℝ) : ℂ)) (((c j : ℝ) : ℂ))]
    rw [← Complex.ofReal_mul]
  rw [hs, Matrix.trace_smul, smul_eq_mul]
  exact SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd1_top.ofReal_mul_re _ _

theorem main (Ω : Set (ℝ × ℝ)) (L a b : ℕ) :
(SphereLib.Slepian.degreeMultiplier L (stTrim L a) * SphereLib.Slepian.regionGram Ω L * SphereLib.Slepian.degreeMultiplier L (stTrim L b) * SphereLib.Slepian.regionGram Ω L).trace.re =
  ∑ j ∈ Finset.range (SphereLib.Slepian.shellCount L), ∑ k ∈ Finset.range (SphereLib.Slepian.shellCount L),
    ((if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j) * ((if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k) *
      (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re := by
  rw [trim_dm L a, trim_dm L b]
  exact trace_expand2 (Finset.range (SphereLib.Slepian.shellCount L))
    (fun j => (if a * stM L + stB L ≤ j ∧ j ≤ (a + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L a j)
    (fun k => (if b * stM L + stB L ≤ k ∧ k ≤ (b + 1) * stM L - stB L then (1 : ℝ) else 0) * tOf L b k)
    (dmW L) (dmW L) (SphereLib.Slepian.regionGram Ω L) (SphereLib.Slepian.regionGram Ω L)


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_expand
