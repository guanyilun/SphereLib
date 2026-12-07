import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
import SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs
import SphereLib.Internal.Service.lean_service.SHELLDISJ
import SphereLib.Internal.Service.lean_service.SCALARSIGN_whole
open Matrix
open SphereLib.Internal.Service.lean_service.SHELLTRANS3Defs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decoupleDefs
open SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2Defs

/-! leaf SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair of blueprint SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta -/

namespace SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair

lemma pair_key {n : Type} [Fintype n] [DecidableEq n] (A B G Gc : Matrix n n ℂ)
    (hAB : A * B = 0) (hG : G = 1 - Gc) :
    A * G * B * G = - (A * Gc * B * G) := by
  have hAG : A * G = A - A * Gc := by rw [hG, mul_sub, mul_one]
  calc A * G * B * G
      = (A - A * Gc) * B * G := by rw [hAG]
    _ = A * B * G - A * Gc * B * G := by rw [sub_mul, sub_mul]
    _ = (0 : Matrix n n ℂ) * G - A * Gc * B * G := by rw [hAB]
    _ = 0 - A * Gc * B * G := by rw [zero_mul]
    _ = - (A * Gc * B * G) := by rw [zero_sub]

theorem main :
    ∀ (Ω : Set (ℝ × ℝ)) (L j k : ℕ), MeasurableSet Ω → j + 2 ≤ k →
    (dmW L j * SphereLib.Slepian.regionGram Ω L * dmW L k * SphereLib.Slepian.regionGram Ω L).trace.re
      = - kap Ω L j k := by
  intro Ω L j k hΩ hjk
  have hdisj : ∀ l : ℕ,
      SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 :=
    fun l => SphereLib.Internal.Service.lean_service.SHELLDISJ.main L j k l hjk
  have hWW : dmW L j * dmW L k = 0 :=
    SphereLib.Internal.Service.lean_service.SCALARSIGN_whole.sc_dmul_zero L
      (SphereLib.Slepian.shellWeight L j) (SphereLib.Slepian.shellWeight L k) hdisj
  have hGG : SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 :=
    SphereLib.Internal.Service.lean_service.SCALARSIGN_whole.sc_gram_add Ω L hΩ
  have hG : SphereLib.Slepian.regionGram Ω L = 1 - SphereLib.Slepian.regionGram Ωᶜ L :=
    eq_sub_of_add_eq hGG
  have key := pair_key (n := SphereLib.Slepian.HarmonicIndex L) (dmW L j) (dmW L k)
    (SphereLib.Slepian.regionGram Ω L) (SphereLib.Slepian.regionGram Ωᶜ L) hWW hG
  rw [key, Matrix.trace_neg, Complex.neg_re]
  rfl


end SphereLib.Internal.Service.lean_service.SHELLTRANS3_st_decouple_sd_ge2_sg_dec2_dd_eta_de_pair
