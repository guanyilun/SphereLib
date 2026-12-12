import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
open Matrix

/-! leaf SHELLDISJ_whole of blueprint SHELLDISJ -/

namespace SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation



noncomputable def shV (L l : ℕ) : ℝ := (L : ℝ) + 1 - l

noncomputable def shX (L j l : ℕ) : ℝ := Real.logb 2 (shV L l / 2 ^ j)

theorem shellw_zero_of_lt (L j l : ℕ) (h : L < l) : SphereLib.Slepian.shellWeight L j l = 0 := by
  show (if L < l then (0:ℝ) else _) = 0
  exact if_pos h

theorem shellw_eq (L j l : ℕ) (h : l ≤ L) :
    SphereLib.Slepian.shellWeight L j l =
      (if j + 1 = SphereLib.Slepian.shellCount L then Real.smoothTransition (1 + shX L j l)
       else if SphereLib.Slepian.shellCount L ≤ j then 0
       else Real.smoothTransition (1 + shX L j l) - Real.smoothTransition (shX L j l)) := by
  show (if L < l then (0:ℝ) else _) = _
  rw [if_neg (Nat.not_lt.mpr h)]
  rfl

theorem shX_eq (L l n : ℕ) (h : l ≤ L) : shX L n l = Real.logb 2 (shV L l) - n := by
  have hln : (l:ℝ) ≤ (L:ℝ) := Nat.cast_le.mpr h
  have hv : 0 < shV L l := by unfold shV; linarith
  have hpow : (0:ℝ) < 2 ^ n := by positivity
  unfold shX
  rw [Real.logb_div hv.ne' hpow.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  ring

theorem shellw_zero_of_x_le_neg (L j l : ℕ) (h : l ≤ L) (hx : shX L j l ≤ -1) :
    SphereLib.Slepian.shellWeight L j l = 0 := by
  rw [shellw_eq L j l h]
  by_cases hj : j + 1 = SphereLib.Slepian.shellCount L
  · rw [if_pos hj]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · rw [if_neg hj]
    by_cases hj2 : SphereLib.Slepian.shellCount L ≤ j
    · rw [if_pos hj2]
    · rw [if_neg hj2]
      have ha : Real.smoothTransition (1 + shX L j l) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have hb : Real.smoothTransition (shX L j l) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [ha, hb]
      ring

theorem shellw_zero_of_one_le_x (L j l : ℕ) (h : l ≤ L)
    (hj : j + 1 ≠ SphereLib.Slepian.shellCount L) (hx : 1 ≤ shX L j l) :
    SphereLib.Slepian.shellWeight L j l = 0 := by
  rw [shellw_eq L j l h, if_neg hj]
  by_cases hj2 : SphereLib.Slepian.shellCount L ≤ j
  · rw [if_pos hj2]
  · rw [if_neg hj2]
    have ha : Real.smoothTransition (1 + shX L j l) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hb : Real.smoothTransition (shX L j l) = 1 :=
      Real.smoothTransition.one_of_one_le hx
    rw [ha, hb]
    ring

theorem shellw_zero_of_shellCount_le (L j l : ℕ) (h : l ≤ L)
    (hj : SphereLib.Slepian.shellCount L ≤ j) :
    SphereLib.Slepian.shellWeight L j l = 0 := by
  rw [shellw_eq L j l h]
  have hne : j + 1 ≠ SphereLib.Slepian.shellCount L := by omega
  rw [if_neg hne, if_pos hj]

theorem main : ∀ (L j k l : ℕ), j + 2 ≤ k →
    SphereLib.Slepian.shellWeight L j l * SphereLib.Slepian.shellWeight L k l = 0 := by
  intro L j k l hjk
  by_cases hl : l ≤ L
  · by_cases hk : SphereLib.Slepian.shellWeight L k l = 0
    · rw [hk, mul_zero]
    · by_cases hj : SphereLib.Slepian.shellWeight L j l = 0
      · rw [hj, zero_mul]
      · exfalso
        have hkx : -1 < shX L k l := by
          by_contra hcon
          exact hk (shellw_zero_of_x_le_neg L k l hl (by linarith))
        by_cases hjlast : j + 1 = SphereLib.Slepian.shellCount L
        · have hJ : SphereLib.Slepian.shellCount L ≤ k := by omega
          exact hk (shellw_zero_of_shellCount_le L k l hl hJ)
        · have hxj : shX L j l < 1 := by
            by_contra hcon
            exact hj (shellw_zero_of_one_le_x L j l hl hjlast (by linarith))
          have hsub : 2 ≤ (k - j : ℕ) := by omega
          have hcast : ((k - j : ℕ) : ℝ) = (k:ℝ) - (j:ℝ) :=
            Nat.cast_sub (by omega : j ≤ k)
          have heq : shX L j l = shX L k l + ((k - j : ℕ) : ℝ) := by
            rw [shX_eq L l j hl, shX_eq L l k hl, hcast]
            ring
          have hgt : 1 < shX L j l := by
            have : ((k - j : ℕ) : ℝ) ≥ 2 := Nat.cast_le.mpr hsub
            nlinarith
          linarith
  · have hlt : L < l := by omega
    rw [shellw_zero_of_lt L j l hlt, zero_mul]


end SphereLib.Internal.Crossing.DisjointShellWeights.ShellWeightSupportSeparation
