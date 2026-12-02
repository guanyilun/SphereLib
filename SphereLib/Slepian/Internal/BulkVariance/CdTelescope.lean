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
import SphereLib.Slepian.Internal.BulkVariance.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs

/-! The proof of `BulkVariance.CdTelescope`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.CdTelescope

theorem t3K_diag (L : ℕ) (t s : ℝ) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L L t s =
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L L t *
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L L s := by
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3K
  have hn : L + 1 - L = 1 := by omega
  rw [hn]
  simp

theorem t3K_succ (L m : ℕ) (hml : m < L) (t s : ℝ) :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3K L m t s =
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3K (L - 1) m t s +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s := by
  unfold SphereLib.Slepian.Internal.BulkVariance.Defs.t3K
  have hlen : L + 1 - m = (L - m) + 1 := by omega
  have hprev : (L - 1) + 1 - m = L - m := by omega
  rw [hlen, Fin.sum_univ_castSucc, hprev]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hv : m + (L - m) = L := by omega
  rw [hv]

theorem t3rec_step (hrec : SphereLib.Slepian.Internal.BulkVariance.Defs.t3rec)
    (l m : ℕ) (hml : m < l) (t s : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) :
    (Real.cos t - Real.cos s) *
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s) =
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3a l m *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (l + 1) m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (l + 1) m s) -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3a (l - 1) m *
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (l - 1) m s -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (l - 1) m t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s) := by
  have hrt := hrec l m (Nat.le_of_lt hml) t ht
  have hrs := hrec l m (Nat.le_of_lt hml) s hs
  calc
    (Real.cos t - Real.cos s) *
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s) =
        (Real.cos t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t) *
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s -
          SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t *
            (Real.cos s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s) := by ring
    _ = _ := by
      rw [hrt, hrs]
      simp [hml]
      ring

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3rec →
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3cd := by
  intro hrec L
  induction L with
  | zero =>
      intro m hm t ht s hs
      have hm0 : m = 0 := by omega
      subst m
      rw [t3K_diag]
      have hrt := hrec 0 0 (by omega) t ht
      have hrs := hrec 0 0 (by omega) s hs
      calc
        (Real.cos t - Real.cos s) *
            (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 t *
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 s) =
            (Real.cos t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 t) *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 s -
              SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 t *
                (Real.cos s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u 0 0 s) := by ring
        _ = _ := by
          rw [hrt, hrs]
          simp
          ring
  | succ L ih =>
      intro m hm t ht s hs
      by_cases hEq : m = L + 1
      · subst m
        rw [t3K_diag]
        have hrt := hrec (L + 1) (L + 1) (by omega) t ht
        have hrs := hrec (L + 1) (L + 1) (by omega) s hs
        calc
          (Real.cos t - Real.cos s) *
              (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) t *
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) s) =
              (Real.cos t * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) t) *
                  SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) s -
                SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) t *
                  (Real.cos s * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) (L + 1) s) := by ring
          _ = _ := by
            rw [hrt, hrs]
            simp
            ring
      · have hmL : m ≤ L := by omega
        have ihprev := ih m hmL t ht s hs
        have hstep := t3rec_step hrec (L + 1) m (by omega) t s ht hs
        have hidx : (L + 1 - 1) = L := by omega
        rw [hidx] at hstep
        have hks := t3K_succ (L + 1) m (by omega) t s
        rw [hidx] at hks
        rw [hks, mul_add, ihprev, hstep]
        ring


end SphereLib.Slepian.Internal.BulkVariance.CdTelescope
