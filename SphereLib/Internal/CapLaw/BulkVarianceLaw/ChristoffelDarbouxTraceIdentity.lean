import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs
open SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs

/-! leaf T3_t3_cd_telescope of blueprint T3 -/

namespace SphereLib.Internal.CapLaw.BulkVarianceLaw.ChristoffelDarbouxTraceIdentity

theorem t3K_diag (L : ℕ) (t s : ℝ) :
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L L t s =
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u L L t *
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u L L s := by
  unfold SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K
  have hn : L + 1 - L = 1 := by omega
  rw [hn]
  simp

theorem t3K_succ (L m : ℕ) (hml : m < L) (t s : ℝ) :
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K L m t s =
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K (L - 1) m t s +
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u L m t *
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u L m s := by
  unfold SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3K
  have hlen : L + 1 - m = (L - m) + 1 := by omega
  have hprev : (L - 1) + 1 - m = L - m := by omega
  rw [hlen, Fin.sum_univ_castSucc, hprev]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hv : m + (L - m) = L := by omega
  rw [hv]

theorem t3rec_step (hrec : SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3rec)
    (l m : ℕ) (hml : m < l) (t s : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) :
    (Real.cos t - Real.cos s) *
        (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t *
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s) =
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3a l m *
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (l + 1) m t *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s -
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (l + 1) m s) -
        SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3a (l - 1) m *
          (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (l - 1) m s -
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (l - 1) m t *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s) := by
  have hrt := hrec l m (Nat.le_of_lt hml) t ht
  have hrs := hrec l m (Nat.le_of_lt hml) s hs
  calc
    (Real.cos t - Real.cos s) *
        (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t *
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s) =
        (Real.cos t * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t) *
            SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s -
          SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m t *
            (Real.cos s * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u l m s) := by ring
    _ = _ := by
      rw [hrt, hrs]
      simp [hml]
      ring

theorem main :
    SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3rec →
      SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3cd := by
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
            (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 t *
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 s) =
            (Real.cos t * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 t) *
                SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 s -
              SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 t *
                (Real.cos s * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u 0 0 s) := by ring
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
              (SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) t *
                SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) s) =
              (Real.cos t * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) t) *
                  SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) s -
                SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) t *
                  (Real.cos s * SphereLib.Internal.CapLaw.BulkVarianceLaw.Defs.t3u (L + 1) (L + 1) s) := by ring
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


end SphereLib.Internal.CapLaw.BulkVarianceLaw.ChristoffelDarbouxTraceIdentity
