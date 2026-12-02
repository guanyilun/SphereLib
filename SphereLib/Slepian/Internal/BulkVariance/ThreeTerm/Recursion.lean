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
open SphereLib.Wigner

/-! The proof of `BulkVariance.ThreeTerm.Recursion`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Recursion

-- draft2: full main body

/-! generic helpers (checked) -/

theorem sgn_pow_pred (t : ℤ) : (-1 : ℝ) ^ (t - 1).natAbs = -(-1 : ℝ) ^ t.natAbs := by
  have h := SphereLib.Wigner.Internal.Neg.wdSignNegShift (-1 : ℤ) t
  have h1 : ((-1 : ℤ) + t) = t - 1 := by ring
  rw [h1] at h
  have h2 : (-1 : ℝ) ^ (-1 : ℤ).natAbs = -1 := by norm_num
  rw [h2] at h
  have h3 : (-1 : ℝ) ^ t.natAbs = -((-1 : ℝ) ^ (t - 1).natAbs) := by
    rw [h]; ring
  linarith

theorem sgn_pow_pred2 (t : ℤ) : (-1 : ℝ) ^ (t - 2).natAbs = (-1 : ℝ) ^ t.natAbs := by
  have h1 := sgn_pow_pred (t - 1)
  have h2 : (t - 1) - 1 = t - 2 := by ring
  rw [h2] at h1
  have h3 := sgn_pow_pred t
  linarith

theorem invFacZ_succ (z : ℤ) :
    SphereLib.Wigner.invFacZ z = ((z + 1 : ℤ) : ℚ) * SphereLib.Wigner.invFacZ (z + 1) := by
  by_cases h : 0 ≤ z
  · rw [SphereLib.Wigner.invFacZ_nonneg h,
      SphereLib.Wigner.invFacZ_nonneg (by omega : 0 ≤ z + 1)]
    have e1 : (z + 1).toNat = z.toNat + 1 := by omega
    rw [e1, Nat.factorial_succ]
    push_cast
    field_simp
    have ee : ((z.toNat : ℕ) : ℚ) = ((z : ℤ) : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [ee]
  · have h' : z < 0 := by omega
    rw [SphereLib.Wigner.invFacZ_neg h']
    by_cases h2 : z + 1 < 0
    · rw [SphereLib.Wigner.invFacZ_neg h2, mul_zero]
    · rw [show z + 1 = 0 by omega, SphereLib.Wigner.invFacZ_zero]
      simp

theorem invFacZ_pred (z : ℤ) :
    SphereLib.Wigner.invFacZ (z - 1) = ((z : ℤ) : ℚ) * SphereLib.Wigner.invFacZ z := by
  have h := invFacZ_succ (z - 1)
  have h1 : (z - 1) + 1 = z := by ring
  rw [h1] at h
  exact h

theorem invFacZ_pred2 (z : ℤ) :
    SphereLib.Wigner.invFacZ (z - 2) = (((z * (z - 1) : ℤ)) : ℚ) * SphereLib.Wigner.invFacZ z := by
  have h := invFacZ_pred (z - 1)
  have h1 : (z - 1) - 1 = z - 2 := by ring
  rw [h1] at h
  rw [h, invFacZ_pred]
  push_cast
  ring

theorem invFacZ_eq_zero_of_neg {z : ℤ} (h : SphereLib.Wigner.invFacZ z = 0) : z < 0 := by
  by_contra h2
  have h3 : 0 ≤ z := by omega
  rw [SphereLib.Wigner.invFacZ_nonneg h3] at h
  have hf : (1 : ℚ) / (z.toNat.factorial : ℚ) ≠ 0 := by positivity
  contradiction

theorem sum_shift1 {N : ℕ} (F : ℕ → ℝ) (h0 : F 0 = 0) :
    (∑ t ∈ Finset.range N, F (t + 1)) = ∑ u ∈ Finset.range (N + 1), F u := by
  rw [Finset.sum_range_succ', h0]
  simp

theorem sum_shift2 {N : ℕ} (F : ℕ → ℝ) (h0 : F 0 = 0) (h1 : F 1 = 0) :
    (∑ t ∈ Finset.range N, F (t + 2)) = ∑ u ∈ Finset.range (N + 2), F u := by
  have e1 : (∑ t ∈ Finset.range N, F (t + 2))
      = ∑ t ∈ Finset.range N, (fun v => F (v + 1)) (t + 1) :=
    Finset.sum_congr rfl (fun x _ => rfl)
  rw [e1, sum_shift1 (N := N) (fun v => F (v + 1)) (by simpa using h1)]
  rw [sum_shift1 (N := N + 1) F h0]

theorem sum_pad {N M : ℕ} (h : N ≤ M) (F : ℕ → ℝ) (hz : ∀ t, N ≤ t → t < M → F t = 0) :
    (∑ t ∈ Finset.range N, F t) = ∑ t ∈ Finset.range M, F t := by
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro x hx hx'
  simp only [Finset.mem_range] at hx hx'
  exact hz x (by omega) (by omega)

theorem pow_toNat_mul (x : ℝ) (E : ℤ) (k : ℕ) (hE : 0 ≤ E) :
    x ^ E.toNat * x ^ k = x ^ (E + (k : ℤ)).toNat := by
  have h1 : (E + (k : ℤ)).toNat = E.toNat + k := by omega
  rw [← pow_add, h1]

theorem rearr (x y z u v : ℝ) : x * (y * z) * (u * v) = x * (y * u) * (z * v) := by ring

theorem poly_id (x y z w : ℝ) :
    x * ((x + 1) ^ 2 - y ^ 2) * ((x + 1) ^ 2 - z ^ 2)
      - (2 * x + 1) * (x * (x + 1) - z * y) * ((x + y - w + 1) * (x - z - w + 1))
      - (2 * x + 1) * (x * (x + 1) + z * y) * (w * (z - y + w))
      + (x + 1) * ((x + y - w) * (x - z - w) * (x + y - w + 1) * (x - z - w + 1)
          - 2 * (x + y - w + 1) * (x - z - w + 1) * (w * (z - y + w))
          + w * (w - 1) * (z - y + w) * (z - y + w - 1)) = 0 := by ring

/-! definitions mirroring the smallD summand -/

def wAf (m' m : ℤ) (j : ℕ) (t : ℤ) : ℝ :=
  ((SphereLib.Wigner.invFacZ ((j : ℤ) + m - t) * SphereLib.Wigner.invFacZ t *
      SphereLib.Wigner.invFacZ (m' - m + t) * SphereLib.Wigner.invFacZ ((j : ℤ) - m' - t) : ℚ) : ℝ)

def sAf (m' m : ℤ) (j : ℕ) (t : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + t).natAbs * wAf m' m j t

noncomputable def sMonJf (m' m : ℤ) (β : ℝ) (j : ℕ) (t : ℤ) : ℝ :=
  Real.cos (β / 2) ^ (2 * (j : ℤ) + m - m' - 2 * t).toNat *
    Real.sin (β / 2) ^ (m' - m + 2 * t).toNat

noncomputable def sMonf (m' m : ℤ) (β : ℝ) (l : ℕ) (u : ℕ) : ℝ :=
  sMonJf m' m β (l + 1) (u : ℤ)

noncomputable def KDf (m' m : ℤ) (j : ℕ) : ℝ :=
  Real.sqrt (((SphereLib.Wigner.facZ ((j : ℤ) + m') * SphereLib.Wigner.facZ ((j : ℤ) - m') *
    SphereLib.Wigner.facZ ((j : ℤ) + m) * SphereLib.Wigner.facZ ((j : ℤ) - m) : ℚ) : ℝ))

def A0f (m : ℤ) (l : ℕ) (u : ℕ) : ℝ := (((l : ℤ) + m - (u : ℤ)) : ℝ)
def B0f (m' : ℤ) (l : ℕ) (u : ℕ) : ℝ := (((l : ℤ) - m' - (u : ℤ)) : ℝ)
def G0f (m' m : ℤ) (u : ℕ) : ℝ := (((m' - m + (u : ℤ)) : ℤ) : ℝ)
def D0f (u : ℕ) : ℝ := (((u : ℤ)) : ℝ)

noncomputable def c1f (m' m : ℤ) (β : ℝ) (l : ℕ) (u : ℕ) : ℝ :=
  smallDAlpha (l + 1) m' m * KDf m' m (l + 1) * sAf m' m (l + 1) (u : ℤ)

noncomputable def c2f (m' m : ℤ) (β : ℝ) (l : ℕ) (u : ℕ) : ℝ :=
  (2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
    ((1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) * sAf m' m l (u : ℤ)
      - (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) * sAf m' m l ((u : ℤ) - 1))

noncomputable def c3f (m' m : ℤ) (β : ℝ) (l : ℕ) (u : ℕ) : ℝ :=
  smallDAlpha l m' m * KDf m' m (l - 1) *
    (sAf m' m (l - 1) (u : ℤ) + 2 * sAf m' m (l - 1) ((u : ℤ) - 1) + sAf m' m (l - 1) ((u : ℤ) - 2))

theorem smallD_eq_sum (l : ℕ) (m' m : ℤ) (β : ℝ) :
    smallD l m' m β = KDf m' m l *
      ∑ t ∈ Finset.range (2 * l + 1), sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ) := by
  show SphereLib.Wigner.smallD l m' m β = _
  simp only [SphereLib.Wigner.smallD, KDf]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t ht
  simp only [sAf, sMonJf, wAf]
  ring

theorem sAf_zero_of {m' m : ℤ} {j : ℕ} {t : ℤ}
    (h : (j : ℤ) + m - t < 0 ∨ t < 0 ∨ m' - m + t < 0 ∨ (j : ℤ) - m' - t < 0) :
    sAf m' m j t = 0 := by
  rcases h with h | h | h | h
  · simp only [sAf, wAf]
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · simp only [sAf, wAf]
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · simp only [sAf, wAf]
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · simp only [sAf, wAf]
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp

theorem shift_lemma (m' m : ℤ) (β : ℝ) (l j a b t : ℕ)
    (hj : j + a + b = l + 1) :
    sAf m' m j (t : ℤ) * sMonJf m' m β j (t : ℤ) *
        (Real.cos (β / 2) ^ (2 * a) * Real.sin (β / 2) ^ (2 * b))
      = sAf m' m j (t : ℤ) * sMonf m' m β l (t + b) := by
  by_cases hz : wAf m' m j (t : ℤ) = 0
  · have h0 : sAf m' m j (t : ℤ) = 0 := by simp only [sAf, hz, mul_zero]
    rw [h0]; ring
  · have hargs : 0 ≤ (j : ℤ) + m - (t : ℤ) ∧ 0 ≤ (t : ℤ) ∧ 0 ≤ m' - m + (t : ℤ) ∧ 0 ≤ (j : ℤ) - m' - (t : ℤ) := by
      have hcast : (SphereLib.Wigner.invFacZ ((j : ℤ) + m - (t : ℤ)) *
          SphereLib.Wigner.invFacZ (t : ℤ) * SphereLib.Wigner.invFacZ (m' - m + (t : ℤ)) *
          SphereLib.Wigner.invFacZ ((j : ℤ) - m' - (t : ℤ)) : ℚ) ≠ 0 := by
        have h2 : ((SphereLib.Wigner.invFacZ ((j : ℤ) + m - (t : ℤ)) *
          SphereLib.Wigner.invFacZ (t : ℤ) * SphereLib.Wigner.invFacZ (m' - m + (t : ℤ)) *
          SphereLib.Wigner.invFacZ ((j : ℤ) - m' - (t : ℤ)) : ℚ) : ℝ) ≠ 0 := by
          simp only [wAf] at hz
          exact hz
        exact_mod_cast h2
      have hne1 : SphereLib.Wigner.invFacZ ((j : ℤ) + m - (t : ℤ)) ≠ 0 := by
        intro hh; rw [hh] at hcast; simp at hcast
      have hne2 : SphereLib.Wigner.invFacZ (t : ℤ) ≠ 0 := by
        intro hh; rw [hh] at hcast; simp at hcast
      have hne3 : SphereLib.Wigner.invFacZ (m' - m + (t : ℤ)) ≠ 0 := by
        intro hh; rw [hh] at hcast; simp at hcast
      have hne4 : SphereLib.Wigner.invFacZ ((j : ℤ) - m' - (t : ℤ)) ≠ 0 := by
        intro hh; rw [hh] at hcast; simp at hcast
      exact ⟨not_lt.mp (fun hh => hne1 (SphereLib.Wigner.invFacZ_neg hh)),
        not_lt.mp (fun hh => hne2 (SphereLib.Wigner.invFacZ_neg hh)),
        not_lt.mp (fun hh => hne3 (SphereLib.Wigner.invFacZ_neg hh)),
        not_lt.mp (fun hh => hne4 (SphereLib.Wigner.invFacZ_neg hh))⟩
    have hE1 : 0 ≤ 2 * (j : ℤ) + m - m' - 2 * (t : ℤ) := by omega
    have hE2 : 0 ≤ m' - m + 2 * (t : ℤ) := by omega
    have hex1 : (2 * (j : ℤ) + m - m' - 2 * (t : ℤ) + ((2 * a : ℕ) : ℤ))
        = (2 * ((l + 1 : ℕ) : ℤ) + m - m' - 2 * ((t + b : ℕ) : ℤ)) := by
      push_cast
      omega
    have hex2 : (m' - m + 2 * (t : ℤ) + ((2 * b : ℕ) : ℤ))
        = (m' - m + 2 * ((t + b : ℕ) : ℤ)) := by
      push_cast
      omega
    simp only [sAf, sMonJf, sMonf]
    rw [rearr, pow_toNat_mul _ _ (2 * a) hE1, pow_toNat_mul _ _ (2 * b) hE2, hex1, hex2]
    ring

theorem wA_rec1 (m' m : ℤ) (l : ℕ) (u : ℕ) :
    wAf m' m l (u : ℤ) = (A0f m l u + 1) * (B0f m' l u + 1) * wAf m' m (l + 1) (u : ℤ) := by
  simp only [wAf, A0f, B0f]
  have e1 : ((l + 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have e2 : ((l + 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  rw [e1, e2]
  rw [invFacZ_succ ((l : ℤ) + m - (u : ℤ)), invFacZ_succ ((l : ℤ) - m' - (u : ℤ))]
  push_cast
  try simp only [Rat.cast_intCast]
  push_cast
  ring

theorem wA_rec2 (m' m : ℤ) (l : ℕ) (u : ℕ) :
    wAf m' m l ((u : ℤ) - 1) = D0f u * G0f m' m u * wAf m' m (l + 1) (u : ℤ) := by
  simp only [wAf, D0f, G0f]
  have ea : (l : ℤ) + m - ((u : ℤ) - 1) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have eb : m' - m + ((u : ℤ) - 1) = (m' - m + (u : ℤ)) - 1 := by omega
  have ec : (l : ℤ) - m' - ((u : ℤ) - 1) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  have e1 : ((l + 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have e2 : ((l + 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  rw [ea, eb, ec, e1, e2]
  rw [invFacZ_pred (u : ℤ), invFacZ_pred (m' - m + (u : ℤ))]
  push_cast
  try simp only [Rat.cast_intCast]
  push_cast
  ring

theorem wA_rec3 (m' m : ℤ) (l : ℕ) (u : ℕ) (hl : 1 ≤ l) :
    wAf m' m (l - 1) (u : ℤ) = A0f m l u * B0f m' l u * (A0f m l u + 1) * (B0f m' l u + 1) *
      wAf m' m (l + 1) (u : ℤ) := by
  simp only [wAf, A0f, B0f]
  have e1 : ((l + 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have e2 : ((l + 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  have hcast : ((l - 1 : ℕ) : ℤ) + 1 = (l : ℤ) := by exact_mod_cast (by omega : l - 1 + 1 = l)
  have hsub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by linarith
  have e3 : ((l - 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) - 1 := by rw [hsub]; ring
  have e4 : ((l - 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) - 1 := by rw [hsub]; ring
  rw [e1, e2, e3, e4]
  rw [invFacZ_pred ((l : ℤ) + m - (u : ℤ)), invFacZ_pred ((l : ℤ) - m' - (u : ℤ))]
  rw [invFacZ_succ ((l : ℤ) + m - (u : ℤ)), invFacZ_succ ((l : ℤ) - m' - (u : ℤ))]
  push_cast
  try simp only [Rat.cast_intCast]
  push_cast
  ring

theorem wA_rec4 (m' m : ℤ) (l : ℕ) (u : ℕ) (hl : 1 ≤ l) :
    wAf m' m (l - 1) ((u : ℤ) - 1) = D0f u * G0f m' m u * (A0f m l u + 1) * (B0f m' l u + 1) *
      wAf m' m (l + 1) (u : ℤ) := by
  simp only [wAf, A0f, B0f, D0f, G0f]
  have hcast : ((l - 1 : ℕ) : ℤ) + 1 = (l : ℤ) := by exact_mod_cast (by omega : l - 1 + 1 = l)
  have hsub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by linarith
  have ea : ((l - 1 : ℕ) : ℤ) + m - ((u : ℤ) - 1) = ((l : ℤ) + m - (u : ℤ)) := by rw [hsub]; ring
  have eb : ((l - 1 : ℕ) : ℤ) - m' - ((u : ℤ) - 1) = ((l : ℤ) - m' - (u : ℤ)) := by rw [hsub]; ring
  have ec : m' - m + ((u : ℤ) - 1) = (m' - m + (u : ℤ)) - 1 := by omega
  have e1 : ((l + 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have e2 : ((l + 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  rw [ea, eb, ec, e1, e2]
  rw [invFacZ_pred (u : ℤ), invFacZ_pred (m' - m + (u : ℤ))]
  rw [invFacZ_succ ((l : ℤ) + m - (u : ℤ)), invFacZ_succ ((l : ℤ) - m' - (u : ℤ))]
  push_cast
  try simp only [Rat.cast_intCast]
  push_cast
  ring

theorem wA_rec5 (m' m : ℤ) (l : ℕ) (u : ℕ) (hl : 1 ≤ l) :
    wAf m' m (l - 1) ((u : ℤ) - 2) = D0f u * (D0f u - 1) * G0f m' m u * (G0f m' m u - 1) *
      wAf m' m (l + 1) (u : ℤ) := by
  simp only [wAf, D0f, G0f]
  have hcast : ((l - 1 : ℕ) : ℤ) + 1 = (l : ℤ) := by exact_mod_cast (by omega : l - 1 + 1 = l)
  have hsub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by linarith
  have ea : ((l - 1 : ℕ) : ℤ) + m - ((u : ℤ) - 2) = ((l : ℤ) + m - (u : ℤ)) + 1 := by rw [hsub]; ring
  have eb : ((l - 1 : ℕ) : ℤ) - m' - ((u : ℤ) - 2) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by rw [hsub]; ring
  have ec : m' - m + ((u : ℤ) - 2) = (m' - m + (u : ℤ)) - 2 := by omega
  have e1 : ((l + 1 : ℕ) : ℤ) + m - (u : ℤ) = ((l : ℤ) + m - (u : ℤ)) + 1 := by omega
  have e2 : ((l + 1 : ℕ) : ℤ) - m' - (u : ℤ) = ((l : ℤ) - m' - (u : ℤ)) + 1 := by omega
  rw [ea, eb, ec, e1, e2]
  rw [invFacZ_pred2 (u : ℤ), invFacZ_pred2 (m' - m + (u : ℤ))]
  push_cast
  try simp only [Rat.cast_intCast]
  push_cast
  ring

noncomputable def NFf (m' m : ℤ) (j : ℕ) : ℝ :=
  ((((((j : ℤ) + m').toNat.factorial * ((j : ℤ) - m').toNat.factorial *
      ((j : ℤ) + m).toNat.factorial * ((j : ℤ) - m).toNat.factorial : ℕ)) : ℝ))

theorem NFf_nonneg (m' m : ℤ) (j : ℕ) : 0 ≤ NFf m' m j := by
  unfold NFf
  positivity

theorem toNat_cast_add1 (z : ℤ) (hz : 0 ≤ z) :
    ((z.toNat + 1 : ℕ) : ℝ) = ((z : ℤ) : ℝ) + 1 := by
  have h1 : (z.toNat + 1 : ℕ) = (z + 1).toNat := by omega
  rw [h1]
  have h3 : (((z + 1).toNat : ℕ) : ℤ) = z + 1 := Int.toNat_of_nonneg (by omega)
  have h4 : (((z + 1).toNat : ℕ) : ℝ) = (((z + 1).toNat : ℤ) : ℝ) := by norm_cast
  rw [h4, h3]
  push_cast
  rfl

theorem KDf_eq (m' m : ℤ) (j : ℕ) (hm' : |m'| ≤ (j : ℤ)) (hm : |m| ≤ (j : ℤ)) :
    KDf m' m j = Real.sqrt (NFf m' m j) := by
  obtain ⟨mlo, mhi⟩ := abs_le.mp hm'
  obtain ⟨mlo2, mhi2⟩ := abs_le.mp hm
  have h1 : (0 : ℤ) ≤ (j : ℤ) + m' := by omega
  have h2 : (0 : ℤ) ≤ (j : ℤ) - m' := by omega
  have h3 : (0 : ℤ) ≤ (j : ℤ) + m := by omega
  have h4 : (0 : ℤ) ≤ (j : ℤ) - m := by omega
  simp only [KDf, NFf]
  rw [SphereLib.Wigner.facZ_nonneg h1, SphereLib.Wigner.facZ_nonneg h2,
    SphereLib.Wigner.facZ_nonneg h3, SphereLib.Wigner.facZ_nonneg h4]
  push_cast
  rfl

theorem NFf_succ (m' m : ℤ) (j : ℕ) (hm' : |m'| ≤ (j : ℤ)) (hm : |m| ≤ (j : ℤ)) :
    NFf m' m (j + 1) =
      (((j : ℕ) : ℝ) + 1 + ((m' : ℤ) : ℝ)) * (((j : ℕ) : ℝ) + 1 - ((m' : ℤ) : ℝ)) *
        (((j : ℕ) : ℝ) + 1 + ((m : ℤ) : ℝ)) * (((j : ℕ) : ℝ) + 1 - ((m : ℤ) : ℝ)) * NFf m' m j := by
  obtain ⟨mlo, mhi⟩ := abs_le.mp hm'
  obtain ⟨mlo2, mhi2⟩ := abs_le.mp hm
  have e1 : ((j + 1 : ℕ) : ℤ) + m' = ((j : ℤ) + m') + 1 := by omega
  have e2 : ((j + 1 : ℕ) : ℤ) - m' = ((j : ℤ) - m') + 1 := by omega
  have e3 : ((j + 1 : ℕ) : ℤ) + m = ((j : ℤ) + m) + 1 := by omega
  have e4 : ((j + 1 : ℕ) : ℤ) - m = ((j : ℤ) - m) + 1 := by omega
  have p1 : (0 : ℤ) ≤ (j : ℤ) + m' := by omega
  have p2 : (0 : ℤ) ≤ (j : ℤ) - m' := by omega
  have p3 : (0 : ℤ) ≤ (j : ℤ) + m := by omega
  have p4 : (0 : ℤ) ≤ (j : ℤ) - m := by omega
  have hto : NFf m' m (j + 1) =
      ((((j : ℤ) + m').toNat + 1 : ℕ) : ℝ) * ((((j : ℤ) - m').toNat + 1 : ℕ) : ℝ) *
        ((((j : ℤ) + m).toNat + 1 : ℕ) : ℝ) * ((((j : ℤ) - m).toNat + 1 : ℕ) : ℝ) * NFf m' m j := by
    simp only [NFf]
    rw [e1, e2, e3, e4]
    rw [show ((j : ℤ) + m' + 1).toNat = ((j : ℤ) + m').toNat + 1 by omega,
        show ((j : ℤ) - m' + 1).toNat = ((j : ℤ) - m').toNat + 1 by omega,
        show ((j : ℤ) + m + 1).toNat = ((j : ℤ) + m).toNat + 1 by omega,
        show ((j : ℤ) - m + 1).toNat = ((j : ℤ) - m).toNat + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hto, toNat_cast_add1 ((j : ℤ) + m') p1, toNat_cast_add1 ((j : ℤ) - m') p2,
    toNat_cast_add1 ((j : ℤ) + m) p3, toNat_cast_add1 ((j : ℤ) - m) p4]
  push_cast
  ring

theorem NFf_pred (m' m : ℤ) (j : ℕ) (hm' : |m'| ≤ (j : ℤ) - 1) (hm : |m| ≤ (j : ℤ) - 1) :
    NFf m' m j =
      (((j : ℕ) : ℝ) + ((m' : ℤ) : ℝ)) * (((j : ℕ) : ℝ) - ((m' : ℤ) : ℝ)) *
        (((j : ℕ) : ℝ) + ((m : ℤ) : ℝ)) * (((j : ℕ) : ℝ) - ((m : ℤ) : ℝ)) * NFf m' m (j - 1) := by
  obtain ⟨mlo, mhi⟩ := abs_le.mp hm'
  obtain ⟨mlo2, mhi2⟩ := abs_le.mp hm
  have hj1 : 1 ≤ j := by omega
  have hsub : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
    have h := (by exact_mod_cast (Nat.sub_add_cancel hj1) :
        ((j - 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((j : ℕ) : ℤ))
    have h2 : ((1 : ℕ) : ℤ) = (1 : ℤ) := by norm_cast
    linarith
  have e1 : ((j : ℕ) : ℤ) + m' = (((j - 1 : ℕ) : ℤ) + m') + 1 := by rw [hsub]; omega
  have e2 : ((j : ℕ) : ℤ) - m' = (((j - 1 : ℕ) : ℤ) - m') + 1 := by rw [hsub]; omega
  have e3 : ((j : ℕ) : ℤ) + m = (((j - 1 : ℕ) : ℤ) + m) + 1 := by rw [hsub]; omega
  have e4 : ((j : ℕ) : ℤ) - m = (((j - 1 : ℕ) : ℤ) - m) + 1 := by rw [hsub]; omega
  have p1 : (0 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) + m' := by rw [hsub]; omega
  have p2 : (0 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) - m' := by rw [hsub]; omega
  have p3 : (0 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) + m := by rw [hsub]; omega
  have p4 : (0 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) - m := by rw [hsub]; omega
  have hto : NFf m' m j =
      (((((j - 1 : ℕ) : ℤ) + m').toNat + 1 : ℕ) : ℝ) *
        (((((j - 1 : ℕ) : ℤ) - m').toNat + 1 : ℕ) : ℝ) *
        (((((j - 1 : ℕ) : ℤ) + m).toNat + 1 : ℕ) : ℝ) *
        (((((j - 1 : ℕ) : ℤ) - m).toNat + 1 : ℕ) : ℝ) * NFf m' m (j - 1) := by
    simp only [NFf]
    rw [e1, e2, e3, e4]
    rw [show ((((j - 1 : ℕ) : ℤ) + m' + 1).toNat) = (((j - 1 : ℕ) : ℤ) + m').toNat + 1 by rw [hsub]; omega,
        show ((((j - 1 : ℕ) : ℤ) - m' + 1).toNat) = (((j - 1 : ℕ) : ℤ) - m').toNat + 1 by rw [hsub]; omega,
        show ((((j - 1 : ℕ) : ℤ) + m + 1).toNat) = (((j - 1 : ℕ) : ℤ) + m).toNat + 1 by rw [hsub]; omega,
        show ((((j - 1 : ℕ) : ℤ) - m + 1).toNat) = (((j - 1 : ℕ) : ℤ) - m).toNat + 1 by rw [hsub]; omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hto, toNat_cast_add1 (((j - 1 : ℕ) : ℤ) + m') p1, toNat_cast_add1 (((j - 1 : ℕ) : ℤ) - m') p2,
    toNat_cast_add1 (((j - 1 : ℕ) : ℤ) + m) p3, toNat_cast_add1 (((j - 1 : ℕ) : ℤ) - m) p4]
  push_cast
  have hsubR : ((j - 1 : ℕ) : ℝ) = ((j : ℕ) : ℝ) - 1 := by exact_mod_cast hsub
  rw [hsubR]
  ring

noncomputable def polyEf (m' m : ℤ) (l : ℕ) (u : ℕ) : ℝ :=
  (((l : ℕ) : ℝ) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2)
    - (2 * ((l : ℕ) : ℝ) + 1) * (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1) - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ)) *
        ((A0f m l u + 1) * (B0f m' l u + 1))
    - (2 * ((l : ℕ) : ℝ) + 1) * (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1) + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ)) *
        (D0f u * G0f m' m u)
    + (((l : ℕ) : ℝ) + 1) *
        ((A0f m l u) * (B0f m' l u) * (A0f m l u + 1) * (B0f m' l u + 1)
          - 2 * ((A0f m l u + 1) * (B0f m' l u + 1) * (D0f u * G0f m' m u))
          + (D0f u * (D0f u - 1) * G0f m' m u * (G0f m' m u - 1))))

noncomputable def bigEf (m' m : ℤ) (l : ℕ) (u : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs) * KDf m' m l * wAf m' m (l + 1) ((u : ℤ)) *
    ((((((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2))
        / (((l : ℕ) : ℝ) + 1))
      - (2 * ((l : ℕ) : ℝ) + 1) * (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))
          * ((A0f m l u + 1) * (B0f m' l u + 1))
      - (2 * ((l : ℕ) : ℝ) + 1) * (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))
          * (D0f u * G0f m' m u)
      + (1 / ((l : ℕ) : ℝ)) *
          ((A0f m l u) * (B0f m' l u) * (A0f m l u + 1) * (B0f m' l u + 1)
            - 2 * ((A0f m l u + 1) * (B0f m' l u + 1) * (D0f u * G0f m' m u))
            + (D0f u * (D0f u - 1) * G0f m' m u * (G0f m' m u - 1)))))

theorem cast_bridge (m' m : ℤ) (l u : ℕ) :
    A0f m l u = ((l : ℕ) : ℝ) + ((m : ℤ) : ℝ) - ((u : ℕ) : ℝ) ∧
    B0f m' l u = ((l : ℕ) : ℝ) - ((m' : ℤ) : ℝ) - ((u : ℕ) : ℝ) ∧
    G0f m' m u = ((m' : ℤ) : ℝ) - ((m : ℤ) : ℝ) + ((u : ℕ) : ℝ) ∧
    D0f u = ((u : ℕ) : ℝ) := by
  simp only [A0f, B0f, G0f, D0f]
  constructor
  · push_cast; ring
  · constructor
    · push_cast; ring
    · constructor
      · push_cast; ring
      · rfl

theorem polyEf_zero (m' m : ℤ) (l u : ℕ) : polyEf m' m l u = 0 := by
  obtain ⟨hA0, hB0, hG0, hD0⟩ := cast_bridge m' m l u
  simp only [polyEf]
  rw [hA0, hB0, hG0, hD0]
  ring

theorem sq_diff_nonneg {a b : ℝ} (h : |b| ≤ a) : 0 ≤ a ^ 2 - b ^ 2 := by
  rw [sq_sub_sq]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact mul_nonneg (by linarith) (by linarith)

theorem cast_sub_nat (u k : ℕ) (hk : k ≤ u) : ((u - k : ℕ) : ℤ) = (u : ℤ) - (k : ℤ) := by
  have h := (by exact_mod_cast (Nat.sub_add_cancel hk) : ((u - k : ℕ) : ℤ) + ((k : ℕ) : ℤ) = ((u : ℕ) : ℤ))
  have h2 : ((k : ℕ) : ℤ) = (k : ℤ) := by norm_cast
  linarith

theorem main : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), 1 ≤ l → |m'| ≤ l → |m| ≤ l → smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β = (2 * l + 1) * (Real.cos β - m' * m / (l * (l + 1))) * smallD l m' m β - smallDAlpha l m' m * smallD (l - 1) m' m β := by
  intro l m' m β h1 hm' hm
  have hm1 : -(l : ℤ) ≤ m' ∧ (m' : ℤ) ≤ (l : ℤ) := abs_le.mp hm'
  have hm2 : -(l : ℤ) ≤ m ∧ (m : ℤ) ≤ (l : ℤ) := abs_le.mp hm
  have hsm : ∀ j : ℕ, smallD j m' m β = KDf m' m j *
      ∑ t ∈ Finset.range (2 * j + 1), sAf m' m j (t : ℤ) * sMonJf m' m β j (t : ℤ) := by
    intro j; exact smallD_eq_sum j m' m β
  have hsfL : ∀ t : ℕ, 2 * l + 1 ≤ t → sAf m' m l (t : ℤ) = 0 := by
    intro t ht
    apply sAf_zero_of
    left
    omega
  have hsfLm1 : ∀ t : ℕ, 2 * l - 1 ≤ t → sAf m' m (l - 1) (t : ℤ) = 0 := by
    intro t ht
    apply sAf_zero_of
    by_contra hc
    push_neg at hc
    rcases hc with ⟨a1, a2, a3, a4⟩
    omega
  have hsfLz : ∀ u : ℕ, 2 * l + 2 ≤ u → sAf m' m l ((u : ℤ) - 1) = 0 := by
    intro u hu
    have h2 : 2 * l + 1 ≤ u - 1 := by omega
    have hcast : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := cast_sub_nat u 1 (by omega)
    rw [← hcast]
    exact hsfL (u - 1) h2
  have hsfLm1a : ∀ u : ℕ, 2 * l ≤ u → sAf m' m (l - 1) ((u : ℤ) - 1) = 0 := by
    intro u hu
    have h2 : 2 * l - 1 ≤ u - 1 := by omega
    have hcast : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := cast_sub_nat u 1 (by omega)
    rw [← hcast]
    exact hsfLm1 (u - 1) h2
  have hsfLm1b : ∀ u : ℕ, 2 * l + 1 ≤ u → sAf m' m (l - 1) ((u : ℤ) - 2) = 0 := by
    intro u hu
    have h2 : 2 * l - 1 ≤ u - 2 := by omega
    have hcast : ((u - 2 : ℕ) : ℤ) = (u : ℤ) - 2 := cast_sub_nat u 2 (by omega)
    rw [← hcast]
    exact hsfLm1 (u - 2) h2
  have hshC : ∀ t : ℕ, sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ) * (Real.cos (β / 2)) ^ 2
      = sAf m' m l (t : ℤ) * sMonf m' m β l t := by
    intro t
    have h := shift_lemma m' m β l l 1 0 t (by omega)
    simpa using h
  have hshS : ∀ t : ℕ, sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ) * (Real.sin (β / 2)) ^ 2
      = sAf m' m l (t : ℤ) * sMonf m' m β l (t + 1) := by
    intro t
    have h := shift_lemma m' m β l l 0 1 t (by omega)
    simpa using h
  have hshCC : ∀ t : ℕ, sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) * (Real.cos (β / 2)) ^ 4
      = sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l t := by
    intro t
    have h := shift_lemma m' m β l (l - 1) 2 0 t (by omega)
    simpa using h
  have hshCS : ∀ t : ℕ, sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) *
        ((Real.cos (β / 2)) ^ 2 * (Real.sin (β / 2)) ^ 2)
      = sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 1) := by
    intro t
    have h := shift_lemma m' m β l (l - 1) 1 1 t (by omega)
    simpa using h
  have hshSS : ∀ t : ℕ, sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) * (Real.sin (β / 2)) ^ 4
      = sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 2) := by
    intro t
    have h := shift_lemma m' m β l (l - 1) 0 2 t (by omega)
    simpa using h
  have hcos : Real.cos β = (Real.cos (β / 2)) ^ 2 - (Real.sin (β / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (β / 2)
    rw [← h]
    congr 1
    ring
  have hcs : ((Real.cos (β / 2)) ^ 2 + (Real.sin (β / 2)) ^ 2 : ℝ) = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have hsub : Real.cos β - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))
      = (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
          (Real.cos (β / 2)) ^ 2
        - (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
          (Real.sin (β / 2)) ^ 2 := by
    rw [hcos]
    calc (Real.cos (β / 2)) ^ 2 - (Real.sin (β / 2)) ^ 2 -
          ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))
        = (Real.cos (β / 2)) ^ 2 - (Real.sin (β / 2)) ^ 2 -
            ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)) *
              ((Real.cos (β / 2)) ^ 2 + (Real.sin (β / 2)) ^ 2) := by
          rw [hcs]; ring
      _ = (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
            (Real.cos (β / 2)) ^ 2
          - (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
            (Real.sin (β / 2)) ^ 2 := by ring
  -- source 1
  have hA : smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β
      = ∑ u ∈ Finset.range (2 * l + 3), c1f m' m β l u * sMonf m' m β l u := by
    rw [hsm (l + 1), show (2 * (l + 1) + 1 : ℕ) = 2 * l + 3 by omega]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u hu
    simp only [c1f, sMonf]
    ring
  -- source 2
  have hB : (2 * ((l : ℕ) : ℝ) + 1) *
        (Real.cos β - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
        smallD l m' m β
      = ∑ u ∈ Finset.range (2 * l + 3), c2f m' m β l u * sMonf m' m β l u := by
    rw [hsm l]
    simp only [Finset.mul_sum]
    have hdist : ∀ t ∈ Finset.range (2 * l + 1),
        ((2 * ((l : ℕ) : ℝ) + 1) *
          (Real.cos β - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
          (KDf m' m l * (sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ)))
          = ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (t : ℤ) * sMonf m' m β l t)
            - ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (t : ℤ) * sMonf m' m β l (t + 1)) := by
      intro t ht
      have h1 : ((2 * ((l : ℕ) : ℝ) + 1) *
          (Real.cos β - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
          (KDf m' m l * (sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ)))
          = (2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              ((1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
                (sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ) * (Real.cos (β / 2)) ^ 2)
              - (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
                (sAf m' m l (t : ℤ) * sMonJf m' m β l (t : ℤ) * (Real.sin (β / 2)) ^ 2)) := by
        rw [hsub]
        ring
      rw [h1, hshC t, hshS t]
      ring
    rw [Finset.sum_congr rfl hdist]
    rw [Finset.sum_sub_distrib]
    have hs1 : (∑ x ∈ Finset.range (2 * l + 1),
          ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (x : ℤ) * sMonf m' m β l x))
        = ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l (u : ℤ) * sMonf m' m β l u) := by
      have hp : (∑ x ∈ Finset.range (2 * l + 1),
            ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (x : ℤ) * sMonf m' m β l x))
          = ∑ u ∈ Finset.range (2 * l + 3),
            ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (u : ℤ) * sMonf m' m β l u) := by
        refine sum_pad (by omega)
          (fun x => ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (x : ℤ) * sMonf m' m β l x)) ?_
        intro t ht1 ht2
        rw [hsfL t (by omega)]
        ring
      rw [hp, ← Finset.mul_sum]
    have hs2 : (∑ x ∈ Finset.range (2 * l + 1),
          ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (x : ℤ) * sMonf m' m β l (x + 1)))
        = ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l ((u : ℤ) - 1) * sMonf m' m β l u) := by
      have hin : (∑ x ∈ Finset.range (2 * l + 1),
            ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l (x : ℤ) * sMonf m' m β l (x + 1)))
          = ∑ u ∈ Finset.range (2 * l + 3),
            ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l ((u : ℤ) - 1) * sMonf m' m β l u) := by
        have heq : (∑ x ∈ Finset.range (2 * l + 1),
              ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                (sAf m' m l (x : ℤ) * sMonf m' m β l (x + 1)))
            = ∑ x ∈ Finset.range (2 * l + 1),
                (((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                  (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                  ((fun (v : ℕ) => sAf m' m l ((v : ℤ) - 1) * sMonf m' m β l v) (x + 1))) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          show ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                  (sAf m' m l (t : ℤ) * sMonf m' m β l (t + 1))
              = ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                  (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                  (sAf m' m l (((t + 1 : ℕ) : ℤ) - 1) * sMonf m' m β l (t + 1))
          rw [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by norm_cast]
          ring
        rw [heq]
        rw [sum_shift1 (N := 2 * l + 1)
            (fun (v : ℕ) => ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
              (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              (sAf m' m l ((v : ℤ) - 1) * sMonf m' m β l v)) ?_]
        · refine sum_pad (by omega) _ ?_
          intro t ht1 ht2
          rw [hsfLz t (by omega)]
          ring
        · have h0 : sAf m' m l (((0 : ℕ) : ℤ) - 1) = 0 :=
            sAf_zero_of (Or.inr (Or.inl (by omega : (((0 : ℕ) : ℤ) - 1) < 0)))
          rw [h0]; ring
      rw [hin, ← Finset.mul_sum]
    rw [hs1, hs2]
    have hcomb : ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
          (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l (u : ℤ) * sMonf m' m β l u)
        - ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
          (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l ((u : ℤ) - 1) * sMonf m' m β l u)
        = ∑ u ∈ Finset.range (2 * l + 3), c2f m' m β l u * sMonf m' m β l u := by
      have hAA : ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
            (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l (u : ℤ) * sMonf m' m β l u)
          = ∑ u ∈ Finset.range (2 * l + 3),
              ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                (1 - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                (sAf m' m l (u : ℤ) * sMonf m' m β l u) := by
        rw [Finset.mul_sum]
      have hBB : ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
            (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
              ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m l ((u : ℤ) - 1) * sMonf m' m β l u)
          = ∑ u ∈ Finset.range (2 * l + 3),
              ((2 * ((l : ℕ) : ℝ) + 1) * KDf m' m l *
                (1 + ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)))) *
                (sAf m' m l ((u : ℤ) - 1) * sMonf m' m β l u) := by
        rw [Finset.mul_sum]
      rw [hAA, hBB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro u hu
      simp only [c2f]
      ring
    exact hcomb
  -- source 3
  have hC : smallDAlpha l m' m * smallD (l - 1) m' m β
      = ∑ u ∈ Finset.range (2 * l + 3), c3f m' m β l u * sMonf m' m β l u := by
    rw [hsm (l - 1), show (2 * (l - 1) + 1 : ℕ) = 2 * l - 1 by omega]
    simp only [Finset.mul_sum]
    have hdist3 : ∀ t ∈ Finset.range (2 * l - 1),
        smallDAlpha l m' m * (KDf m' m (l - 1) * (sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ)))
          = smallDAlpha l m' m * KDf m' m (l - 1) *
              (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l t
                + 2 * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 1))
                + sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 2)) := by
      intro t ht
      have h1 : smallDAlpha l m' m * (KDf m' m (l - 1) *
            (sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ)))
          = smallDAlpha l m' m * KDf m' m (l - 1) *
              ((sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ)) *
                (((Real.cos (β / 2)) ^ 2 + (Real.sin (β / 2)) ^ 2) ^ 2)) := by
        rw [hcs]
        ring
      rw [h1]
      have h2 : ((sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ)) *
            (((Real.cos (β / 2)) ^ 2 + (Real.sin (β / 2)) ^ 2) ^ 2))
          = (sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) * (Real.cos (β / 2)) ^ 4)
            + 2 * (sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) *
                ((Real.cos (β / 2)) ^ 2 * (Real.sin (β / 2)) ^ 2))
            + (sAf m' m (l - 1) (t : ℤ) * sMonJf m' m β (l - 1) (t : ℤ) * (Real.sin (β / 2)) ^ 4) := by
        ring
      rw [h2, hshCC t, hshCS t, hshSS t]
    rw [Finset.sum_congr rfl hdist3]
    -- split into three sums
    have hsplit : ∀ t ∈ Finset.range (2 * l - 1),
        smallDAlpha l m' m * KDf m' m (l - 1) *
            (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l t
              + 2 * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 1))
              + sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 2))
          = smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l t)
            + smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 1)))
            + smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 2)) := by
      intro t ht
      ring
    rw [Finset.sum_congr rfl hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA1 : (∑ x ∈ Finset.range (2 * l - 1),
          smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l x))
        = smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) (u : ℤ) * sMonf m' m β l u) := by
      have hp : (∑ x ∈ Finset.range (2 * l - 1),
            smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l x))
          = ∑ u ∈ Finset.range (2 * l + 3),
            smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (u : ℤ) * sMonf m' m β l u) := by
        refine sum_pad (by omega)
          (fun x => smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l x)) ?_
        intro t ht1 ht2
        rw [hsfLm1 t (by omega)]
        ring
      rw [hp, ← Finset.mul_sum]
    have hA2 : (∑ x ∈ Finset.range (2 * l - 1),
          smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 1))))
        = smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (2 * (sAf m' m (l - 1) ((u : ℤ) - 1) * sMonf m' m β l u)) := by
      have hin : (∑ x ∈ Finset.range (2 * l - 1),
            smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 1))))
          = ∑ u ∈ Finset.range (2 * l + 3),
            smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) ((u : ℤ) - 1) * sMonf m' m β l u)) := by
        have heq : (∑ x ∈ Finset.range (2 * l - 1),
              smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 1))))
            = ∑ x ∈ Finset.range (2 * l - 1),
                (smallDAlpha l m' m * KDf m' m (l - 1) *
                  (2 * ((fun (v : ℕ) => sAf m' m (l - 1) ((v : ℤ) - 1) * sMonf m' m β l v) (x + 1)))) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          show smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 1)))
              = smallDAlpha l m' m * KDf m' m (l - 1) *
                  (2 * (sAf m' m (l - 1) (((t + 1 : ℕ) : ℤ) - 1) * sMonf m' m β l (t + 1)))
          rw [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by norm_cast]
          ring
        rw [heq]
        rw [sum_shift1 (N := 2 * l - 1)
            (fun (v : ℕ) => smallDAlpha l m' m * KDf m' m (l - 1) *
              (2 * (sAf m' m (l - 1) ((v : ℤ) - 1) * sMonf m' m β l v))) ?_]
        · refine sum_pad (by omega) _ ?_
          intro t ht1 ht2
          rw [hsfLm1a t (by omega)]
          ring
        · have h0 : sAf m' m (l - 1) (((0 : ℕ) : ℤ) - 1) = 0 :=
            sAf_zero_of (Or.inr (Or.inl (by omega : (((0 : ℕ) : ℤ) - 1) < 0)))
          rw [h0]; ring
      rw [hin, ← Finset.mul_sum]
    have hA3 : (∑ x ∈ Finset.range (2 * l - 1),
          smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 2)))
        = smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) ((u : ℤ) - 2) * sMonf m' m β l u) := by
      have hin : (∑ x ∈ Finset.range (2 * l - 1),
            smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 2)))
          = ∑ u ∈ Finset.range (2 * l + 3),
            smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) ((u : ℤ) - 2) * sMonf m' m β l u) := by
        have heq : (∑ x ∈ Finset.range (2 * l - 1),
              smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (x : ℤ) * sMonf m' m β l (x + 2)))
            = ∑ x ∈ Finset.range (2 * l - 1),
                (smallDAlpha l m' m * KDf m' m (l - 1) *
                  ((fun (v : ℕ) => sAf m' m (l - 1) ((v : ℤ) - 2) * sMonf m' m β l v) (x + 2))) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          show smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (t : ℤ) * sMonf m' m β l (t + 2))
              = smallDAlpha l m' m * KDf m' m (l - 1) *
                  (sAf m' m (l - 1) (((t + 2 : ℕ) : ℤ) - 2) * sMonf m' m β l (t + 2))
          rw [show ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 by norm_cast]
          ring
        rw [heq]
        rw [sum_shift2 (N := 2 * l - 1)
            (fun (v : ℕ) => smallDAlpha l m' m * KDf m' m (l - 1) *
              (sAf m' m (l - 1) ((v : ℤ) - 2) * sMonf m' m β l v)) ?_ ?_]
        · refine sum_pad (by omega) _ ?_
          intro t ht1 ht2
          rw [hsfLm1b t (by omega)]
          ring
        · have h0 : sAf m' m (l - 1) (((0 : ℕ) : ℤ) - 2) = 0 :=
            sAf_zero_of (Or.inr (Or.inl (by omega : (((0 : ℕ) : ℤ) - 2) < 0)))
          rw [h0]; ring
        · have h1 : sAf m' m (l - 1) (((1 : ℕ) : ℤ) - 2) = 0 :=
            sAf_zero_of (Or.inr (Or.inl (by omega : (((1 : ℕ) : ℤ) - 2) < 0)))
          rw [h1]; ring
      rw [hin, ← Finset.mul_sum]
    rw [hA1, hA2, hA3]
    have hcomb3 : smallDAlpha l m' m * KDf m' m (l - 1) *
          ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) (u : ℤ) * sMonf m' m β l u)
        + smallDAlpha l m' m * KDf m' m (l - 1) *
          ∑ u ∈ Finset.range (2 * l + 3), (2 * (sAf m' m (l - 1) ((u : ℤ) - 1) * sMonf m' m β l u))
        + smallDAlpha l m' m * KDf m' m (l - 1) *
          ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) ((u : ℤ) - 2) * sMonf m' m β l u)
        = ∑ u ∈ Finset.range (2 * l + 3), c3f m' m β l u * sMonf m' m β l u := by
      have hAA : smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) (u : ℤ) * sMonf m' m β l u)
          = ∑ u ∈ Finset.range (2 * l + 3),
              smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) (u : ℤ) * sMonf m' m β l u) := by
        rw [Finset.mul_sum]
      have hBB : smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (2 * (sAf m' m (l - 1) ((u : ℤ) - 1) * sMonf m' m β l u))
          = ∑ u ∈ Finset.range (2 * l + 3),
              smallDAlpha l m' m * KDf m' m (l - 1) * (2 * (sAf m' m (l - 1) ((u : ℤ) - 1) * sMonf m' m β l u)) := by
        rw [Finset.mul_sum]
      have hCC : smallDAlpha l m' m * KDf m' m (l - 1) *
            ∑ u ∈ Finset.range (2 * l + 3), (sAf m' m (l - 1) ((u : ℤ) - 2) * sMonf m' m β l u)
          = ∑ u ∈ Finset.range (2 * l + 3),
              smallDAlpha l m' m * KDf m' m (l - 1) * (sAf m' m (l - 1) ((u : ℤ) - 2) * sMonf m' m β l u) := by
        rw [Finset.mul_sum]
      rw [hAA, hBB, hCC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro u hu
      simp only [c3f]
      ring
    exact hcomb3
  -- scalar identity
  have hcore : ∀ u : ℕ, c1f m' m β l u - c2f m' m β l u + c3f m' m β l u = 0 := by
    intro u
    have hsg1 : (-1 : ℝ) ^ (m' - m + ((u : ℤ) - 1)).natAbs = -((-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs) := by
      have he : m' - m + ((u : ℤ) - 1) = (m' - m + (u : ℤ)) - 1 := by ring
      rw [he]
      exact sgn_pow_pred (m' - m + (u : ℤ))
    have hsg2 : (-1 : ℝ) ^ (m' - m + ((u : ℤ) - 2)).natAbs = (-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs := by
      have he : m' - m + ((u : ℤ) - 2) = (m' - m + (u : ℤ)) - 2 := by ring
      rw [he]
      exact sgn_pow_pred2 (m' - m + (u : ℤ))
    have hz1 : |((m' : ℤ) : ℝ)| ≤ ((l : ℕ) : ℝ) + 1 := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hm'
      have e1 : (m' : ℤ) ≤ (l : ℤ) + 1 := by omega
      have e2 : -((l : ℤ) + 1) ≤ m' := by omega
      exact_mod_cast (abs_le.mpr ⟨e2, e1⟩)
    have hz2 : |((m : ℤ) : ℝ)| ≤ ((l : ℕ) : ℝ) + 1 := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hm
      have e1 : (m : ℤ) ≤ (l : ℤ) + 1 := by omega
      have e2 : -((l : ℤ) + 1) ≤ m := by omega
      exact_mod_cast (abs_le.mpr ⟨e2, e1⟩)
    have hRt : smallDAlpha (l + 1) m' m * KDf m' m (l + 1) =
        (((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) / (((l : ℕ) : ℝ) + 1)) * KDf m' m l := by
      have hnn : 0 ≤ ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) :=
        mul_nonneg (sq_diff_nonneg hz1) (sq_diff_nonneg hz2)
      have a1 : smallDAlpha (l + 1) m' m ^ 2 =
          ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) / (((l : ℕ) : ℝ) + 1) ^ 2 := by
        simp only [SphereLib.Wigner.smallDAlpha]
        push_cast
        rw [div_pow, Real.sq_sqrt hnn]
      have a2 : KDf m' m (l + 1) ^ 2 = NFf m' m (l + 1) := by
        rw [KDf_eq m' m (l + 1) (by omega) (by omega)]
        exact Real.sq_sqrt (NFf_nonneg m' m (l + 1))
      have a3 : KDf m' m l ^ 2 = NFf m' m l := by
        rw [KDf_eq m' m l hm' hm]
        exact Real.sq_sqrt (NFf_nonneg m' m l)
      have hsq : (smallDAlpha (l + 1) m' m * KDf m' m (l + 1)) ^ 2 =
          ((((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) / (((l : ℕ) : ℝ) + 1)) * KDf m' m l) ^ 2 := by
        simp only [mul_pow]
        rw [KDf_eq m' m (l + 1) (by omega) (by omega), KDf_eq m' m l hm' hm]
        rw [Real.sq_sqrt (NFf_nonneg m' m (l + 1)), Real.sq_sqrt (NFf_nonneg m' m l)]
        rw [a1, NFf_succ m' m l hm' hm]
        have hAB : ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) =
            (((l : ℕ) : ℝ) + 1 + ((m' : ℤ) : ℝ)) * (((l : ℕ) : ℝ) + 1 - ((m' : ℤ) : ℝ)) *
              (((l : ℕ) : ℝ) + 1 + ((m : ℤ) : ℝ)) * (((l : ℕ) : ℝ) + 1 - ((m : ℤ) : ℝ)) := by ring
        try rw [hAB]
        try field_simp
        try ring
      have hnn1 : 0 ≤ smallDAlpha (l + 1) m' m * KDf m' m (l + 1) := by
        apply mul_nonneg
        · simp only [SphereLib.Wigner.smallDAlpha]
          positivity
        · exact Real.sqrt_nonneg _
      have hnn2 : 0 ≤ (((((l : ℕ) : ℝ) + 1) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * ((((l : ℕ) : ℝ) + 1) ^ 2 - ((m : ℤ) : ℝ) ^ 2) / (((l : ℕ) : ℝ) + 1)) * KDf m' m l := by
        apply mul_nonneg
        · apply div_nonneg hnn (by positivity)
        · exact Real.sqrt_nonneg _
      exact (sq_eq_sq₀ hnn1 hnn2).mp hsq
    have hRtl : ∀ t : ℤ, smallDAlpha l m' m * KDf m' m (l - 1) * wAf m' m (l - 1) t =
        (KDf m' m l / ((l : ℕ) : ℝ)) * wAf m' m (l - 1) t := by
      intro t
      by_cases hz : wAf m' m (l - 1) t = 0
      · rw [hz, mul_zero, mul_zero]
      · have hargs : 0 ≤ ((l - 1 : ℕ) : ℤ) + m - t ∧ 0 ≤ t ∧ 0 ≤ m' - m + t ∧ 0 ≤ ((l - 1 : ℕ) : ℤ) - m' - t := by
          have hcast : (SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) + m - t) *
              SphereLib.Wigner.invFacZ t * SphereLib.Wigner.invFacZ (m' - m + t) *
              SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) - m' - t) : ℚ) ≠ 0 := by
            have h2 : ((SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) + m - t) *
              SphereLib.Wigner.invFacZ t * SphereLib.Wigner.invFacZ (m' - m + t) *
              SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) - m' - t) : ℚ) : ℝ) ≠ 0 := by
              simp only [wAf] at hz
              exact hz
            exact_mod_cast h2
          have hne1 : SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) + m - t) ≠ 0 := by
            intro hh; rw [hh] at hcast; simp at hcast
          have hne2 : SphereLib.Wigner.invFacZ t ≠ 0 := by
            intro hh; rw [hh] at hcast; simp at hcast
          have hne3 : SphereLib.Wigner.invFacZ (m' - m + t) ≠ 0 := by
            intro hh; rw [hh] at hcast; simp at hcast
          have hne4 : SphereLib.Wigner.invFacZ (((l - 1 : ℕ) : ℤ) - m' - t) ≠ 0 := by
            intro hh; rw [hh] at hcast; simp at hcast
          exact ⟨not_lt.mp (fun hh => hne1 (SphereLib.Wigner.invFacZ_neg hh)),
            not_lt.mp (fun hh => hne2 (SphereLib.Wigner.invFacZ_neg hh)),
            not_lt.mp (fun hh => hne3 (SphereLib.Wigner.invFacZ_neg hh)),
            not_lt.mp (fun hh => hne4 (SphereLib.Wigner.invFacZ_neg hh))⟩
        obtain ⟨mlo, mhi⟩ := abs_le.mp hm'
        obtain ⟨mlo2, mhi2⟩ := abs_le.mp hm
        have hsub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
          have hh : ((l - 1 : ℕ) : ℤ) + 1 = (l : ℤ) := by
            exact_mod_cast (Nat.sub_add_cancel h1)
          linarith
        have hm1' : |m'| ≤ (l : ℤ) - 1 := by
          rw [abs_le]
          constructor <;> omega
        have hm2' : |m| ≤ (l : ℤ) - 1 := by
          rw [abs_le]
          constructor <;> omega
        have hm1'' : |m'| ≤ ((l - 1 : ℕ) : ℤ) := by rw [hsub]; exact hm1'
        have hm2'' : |m| ≤ ((l - 1 : ℕ) : ℤ) := by rw [hsub]; exact hm2'
        have hz1' : |((m' : ℤ) : ℝ)| ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hm'
        have hz2' : |((m : ℤ) : ℝ)| ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hm
        have nnn : 0 ≤ (((l : ℕ) : ℝ) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * (((l : ℕ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2) :=
          mul_nonneg (sq_diff_nonneg hz1') (sq_diff_nonneg hz2')
        have a1 : smallDAlpha l m' m ^ 2 =
            (((l : ℕ) : ℝ) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * (((l : ℕ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2) / ((l : ℕ) : ℝ) ^ 2 := by
          simp only [SphereLib.Wigner.smallDAlpha]
          push_cast
          rw [div_pow, Real.sq_sqrt nnn]
        have a2 : KDf m' m (l - 1) ^ 2 = NFf m' m (l - 1) := by
          rw [KDf_eq m' m (l - 1) hm1'' hm2'']
          exact Real.sq_sqrt (NFf_nonneg m' m (l - 1))
        have a3 : KDf m' m l ^ 2 = NFf m' m l := by
          rw [KDf_eq m' m l hm' hm]
          exact Real.sq_sqrt (NFf_nonneg m' m l)
        have hsq : (smallDAlpha l m' m * KDf m' m (l - 1)) ^ 2 = (KDf m' m l / ((l : ℕ) : ℝ)) ^ 2 := by
          simp only [mul_pow]
          rw [KDf_eq m' m (l - 1) hm1'' hm2'', KDf_eq m' m l hm' hm]
          rw [Real.sq_sqrt (NFf_nonneg m' m (l - 1))]
          rw [div_pow]
          rw [Real.sq_sqrt (NFf_nonneg m' m l)]
          rw [a1, NFf_pred m' m l hm1' hm2']
          have hAB : (((l : ℕ) : ℝ) ^ 2 - ((m' : ℤ) : ℝ) ^ 2) * (((l : ℕ) : ℝ) ^ 2 - ((m : ℤ) : ℝ) ^ 2) =
              (((l : ℕ) : ℝ) + ((m' : ℤ) : ℝ)) * (((l : ℕ) : ℝ) - ((m' : ℤ) : ℝ)) *
                (((l : ℕ) : ℝ) + ((m : ℤ) : ℝ)) * (((l : ℕ) : ℝ) - ((m : ℤ) : ℝ)) := by ring
          try rw [hAB]
          try field_simp
          try ring
        have hnn1 : 0 ≤ smallDAlpha l m' m * KDf m' m (l - 1) := by
          apply mul_nonneg
          · simp only [SphereLib.Wigner.smallDAlpha]
            positivity
          · exact Real.sqrt_nonneg _
        have hnn2 : 0 ≤ KDf m' m l / ((l : ℕ) : ℝ) :=
          div_nonneg (Real.sqrt_nonneg _) (by positivity)
        have key : smallDAlpha l m' m * KDf m' m (l - 1) = KDf m' m l / ((l : ℕ) : ℝ) :=
          (sq_eq_sq₀ hnn1 hnn2).mp hsq
        rw [key]
    have hE : c1f m' m β l u - c2f m' m β l u + c3f m' m β l u = bigEf m' m l u := by
      simp only [c1f, c2f, c3f, sAf]
      have hdist : smallDAlpha l m' m * KDf m' m (l - 1) *
          ((-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs * wAf m' m (l - 1) ((u : ℤ))
            + 2 * ((-1 : ℝ) ^ (m' - m + ((u : ℤ) - 1)).natAbs * wAf m' m (l - 1) ((u : ℤ) - 1))
            + ((-1 : ℝ) ^ (m' - m + ((u : ℤ) - 2)).natAbs * wAf m' m (l - 1) ((u : ℤ) - 2))) =
          ((-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs) * (smallDAlpha l m' m * KDf m' m (l - 1) * wAf m' m (l - 1) ((u : ℤ)))
            + 2 * ((-1 : ℝ) ^ (m' - m + ((u : ℤ) - 1)).natAbs) * (smallDAlpha l m' m * KDf m' m (l - 1) * wAf m' m (l - 1) ((u : ℤ) - 1))
            + (-1 : ℝ) ^ (m' - m + ((u : ℤ) - 2)).natAbs * (smallDAlpha l m' m * KDf m' m (l - 1) * wAf m' m (l - 1) ((u : ℤ) - 2)) := by
        ring
      rw [hdist]
      rw [hRtl ((u : ℤ)), hRtl ((u : ℤ) - 1), hRtl ((u : ℤ) - 2)]
      rw [hsg1, hsg2]
      rw [hRt]
      rw [wA_rec1 m' m l u, wA_rec2 m' m l u]
      rw [wA_rec3 m' m l u h1, wA_rec4 m' m l u h1, wA_rec5 m' m l u h1]
      simp only [bigEf]
      have hl0 : ((l : ℕ) : ℝ) ≠ 0 := by positivity
      have hl1 : ((l : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hl2 : ((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1) ≠ 0 := mul_ne_zero hl0 hl1
      field_simp [hl0, hl1, hl2]
      ring
    have hkey : bigEf m' m l u * (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)) =
        (-1 : ℝ) ^ (m' - m + (u : ℤ)).natAbs * KDf m' m l * wAf m' m (l + 1) ((u : ℤ)) * polyEf m' m l u := by
      simp only [bigEf, polyEf]
      have hl0 : ((l : ℕ) : ℝ) ≠ 0 := by positivity
      have hl1 : ((l : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hl0, hl1]
      try ring
    have h2 : (c1f m' m β l u - c2f m' m β l u + c3f m' m β l u) * (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)) = 0 := by
      rw [hE, hkey, polyEf_zero]
      try ring
    have hne : (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h2).resolve_right hne
  -- assemble
  have hgoal : smallDAlpha (l + 1) m' m * smallD (l + 1) m' m β
      - (2 * ((l : ℕ) : ℝ) + 1) *
          (Real.cos β - ((m' : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (((l : ℕ) : ℝ) * (((l : ℕ) : ℝ) + 1))) *
          smallD l m' m β
      + smallDAlpha l m' m * smallD (l - 1) m' m β = 0 := by
    rw [hA, hB, hC]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero ?_
    intro u hu
    have h9 : (c1f m' m β l u - c2f m' m β l u + c3f m' m β l u) * sMonf m' m β l u = 0 := by
      rw [hcore u, zero_mul]
    have h8 : c1f m' m β l u * sMonf m' m β l u - c2f m' m β l u * sMonf m' m β l u
        + c3f m' m β l u * sMonf m' m β l u
        = (c1f m' m β l u - c2f m' m β l u + c3f m' m β l u) * sMonf m' m β l u := by ring
    rw [h8]
    exact h9
  linarith


end SphereLib.Slepian.Internal.BulkVariance.ThreeTerm.Recursion
