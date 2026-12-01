import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip

/-!
# Symmetries of the Wigner small-d functions

Index swap, index negation, angle negation and the supplementary angle, for all `l, m', m, β`.

The proofs were found by the riemann project's formalization service (2026-11-30) and checked by Lean;
they are kept as found in `Internal` namespaces.
-/

open SphereLib.Wigner

namespace SphereLib.Wigner.Internal.Swap

noncomputable def WDterm (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + s).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - s) * SphereLib.Wigner.invFacZ s *
      SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - s) : ℚ) : ℝ) *
    Real.cos (β / 2) ^ (2 * (l : ℤ) + m - m' - 2 * s).toNat *
    Real.sin (β / 2) ^ (m' - m + 2 * s).toNat

theorem WDterm_swap_shift (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℕ) (hm : m' ≤ m) :
    WDterm l m m' β s = (-1 : ℝ) ^ (m - m').natAbs *
      WDterm l m' m β (s + (m - m').toNat) := by
  have hu : ((m - m').toNat : ℤ) = m - m' := Int.toNat_of_nonneg (by omega)
  have hargL : m - m' + (s : ℤ) = ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hargR : m' - m + ((s + (m - m').toNat : ℕ) : ℤ) = (s : ℤ) := by omega
  have hfac1 : (l : ℤ) + m' - (s : ℤ) = (l : ℤ) + m - ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hfac3 : m - m' + (s : ℤ) = ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hfac4 : (l : ℤ) - m - (s : ℤ) = (l : ℤ) - m' - ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hcos : 2 * (l : ℤ) + m' - m - 2 * (s : ℤ) =
      2 * (l : ℤ) + m - m' - 2 * ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hsin : m - m' + 2 * (s : ℤ) =
      m' - m + 2 * ((s + (m - m').toNat : ℕ) : ℤ) := by omega
  have hsignL : (m - m' + (s : ℤ)).natAbs = (m - m').toNat + s := by omega
  have hsignR : (m' - m + ((s + (m - m').toNat : ℕ) : ℤ)).natAbs = s := by
    rw [hargR]
    simp
  have hnabs : ((m - m').natAbs : ℤ) = m - m' := Int.natAbs_of_nonneg (by omega)
  have htoNat : ((m - m').toNat : ℤ) = m - m' := Int.toNat_of_nonneg (by omega)
  have hsign : (m - m').natAbs = (m - m').toNat := by exact_mod_cast hnabs.trans htoNat.symm
  unfold WDterm
  rw [hsignL, hsignR, hsign, hfac1, hfac3, hfac4, hcos, hsin]
  all_goals rw [hargR]
  all_goals rw [pow_add]
  all_goals ring

theorem WDterm_zero_transpose_prefix (l : ℕ) (m' m : ℤ) (β : ℝ) (s u : ℕ)
    (hu : (u : ℤ) = m - m') (hs : s < u) : WDterm l m' m β s = 0 := by
  have hneg : m' - m + (s : ℤ) < 0 := by omega
  unfold WDterm
  have hz : SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) = 0 :=
    SphereLib.Wigner.invFacZ_neg hneg
  rw [hz]
  simp

theorem WDterm_zero_transpose_tail (l : ℕ) (m' m : ℤ) (β : ℝ) (s u : ℕ)
    (hu : (u : ℤ) = m - m') (hm' : -(l : ℤ) ≤ m') (hm : m ≤ (l : ℤ))
    (hs : 2 * l + 1 - u ≤ s) : WDterm l m m' β s = 0 := by
  have huBound : u ≤ 2 * l := by omega
  have hsub : 2 * l + 1 - u + u = 2 * l + 1 := Nat.sub_add_cancel (by omega)
  have hsum : 2 * l + 1 ≤ s + u := by omega
  have hneg : (l : ℤ) - m - (s : ℤ) < 0 := by omega
  unfold WDterm
  have hz : SphereLib.Wigner.invFacZ ((l : ℤ) - m - (s : ℤ)) = 0 :=
    SphereLib.Wigner.invFacZ_neg hneg
  rw [hz]
  simp

theorem smallD_transpose_pos (l : ℕ) (m' m : ℤ) (β : ℝ)
    (hm : m' ≤ m) (hm'lo : -(l : ℤ) ≤ m') (hmhi : m ≤ (l : ℤ)) :
    SphereLib.Wigner.smallD l m m' β = (-1 : ℝ) ^ (m - m').natAbs * SphereLib.Wigner.smallD l m' m β := by
  let u : ℕ := (m - m').toNat
  let N : ℕ := 2 * l + 1
  let n : ℕ := N - u
  have hu : (u : ℤ) = m - m' := by
    dsimp [u]
    exact Int.toNat_of_nonneg (by omega)
  have huBound : u ≤ 2 * l := by omega
  have hsplit : n + u = N := by
    dsimp [n, N]
    exact Nat.sub_add_cancel (by omega)
  have hpre :
      Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
        SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') : ℚ) : ℝ)) =
      Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) := by
    apply congrArg Real.sqrt
    push_cast
    all_goals ring
  have htail : (∑ s ∈ Finset.range u, WDterm l m m' β (n + s)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hs' : 2 * l + 1 - u ≤ n + s := by
      dsimp [n, N]
      omega
    exact WDterm_zero_transpose_tail l m' m β (n + s) u hu hm'lo hmhi hs'
  have hprefix : (∑ s ∈ Finset.range u, WDterm l m' m β s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact WDterm_zero_transpose_prefix l m' m β s u hu (Finset.mem_range.mp hs)
  have hB :
      (∑ s ∈ Finset.range N, WDterm l m' m β s) =
        (∑ s ∈ Finset.range n, WDterm l m' m β (s + u)) := by
    calc
      (∑ s ∈ Finset.range N, WDterm l m' m β s) =
          (∑ s ∈ Finset.range (u + n), WDterm l m' m β s) := by rw [← hsplit, Nat.add_comm]
      _ = (∑ s ∈ Finset.range u, WDterm l m' m β s) +
          (∑ s ∈ Finset.range n, WDterm l m' m β (u + s)) := by rw [Finset.sum_range_add]
      _ = (∑ s ∈ Finset.range n, WDterm l m' m β (s + u)) := by
          rw [hprefix, zero_add]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Nat.add_comm]
  have hsum :
      (∑ s ∈ Finset.range N, WDterm l m m' β s) =
        (-1 : ℝ) ^ (m - m').natAbs * (∑ s ∈ Finset.range N, WDterm l m' m β s) := by
    calc
      (∑ s ∈ Finset.range N, WDterm l m m' β s) =
          (∑ s ∈ Finset.range (n + u), WDterm l m m' β s) := by rw [hsplit]
      _ = (∑ s ∈ Finset.range n, WDterm l m m' β s) +
          (∑ s ∈ Finset.range u, WDterm l m m' β (n + s)) := by rw [Finset.sum_range_add]
      _ = (∑ s ∈ Finset.range n, WDterm l m m' β s) := by rw [htail, add_zero]
      _ = (∑ s ∈ Finset.range n,
          (-1 : ℝ) ^ (m - m').natAbs * WDterm l m' m β (s + u)) := by
            apply Finset.sum_congr rfl
            intro s hs
            exact WDterm_swap_shift l m' m β s hm
      _ = (-1 : ℝ) ^ (m - m').natAbs *
          (∑ s ∈ Finset.range n, WDterm l m' m β (s + u)) := by rw [← Finset.mul_sum]
      _ = (-1 : ℝ) ^ (m - m').natAbs *
          (∑ s ∈ Finset.range N, WDterm l m' m β s) := by rw [hB]
  change Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
      SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') : ℚ) : ℝ)) *
      (∑ s ∈ Finset.range N, WDterm l m m' β s) =
    (-1 : ℝ) ^ (m - m').natAbs *
      (Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) *
        (∑ s ∈ Finset.range N, WDterm l m' m β s))
  rw [hpre, hsum]
  all_goals ring

theorem smallD_zero_of_bad_index (l : ℕ) (m' m : ℤ) (β : ℝ)
    (hbad : m' < -(l : ℤ) ∨ (l : ℤ) < m' ∨ m < -(l : ℤ) ∨ (l : ℤ) < m) :
    SphereLib.Wigner.smallD l m' m β = 0 := by
  unfold SphereLib.Wigner.smallD
  rcases hbad with h | h | h | h
  · have hz : SphereLib.Wigner.facZ ((l : ℤ) + m') = 0 := by
      rw [SphereLib.Wigner.facZ]
      simp [show (l : ℤ) + m' < 0 by omega]
    simp [hz]
  · have hz : SphereLib.Wigner.facZ ((l : ℤ) - m') = 0 := by
      rw [SphereLib.Wigner.facZ]
      simp [show (l : ℤ) - m' < 0 by omega]
    simp [hz]
  · have hz : SphereLib.Wigner.facZ ((l : ℤ) + m) = 0 := by
      rw [SphereLib.Wigner.facZ]
      simp [show (l : ℤ) + m < 0 by omega]
    simp [hz]
  · have hz : SphereLib.Wigner.facZ ((l : ℤ) - m) = 0 := by
      rw [SphereLib.Wigner.facZ]
      simp [show (l : ℤ) - m < 0 by omega]
    simp [hz]

theorem main : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ),
    SphereLib.Wigner.smallD l m m' β = (-1 : ℝ) ^ (m - m').natAbs * SphereLib.Wigner.smallD l m' m β := by
  intro l m' m β
  by_cases hvalid : -(l : ℤ) ≤ m' ∧ m' ≤ (l : ℤ) ∧ -(l : ℤ) ≤ m ∧ m ≤ (l : ℤ)
  · rcases hvalid with ⟨hm'lo, hm'hi, hmlo, hmhi⟩
    by_cases horder : m' ≤ m
    · exact smallD_transpose_pos l m' m β horder hm'lo hmhi
    · have hpos := smallD_transpose_pos l m m' β (by omega) hmlo hm'hi
      have hsign : (m' - m).natAbs = (m - m').natAbs := by
        have hneg : m' - m = -(m - m') := by omega
        rw [hneg, Int.natAbs_neg]
      let q : ℝ := (-1 : ℝ) ^ (m - m').natAbs
      have hq : q * q = 1 := by
        dsimp [q]
        rw [← pow_add]
        have heven : (m - m').natAbs + (m - m').natAbs = 2 * (m - m').natAbs := by omega
        rw [heven, pow_mul]
        norm_num
      have hpos' : SphereLib.Wigner.smallD l m' m β = q * SphereLib.Wigner.smallD l m m' β := by
        rw [hsign] at hpos
        simpa [q] using hpos
      change SphereLib.Wigner.smallD l m m' β = q * SphereLib.Wigner.smallD l m' m β
      calc
        SphereLib.Wigner.smallD l m m' β = (q * q) * SphereLib.Wigner.smallD l m m' β := by rw [hq]; simp
        _ = q * (q * SphereLib.Wigner.smallD l m m' β) := by ring
        _ = q * SphereLib.Wigner.smallD l m' m β := by rw [hpos']
  · have hleft : SphereLib.Wigner.smallD l m m' β = 0 :=
      smallD_zero_of_bad_index l m m' β (by omega)
    have hright : SphereLib.Wigner.smallD l m' m β = 0 :=
      smallD_zero_of_bad_index l m' m β (by omega)
    simp [hleft, hright]

end SphereLib.Wigner.Internal.Swap

namespace SphereLib.Wigner.Internal.Neg

theorem wdSignMul (x y : ℤ) : (-1 : ℝ) ^ x.natAbs * (-1 : ℝ) ^ y.natAbs = (-1 : ℝ) ^ (x + y).natAbs := by
  have hmod : ((x.natAbs + y.natAbs : ℕ) : ℤ) ≡ x + y [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    change ((x.natAbs + y.natAbs : ℕ) : ZMod 2) = ((x + y : ℤ) : ZMod 2)
    rw [Nat.cast_add, ZMod.natAbs_mod_two, ZMod.natAbs_mod_two]
    exact (map_add (Int.castRingHom (ZMod 2)) x y).symm
  calc
    (-1 : ℝ) ^ x.natAbs * (-1 : ℝ) ^ y.natAbs = (-1 : ℝ) ^ (x.natAbs + y.natAbs) := by rw [← pow_add]
    _ = (-1 : ℝ) ^ (((x.natAbs + y.natAbs : ℕ) : ℤ).natAbs) := by simp only [Int.natAbs_natCast]
    _ = (-1 : ℝ) ^ (x + y).natAbs := SphereLib.Wigner.sign_natAbs_modEq _ _ hmod

lemma wdSignNegShift (d s : ℤ) :
    (-1 : ℝ) ^ s.natAbs = (-1 : ℝ) ^ d.natAbs * (-1 : ℝ) ^ (d + s).natAbs := by
  rw [wdSignMul]
  have hmod : 2 * d + s ≡ s [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-d, ?_⟩
    ring
  have hs := SphereLib.Wigner.sign_natAbs_modEq (2 * d + s) s hmod
  rw [show d + (d + s) = 2 * d + s by ring]
  exact hs.symm

noncomputable def wdTerm (l : ℕ) (m' m s : ℤ) (β : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + s).natAbs *
    ((SphereLib.Wigner.invFacZ (l + m - s) * SphereLib.Wigner.invFacZ s *
      SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ (l - m' - s) : ℚ) : ℝ) *
    Real.cos (β / 2) ^ (2 * (l : ℤ) + m - m' - 2 * s).toNat *
    Real.sin (β / 2) ^ (m' - m + 2 * s).toNat

lemma wdTerm_neg_shift (l : ℕ) (m' m s : ℤ) (β : ℝ) :
    wdTerm l (-m') (-m) (s + (m' - m)) β =
      (-1 : ℝ) ^ (m' - m).natAbs * wdTerm l m' m s β := by
  unfold wdTerm
  have hsign : (-1 : ℝ) ^ s.natAbs = (-1 : ℝ) ^ (m' - m).natAbs * (-1 : ℝ) ^ (m' - m + s).natAbs :=
    wdSignNegShift (m' - m) s
  rw [show -m' - -m + (s + (m' - m)) = s by ring]
  rw [show l + -m - (s + (m' - m)) = l - m' - s by ring]
  rw [show s + (m' - m) = m' - m + s by ring]
  rw [show l - -m' - (m' - m + s) = l + m - s by ring]
  rw [show 2 * (l : ℤ) + -m - -m' - 2 * (m' - m + s) = 2 * (l : ℤ) + m - m' - 2 * s by ring]
  rw [show -m' - -m + 2 * (m' - m + s) = m' - m + 2 * s by ring]
  rw [hsign]
  ring

def wdValid (l : ℕ) (m' m s : ℤ) : Prop :=
  0 ≤ (l : ℤ) + m - s ∧ 0 ≤ s ∧ 0 ≤ m' - m + s ∧ 0 ≤ (l : ℤ) - m' - s

lemma wdValid_shift (l : ℕ) (m' m s : ℤ) :
    wdValid l (-m') (-m) (s + (m' - m)) ↔ wdValid l m' m s := by
  simp only [wdValid]
  constructor <;> intro h <;> omega

lemma wdValid_reflect (l : ℕ) (m' m s : ℤ) :
    wdValid l (-m') (-m) s ↔ wdValid l m' m (s - (m' - m)) := by
  simp only [wdValid]
  constructor <;> intro h <;> omega

lemma wdShift_bound (l : ℕ) (m' m s : ℤ) (h : wdValid l m' m s) :
    0 ≤ s + (m' - m) ∧ s + (m' - m) ≤ 2 * (l : ℤ) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  constructor <;> omega

lemma wdShift_bound_neg (l : ℕ) (m' m s : ℤ) (h : wdValid l (-m') (-m) s) :
    0 ≤ s - (m' - m) ∧ s - (m' - m) ≤ 2 * (l : ℤ) := by
  have hh := (wdValid_reflect l m' m s).mp h
  rcases hh with ⟨h₁, h₂, h₃, h₄⟩
  constructor <;> omega

lemma wdTerm_zero_of_not_valid (l : ℕ) (m' m s : ℤ) (β : ℝ)
    (h : ¬ wdValid l m' m s) : wdTerm l m' m s β = 0 := by
  simp only [wdValid, not_and_or, not_le] at h
  rcases h with h | h | h | h
  · unfold wdTerm
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · unfold wdTerm
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · unfold wdTerm
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp
  · unfold wdTerm
    rw [SphereLib.Wigner.invFacZ_neg h]
    simp

noncomputable def wdSupport (l : ℕ) (m' m : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * l + 1)).filter (fun s : ℕ => wdValid l m' m (s : ℤ))

noncomputable def wdShiftNat (d : ℤ) (s : ℕ) : ℕ := ((s : ℤ) + d).toNat
noncomputable def wdUnshiftNat (d : ℤ) (s : ℕ) : ℕ := ((s : ℤ) - d).toNat

lemma wdSum_filter (l : ℕ) (m' m : ℤ) (β : ℝ) :
    (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' m (s : ℤ) β) =
      ∑ s ∈ wdSupport l m' m, wdTerm l m' m (s : ℤ) β := by
  classical
  symm
  unfold wdSupport
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hnot
  apply wdTerm_zero_of_not_valid
  intro hv
  exact hnot (Finset.mem_filter.mpr ⟨hs, hv⟩)

lemma wdShift_mem (l : ℕ) (m' m : ℤ) (s : ℕ) (hs : s ∈ wdSupport l m' m) :
    wdShiftNat (m' - m) s ∈ wdSupport l (-m') (-m) := by
  classical
  have hmem : s ∈ (Finset.range (2 * l + 1)).filter (fun k : ℕ => wdValid l m' m (k : ℤ)) := by
    simpa [wdSupport] using hs
  rcases Finset.mem_filter.mp hmem with ⟨hsr, hv⟩
  have hb := wdShift_bound l m' m (s : ℤ) hv
  have hidx : ((wdShiftNat (m' - m) s : ℕ) : ℤ) = (s : ℤ) + (m' - m) := by
    exact Int.toNat_of_nonneg hb.1
  have hltz : ((wdShiftNat (m' - m) s : ℕ) : ℤ) < 2 * (l : ℤ) + 1 := by
    rw [hidx]
    omega
  have hlt : wdShiftNat (m' - m) s < 2 * l + 1 := by exact_mod_cast hltz
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
  rw [hidx]
  exact (wdValid_shift l m' m (s : ℤ)).2 hv

lemma wdUnshift_mem (l : ℕ) (m' m : ℤ) (t : ℕ) (ht : t ∈ wdSupport l (-m') (-m)) :
    wdUnshiftNat (m' - m) t ∈ wdSupport l m' m := by
  classical
  have hmem : t ∈ (Finset.range (2 * l + 1)).filter (fun k : ℕ => wdValid l (-m') (-m) (k : ℤ)) := by
    simpa [wdSupport] using ht
  rcases Finset.mem_filter.mp hmem with ⟨htr, hv⟩
  have hb := wdShift_bound_neg l m' m (t : ℤ) hv
  have hidx : ((wdUnshiftNat (m' - m) t : ℕ) : ℤ) = (t : ℤ) - (m' - m) := by
    exact Int.toNat_of_nonneg hb.1
  have hltz : ((wdUnshiftNat (m' - m) t : ℕ) : ℤ) < 2 * (l : ℤ) + 1 := by
    rw [hidx]
    omega
  have hlt : wdUnshiftNat (m' - m) t < 2 * l + 1 := by exact_mod_cast hltz
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
  rw [hidx]
  exact (wdValid_reflect l m' m (t : ℤ)).mp hv

lemma wdUnshift_shift (l : ℕ) (m' m : ℤ) (s : ℕ) (hs : s ∈ wdSupport l m' m) :
    wdUnshiftNat (m' - m) (wdShiftNat (m' - m) s) = s := by
  have hb := wdShift_bound l m' m (s : ℤ) (by
    classical
    have hmem : s ∈ (Finset.range (2 * l + 1)).filter (fun k : ℕ => wdValid l m' m (k : ℤ)) := by
      simpa [wdSupport] using hs
    exact (Finset.mem_filter.mp hmem).2)
  unfold wdUnshiftNat wdShiftNat
  rw [Int.toNat_of_nonneg hb.1]
  rw [show (s : ℤ) + (m' - m) - (m' - m) = (s : ℤ) by ring]
  simp

lemma wdShift_unshift (l : ℕ) (m' m : ℤ) (t : ℕ) (ht : t ∈ wdSupport l (-m') (-m)) :
    wdShiftNat (m' - m) (wdUnshiftNat (m' - m) t) = t := by
  have hb := wdShift_bound_neg l m' m (t : ℤ) (by
    classical
    have hmem : t ∈ (Finset.range (2 * l + 1)).filter (fun k : ℕ => wdValid l (-m') (-m) (k : ℤ)) := by
      simpa [wdSupport] using ht
    exact (Finset.mem_filter.mp hmem).2)
  unfold wdShiftNat wdUnshiftNat
  rw [Int.toNat_of_nonneg hb.1]
  rw [show (t : ℤ) - (m' - m) + (m' - m) = (t : ℤ) by ring]
  simp

lemma wdSum_bij (l : ℕ) (m' m : ℤ) (β : ℝ) :
    (∑ t ∈ wdSupport l (-m') (-m), wdTerm l (-m') (-m) (t : ℤ) β) =
      ∑ s ∈ wdSupport l m' m, (-1 : ℝ) ^ (m' - m).natAbs * wdTerm l m' m (s : ℤ) β := by
  classical
  apply Finset.sum_bij'
    (fun t _ => wdUnshiftNat (m' - m) t)
    (fun s _ => wdShiftNat (m' - m) s)
  · intro t ht
    exact wdUnshift_mem l m' m t ht
  · intro s hs
    exact wdShift_mem l m' m s hs
  · intro t ht
    exact wdShift_unshift l m' m t ht
  · intro s hs
    exact wdUnshift_shift l m' m s hs
  · intro t ht
    have hmem : t ∈ (Finset.range (2 * l + 1)).filter (fun k : ℕ => wdValid l (-m') (-m) (k : ℤ)) := by
      simpa [wdSupport] using ht
    have hv := (Finset.mem_filter.mp hmem).2
    have hb := wdShift_bound_neg l m' m (t : ℤ) hv
    have hidx : ((wdUnshiftNat (m' - m) t : ℕ) : ℤ) = (t : ℤ) - (m' - m) := by
      exact Int.toNat_of_nonneg hb.1
    calc
      wdTerm l (-m') (-m) (t : ℤ) β =
          wdTerm l (-m') (-m) ((t : ℤ) - (m' - m) + (m' - m)) β := by congr 1 <;> ring
      _ = (-1 : ℝ) ^ (m' - m).natAbs * wdTerm l m' m ((t : ℤ) - (m' - m)) β :=
        wdTerm_neg_shift l m' m ((t : ℤ) - (m' - m)) β
      _ = (-1 : ℝ) ^ (m' - m).natAbs * wdTerm l m' m ((wdUnshiftNat (m' - m) t : ℕ) : ℤ) β := by rw [hidx]

lemma wdSum_reflect (l : ℕ) (m' m : ℤ) (β : ℝ) :
    (∑ t ∈ Finset.range (2 * l + 1), wdTerm l (-m') (-m) (t : ℤ) β) =
      (-1 : ℝ) ^ (m' - m).natAbs *
        (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' m (s : ℤ) β) := by
  rw [wdSum_filter, wdSum_bij, ← Finset.mul_sum, ← wdSum_filter]

theorem main (l : ℕ) (m' m : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD l (-m') (-m) β =
      (-1 : ℝ) ^ (m' - m).natAbs * SphereLib.Wigner.smallD l m' m β := by
  unfold SphereLib.Wigner.smallD
  change
    Real.sqrt ((SphereLib.Wigner.facZ ((l : ℤ) + -m') * SphereLib.Wigner.facZ ((l : ℤ) - -m') *
      SphereLib.Wigner.facZ ((l : ℤ) + -m) * SphereLib.Wigner.facZ ((l : ℤ) - -m) : ℚ) : ℝ) *
      (∑ s ∈ Finset.range (2 * l + 1), wdTerm l (-m') (-m) (s : ℤ) β) =
    (-1 : ℝ) ^ (m' - m).natAbs *
      (Real.sqrt ((SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ) *
        (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' m (s : ℤ) β))
  rw [wdSum_reflect]
  have hpref :
      Real.sqrt ((SphereLib.Wigner.facZ ((l : ℤ) + -m') * SphereLib.Wigner.facZ ((l : ℤ) - -m') *
        SphereLib.Wigner.facZ ((l : ℤ) + -m) * SphereLib.Wigner.facZ ((l : ℤ) - -m) : ℚ) : ℝ) =
      Real.sqrt ((SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ) := by
    congr 1
    simp only [add_neg, sub_neg_eq_add]
    ring
  rw [hpref]
  ring

end SphereLib.Wigner.Internal.Neg

namespace SphereLib.Wigner.Internal.NegAngle

noncomputable def WDterm (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + s).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - s) * SphereLib.Wigner.invFacZ s *
      SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - s) : ℚ) : ℝ) *
    Real.cos (β / 2) ^ (2 * (l : ℤ) + m - m' - 2 * s).toNat *
    Real.sin (β / 2) ^ (m' - m + 2 * s).toNat

theorem WDterm_neg_shift (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℕ) (hm : m' ≤ m) :
    WDterm l m' m (-β) (s + (m - m').toNat) = WDterm l m m' β s := by
  let u : ℕ := (m - m').toNat
  have hu : (u : ℤ) = m - m' := by
    dsimp [u]
    exact Int.toNat_of_nonneg (by omega)
  have hk : ((s + u : ℕ) : ℤ) = (s : ℤ) + (m - m') := by
    rw [Nat.cast_add, hu]
  have hargL : m' - m + ((s + u : ℕ) : ℤ) = (s : ℤ) := by
    rw [hk]
    ring
  have hsignL : (m' - m + ((s + u : ℕ) : ℤ)).natAbs = s := by
    rw [hargL]
    simp
  have hargR : m - m' + (s : ℤ) = ((u + s : ℕ) : ℤ) := by
    rw [← hu, Nat.cast_add]
  have hsignR : (m - m' + (s : ℤ)).natAbs = u + s := by
    rw [hargR]
    exact_mod_cast (Int.natAbs_of_nonneg (show 0 ≤ ((u + s : ℕ) : ℤ) by positivity))
  have hfac1 : (l : ℤ) + m - ((s + u : ℕ) : ℤ) = (l : ℤ) + m' - s := by
    rw [hk]
    ring
  have hfac2 : ((s + u : ℕ) : ℤ) = m - m' + (s : ℤ) := by
    rw [hk]
    ring
  have hfac3 : m' - m + ((s + u : ℕ) : ℤ) = (s : ℤ) := hargL
  have hfac4 : (l : ℤ) - m' - ((s + u : ℕ) : ℤ) = (l : ℤ) - m - s := by
    rw [hk]
    ring
  have hcos : 2 * (l : ℤ) + m - m' - 2 * ((s + u : ℕ) : ℤ) =
      2 * (l : ℤ) + m' - m - 2 * (s : ℤ) := by
    rw [hk]
    ring
  have hsin : m' - m + 2 * ((s + u : ℕ) : ℤ) = m - m' + 2 * (s : ℤ) := by
    rw [hk]
    ring
  have hsinArg : m - m' + 2 * (s : ℤ) = ((u + 2 * s : ℕ) : ℤ) := by
    rw [← hu, Nat.cast_add]
    push_cast
    ring
  have hsinNatR : (m - m' + 2 * (s : ℤ)).toNat = u + 2 * s := by
    rw [hsinArg]
    exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ ((u + 2 * s : ℕ) : ℤ) by positivity))
  have hsinNat : (m' - m + 2 * ((s + u : ℕ) : ℤ)).toNat = u + 2 * s := by
    rw [hsin, hsinNatR]
  have hsgn2 : (-1 : ℝ) ^ (s * 3) = (-1 : ℝ) ^ s := by
    rw [show s * 3 = 3 * s by omega, pow_mul]
    norm_num
  have hangle : (-β) / 2 = -(β / 2) := by ring
  unfold WDterm
  rw [hangle, Real.cos_neg, Real.sin_neg]
  rw [hsignL, hsignR, hfac1, hfac3, hfac4, hcos, hsinNat, hsinNatR, neg_pow]
  rw [hfac2]
  ring_nf
  rw [hsgn2]
  all_goals ring

theorem WDterm_zero_prefix (l : ℕ) (m' m : ℤ) (β : ℝ) (s u : ℕ)
    (hu : (u : ℤ) = m - m') (hs : s < u) : WDterm l m' m β s = 0 := by
  unfold WDterm
  rw [SphereLib.Wigner.invFacZ_neg (z := m' - m + (s : ℤ)) (by omega)]
  all_goals simp

theorem WDterm_zero_tail (l : ℕ) (m' m : ℤ) (β : ℝ) (s u : ℕ)
    (hu : (u : ℤ) = m - m') (hm'lo : -(l : ℤ) ≤ m') (hs : 2 * l + 1 - u ≤ s) :
    WDterm l m m' β s = 0 := by
  unfold WDterm
  rw [SphereLib.Wigner.invFacZ_neg (z := (l : ℤ) - m - (s : ℤ)) (by omega)]
  all_goals simp

theorem WDsum_neg_bounded (l : ℕ) (m' m : ℤ) (β : ℝ)
    (hm'lo : -(l : ℤ) ≤ m') (hm'hi : m' ≤ (l : ℤ))
    (hmlo : -(l : ℤ) ≤ m) (hmhi : m ≤ (l : ℤ)) :
    (∑ s ∈ Finset.range (2 * l + 1), WDterm l m' m (-β) s) =
      ∑ s ∈ Finset.range (2 * l + 1), WDterm l m m' β s := by
  let N : ℕ := 2 * l + 1
  by_cases hmle : m' ≤ m
  · let u : ℕ := (m - m').toNat
    have hu : (u : ℤ) = m - m' := by
      dsimp [u]
      exact Int.toNat_of_nonneg (by omega)
    have huN : u ≤ N := by dsimp [u, N]; omega
    have hsrcPref : (∑ s ∈ Finset.range u, WDterm l m' m (-β) s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      exact WDterm_zero_prefix l m' m (-β) s u hu (Finset.mem_range.mp hs)
    have hsrcDecomp : (∑ s ∈ Finset.range u, WDterm l m' m (-β) s) +
        (∑ s ∈ Finset.Ico u N, WDterm l m' m (-β) s) =
          ∑ s ∈ Finset.range N, WDterm l m' m (-β) s :=
      Finset.sum_range_add_sum_Ico _ huN
    have hsrcRange : (∑ s ∈ Finset.range N, WDterm l m' m (-β) s) =
        ∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) (u + s) := by
      calc
        _ = (∑ s ∈ Finset.range u, WDterm l m' m (-β) s) +
              ∑ s ∈ Finset.Ico u N, WDterm l m' m (-β) s := hsrcDecomp.symm
        _ = _ := by rw [hsrcPref, zero_add, Finset.sum_Ico_eq_sum_range]
    have htgtTail : (∑ s ∈ Finset.Ico (N - u) N, WDterm l m m' β s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hs' := Finset.mem_Ico.mp hs
      exact WDterm_zero_tail l m' m β s u hu hm'lo (by dsimp [N] at hs'; omega)
    have htgtDecomp : (∑ s ∈ Finset.range (N - u), WDterm l m m' β s) +
        (∑ s ∈ Finset.Ico (N - u) N, WDterm l m m' β s) =
          ∑ s ∈ Finset.range N, WDterm l m m' β s :=
      Finset.sum_range_add_sum_Ico _ (by omega)
    have htgtRange : (∑ s ∈ Finset.range N, WDterm l m m' β s) =
        ∑ s ∈ Finset.range (N - u), WDterm l m m' β s := by
      calc
        _ = (∑ s ∈ Finset.range (N - u), WDterm l m m' β s) +
              ∑ s ∈ Finset.Ico (N - u) N, WDterm l m m' β s := htgtDecomp.symm
        _ = _ := by rw [htgtTail, add_zero]
    calc
      (∑ s ∈ Finset.range (2 * l + 1), WDterm l m' m (-β) s) =
          ∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) (u + s) := by simpa [N] using hsrcRange
      _ = ∑ s ∈ Finset.range (N - u), WDterm l m m' β s := by
        apply Finset.sum_congr rfl
        intro s hs
        simpa [u, Nat.add_comm] using WDterm_neg_shift l m' m β s hmle
      _ = ∑ s ∈ Finset.range (2 * l + 1), WDterm l m m' β s := by
        simpa [N] using htgtRange.symm
  · have hmle' : m ≤ m' := by omega
    let u : ℕ := (m' - m).toNat
    have hu : (u : ℤ) = m' - m := by
      dsimp [u]
      exact Int.toNat_of_nonneg (by omega)
    have huN : u ≤ N := by dsimp [u, N]; omega
    have hsrcTail : (∑ s ∈ Finset.Ico (N - u) N, WDterm l m' m (-β) s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hs' := Finset.mem_Ico.mp hs
      exact WDterm_zero_tail l m m' (-β) s u hu hmlo (by dsimp [N] at hs'; omega)
    have hsrcDecomp : (∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) s) +
        (∑ s ∈ Finset.Ico (N - u) N, WDterm l m' m (-β) s) =
          ∑ s ∈ Finset.range N, WDterm l m' m (-β) s :=
      Finset.sum_range_add_sum_Ico _ (by omega)
    have hsrcRange : (∑ s ∈ Finset.range N, WDterm l m' m (-β) s) =
        ∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) s := by
      calc
        _ = (∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) s) +
              ∑ s ∈ Finset.Ico (N - u) N, WDterm l m' m (-β) s := hsrcDecomp.symm
        _ = _ := by rw [hsrcTail, add_zero]
    have htgtPref : (∑ s ∈ Finset.range u, WDterm l m m' β s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      exact WDterm_zero_prefix l m m' β s u hu (Finset.mem_range.mp hs)
    have htgtDecomp : (∑ s ∈ Finset.range u, WDterm l m m' β s) +
        (∑ s ∈ Finset.Ico u N, WDterm l m m' β s) =
          ∑ s ∈ Finset.range N, WDterm l m m' β s :=
      Finset.sum_range_add_sum_Ico _ huN
    have htgtRange : (∑ s ∈ Finset.range N, WDterm l m m' β s) =
        ∑ s ∈ Finset.range (N - u), WDterm l m m' β (u + s) := by
      calc
        _ = (∑ s ∈ Finset.range u, WDterm l m m' β s) +
              ∑ s ∈ Finset.Ico u N, WDterm l m m' β s := htgtDecomp.symm
        _ = _ := by rw [htgtPref, zero_add, Finset.sum_Ico_eq_sum_range]
    calc
      (∑ s ∈ Finset.range (2 * l + 1), WDterm l m' m (-β) s) =
          ∑ s ∈ Finset.range (N - u), WDterm l m' m (-β) s := by simpa [N] using hsrcRange
      _ = ∑ s ∈ Finset.range (N - u), WDterm l m m' β (u + s) := by
        apply Finset.sum_congr rfl
        intro s hs
        simpa [u, Nat.add_comm] using (WDterm_neg_shift l m m' (-β) s hmle').symm
      _ = ∑ s ∈ Finset.range (2 * l + 1), WDterm l m m' β s := by
        simpa [N] using htgtRange.symm

theorem WDfacZ_zero_neg (z : ℤ) (hz : z < 0) : SphereLib.Wigner.facZ z = 0 := by
  simp [SphereLib.Wigner.facZ, hz]

theorem WDsmallD_zero_of_outside (l : ℕ) (m' m : ℤ) (β : ℝ)
    (hout : m' < -(l : ℤ) ∨ (l : ℤ) < m' ∨ m < -(l : ℤ) ∨ (l : ℤ) < m) :
    SphereLib.Wigner.smallD l m' m β = 0 := by
  unfold SphereLib.Wigner.smallD
  rcases hout with h | h | h | h
  · rw [WDfacZ_zero_neg (z := (l : ℤ) + m') (by omega)]
    simp
  · rw [WDfacZ_zero_neg (z := (l : ℤ) - m') (by omega)]
    simp
  · rw [WDfacZ_zero_neg (z := (l : ℤ) + m) (by omega)]
    simp
  · rw [WDfacZ_zero_neg (z := (l : ℤ) - m) (by omega)]
    simp

theorem main (l : ℕ) (m' m : ℤ) (β : ℝ) :
    SphereLib.Wigner.smallD l m' m (-β) = SphereLib.Wigner.smallD l m m' β := by
  by_cases hout : m' < -(l : ℤ) ∨ (l : ℤ) < m' ∨ m < -(l : ℤ) ∨ (l : ℤ) < m
  · rcases hout with h | h | h | h
    · have hout' : m < -(l : ℤ) ∨ (l : ℤ) < m ∨ m' < -(l : ℤ) ∨ (l : ℤ) < m' :=
        Or.inr (Or.inr (Or.inl h))
      rw [WDsmallD_zero_of_outside l m' m (-β) (Or.inl h),
        WDsmallD_zero_of_outside l m m' β hout']
    · have hout' : m < -(l : ℤ) ∨ (l : ℤ) < m ∨ m' < -(l : ℤ) ∨ (l : ℤ) < m' :=
        Or.inr (Or.inr (Or.inr h))
      rw [WDsmallD_zero_of_outside l m' m (-β) (Or.inr (Or.inl h)),
        WDsmallD_zero_of_outside l m m' β hout']
    · have hout' : m < -(l : ℤ) ∨ (l : ℤ) < m ∨ m' < -(l : ℤ) ∨ (l : ℤ) < m' :=
        Or.inl h
      rw [WDsmallD_zero_of_outside l m' m (-β) (Or.inr (Or.inr (Or.inl h))),
        WDsmallD_zero_of_outside l m m' β hout']
    · have hout' : m < -(l : ℤ) ∨ (l : ℤ) < m ∨ m' < -(l : ℤ) ∨ (l : ℤ) < m' :=
        Or.inr (Or.inl h)
      rw [WDsmallD_zero_of_outside l m' m (-β) (Or.inr (Or.inr (Or.inr h))),
        WDsmallD_zero_of_outside l m m' β hout']
  · have hm'lo : -(l : ℤ) ≤ m' := by omega
    have hm'hi : m' ≤ (l : ℤ) := by omega
    have hmlo : -(l : ℤ) ≤ m := by omega
    have hmhi : m ≤ (l : ℤ) := by omega
    have hpref :
        SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
          SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) =
        SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
          SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') := by ring
    unfold SphereLib.Wigner.smallD
    rw [hpref]
    change Real.sqrt
        ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
          SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') : ℚ) : ℝ) *
        (∑ s ∈ Finset.range (2 * l + 1), WDterm l m' m (-β) s) =
      Real.sqrt
        ((SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) *
          SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') : ℚ) : ℝ) *
        (∑ s ∈ Finset.range (2 * l + 1), WDterm l m m' β s)
    rw [WDsum_neg_bounded l m' m β hm'lo hm'hi hmlo hmhi]

end SphereLib.Wigner.Internal.NegAngle

namespace SphereLib.Wigner.Internal.PiSub

noncomputable def wdTerm (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m' - m + s).natAbs *
    ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - s) * SphereLib.Wigner.invFacZ s *
      SphereLib.Wigner.invFacZ (m' - m + s) * SphereLib.Wigner.invFacZ ((l : ℤ) - m' - s) : ℚ) : ℝ) *
    Real.cos (β / 2) ^ (2 * (l : ℤ) + m - m' - 2 * s).toNat *
    Real.sin (β / 2) ^ (m' - m + 2 * s).toNat

lemma wd_sign_mul (a b : ℤ) :
    (-1 : ℝ) ^ a.natAbs * (-1 : ℝ) ^ b.natAbs = (-1 : ℝ) ^ (a + b).natAbs := by
  have ha : (a.natAbs : ℤ) = |a| := by simp
  have hb : (b.natAbs : ℤ) = |b| := by simp
  have habs : (a.natAbs : ℤ) + b.natAbs ≡ (a + b).natAbs [ZMOD 2] := by
    rw [ha, hb]
    have h₁ : |a| + |b| ≡ a + b [ZMOD 2] := Int.abs_modEq_two.add Int.abs_modEq_two
    have h₂ : a + b ≡ |a + b| [ZMOD 2] := Int.abs_modEq_two.symm
    rw [show ((a + b).natAbs : ℤ) = |a + b| by simp]
    exact h₁.trans h₂
  have hmodz := habs.eq
  have hmod : (a.natAbs + b.natAbs) % 2 = (a + b).natAbs % 2 := by exact_mod_cast hmodz
  have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [← pow_add]
  rw [pow_eq_pow_mod (m := a.natAbs + b.natAbs) (n := 2) hsq,
      pow_eq_pow_mod (m := (a + b).natAbs) (n := 2) hsq, hmod]

lemma wdTerm_reflect (l : ℕ) (m' m : ℤ) (β : ℝ) (N s : ℕ)
    (hN : (N : ℤ) = (l : ℤ) - m') (hs : s ≤ N) :
    wdTerm l m' m (Real.pi - β) (s : ℤ) =
      (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
        wdTerm l m' (-m) β ((N - s : ℕ) : ℤ) := by
  have ht : ((N - s : ℕ) : ℤ) = (l : ℤ) - m' - (s : ℤ) := by
    rw [Nat.cast_sub hs, hN]
  have hangle : (Real.pi - β) / 2 = Real.pi / 2 - β / 2 := by ring
  have hc : Real.cos ((Real.pi - β) / 2) = Real.sin (β / 2) := by
    calc
      Real.cos ((Real.pi - β) / 2) = Real.cos (Real.pi / 2 - β / 2) := by rw [hangle]
      _ = Real.sin (β / 2) := Real.cos_pi_div_two_sub _
  have hsine : Real.sin ((Real.pi - β) / 2) = Real.cos (β / 2) := by
    calc
      Real.sin ((Real.pi - β) / 2) = Real.sin (Real.pi / 2 - β / 2) := by rw [hangle]
      _ = Real.cos (β / 2) := Real.sin_pi_div_two_sub _
  have hA : (m' - m + (s : ℤ)) + ((l : ℤ) + m - (s : ℤ)) = (l : ℤ) + m' := by ring
  have hsign : (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
        (-1 : ℝ) ^ ((l : ℤ) + m - (s : ℤ)).natAbs =
        (-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs := by
    calc
      (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
          (-1 : ℝ) ^ ((l : ℤ) + m - (s : ℤ)).natAbs =
          (-1 : ℝ) ^ (((l : ℤ) + m') + ((l : ℤ) + m - (s : ℤ))).natAbs := by
            exact wd_sign_mul _ _
      _ = (-1 : ℝ) ^ (m' - m + (s : ℤ)).natAbs := by
        apply SphereLib.Wigner.sign_natAbs_modEq _ _ ?_
        rw [Int.modEq_iff_dvd]
        refine ⟨-((l : ℤ) + m - (s : ℤ)), ?_⟩
        linear_combination hA
  have hfac1 : (l : ℤ) + (-m) - ((l : ℤ) - m' - (s : ℤ)) = m' - m + (s : ℤ) := by ring
  have hfac2 : m' - (-m) + ((l : ℤ) - m' - (s : ℤ)) = (l : ℤ) + m - (s : ℤ) := by ring
  have hfac3 : (l : ℤ) - m' - ((l : ℤ) - m' - (s : ℤ)) = (s : ℤ) := by ring
  have hcos : (2 * (l : ℤ) + (-m) - m' - 2 * ((l : ℤ) - m' - (s : ℤ))) = m' - m + 2 * (s : ℤ) := by ring
  have hsin : (m' - (-m) + 2 * ((l : ℤ) - m' - (s : ℤ))) =
      2 * (l : ℤ) + m - m' - 2 * (s : ℤ) := by ring
  have hdenq :
      SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
        SphereLib.Wigner.invFacZ (s : ℤ) *
        SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) =
      SphereLib.Wigner.invFacZ ((l : ℤ) + (-m) - ((l : ℤ) - m' - (s : ℤ))) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) *
        SphereLib.Wigner.invFacZ (m' - (-m) + ((l : ℤ) - m' - (s : ℤ))) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - ((l : ℤ) - m' - (s : ℤ))) := by
    rw [hfac1, hfac3, hfac2]
    ac_rfl
  unfold wdTerm
  rw [hc, hsine, ht]
  rw [hcos, hsin]
  have hdenR :
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + m - (s : ℤ)) *
        SphereLib.Wigner.invFacZ (s : ℤ) *
        SphereLib.Wigner.invFacZ (m' - m + (s : ℤ)) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) : ℚ) : ℝ) =
      ((SphereLib.Wigner.invFacZ ((l : ℤ) + (-m) - ((l : ℤ) - m' - (s : ℤ))) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - (s : ℤ)) *
        SphereLib.Wigner.invFacZ (m' - (-m) + ((l : ℤ) - m' - (s : ℤ))) *
        SphereLib.Wigner.invFacZ ((l : ℤ) - m' - ((l : ℤ) - m' - (s : ℤ))) : ℚ) : ℝ) := by
    exact_mod_cast hdenq
  rw [hdenR]
  simp only [hfac2]
  rw [← hsign]
  ac_rfl

lemma wdTerm_zero_after (l : ℕ) (m' m : ℤ) (β : ℝ) (s : ℕ)
    (hs : (l : ℤ) - m' - (s : ℤ) < 0) : wdTerm l m' m β (s : ℤ) = 0 := by
  unfold wdTerm
  rw [SphereLib.Wigner.invFacZ_neg hs]
  simp

theorem main : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ),
    SphereLib.Wigner.smallD l m' m (Real.pi - β) =
      (-1 : ℝ) ^ ((l : ℤ) + m').natAbs * SphereLib.Wigner.smallD l m' (-m) β := by
  intro l m' m β
  by_cases hlo : -(l : ℤ) ≤ m'
  · by_cases hhi : m' ≤ (l : ℤ)
    · let c : ℤ := (l : ℤ) - m'
      let N : ℕ := c.toNat
      have hc0 : 0 ≤ c := by dsimp [c]; omega
      have hN : (N : ℤ) = (l : ℤ) - m' := by
        dsimp [N, c]
        exact Int.toNat_of_nonneg (by omega)
      have hNle : N ≤ 2 * l := by
        have hNi : (N : ℤ) ≤ (2 * l : ℕ) := by rw [hN]; dsimp [c]; omega
        exact_mod_cast hNi
      have hleftsum :
          (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' m (Real.pi - β) (s : ℤ)) =
            ∑ s ∈ Finset.range (N + 1), wdTerm l m' m (Real.pi - β) (s : ℤ) := by
        rw [show 2 * l + 1 = (N + 1) + (2 * l - N) by omega,
          Finset.sum_range_add]
        have htail :
            (∑ s ∈ Finset.range (2 * l - N),
              wdTerm l m' m (Real.pi - β) ((N + 1 + s : ℕ) : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro s hs
          have hgt : (N + 1 + s : ℕ) > N := by omega
          have hneg : (l : ℤ) - m' - ((N + 1 + s : ℕ) : ℤ) < 0 := by
            rw [← hN]
            push_cast
            omega
          exact wdTerm_zero_after l m' m (Real.pi - β) (N + 1 + s) hneg
        rw [htail]
        simp
      have hrightsum :
          (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' (-m) β (s : ℤ)) =
            ∑ s ∈ Finset.range (N + 1), wdTerm l m' (-m) β (s : ℤ) := by
        rw [show 2 * l + 1 = (N + 1) + (2 * l - N) by omega,
          Finset.sum_range_add]
        have htail :
            (∑ s ∈ Finset.range (2 * l - N),
              wdTerm l m' (-m) β ((N + 1 + s : ℕ) : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro s hs
          have hgt : (N + 1 + s : ℕ) > N := by omega
          have hneg : (l : ℤ) - m' - ((N + 1 + s : ℕ) : ℤ) < 0 := by
            rw [← hN]
            push_cast
            omega
          exact wdTerm_zero_after l m' (-m) β (N + 1 + s) hneg
        rw [htail]
        simp
      have hbij :
          (∑ s ∈ Finset.range (N + 1), wdTerm l m' m (Real.pi - β) (s : ℤ)) =
            ∑ s ∈ Finset.range (N + 1),
              ((-1 : ℝ) ^ ((l : ℤ) + m').natAbs * wdTerm l m' (-m) β (s : ℤ)) := by
        apply Finset.sum_bij (fun s _ => N - s)
        · intro s hs
          simp only [Finset.mem_range] at hs ⊢
          omega
        · intro a ha b hb hab
          have haN : a ≤ N := by simp only [Finset.mem_range] at ha; omega
          have hbN : b ≤ N := by simp only [Finset.mem_range] at hb; omega
          omega
        · intro b hb
          simp only [Finset.mem_range] at hb ⊢
          have hbN : b ≤ N := by omega
          refine ⟨N - b, by omega, ?_⟩
          rw [Nat.sub_sub_self hbN]
        · intro s hs
          have hsle : s ≤ N := by simp only [Finset.mem_range] at hs; omega
          exact wdTerm_reflect l m' m β N s hN hsle
      have hpref :
          Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
            SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + m) *
            SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) =
          Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
            SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + (-m)) *
            SphereLib.Wigner.facZ ((l : ℤ) - (-m)) : ℚ) : ℝ)) := by
        have hq : SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
            SphereLib.Wigner.facZ ((l : ℤ) + m) * SphereLib.Wigner.facZ ((l : ℤ) - m) =
            SphereLib.Wigner.facZ ((l : ℤ) + m') * SphereLib.Wigner.facZ ((l : ℤ) - m') *
            SphereLib.Wigner.facZ ((l : ℤ) + (-m)) * SphereLib.Wigner.facZ ((l : ℤ) - (-m)) := by
          have h₁ : (l : ℤ) + (-m) = (l : ℤ) - m := by ring
          have h₂ : (l : ℤ) - (-m) = (l : ℤ) + m := by ring
          rw [h₁, h₂]
          ac_rfl
        apply congrArg Real.sqrt
        exact_mod_cast hq
      have hbijProd :
          (∑ s ∈ Finset.range (N + 1), wdTerm l m' m (Real.pi - β) (s : ℤ)) =
            (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
              (∑ s ∈ Finset.range (N + 1), wdTerm l m' (-m) β (s : ℤ)) := by
        rw [hbij, ← Finset.mul_sum]
      unfold SphereLib.Wigner.smallD
      change
        Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
          SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + m) *
          SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) *
          (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' m (Real.pi - β) (s : ℤ)) =
        (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
          (Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
            SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + (-m)) *
            SphereLib.Wigner.facZ ((l : ℤ) - (-m)) : ℚ) : ℝ)) *
            (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' (-m) β (s : ℤ)))
      calc
        _ = Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
            SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + m) *
            SphereLib.Wigner.facZ ((l : ℤ) - m) : ℚ) : ℝ)) *
              (∑ s ∈ Finset.range (N + 1), wdTerm l m' m (Real.pi - β) (s : ℤ)) := by rw [hleftsum]
        _ = (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
              (Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
                SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + (-m)) *
                SphereLib.Wigner.facZ ((l : ℤ) - (-m)) : ℚ) : ℝ)) *
                (∑ s ∈ Finset.range (N + 1), wdTerm l m' (-m) β (s : ℤ))) := by
          rw [hbijProd]
          rw [hpref]
          ring
        _ = (-1 : ℝ) ^ ((l : ℤ) + m').natAbs *
              (Real.sqrt (((SphereLib.Wigner.facZ ((l : ℤ) + m') *
                SphereLib.Wigner.facZ ((l : ℤ) - m') * SphereLib.Wigner.facZ ((l : ℤ) + (-m)) *
                SphereLib.Wigner.facZ ((l : ℤ) - (-m)) : ℚ) : ℝ)) *
                (∑ s ∈ Finset.range (2 * l + 1), wdTerm l m' (-m) β (s : ℤ))) := by
          rw [← hrightsum]
    · have hneg : (l : ℤ) - m' < 0 := by omega
      simp [SphereLib.Wigner.smallD, SphereLib.Wigner.facZ, hneg]
  · have hneg : (l : ℤ) + m' < 0 := by omega
    simp [SphereLib.Wigner.smallD, SphereLib.Wigner.facZ, hneg]

end SphereLib.Wigner.Internal.PiSub

namespace SphereLib.Wigner

/-- Swapping the indices: `d^l_{m m'}(β) = (-1)^(m-m') d^l_{m'm}(β)`. -/
theorem smallD_swap : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), smallD l m m' β = (-1 : ℝ) ^ (m - m').natAbs * smallD l m' m β :=
  Internal.Swap.main

/-- Negating both indices: `d^l_{-m',-m}(β) = (-1)^(m'-m) d^l_{m'm}(β)`. -/
theorem smallD_neg : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), smallD l (-m') (-m) β = (-1 : ℝ) ^ (m' - m).natAbs * smallD l m' m β :=
  Internal.Neg.main

/-- Negating the angle swaps the indices: `d^l_{m'm}(-β) = d^l_{m m'}(β)`. -/
theorem smallD_neg_angle : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), smallD l m' m (-β) = smallD l m m' β :=
  Internal.NegAngle.main

/-- The supplementary angle: `d^l_{m'm}(π - β) = (-1)^(l+m') d^l_{m',-m}(β)`. -/
theorem smallD_pi_sub : ∀ (l : ℕ) (m' m : ℤ) (β : ℝ), smallD l m' m (Real.pi - β) = (-1 : ℝ) ^ ((l : ℤ) + m').natAbs * smallD l m' (-m) β :=
  Internal.PiSub.main

end SphereLib.Wigner
