import Mathlib
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating

/-! Internal: found by the riemann project's formalization service (2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Wigner.SmallDOrthogonality`. -/
open SphereLib.Wigner

/-! leaf WD_unitary_whole of blueprint WD_unitary -/

namespace SphereLib.Wigner.Internal.WD_unitary_whole

noncomputable def wdPoly (c s : ℝ) (N k : ℕ) : Polynomial ℝ :=
  (Polynomial.C c * Polynomial.X + Polynomial.C s) ^ k *
    (Polynomial.C (-s) * Polynomial.X + Polynomial.C c) ^ (N - k)

noncomputable def wdLift (p : Polynomial ℝ) : Polynomial (Polynomial ℝ) := Polynomial.map Polynomial.C p

theorem wdCpow (p : Polynomial ℝ) (k : ℕ) :
    Polynomial.C p ^ k = Polynomial.C (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, ← Polynomial.C_mul]

theorem wdIndexComplement (l : ℕ) (a : ℤ) (ha : |a| ≤ (l : ℤ)) :
    ((l : ℤ) - a).toNat = 2 * l - ((l : ℤ) + a).toNat := by
  have hb := abs_le.mp ha
  have hp : 0 ≤ (l : ℤ) + a := by omega
  have hm : 0 ≤ (l : ℤ) - a := by omega
  have hsum : (((l : ℤ) + a).toNat : ℤ) + (((l : ℤ) - a).toNat : ℤ) = 2 * (l : ℤ) := by
    rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hm]
    omega
  have hsum' : ((l : ℤ) + a).toNat + ((l : ℤ) - a).toNat = 2 * l := by
    exact_mod_cast hsum
  omega

theorem wdSqrtFactor (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    Real.sqrt (a / d) * Real.sqrt (b / d) = Real.sqrt (a * b) / d := by
  rw [Real.sqrt_div ha, Real.sqrt_div hb, Real.sqrt_mul ha]
  have hdsqrt : Real.sqrt d ≠ 0 := by positivity
  field_simp [hdsqrt, ne_of_gt hd]
  rw [Real.sq_sqrt (le_of_lt hd)]
  ring

theorem wdKernelPoly (N : ℕ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (∑ k ∈ Finset.range (N + 1),
      Polynomial.C (Polynomial.C (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) : Polynomial ℝ) *
        (wdLift (wdPoly c s N k) * Polynomial.C (wdPoly c s N k))) =
      Polynomial.C (Polynomial.C (1 / (N.factorial : ℝ)) : Polynomial ℝ) *
        (Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1) ^ N := by
  classical
  let a : Polynomial ℝ := Polynomial.C c * Polynomial.X + Polynomial.C s
  let b : Polynomial ℝ := Polynomial.C (-s) * Polynomial.X + Polynomial.C c
  let u : Polynomial (Polynomial ℝ) := wdLift a * Polynomial.C a
  let v : Polynomial (Polynomial ℝ) := wdLift b * Polynomial.C b
  have hcc1 : Polynomial.C (Polynomial.C c) * Polynomial.C (Polynomial.C c) =
      Polynomial.C (Polynomial.C (c ^ 2)) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2 <;> ring
  have hcc2 : Polynomial.C (Polynomial.C s) * Polynomial.C (Polynomial.C s) =
      Polynomial.C (Polynomial.C (s ^ 2)) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2 <;> ring
  have hp1 : Polynomial.C (Polynomial.C c) ^ 2 = Polynomial.C (Polynomial.C (c ^ 2)) := by
    rw [pow_two, hcc1]
  have hp2 : Polynomial.C (Polynomial.C s) ^ 2 = Polynomial.C (Polynomial.C (s ^ 2)) := by
    rw [pow_two, hcc2]
  have huv : u + v = Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1 := by
    dsimp [u, v, wdLift, a, b]
    simp [Polynomial.map_C, Polynomial.map_X]
    ring_nf
    rw [hp1, hp2]
    have hadd : Polynomial.C (Polynomial.C (c ^ 2 + s ^ 2)) =
        Polynomial.C (Polynomial.C (c ^ 2)) + Polynomial.C (Polynomial.C (s ^ 2)) := by
      rw [Polynomial.C_add, Polynomial.C_add]
    have hsum : Polynomial.C (Polynomial.C (c ^ 2)) + Polynomial.C (Polynomial.C (s ^ 2)) =
        (1 : Polynomial (Polynomial ℝ)) := by
      rw [← hadd, hcs]
      simp
    calc
      _ = (Polynomial.C (Polynomial.C (c ^ 2)) + Polynomial.C (Polynomial.C (s ^ 2))) *
            (Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1) := by
            simp only [Polynomial.C_1]
            ring
      _ = _ := by rw [hsum]; simp only [Polynomial.C_1]; ring
  have hbin :
      (∑ k ∈ Finset.range (N + 1),
        (↑(N.choose k) : Polynomial (Polynomial ℝ)) * (u ^ k * v ^ (N - k))) = (u + v) ^ N := by
    rw [add_pow u v N]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hterm (k : ℕ) : u ^ k * v ^ (N - k) =
      wdLift (wdPoly c s N k) * Polynomial.C (wdPoly c s N k) := by
    change (wdLift a * Polynomial.C a) ^ k * (wdLift b * Polynomial.C b) ^ (N - k) = _
    rw [mul_pow, mul_pow]
    have hlift : wdLift a ^ k * wdLift b ^ (N - k) = wdLift (a ^ k * b ^ (N - k)) := by
      dsimp [wdLift]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    have hconst : Polynomial.C a ^ k * Polynomial.C b ^ (N - k) =
        Polynomial.C (a ^ k * b ^ (N - k)) := by
      rw [wdCpow, wdCpow, ← Polynomial.C_mul]
    calc
      _ = (wdLift a ^ k * wdLift b ^ (N - k)) *
          (Polynomial.C a ^ k * Polynomial.C b ^ (N - k)) := by ring
      _ = wdLift (a ^ k * b ^ (N - k)) * Polynomial.C (a ^ k * b ^ (N - k)) := by rw [hlift, hconst]
  have hscale :
      (∑ k ∈ Finset.range (N + 1),
        Polynomial.C (Polynomial.C (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) : Polynomial ℝ) *
          (wdLift (wdPoly c s N k) * Polynomial.C (wdPoly c s N k))) =
      Polynomial.C (Polynomial.C (1 / (N.factorial : ℝ)) : Polynomial ℝ) *
        (∑ k ∈ Finset.range (N + 1),
          (↑(N.choose k) : Polynomial (Polynomial ℝ)) * (u ^ k * v ^ (N - k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm]
    have hr : (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) =
        (1 / (N.factorial : ℝ)) * (N.choose k : ℝ) := by
      field_simp
    rw [hr]
    have hcast : (↑(N.choose k) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ)) := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
    rw [hcast]
    simp only [Polynomial.C_mul]
    ring
  calc
    _ = Polynomial.C (Polynomial.C (1 / (N.factorial : ℝ)) : Polynomial ℝ) *
        (∑ k ∈ Finset.range (N + 1),
          (↑(N.choose k) : Polynomial (Polynomial ℝ)) * (u ^ k * v ^ (N - k))) := hscale
    _ = Polynomial.C (Polynomial.C (1 / (N.factorial : ℝ)) : Polynomial ℝ) * (u + v) ^ N := by rw [hbin]
    _ = _ := by rw [huv]

theorem wdZCoeff (N n r : ℕ) (hn : n ≤ N) (hr : r ≤ N) :
    (((Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1) ^ N).coeff n).coeff r =
      if n = r then (N.choose n : ℝ) else 0 := by
  classical
  let z : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1
  have hmono (k : ℕ) : (Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X) ^ k =
      Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ k) * Polynomial.X ^ k := by
    rw [mul_pow]
    have hx : Polynomial.C (Polynomial.X : Polynomial ℝ) ^ k =
        Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ, ← Polynomial.C_mul]
    rw [hx]
  have hcast (k : ℕ) : (↑(N.choose k) : Polynomial (Polynomial ℝ)) =
      Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ)) := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast]
  have hterm (k : ℕ) :
      (Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X) ^ k *
          (Polynomial.C (1 : Polynomial ℝ)) ^ (N - k) * (↑(N.choose k) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ) * (Polynomial.X : Polynomial ℝ) ^ k) *
          Polynomial.X ^ k := by
    rw [hmono, hcast]
    simp only [Polynomial.C_1, one_pow, one_mul]
    have hcc : Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ k) *
        Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ)) =
        Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ) * (Polynomial.X : Polynomial ℝ) ^ k) := by
      rw [← Polynomial.C_mul]
      congr 1
      ring
    calc
      _ = (Polynomial.C ((Polynomial.X : Polynomial ℝ) ^ k) *
            Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ))) * Polynomial.X ^ k := by ring
      _ = _ := by rw [hcc]
  have hp : z ^ N =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ) * (Polynomial.X : Polynomial ℝ) ^ k) * Polynomial.X ^ k := by
    dsimp [z]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    exact hterm k
  have hcoef (k : ℕ) :
      (((Polynomial.C (Polynomial.C ((N.choose k : ℕ) : ℝ) * (Polynomial.X : Polynomial ℝ) ^ k) *
          Polynomial.X ^ k).coeff n).coeff r) =
        if n = k then if r = k then (N.choose k : ℝ) else 0 else 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hkn : k = n
    · subst n
      simp [Polynomial.coeff_C_mul_X_pow]
    · have hnk : n ≠ k := fun h => hkn h.symm
      simp [hkn, hnk]
  have hsum :
      (((z ^ N).coeff n).coeff r) =
        ∑ k ∈ Finset.range (N + 1), if n = k then if r = k then (N.choose k : ℝ) else 0 else 0 := by
    rw [hp]
    simp only [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    exact hcoef k
  change (((z ^ N).coeff n).coeff r) = _
  rw [hsum]
  rw [Finset.sum_eq_single n]
  · by_cases hnr : n = r <;> simp [hnr, eq_comm]
  · intro k hk hkn
    by_cases he : n = k
    · exact False.elim (hkn he.symm)
    · simp [he]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem wdKernelCoeff (N n r : ℕ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hn : n ≤ N) (hr : r ≤ N) :
    (∑ k ∈ Finset.range (N + 1),
      (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) *
        (wdPoly c s N k).coeff n * (wdPoly c s N k).coeff r) =
      if n = r then 1 / ((n.factorial * (N - n).factorial : ℕ) : ℝ) else 0 := by
  classical
  have hpoly := wdKernelPoly N c s hcs
  have hcoef := congrArg (fun q : Polynomial (Polynomial ℝ) => (q.coeff n).coeff r) hpoly
  have hsum :
      (∑ k ∈ Finset.range (N + 1),
        (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) *
          (wdPoly c s N k).coeff n * (wdPoly c s N k).coeff r) =
        (1 / (N.factorial : ℝ)) *
          (((Polynomial.C (Polynomial.X : Polynomial ℝ) * Polynomial.X + Polynomial.C 1) ^ N).coeff n).coeff r := by
    simpa [wdLift, mul_assoc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_map] using hcoef
  rw [wdZCoeff N n r hn hr] at hsum
  have hfact : (N.choose n : ℝ) * (n.factorial : ℝ) * ((N - n).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hn)
  by_cases hnr : n = r
  · subst r
    rw [if_pos rfl] at hsum
    have hscale : (1 / (N.factorial : ℝ)) * (N.choose n : ℝ) =
        1 / ((n.factorial * (N - n).factorial : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      field_simp
      nlinarith [hfact]
    rw [hscale] at hsum
    simpa using hsum
  · rw [if_neg hnr] at hsum
    simp [hnr] at hsum ⊢
    exact hsum

theorem main : ∀ (l : ℕ) (m' m'' : ℤ) (β : ℝ), |m'| ≤ l → |m''| ≤ l →
    (∑ m ∈ Finset.Icc (-(l : ℤ)) l, SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD l m'' m β) =
      if m' = m'' then 1 else 0 := by
  intro l m' m'' β hm' hm''
  classical
  let N : ℕ := 2 * l
  let idx : ℤ → ℕ := fun a => ((l : ℤ) + a).toNat
  let F : ℕ → ℝ := fun j => (((j.factorial * (N - j).factorial : ℕ) : ℝ))
  let c : ℝ := Real.cos (β / 2)
  let s : ℝ := Real.sin (β / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact Real.cos_sq_add_sin_sq (β / 2)
  have idx_le (a : ℤ) (ha : |a| ≤ (l : ℤ)) : idx a ≤ N := by
    have hab := abs_le.mp ha
    have hp : 0 ≤ (l : ℤ) + a := by omega
    have hm : 0 ≤ (l : ℤ) - a := by omega
    have hs : (((l : ℤ) + a).toNat : ℤ) + (((l : ℤ) - a).toNat : ℤ) = 2 * (l : ℤ) := by
      rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hm]
      omega
    have hs' : idx a + ((l : ℤ) - a).toNat = N := by
      dsimp [idx, N]
      exact_mod_cast hs
    rw [wdIndexComplement l a ha] at hs'
    omega
  have dform (a b : ℤ) (ha : |a| ≤ (l : ℤ)) (hb : |b| ≤ (l : ℤ)) :
      SphereLib.Wigner.smallD l a b β =
        Real.sqrt (F (idx a) / F (idx b)) * (wdPoly c s N (idx b)).coeff (idx a) := by
    have h := SphereLib.Wigner.smallD_eq_coeff l a b β ha hb
    rw [wdIndexComplement l a ha, wdIndexComplement l b hb] at h
    simpa [F, idx, N, wdPoly, c, s] using h
  have hidxeq : idx m' = idx m'' ↔ m' = m'' := by
    constructor
    · intro he
      have hcast : (idx m' : ℤ) = (idx m'' : ℤ) := congrArg (fun j : ℕ => (j : ℤ)) he
      have hb' := abs_le.mp hm'
      have hb'' := abs_le.mp hm''
      have hp' : 0 ≤ (l : ℤ) + m' := by omega
      have hp'' : 0 ≤ (l : ℤ) + m'' := by omega
      rw [show (idx m' : ℤ) = (l : ℤ) + m' by exact Int.toNat_of_nonneg hp',
        show (idx m'' : ℤ) = (l : ℤ) + m'' by exact Int.toNat_of_nonneg hp''] at hcast
      omega
    · intro he
      subst m''
      rfl
  have hnle : idx m' ≤ N := idx_le m' hm'
  have hrle : idx m'' ≤ N := idx_le m'' hm''
  have hsumReindex :
      (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD l m'' m β) =
      ∑ k ∈ Finset.range (N + 1),
        Real.sqrt (F (idx m') * F (idx m'')) *
          ((((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) *
            (wdPoly c s N k).coeff (idx m') * (wdPoly c s N k).coeff (idx m'')) := by
    apply Finset.sum_bij'
      (fun m _ => idx m)
      (fun k _ => (k : ℤ) - (l : ℤ))
    · intro m hm
      have hb := Finset.mem_Icc.mp hm
      have hmb : |m| ≤ (l : ℤ) := abs_le.mpr hb
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (idx_le m hmb))
    · intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkN' : k ≤ 2 * l := by simpa [N] using hkN
      apply Finset.mem_Icc.mpr
      constructor <;> omega
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hp : 0 ≤ (l : ℤ) + m := by omega
      change ((l : ℤ) + m).toNat - (l : ℤ) = m
      rw [show (((l : ℤ) + m).toNat : ℤ) = (l : ℤ) + m by exact Int.toNat_of_nonneg hp]
      ring
    · intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hp : 0 ≤ (l : ℤ) + ((k : ℤ) - (l : ℤ)) := by
        have hkN' : k ≤ 2 * l := by simpa [N] using hkN
        omega
      change ((l : ℤ) + ((k : ℤ) - (l : ℤ))).toNat = k
      have hcast : (((l : ℤ) + ((k : ℤ) - (l : ℤ))).toNat : ℤ) =
          (l : ℤ) + ((k : ℤ) - (l : ℤ)) := Int.toNat_of_nonneg hp
      have heq : (((l : ℤ) + ((k : ℤ) - (l : ℤ))).toNat : ℤ) = (k : ℤ) := by
        rw [hcast]
        ring
      exact_mod_cast heq
    · intro m hm
      have hb := Finset.mem_Icc.mp hm
      have hmb : |m| ≤ (l : ℤ) := abs_le.mpr hb
      have h1 := dform m' m hm' hmb
      have h2 := dform m'' m hm'' hmb
      have hkN : idx m ≤ N := idx_le m hmb
      have hFpos (j : ℕ) : 0 < F j := by
        dsimp [F]
        positivity
      have hfac : (N.choose (idx m) : ℝ) * ((idx m).factorial : ℝ) *
          ((N - idx m).factorial : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkN)
      have hweight : 1 / F (idx m) = (((N.choose (idx m) : ℕ) : ℝ) / (N.factorial : ℝ)) := by
        dsimp [F]
        rw [Nat.cast_mul]
        field_simp
        nlinarith [hfac]
      calc
        SphereLib.Wigner.smallD l m' m β * SphereLib.Wigner.smallD l m'' m β =
            (Real.sqrt (F (idx m') / F (idx m)) * (wdPoly c s N (idx m)).coeff (idx m')) *
              (Real.sqrt (F (idx m'') / F (idx m)) * (wdPoly c s N (idx m)).coeff (idx m'')) := by rw [h1, h2]
        _ = (Real.sqrt (F (idx m') / F (idx m)) * Real.sqrt (F (idx m'') / F (idx m))) *
              ((wdPoly c s N (idx m)).coeff (idx m') * (wdPoly c s N (idx m)).coeff (idx m'')) := by ring
        _ = (Real.sqrt (F (idx m') * F (idx m'')) / F (idx m)) *
              ((wdPoly c s N (idx m)).coeff (idx m') * (wdPoly c s N (idx m)).coeff (idx m'')) := by
                rw [wdSqrtFactor (F (idx m')) (F (idx m'')) (F (idx m)) (le_of_lt (hFpos _))
                  (le_of_lt (hFpos _)) (hFpos _)]
        _ = Real.sqrt (F (idx m') * F (idx m'')) *
              ((1 / F (idx m)) * ((wdPoly c s N (idx m)).coeff (idx m') * (wdPoly c s N (idx m)).coeff (idx m''))) := by ring
        _ = Real.sqrt (F (idx m') * F (idx m'')) *
              ((((N.choose (idx m) : ℕ) : ℝ) / (N.factorial : ℝ)) *
                (wdPoly c s N (idx m)).coeff (idx m') * (wdPoly c s N (idx m)).coeff (idx m'')) := by rw [hweight]; ring
  have hfactor :
      (∑ k ∈ Finset.range (N + 1),
        Real.sqrt (F (idx m') * F (idx m'')) *
          ((((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) *
            (wdPoly c s N k).coeff (idx m') * (wdPoly c s N k).coeff (idx m''))) =
      Real.sqrt (F (idx m') * F (idx m'')) *
        (∑ k ∈ Finset.range (N + 1),
          (((N.choose k : ℕ) : ℝ) / (N.factorial : ℝ)) *
            (wdPoly c s N k).coeff (idx m') * (wdPoly c s N k).coeff (idx m'')) := by
    rw [Finset.mul_sum]
  rw [hsumReindex, hfactor, wdKernelCoeff N (idx m') (idx m'') c s hcs hnle hrle]
  by_cases he : m' = m''
  · subst m''
    have hF : 0 < F (idx m') := by
      dsimp [F]
      positivity
    have hroot : Real.sqrt (F (idx m') * F (idx m')) = F (idx m') :=
      Real.sqrt_mul_self (le_of_lt hF)
    simp only [if_pos rfl]
    rw [hroot]
    simp only [if_true]
    field_simp [ne_of_gt hF] <;> rfl
  · have hne : idx m' ≠ idx m'' := by
      intro h
      exact he (hidxeq.mp h)
    simp [hne, he]


end SphereLib.Wigner.Internal.WD_unitary_whole
