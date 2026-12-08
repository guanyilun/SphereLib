import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs
import SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2
import SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep
open Matrix
open SphereLib.Internal.Service.lean_service.C2CELLS2_wholeDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layoutDefs
open SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcsDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_arcs_ar_loops of blueprint C2CELLS2_whole_c2_layout_c2_arcs -/

namespace SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops

-- C2CELLS2_whole_c2_layout_c2_arcs_ar_loops
-- Every c2Flow on a compact set of unit vectors decomposes the set into finitely
-- many closed periodic orbits; those orbits, parametrised with the minimal periods
-- as lengths, form a c2ArcSystem.  The parameters are kept: kappa' = kappa, r' = r.

noncomputable def mygd (x y : Fin 3 → ℝ) : ℝ := Real.arccos (x ⬝ᵥ y)

noncomputable def mycd (L s t : ℝ) : ℝ := min |s - t| (L - |s - t|)

theorem mygd_def (x y : Fin 3 → ℝ) : mygd x y = Real.arccos (x ⬝ᵥ y) := rfl

theorem mycd_def (L s t : ℝ) : mycd L s t = min |s - t| (L - |s - t|) := rfl

theorem mygd_comm (x y : Fin 3 → ℝ) : mygd x y = mygd y x := by
  rw [mygd_def, mygd_def, dotProduct_comm]

theorem mygd_self (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) : mygd x x = 0 := by
  rw [mygd_def, hx, Real.arccos_one]

theorem mygd_nonneg (x y : Fin 3 → ℝ) : 0 ≤ mygd x y := by
  rw [mygd_def]
  exact Real.arccos_nonneg _

theorem mygd_le_pi (x y : Fin 3 → ℝ) : mygd x y ≤ Real.pi := by
  rw [mygd_def]
  exact Real.arccos_le_pi _

theorem mygd_tri (x y z : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hz : z ⬝ᵥ z = 1) : mygd x z ≤ mygd x y + mygd y z := by
  rw [mygd_def, mygd_def, mygd_def]
  exact SphereLib.Internal.Service.lean_service.POLYCELLS2_pl_disj2.arccos_triangle x z y hx hz hy

theorem mygd_dot_mem (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    -1 ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 :=
  SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.dot_le_one x y hx hy

theorem mygd_zero_of (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : mygd x y = 0) : x = y := by
  have hmem := mygd_dot_mem x y hx hy
  have hz : (Real.arccos (x ⬝ᵥ y) = 0) ↔ (1:ℝ) ≤ x ⬝ᵥ y := Real.arccos_eq_zero
  rw [mygd_def] at h
  have h1 : (1:ℝ) ≤ x ⬝ᵥ y := hz.1 h
  have h2 : x ⬝ᵥ y = 1 := le_antisymm hmem.2 h1
  exact SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_sep.arccos_one_of_dot_one
    x y hx hy h2

theorem mygd_eq_zero_iff (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    mygd x y = 0 ↔ x = y := by
  constructor
  · exact mygd_zero_of x y hx hy
  · intro h
    rw [h]
    exact mygd_self y hy

theorem mygd_pos_of_ne (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hne : x ≠ y) : 0 < mygd x y := by
  by_contra h
  have hle : mygd x y ≤ 0 := le_of_not_gt h
  have hnn := mygd_nonneg x y
  exact hne (mygd_zero_of x y hx hy (le_antisymm hle hnn))

theorem mygd_cont (y : Fin 3 → ℝ) : Continuous fun w : Fin 3 → ℝ => mygd y w := by
  change Continuous fun w => Real.arccos (y ⬝ᵥ w)
  exact Real.continuous_arccos.comp (continuous_const.dotProduct continuous_id)

theorem mygd_lt_open (y : Fin 3 → ℝ) (c : ℝ) : IsOpen {w : Fin 3 → ℝ | mygd y w < c} :=
  isOpen_lt (mygd_cont y) continuous_const

theorem mygd_le_of_lt_all (x y : Fin 3 → ℝ) (h : ∀ ε : ℝ, 0 < ε → mygd x y < ε) :
    mygd x y = 0 := by
  by_contra hc
  have hpos : 0 < mygd x y :=
    lt_of_not_ge (fun hp => hc (le_antisymm hp (mygd_nonneg x y)))
  have hhalf : mygd x y / 2 < mygd x y := by linarith
  exact lt_irrefl (mygd x y) (lt_trans (h (mygd x y / 2) (by positivity)) hhalf)

theorem mycd_le_left (L s t : ℝ) : mycd L s t ≤ |s - t| := by
  rw [mycd_def]
  exact min_le_left _ _

theorem mycd_le_right (L s t : ℝ) : mycd L s t ≤ L - |s - t| := by
  rw [mycd_def]
  exact min_le_right _ _

theorem mycd_nonneg (L s t : ℝ) (h : |s - t| ≤ L) : 0 ≤ mycd L s t := by
  rw [mycd_def]
  exact le_min (abs_nonneg _) (by linarith)

theorem mycd_eq_abs (L s t : ℝ) (h : |s - t| ≤ L - |s - t|) : mycd L s t = |s - t| := by
  rw [mycd_def]
  exact min_eq_left h

theorem mycd_eq_sub (L s t : ℝ) (h : L - |s - t| ≤ |s - t|) : mycd L s t = L - |s - t| := by
  rw [mycd_def]
  exact min_eq_right h
-- Flow facts, from the five clauses of c2Flow.

theorem flow_mem (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ) : Φ z t ∈ Z :=
  hF.1 z hz t

theorem flow_zero (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) : Φ z 0 = z :=
  hF.2.1 z hz

theorem flow_add (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s t : ℝ) :
    Φ (Φ z s) t = Φ z (s + t) :=
  hF.2.2.1 z hz s t

theorem flow_step_le (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s : ℝ) (hs : |s| ≤ r) :
    mygd z (Φ z s) ≤ |s| :=
  (hF.2.2.2.1 z hz s hs).1

theorem flow_step_ge (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s : ℝ) (hs : |s| ≤ r) :
    |s| ≤ mygd z (Φ z s) + κ * s ^ 2 :=
  (hF.2.2.2.1 z hz s hs).2

theorem flow_reach (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z w : Fin 3 → ℝ} (hz : z ∈ Z) (hw : w ∈ Z) (h : mygd z w < r) :
    ∃ s : ℝ, |s| ≤ 2 * mygd z w ∧ Φ z s = w :=
  hF.2.2.2.2 z hz w hw h

theorem flow_unit (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ) :
    Φ z t ⬝ᵥ Φ z t = 1 :=
  hU (Φ z t) (flow_mem Z Φ κ r hF hz t)

theorem flow_shift (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (a b : ℝ) :
    Φ z (a + b) = Φ (Φ z a) b :=
  (flow_add Z Φ κ r hF hz a b).symm

theorem flow_eq_shift (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {a b : ℝ} (h : Φ z a = Φ z b)
    (u : ℝ) : Φ z (a + u) = Φ z (b + u) := by
  rw [flow_shift Z Φ κ r hF hz a u, flow_shift Z Φ κ r hF hz b u, h]

theorem flow_eq_diff (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {a b : ℝ} (h : Φ z a = Φ z b) :
    Φ z (b - a) = z := by
  have key : Φ z (a + -a) = Φ z (b + -a) :=
    flow_eq_shift Z Φ κ r hF hz h (-a)
  have h1 : Φ z (a + -a) = z := by
    rw [add_neg_cancel]
    exact flow_zero Z Φ κ r hF hz
  have h2 : Φ z (b + -a) = Φ z (b - a) := rfl
  exact (h2.symm.trans key.symm).trans h1

theorem flow_per (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {T : ℝ} (hT : Φ z T = z) (t : ℝ) :
    Φ z (t + T) = Φ z t := by
  have h1 : Φ z (T + t) = Φ (Φ z T) t := flow_shift Z Φ κ r hF hz T t
  rw [hT] at h1
  have h2 : t + T = T + t := by ring
  rw [h2]
  exact h1

theorem flow_per_sub (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {T : ℝ} (hT : Φ z T = z) (t : ℝ) :
    Φ z (t - T) = Φ z t := by
  have h1 := flow_per Z Φ κ r hF hz hT (t - T)
  have h2 : t - T + T = t := by ring
  rw [h2] at h1
  exact h1.symm

theorem flow_nat_period (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {T : ℝ} (hT : Φ z T = z)
    (n : ℕ) : Φ z ((n : ℝ) * T) = z := by
  induction n with
  | zero =>
    have h1 : ((0:ℕ) : ℝ) * T = 0 := by ring
    rw [h1]
    exact flow_zero Z Φ κ r hF hz
  | succ n ih =>
    have h1 : Φ z ((((n:ℕ) + 1 : ℕ) : ℝ) * T) = Φ z ((n:ℝ) * T + T) := by
      congr 1
      push_cast
      ring
    rw [h1]
    have h2 : Φ z ((n:ℝ) * T + T) = Φ (Φ z ((n:ℝ) * T)) T :=
      flow_shift Z Φ κ r hF hz ((n:ℝ) * T) T
    rw [h2, ih, hT]

theorem flow_int_period (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {T : ℝ} (hT : Φ z T = z)
    (m : ℤ) : Φ z ((m : ℝ) * T) = z := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    exact flow_nat_period Z Φ κ r hF hz hT m
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    have hcast : (m : ℝ) = -((n : ℝ)) := by
      simp [hn]
    rw [hcast, neg_mul]
    have h1 : Φ z ((n:ℝ) * T) = z := flow_nat_period Z Φ κ r hF hz hT n
    have h2 : Φ z (0 - (n:ℝ) * T) = z :=
      flow_eq_diff Z Φ κ r hF hz (Eq.trans h1 (flow_zero Z Φ κ r hF hz).symm)
    have h3 : (0:ℝ) - (n:ℝ) * T = -((n:ℝ) * T) := by ring
    rw [← h3]
    exact h2

theorem flow_shift_period (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {T : ℝ} (hT : Φ z T = z)
    (t : ℝ) (m : ℤ) : Φ z (t + (m : ℝ) * T) = Φ z t := by
  have h1 : Φ z ((m:ℝ) * T + t) = Φ (Φ z ((m:ℝ) * T)) t :=
    flow_shift Z Φ κ r hF hz ((m:ℝ) * T) t
  have h3 : t + (m:ℝ) * T = (m:ℝ) * T + t := by ring
  rw [h3, h1]
  rw [flow_int_period Z Φ κ r hF hz hT m]

theorem flow_lip_core (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hF : c2Flow Z Φ κ r) (hr : 0 < r) {z : Fin 3 → ℝ}
    (hz : z ∈ Z) :
    ∀ n : ℕ, ∀ a u : ℝ, 0 ≤ u → u ≤ (n : ℝ) * r → mygd (Φ z a) (Φ z (a + u)) ≤ u := by
  intro n
  induction n with
  | zero =>
    intro a u _ hu
    simp only [Nat.cast_zero, zero_mul] at hu
    have : u = 0 := le_antisymm hu (by linarith)
    rw [this, add_zero]
    exact le_of_eq (mygd_self (Φ z a) (flow_unit Z Φ κ r hU hF hz a))
  | succ n ih =>
    intro a u hu htot
    by_cases hsmall : u ≤ (n:ℝ) * r
    · exact ih a u hu hsmall
    · have hnr : 0 ≤ (n:ℝ) * r := by positivity
      have h1 : mygd (Φ z a) (Φ z (a + (n:ℝ) * r)) ≤ (n:ℝ) * r :=
        ih a ((n:ℝ) * r) hnr (le_refl _)
      have hstep : |u - (n:ℝ) * r| ≤ r := by
        have hle : u - (n:ℝ) * r ≤ r := by
          have hk : (((n:ℕ) + 1 : ℕ) : ℝ) * r = (n:ℝ) * r + r := by
            push_cast
            ring
          have htot2 := htot
          rw [hk] at htot2
          linarith
        exact abs_le.mpr ⟨by linarith, hle⟩
      have h2 : mygd (Φ z (a + (n:ℝ) * r)) (Φ z (a + u)) ≤ u - (n:ℝ) * r := by
        have hh := flow_step_le Z Φ κ r hF
          (flow_mem Z Φ κ r hF hz (a + (n:ℝ) * r)) (u - (n:ℝ) * r) hstep
        have heq : Φ (Φ z (a + (n:ℝ) * r)) (u - (n:ℝ) * r) = Φ z (a + u) := by
          rw [← flow_shift Z Φ κ r hF hz (a + (n:ℝ) * r) (u - (n:ℝ) * r)]
          congr 1
          ring
        rw [heq] at hh
        have habs : |u - (n:ℝ) * r| = u - (n:ℝ) * r :=
          abs_of_nonneg (by linarith)
        rw [habs] at hh
        exact hh
      have htri := mygd_tri (Φ z a) (Φ z (a + (n:ℝ) * r)) (Φ z (a + u))
        (flow_unit Z Φ κ r hU hF hz a)
        (flow_unit Z Φ κ r hU hF hz (a + (n:ℝ) * r))
        (flow_unit Z Φ κ r hU hF hz (a + u))
      linarith

theorem flow_lip_nn (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hF : c2Flow Z Φ κ r) (hr : 0 < r) {z : Fin 3 → ℝ}
    (hz : z ∈ Z) (a u : ℝ) (hu : 0 ≤ u) : mygd (Φ z a) (Φ z (a + u)) ≤ u := by
  obtain ⟨n, hn⟩ := exists_nat_ge (u / r)
  have hru : u ≤ (n:ℝ) * r := (div_le_iff₀ hr).1 hn
  exact flow_lip_core Z Φ κ r hU hF hr hz n a u hu hru

theorem flow_lip (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hF : c2Flow Z Φ κ r) (hr : 0 < r) {z : Fin 3 → ℝ}
    (hz : z ∈ Z) (a b : ℝ) : mygd (Φ z a) (Φ z b) ≤ |a - b| := by
  by_cases hpos : 0 ≤ b - a
  · have h1 : mygd (Φ z a) (Φ z (a + (b - a))) ≤ b - a :=
      flow_lip_nn Z Φ κ r hU hF hr hz a (b - a) hpos
    have heq : Φ z (a + (b - a)) = Φ z b := by
      congr 1
      ring
    rw [heq] at h1
    have habs : |a - b| = b - a := by
      rw [abs_sub_comm a b, abs_of_nonneg hpos]
    rw [habs]
    exact h1
  · have hneg : 0 ≤ a - b := by linarith
    have h2 : mygd (Φ z b) (Φ z (b + (a - b))) ≤ a - b :=
      flow_lip_nn Z Φ κ r hU hF hr hz b (a - b) hneg
    have heq : Φ z (b + (a - b)) = Φ z a := by
      congr 1
      ring
    rw [heq, mygd_comm] at h2
    have habs : |a - b| = a - b := by
      rw [abs_of_nonneg hneg]
    rw [habs]
    exact h2
-- Recurrence on a compact set: two orbit points at large time gap are close;
-- the reachability clause then yields a period.

theorem my_cover (Z : Set (Fin 3 → ℝ)) (r : ℝ) (hZ : IsCompact Z)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hr : 0 < r) :
    ∃ s : Finset ↥Z, ∀ w : ↥Z,
      ∃ y ∈ s, mygd (y : Fin 3 → ℝ) (w : Fin 3 → ℝ) < r / 2 := by
  have hop : ∀ y : ↥Z, IsOpen {w : Fin 3 → ℝ | mygd (y : Fin 3 → ℝ) w < r / 2} :=
    fun y => mygd_lt_open (y : Fin 3 → ℝ) (r / 2)
  have hsub : Z ⊆ ⋃ y : ↥Z, {w : Fin 3 → ℝ | mygd (y : Fin 3 → ℝ) w < r / 2} := by
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [mygd_self w (hU w hw)]
    exact half_pos hr
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hZ
    (fun y : ↥Z => {w : Fin 3 → ℝ | mygd (y : Fin 3 → ℝ) w < r / 2}) hop hsub
  refine ⟨t, ?_⟩
  intro w
  have hmem : (w : Fin 3 → ℝ) ∈ ⋃ y ∈ t,
      {w : Fin 3 → ℝ | mygd (y : Fin 3 → ℝ) w < r / 2} := ht w.2
  simp only [Set.mem_iUnion₂, Set.mem_setOf_eq] at hmem
  obtain ⟨y, hy, hgd⟩ := hmem
  exact ⟨y, hy, hgd⟩

theorem my_recur_aux (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z)
    (s : Finset ↥Z) (f : Fin (s.card + 1) → ↥s)
    (hf : ∀ k : Fin (s.card + 1),
      mygd (f k : Fin 3 → ℝ) (Φ z (4 * r * ((k : ℕ) : ℝ))) < r / 2)
    (x y : Fin (s.card + 1)) (hne : x ≠ y) (heq : f x = f y) (hlt : x.val < y.val) :
    ∃ t₁ t₂ : ℝ, 4 * r ≤ t₂ - t₁ ∧ mygd (Φ z t₁) (Φ z t₂) < r := by
  refine ⟨4 * r * ((x : ℕ) : ℝ), 4 * r * ((y : ℕ) : ℝ), ?_, ?_⟩
  · have h1 : ((x : ℕ) : ℝ) + 1 ≤ ((y : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have h2 : (1:ℝ) ≤ ((y : ℕ) : ℝ) - ((x : ℕ) : ℝ) := by linarith
    have h3 : 4 * r * ((y : ℕ) : ℝ) - 4 * r * ((x : ℕ) : ℝ)
        = 4 * r * (((y : ℕ) : ℝ) - ((x : ℕ) : ℝ)) := by ring
    rw [h3]
    nlinarith [le_of_lt hr]
  · have hcx : mygd (f x : Fin 3 → ℝ) (Φ z (4 * r * ((x : ℕ) : ℝ))) < r / 2 := hf x
    have hcy : mygd (f x : Fin 3 → ℝ) (Φ z (4 * r * ((y : ℕ) : ℝ))) < r / 2 := by
      rw [heq]
      exact hf y
    have hunitx : Φ z (4 * r * ((x : ℕ) : ℝ)) ⬝ᵥ Φ z (4 * r * ((x : ℕ) : ℝ)) = 1 :=
      flow_unit Z Φ κ r hU hF hz _
    have hunity : Φ z (4 * r * ((y : ℕ) : ℝ)) ⬝ᵥ Φ z (4 * r * ((y : ℕ) : ℝ)) = 1 :=
      flow_unit Z Φ κ r hU hF hz _
    have hunitc : (f x : Fin 3 → ℝ) ⬝ᵥ (f x : Fin 3 → ℝ) = 1 :=
      hU (f x : Fin 3 → ℝ) (f x : ↥Z).2
    have htri := mygd_tri (Φ z (4 * r * ((x : ℕ) : ℝ))) (f x : Fin 3 → ℝ)
      (Φ z (4 * r * ((y : ℕ) : ℝ))) hunitx hunitc hunity
    have htri2 : mygd (Φ z (4 * r * ((x : ℕ) : ℝ))) (f x : Fin 3 → ℝ)
        = mygd (f x : Fin 3 → ℝ) (Φ z (4 * r * ((x : ℕ) : ℝ))) := mygd_comm _ _
    rw [htri2] at htri
    linarith

theorem my_recur (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    ∃ t₁ t₂ : ℝ, 4 * r ≤ t₂ - t₁ ∧ mygd (Φ z t₁) (Φ z t₂) < r := by
  obtain ⟨s, hs⟩ := my_cover Z r hZ hU hr
  have hpick : ∀ k : Fin (s.card + 1),
      ∃ y : ↥s, mygd (y : Fin 3 → ℝ) (Φ z (4 * r * ((k : ℕ) : ℝ))) < r / 2 := by
    intro k
    obtain ⟨y, hy, hgd⟩ := hs ⟨Φ z (4 * r * ((k : ℕ) : ℝ)), flow_mem Z Φ κ r hF hz _⟩
    exact ⟨⟨y, hy⟩, hgd⟩
  let f : Fin (s.card + 1) → ↥s := fun k => Classical.choose (hpick k)
  have hf : ∀ k : Fin (s.card + 1),
      mygd (f k : Fin 3 → ℝ) (Φ z (4 * r * ((k : ℕ) : ℝ))) < r / 2 :=
    fun k => Classical.choose_spec (hpick k)
  have hcard : Fintype.card ↥s < Fintype.card (Fin (s.card + 1)) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_self _
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hcmp : x.val < y.val ∨ y.val < x.val :=
    lt_or_gt_of_ne (fun h => hne (Fin.val_injective h))
  cases hcmp with
  | inl hlt =>
    exact my_recur_aux Z Φ κ r hU hr hF hz s f hf x y hne heq hlt
  | inr hgt =>
    exact my_recur_aux Z Φ κ r hU hr hF hz s f hf y x hne.symm heq.symm hgt

theorem my_T_eq (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    ∃ T : ℝ, 2 * r ≤ T ∧ Φ z T = z := by
  obtain ⟨t₁, t₂, hgap, hclose⟩ := my_recur Z Φ κ r hZ hU hr hF hz
  have hmem1 : Φ z t₁ ∈ Z := flow_mem Z Φ κ r hF hz t₁
  have hmem2 : Φ z t₂ ∈ Z := flow_mem Z Φ κ r hF hz t₂
  obtain ⟨s, hs, hsr⟩ := flow_reach Z Φ κ r hF hmem1 hmem2 hclose
  have hshift : Φ z (t₁ + s) = Φ z t₂ := by
    rw [flow_shift Z Φ κ r hF hz t₁ s]
    exact hsr
  have hTb : 2 * r ≤ t₂ - t₁ - s := by
    have h1 : |s| ≤ 2 * mygd (Φ z t₁) (Φ z t₂) := hs
    have h2 : 2 * mygd (Φ z t₁) (Φ z t₂) < 2 * r := by linarith
    have h3 : |s| < 2 * r := lt_of_le_of_lt h1 h2
    have h4 : s < 2 * r := lt_of_le_of_lt (le_abs_self s) h3
    linarith
  refine ⟨t₂ - t₁ - s, hTb, ?_⟩
  have h4 : Φ z (t₁ + s + (t₂ - t₁ - s - t₂)) = Φ z (t₂ + (t₂ - t₁ - s - t₂)) :=
    flow_eq_shift Z Φ κ r hF hz hshift (t₂ - t₁ - s - t₂)
  have h5 : t₁ + s + (t₂ - t₁ - s - t₂) = 0 := by ring
  have h6 : t₂ + (t₂ - t₁ - s - t₂) = t₂ - t₁ - s := by ring
  rw [h5, h6, flow_zero Z Φ κ r hF hz] at h4
  exact h4.symm

theorem my_exists_period (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) :
    ∃ T : ℝ, 0 < T ∧ Φ z T = z ∧ ∀ t : ℝ, Φ z (t + T) = Φ z t := by
  obtain ⟨T, hT, hper⟩ := my_T_eq Z Φ κ r hZ hU hr hF hz
  refine ⟨T, ?_, hper, ?_⟩
  · have : (0:ℝ) < 2 * r := by positivity
    linarith
  · intro t
    exact flow_per Z Φ κ r hF hz hper t
-- Minimal period: the stabiliser of a point under the flow is a cyclic group.

noncomputable def myT (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ Φ z t = z}

theorem my_period_bound (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ)
    (h : Φ z t = z) (ht : t ≠ 0) : min r (1 / (κ + 1)) ≤ |t| := by
  by_cases hgt : r < |t|
  · have hmin : min r (1 / (κ + 1)) ≤ r := min_le_left _ _
    linarith
  · have hle : |t| ≤ r := le_of_not_gt hgt
    have h1 : |t| ≤ mygd z (Φ z t) + κ * t ^ 2 :=
      flow_step_ge Z Φ κ r hF hz t hle
    rw [h] at h1
    have h2 : mygd z z = 0 := mygd_self z (hU z hz)
    rw [h2] at h1
    have h3 : |t| ≤ κ * t ^ 2 := by linarith
    have hpos : 0 < |t| := abs_pos.mpr ht
    have h3b : |t| ≤ κ * |t| ^ 2 := by
      rw [sq_abs]
      exact h3
    by_cases hk0 : κ = 0
    · rw [hk0, zero_mul] at h3b
      linarith
    · have hkpos : 0 < κ := by
        by_contra hc
        push_neg at hc
        exact hk0 (le_antisymm hc hk)
      have hq0 : |t| / |t| ≤ (κ * |t| ^ 2) / |t| :=
        div_le_div_of_nonneg_right h3b (le_of_lt hpos)
      have h5 : |t| / |t| = 1 := div_self (ne_of_gt hpos)
      have h6 : (κ * |t| ^ 2) / |t| = κ * |t| := by
        rw [sq]
        field_simp
      rw [h5, h6] at hq0
      have h4 : (1:ℝ) ≤ |t| * κ := by
        rw [mul_comm]
        exact hq0
      have h7 : 1 / κ ≤ |t| := (div_le_iff₀ hkpos).mpr h4
      have h8 : 1 / (κ + 1) ≤ 1 / κ := by
        have hkk : κ ≤ κ + 1 := by linarith
        exact one_div_le_one_div_of_le hkpos hkk
      have hmin : min r (1 / (κ + 1)) ≤ 1 / (κ + 1) := min_le_right _ _
      linarith

theorem myT_pos (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) : 0 < myT Φ z := by
  obtain ⟨T, hT0, hT, _⟩ := my_exists_period Z Φ κ r hZ hU hr hF hz
  have hne : {t : ℝ | 0 < t ∧ Φ z t = z}.Nonempty := ⟨T, hT0, hT⟩
  have hbound : ∀ w ∈ {t : ℝ | 0 < t ∧ Φ z t = z}, min r (1 / (κ + 1)) ≤ w := by
    intro w hw
    have h := my_period_bound Z Φ κ r hU hk hr hF hz w hw.2 (ne_of_gt hw.1)
    rw [abs_of_nonneg (le_of_lt hw.1)] at h
    exact h
  have hle : min r (1 / (κ + 1)) ≤ myT Φ z := le_csInf hne hbound
  have hmin : (0:ℝ) < min r (1 / (κ + 1)) :=
    lt_min_iff.mpr ⟨hr, one_div_pos.mpr (by positivity : (0:ℝ) < κ + 1)⟩
  linarith

theorem myT_le (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ)
    (ht0 : 0 < t) (ht : Φ z t = z) : myT Φ z ≤ t := by
  have hbound : ∀ w ∈ {t : ℝ | 0 < t ∧ Φ z t = z}, min r (1 / (κ + 1)) ≤ w := by
    intro w hw
    have h := my_period_bound Z Φ κ r hU hk hr hF hz w hw.2 (ne_of_gt hw.1)
    rw [abs_of_nonneg (le_of_lt hw.1)] at h
    exact h
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ Φ z t = z} :=
    ⟨min r (1 / (κ + 1)), hbound⟩
  exact csInf_le hbdd ⟨ht0, ht⟩

theorem myT_mem (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) : Φ z (myT Φ z) = z := by
  have hne : {t : ℝ | 0 < t ∧ Φ z t = z}.Nonempty := by
    obtain ⟨T, hT0, hT, _⟩ := my_exists_period Z Φ κ r hZ hU hr hF hz
    exact ⟨T, hT0, hT⟩
  have hbound : ∀ w ∈ {t : ℝ | 0 < t ∧ Φ z t = z}, min r (1 / (κ + 1)) ≤ w := by
    intro w hw
    have h := my_period_bound Z Φ κ r hU hk hr hF hz w hw.2 (ne_of_gt hw.1)
    rw [abs_of_nonneg (le_of_lt hw.1)] at h
    exact h
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ Φ z t = z} :=
    ⟨min r (1 / (κ + 1)), hbound⟩
  have hEq : sInf {t : ℝ | 0 < t ∧ Φ z t = z} = myT Φ z := rfl
  have hsub : ∀ ε : ℝ, 0 < ε → mygd z (Φ z (myT Φ z)) < ε := by
    intro ε hε
    by_contra hc
    have hc2 : ε ≤ mygd z (Φ z (myT Φ z)) := le_of_not_gt hc
    have hex : ∃ t : ℝ, 0 < t ∧ Φ z t = z ∧ t < myT Φ z + ε := by
      by_contra hno
      push_neg at hno
      have hlb : ∀ w ∈ {t : ℝ | 0 < t ∧ Φ z t = z}, myT Φ z + ε ≤ w :=
        fun w hw => hno w hw.1 hw.2
      have hle := le_csInf hne hlb
      linarith
    obtain ⟨t, ht0, hteq, hlt⟩ := hex
    have hTle : myT Φ z ≤ t :=
      myT_le Z Φ κ r hZ hU hk hr hF hz t ht0 hteq
    have hlip := flow_lip Z Φ κ r hU hF hr hz t (myT Φ z)
    have hgd : mygd (Φ z t) (Φ z (myT Φ z)) = mygd z (Φ z (myT Φ z)) := by
      rw [hteq]
    have habs : |t - myT Φ z| = t - myT Φ z := abs_of_nonneg (by linarith)
    rw [hgd, habs] at hlip
    linarith
  have hgd : mygd z (Φ z (myT Φ z)) = 0 :=
    mygd_le_of_lt_all z (Φ z (myT Φ z)) hsub
  have hmem : Φ z (myT Φ z) ∈ Z := flow_mem Z Φ κ r hF hz _
  exact (mygd_zero_of z (Φ z (myT Φ z)) (hU z hz) (hU _ hmem) hgd).symm

theorem myT_per (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ) :
    Φ z (t + myT Φ z) = Φ z t :=
  flow_per Z Φ κ r hF hz (myT_mem Z Φ κ r hZ hU hk hr hF hz) t

theorem myT_per_sub (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ) :
    Φ z (t - myT Φ z) = Φ z t :=
  flow_per_sub Z Φ κ r hF hz (myT_mem Z Φ κ r hZ hU hk hr hF hz) t

theorem myT_cong (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (a : ℝ) (m : ℤ) :
    Φ z (a + (m : ℝ) * myT Φ z) = Φ z a :=
  flow_shift_period Z Φ κ r hF hz (myT_mem Z Φ κ r hZ hU hk hr hF hz) a m

theorem myT_div (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) {a b : ℝ}
    (h : Φ z a = Φ z b) : ∃ m : ℤ, b - a = (m : ℝ) * myT Φ z := by
  have hd : Φ z (b - a) = z := flow_eq_diff Z Φ κ r hF hz h
  have hper : Φ z (myT Φ z) = z := myT_mem Z Φ κ r hZ hU hk hr hF hz
  have hpos : 0 < myT Φ z := myT_pos Z Φ κ r hZ hU hk hr hF hz
  have hρ0 : (0:ℝ) ≤ (b - a) - ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) :=
    Int.sub_floor_div_mul_nonneg (b - a) hpos
  have hρ1 : (b - a) - ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) < myT Φ z :=
    Int.sub_floor_div_mul_lt (b - a) hpos
  have hq : Φ z ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) = z :=
    flow_int_period Z Φ κ r hF hz hper ⌊(b - a) / myT Φ z⌋
  have hsum : (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z
      + ((b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) = b - a := by ring
  have hρeq : Φ z ((b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) = z := by
    have h1 : Φ z ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z
        + ((b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z)) = Φ z (b - a) := by
      rw [hsum]
    have h2 : Φ z ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z
        + ((b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z))
        = Φ (Φ z ((⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z))
            ((b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z) :=
      flow_shift Z Φ κ r hF hz _ _
    rw [h2, hq] at h1
    rw [hd] at h1
    exact h1
  by_cases h0 : (b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z = 0
  · refine ⟨⌊(b - a) / myT Φ z⌋, ?_⟩
    linarith
  · have hρpos : (0:ℝ) < (b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z :=
      lt_of_le_of_ne hρ0 (Ne.symm h0)
    have hle : myT Φ z ≤ (b - a) - (⌊(b - a) / myT Φ z⌋ : ℝ) * myT Φ z :=
      myT_le Z Φ κ r hZ hU hk hr hF hz _ hρpos hρeq
    linarith
-- p5: orbit relation and the geometric cores for clauses 5,6,7.

theorem my_min_le (T x : ℝ) (hT : 0 < T) (hx : |x| ≤ T) (m : ℤ) :
    min |x| (T - |x|) ≤ |x - (m : ℝ) * T| := by
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, zero_mul, sub_zero]
    exact min_le_left _ _
  · have hma : (1:ℝ) ≤ |(m:ℝ)| := by
      have hz : (1:ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast hz
    have hmul : |(m:ℝ) * T| = |(m:ℝ)| * T := by
      rw [abs_mul, abs_of_nonneg (le_of_lt hT)]
    have step1 : T ≤ |(m:ℝ)| * T := by
      have hbase : (1:ℝ) * T ≤ |(m:ℝ)| * T := mul_le_mul_of_nonneg_right hma (le_of_lt hT)
      rwa [one_mul] at hbase
    have step3 : |(m:ℝ)| * T - |x| ≤ |(m:ℝ) * T - x| := by
      rw [← hmul]
      exact abs_sub_abs_le_abs_sub _ _
    have key : T - |x| ≤ |x - (m:ℝ) * T| := by
      have h1 : T - |x| ≤ |(m:ℝ)| * T - |x| := by linarith
      have h2 : |(m:ℝ) * T - x| = |x - (m:ℝ) * T| := abs_sub_comm _ _
      linarith [h1, step3, h2]
    have hmin : min |x| (T - |x|) ≤ T - |x| := min_le_right _ _
    linarith

theorem my_cd_le (T s t : ℝ) (hT : 0 < T) (hs : |s - t| ≤ T) (m : ℤ) :
    mycd T s t ≤ |(t - s) - (m : ℝ) * T| := by
  have h1 : |t - s| = |s - t| := abs_sub_comm t s
  have h2 : mycd T s t = min |t - s| (T - |t - s|) := by
    rw [mycd_def, h1]
  rw [h2]
  have h3 : |t - s| ≤ T := by rw [h1]; exact hs
  exact my_min_le T (t - s) hT h3 m

def myRel (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (a b : Fin 3 → ℝ) : Prop :=
  ∃ t : ℝ, Φ a t = b

theorem myRel_refl (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {a : Fin 3 → ℝ} (ha : a ∈ Z) : myRel Z Φ a a :=
  ⟨0, flow_zero Z Φ κ r hF ha⟩

theorem myRel_symm (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {a b : Fin 3 → ℝ} (ha : a ∈ Z) (h : myRel Z Φ a b) :
    myRel Z Φ b a := by
  obtain ⟨t, ht⟩ := h
  refine ⟨-t, ?_⟩
  have h1 : Φ (Φ a t) (-t) = Φ a (t + -t) := flow_add Z Φ κ r hF ha t (-t)
  have h2 : t + -t = 0 := add_neg_cancel t
  rw [ht, h2, flow_zero Z Φ κ r hF ha] at h1
  exact h1

theorem myRel_trans (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {a b c : Fin 3 → ℝ} (ha : a ∈ Z) (h1 : myRel Z Φ a b)
    (h2 : myRel Z Φ b c) : myRel Z Φ a c := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  refine ⟨t + s, ?_⟩
  have key : Φ (Φ a t) s = Φ a (t + s) := flow_add Z Φ κ r hF ha t s
  rw [ht, hs] at key
  exact key.symm

theorem my_wrapped_step (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ myT Φ z) (ht : 0 ≤ t) (ht' : t ≤ myT Φ z) :
    ∃ v : ℝ, |v| = mycd (myT Φ z) s t ∧ Φ z (s + v) = Φ z t := by
  have hTpos : 0 < myT Φ z := myT_pos Z Φ κ r hZ hU hk hr hF hz
  have hper_sub : ∀ u : ℝ, Φ z (u - myT Φ z) = Φ z u := myT_per_sub Z Φ κ r hZ hU hk hr hF hz
  have hper_add : ∀ u : ℝ, Φ z (u + myT Φ z) = Φ z u := myT_per Z Φ κ r hZ hU hk hr hF hz
  by_cases hst : s ≤ t
  · have habs : |s - t| = t - s := by
      rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    have hst2 : 0 ≤ t - s := sub_nonneg.mpr hst
    by_cases hsmall : |s - t| ≤ myT Φ z - |s - t|
    · refine ⟨t - s, ?_, ?_⟩
      · have hthis : mycd (myT Φ z) s t = |s - t| := mycd_eq_abs (myT Φ z) s t hsmall
        rw [hthis, habs]
        exact abs_of_nonneg hst2
      · have : s + (t - s) = t := by ring
        rw [this]
    · have hsub2 : myT Φ z - |s - t| ≤ |s - t| := le_of_lt (not_le.1 hsmall)
      refine ⟨t - s - myT Φ z, ?_, ?_⟩
      · have hthis : mycd (myT Φ z) s t = myT Φ z - |s - t| := mycd_eq_sub (myT Φ z) s t hsub2
        rw [hthis, habs]
        have habs2 : |t - s - myT Φ z| = myT Φ z - (t - s) := by
          have eq : t - s - myT Φ z = -(myT Φ z - (t - s)) := by ring
          rw [eq, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ myT Φ z - (t - s))]
        exact habs2
      · have h1 : s + (t - s - myT Φ z) = t - myT Φ z := by ring
        rw [h1, hper_sub t]
  · have hts : t < s := lt_of_not_ge hst
    have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr (le_of_lt hts))
    by_cases hsmall : |s - t| ≤ myT Φ z - |s - t|
    · refine ⟨t - s, ?_, ?_⟩
      · have hthis : mycd (myT Φ z) s t = |s - t| := mycd_eq_abs (myT Φ z) s t hsmall
        rw [hthis, habs]
        have : |t - s| = s - t := by
          rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hts))]
        exact this
      · have : s + (t - s) = t := by ring
        rw [this]
    · have hsub2 : myT Φ z - |s - t| ≤ |s - t| := le_of_lt (not_le.1 hsmall)
      refine ⟨t - s + myT Φ z, ?_, ?_⟩
      · have hthis : mycd (myT Φ z) s t = myT Φ z - |s - t| := mycd_eq_sub (myT Φ z) s t hsub2
        rw [hthis, habs]
        have habs2 : |t - s + myT Φ z| = myT Φ z - (s - t) := by
          have eq : t - s + myT Φ z = myT Φ z - (s - t) := by ring
          rw [eq, abs_of_nonneg (by linarith : (0:ℝ) ≤ myT Φ z - (s - t))]
        exact habs2
      · have h1 : s + (t - s + myT Φ z) = t + myT Φ z := by ring
        rw [h1, hper_add t]

theorem my_iso1 (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ myT Φ z) (ht : 0 ≤ t) (ht' : t ≤ myT Φ z) :
    mygd (Φ z s) (Φ z t) ≤ mycd (myT Φ z) s t := by
  obtain ⟨v, hv, hper⟩ := my_wrapped_step Z Φ κ r hZ hU hk hr hF hz s t hs hs' ht ht'
  have hlip := flow_lip Z Φ κ r hU hF hr hz s (s + v)
  have hrew : Φ z (s + v) = Φ z t := hper
  rw [hrew] at hlip
  have habs : |s - (s + v)| = |v| := by
    have : s - (s + v) = -v := by ring
    rw [this, abs_neg]
  rw [habs, hv] at hlip
  exact hlip

theorem my_iso2 (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ myT Φ z) (ht : 0 ≤ t) (ht' : t ≤ myT Φ z)
    (hd : mycd (myT Φ z) s t ≤ r) :
    mycd (myT Φ z) s t ≤ mygd (Φ z s) (Φ z t) + κ * mycd (myT Φ z) s t ^ 2 := by
  obtain ⟨v, hv, hper⟩ := my_wrapped_step Z Φ κ r hZ hU hk hr hF hz s t hs hs' ht ht'
  have hmem : Φ z s ∈ Z := flow_mem Z Φ κ r hF hz s
  have hvr : |v| ≤ r := by rw [hv]; exact hd
  have hge := flow_step_ge Z Φ κ r hF hmem v hvr
  have key : Φ (Φ z s) v = Φ z (s + v) := flow_add Z Φ κ r hF hz s v
  rw [key, hper] at hge
  rw [hv] at hge
  have hv2 : v ^ 2 = mycd (myT Φ z) s t ^ 2 := by rw [← sq_abs, hv]
  rw [hv2] at hge
  exact hge

theorem my_c2cd_le_two_gd (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ myT Φ z) (ht : 0 ≤ t) (ht' : t ≤ myT Φ z)
    (hgd : mygd (Φ z s) (Φ z t) < r) :
    mycd (myT Φ z) s t ≤ 2 * mygd (Φ z s) (Φ z t) := by
  have hms : Φ z s ∈ Z := flow_mem Z Φ κ r hF hz s
  have hmt : Φ z t ∈ Z := flow_mem Z Φ κ r hF hz t
  obtain ⟨u, hu, hreach⟩ := flow_reach Z Φ κ r hF hms hmt hgd
  have key : Φ (Φ z s) u = Φ z (s + u) := flow_add Z Φ κ r hF hz s u
  rw [key] at hreach
  have hsh : Φ z (s + u) = Φ z t := hreach
  obtain ⟨m, hm⟩ := myT_div Z Φ κ r hZ hU hk hr hF hz hsh
  have hsub : |s - t| ≤ myT Φ z := abs_le.mpr ⟨by linarith, by linarith⟩
  have hle := my_cd_le (myT Φ z) s t (myT_pos Z Φ κ r hZ hU hk hr hF hz) hsub m
  have hcast : (t - s) - (m : ℝ) * myT Φ z = u := by linarith [hm]
  rw [hcast] at hle
  have hle2 : |u| ≤ 2 * mygd (Φ z s) (Φ z t) := hu
  linarith

theorem my_reach_rel (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {p w : Fin 3 → ℝ} (hp : p ∈ Z) (hw : w ∈ Z)
    (h : mygd p w < r) : myRel Z Φ p w := by
  obtain ⟨s, _, hs⟩ := flow_reach Z Φ κ r hF hp hw h
  exact ⟨s, hs⟩

theorem my_sep (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hF : c2Flow Z Φ κ r) {a b : Fin 3 → ℝ} (ha : a ∈ Z) (hb : b ∈ Z)
    (hne : ¬ myRel Z Φ a b) (s t : ℝ) :
    r ≤ mygd (Φ a s) (Φ b t) := by
  by_contra hc
  have hc2 : mygd (Φ a s) (Φ b t) < r := lt_of_not_ge hc
  have hms : Φ a s ∈ Z := flow_mem Z Φ κ r hF ha s
  have hmt : Φ b t ∈ Z := flow_mem Z Φ κ r hF hb t
  have h1 : myRel Z Φ (Φ a s) (Φ b t) := my_reach_rel Z Φ κ r hF hms hmt hc2
  have h2 : myRel Z Φ a (Φ a s) := ⟨s, rfl⟩
  have h3 : myRel Z Φ (Φ b t) b := myRel_symm Z Φ κ r hF hb ⟨t, rfl⟩
  have h4 : myRel Z Φ a (Φ b t) := myRel_trans Z Φ κ r hF ha h2 h1
  have h5 : myRel Z Φ a b := myRel_trans Z Φ κ r hF ha h4 h3
  exact hne h5
-- p6: finitely many orbit representatives covering Z, pairwise on distinct orbits.

def myKept (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (m : ℕ) (q : ℕ → Fin 3 → ℝ) (i : ℕ) : Prop :=
  i < m ∧ ∀ k < i, ¬ myRel Z Φ (q k) (q i)

def myS (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (m : ℕ) (q : ℕ → Fin 3 → ℝ) : Set ℕ :=
  {i | myKept Z Φ m q i}

theorem myS_mem (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (m : ℕ) (q : ℕ → Fin 3 → ℝ) (i : ℕ) :
    i ∈ myS Z Φ m q ↔ myKept Z Φ m q i := by
  simp [myS]

theorem my_fin_reps (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) (m : ℕ) (q : ℕ → Fin 3 → ℝ)
    (hq : ∀ i < m, q i ∈ Z) (hcover : ∀ w ∈ Z, ∃ i < m, mygd w (q i) < r) :
    ∃ (n : ℕ) (z : Fin n → Fin 3 → ℝ), (∀ j, z j ∈ Z) ∧
      (∀ j k, j ≠ k → ¬ myRel Z Φ (z j) (z k)) ∧ (∀ w ∈ Z, ∃ j, myRel Z Φ (z j) w) := by
  classical
  have hP : ∀ w : Fin 3 → ℝ, w ∈ Z → ∃ i, i < m ∧ myRel Z Φ (q i) w := by
    intro w hw
    obtain ⟨i, hi, hgd⟩ := hcover w hw
    have hgdi : mygd (q i) w < r := by rw [mygd_comm]; exact hgd
    exact ⟨i, hi, my_reach_rel Z Φ κ r hF (hq i hi) hw hgdi⟩
  have claim1 : ∀ w : Fin 3 → ℝ, ∀ hw : w ∈ Z, myKept Z Φ m q (Nat.find (hP w hw)) := by
    intro w hw
    have hspec := Nat.find_spec (hP w hw)
    refine ⟨hspec.1, ?_⟩
    intro k hk hrel
    have hkm : k < m := lt_trans hk hspec.1
    have htrans : myRel Z Φ (q k) w :=
      myRel_trans Z Φ κ r hF (hq k hkm) hrel hspec.2
    exact Nat.find_min (hP w hw) hk ⟨hkm, htrans⟩
  have claim2 : ∀ i j : ℕ, myKept Z Φ m q i → myKept Z Φ m q j → i ≠ j → ¬ myRel Z Φ (q i) (q j) := by
    intro i j hi hj hne hrel
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj.2 i hlt hrel
    · have hrel2 : myRel Z Φ (q j) (q i) := myRel_symm Z Φ κ r hF (hq i hi.1) hrel
      exact hi.2 j hgt hrel2
  have hSfin : (myS Z Φ m q).Finite := by
    apply (Set.finite_Icc 0 m).subset
    intro i hi
    exact ⟨Nat.zero_le i, le_of_lt ((myS_mem Z Φ m q i).1 hi).1⟩
  let K : Finset ℕ := hSfin.toFinset
  have hKmem : ∀ i, i ∈ K ↔ myKept Z Φ m q i := by
    intro i
    rw [hSfin.mem_toFinset]
    exact myS_mem Z Φ m q i
  let n : ℕ := K.card
  let e : K ≃ Fin n := Finset.equivFin K
  let z : Fin n → Fin 3 → ℝ := fun j => q (e.symm j).val
  refine ⟨n, z, ?_, ?_, ?_⟩
  · intro j
    have hmem : (e.symm j).val ∈ K := (e.symm j).property
    exact hq _ (hKmem _ |>.1 hmem).1
  · intro j k hjk
    have hval : (e.symm j).val ≠ (e.symm k).val := by
      intro hc
      exact hjk (e.symm.injective (Subtype.ext hc))
    exact claim2 _ _ (hKmem _ |>.1 (e.symm j).property) (hKmem _ |>.1 (e.symm k).property) hval
  · intro w hw
    have hspec := Nat.find_spec (hP w hw)
    have hkept : myKept Z Φ m q (Nat.find (hP w hw)) := claim1 w hw
    have hmem : Nat.find (hP w hw) ∈ K := (hKmem _).2 hkept
    refine ⟨e ⟨Nat.find (hP w hw), hmem⟩, ?_⟩
    have h1 : e.symm (e ⟨Nat.find (hP w hw), hmem⟩) = ⟨Nat.find (hP w hw), hmem⟩ :=
      e.symm_apply_apply _
    have hrew : z (e ⟨Nat.find (hP w hw), hmem⟩) = q (Nat.find (hP w hw)) := by
      have h2 : z (e ⟨Nat.find (hP w hw), hmem⟩) = q (e.symm (e ⟨Nat.find (hP w hw), hmem⟩)).val := rfl
      simp [h2, h1]
    rw [hrew]
    exact hspec.2
-- p7: mod reduction, finite cover, and assembly of the arc system.

theorem my_mod_reduce (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) {z : Fin 3 → ℝ} (hz : z ∈ Z) (t : ℝ) :
    ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ myT Φ z ∧ Φ z t' = Φ z t := by
  have hTpos : 0 < myT Φ z := myT_pos Z Φ κ r hZ hU hk hr hF hz
  have hper : Φ z ((⌊t / myT Φ z⌋ : ℝ) * myT Φ z) = z :=
    flow_int_period Z Φ κ r hF hz (myT_mem Z Φ κ r hZ hU hk hr hF hz) ⌊t / myT Φ z⌋
  refine ⟨t - (⌊t / myT Φ z⌋ : ℝ) * myT Φ z, Int.sub_floor_div_mul_nonneg t hTpos,
    le_of_lt (Int.sub_floor_div_mul_lt t hTpos), ?_⟩
  have hadd := flow_add Z Φ κ r hF hz ((⌊t / myT Φ z⌋ : ℝ) * myT Φ z)
    (t - (⌊t / myT Φ z⌋ : ℝ) * myT Φ z)
  have hsum : (⌊t / myT Φ z⌋ : ℝ) * myT Φ z + (t - (⌊t / myT Φ z⌋ : ℝ) * myT Φ z) = t := by ring
  rw [hsum] at hadd
  rw [hper] at hadd
  exact hadd

theorem my_finite_cover (Z : Set (Fin 3 → ℝ)) (r : ℝ) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1)
    (hZ : IsCompact Z) (hr : 0 < r) :
    ∃ (m : ℕ) (q : ℕ → Fin 3 → ℝ), (∀ i < m, q i ∈ Z) ∧ (∀ w ∈ Z, ∃ i < m, mygd w (q i) < r) := by
  let t : ↥Z → Set (Fin 3 → ℝ) := fun z => {w | mygd z.val w < r}
  have hop : ∀ i : ↥Z, IsOpen (t i) := fun z => mygd_lt_open z.val r
  have hsub : Z ⊆ ⋃ i : ↥Z, t i := by
    intro w hw
    have hself : mygd w w = 0 := mygd_self w (hU w hw)
    exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, Set.mem_setOf.2 (by rw [hself]; exact hr)⟩
  obtain ⟨u, hu⟩ := hZ.elim_finite_subcover t hop hsub
  let e : u ≃ Fin u.card := Finset.equivFin u
  let q : ℕ → Fin 3 → ℝ := fun i =>
    if h : i < u.card then ((e.symm ⟨i, h⟩).val).val else 0
  refine ⟨u.card, q, ?_, ?_⟩
  · intro i hi
    have hqi : q i = ((e.symm ⟨i, hi⟩).val).val := by simp [q, hi]
    rw [hqi]
    exact ((e.symm ⟨i, hi⟩).val).property
  · intro w hw
    obtain ⟨i, hiu, hti⟩ := Set.mem_iUnion₂.1 (hu hw)
    have hgd : mygd i.val w < r := Set.mem_setOf.1 hti
    have hq : q (e ⟨i, hiu⟩).val = i.val := by
      have h2 : e.symm (e ⟨i, hiu⟩) = ⟨i, hiu⟩ := e.symm_apply_apply _
      simp [q, dif_pos (e ⟨i, hiu⟩).isLt, h2]
    refine ⟨(e ⟨i, hiu⟩).val, (e ⟨i, hiu⟩).isLt, ?_⟩
    rw [hq]
    rw [mygd_comm]
    exact hgd

theorem my_arc_system (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) (n : ℕ) (z : Fin n → Fin 3 → ℝ)
    (hz : ∀ j, z j ∈ Z) (hsep : ∀ j k, j ≠ k → ¬ myRel Z Φ (z j) (z k))
    (hcov : ∀ w ∈ Z, ∃ j, myRel Z Φ (z j) w) :
    c2ArcSystem Z (∑ j, myT Φ (z j)) κ r n (fun j t => Φ (z j) t) (fun j => myT Φ (z j)) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact myT_pos Z Φ κ r hZ hU hk hr hF (hz j)
  · intro j
    exact (myT_mem Z Φ κ r hZ hU hk hr hF (hz j)).trans (flow_zero Z Φ κ r hF (hz j)).symm
  · intro j t _ _; exact flow_mem Z Φ κ r hF (hz j) t
  · intro w hw
    obtain ⟨j, hj⟩ := hcov w hw
    obtain ⟨t0, ht0⟩ := hj
    obtain ⟨t', ht'0, ht'1, ht'2⟩ := my_mod_reduce Z Φ κ r hZ hU hk hr hF (hz j) t0
    exact ⟨j, t', ht'0, ht'1, ht'2.trans ht0⟩
  · intro j s t hs hs' ht ht'
    exact ⟨my_iso1 Z Φ κ r hZ hU hk hr hF (hz j) s t hs hs' ht ht',
      fun hd => my_iso2 Z Φ κ r hZ hU hk hr hF (hz j) s t hs hs' ht ht' hd⟩
  · intro j k s t hs hs' ht ht' hgd
    by_cases hjk : j = k
    · refine ⟨hjk, ?_⟩
      rw [← hjk] at ht' hgd
      rw [← hjk]
      exact my_c2cd_le_two_gd Z Φ κ r hZ hU hk hr hF (hz j) s t hs hs' ht ht' hgd
    · exact absurd hgd (not_lt.mpr (my_sep Z Φ κ r hF (hz j) (hz k) (hsep j k hjk) s t))

theorem main (Z : Set (Fin 3 → ℝ)) (Φ : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (κ r : ℝ)
    (hZ : IsCompact Z) (hU : ∀ z ∈ Z, z ⬝ᵥ z = 1) (hk : 0 ≤ κ) (hr : 0 < r)
    (hF : c2Flow Z Φ κ r) :
    ∃ (κ' r' : ℝ) (n : ℕ) (γ : Fin n → ℝ → Fin 3 → ℝ) (len : Fin n → ℝ), 0 ≤ κ' ∧ 0 < r' ∧
      c2ArcSystem Z (∑ j, len j) κ' r' n γ len := by
  obtain ⟨m, q, hq, hcover⟩ := my_finite_cover Z r hU hZ hr
  obtain ⟨n, z, hz, hsep, hcov⟩ := my_fin_reps Z Φ κ r hZ hU hk hr hF m q hq hcover
  refine ⟨κ, r, n, (fun j t => Φ (z j) t), (fun j => myT Φ (z j)), hk, hr, ?_⟩
  exact my_arc_system Z Φ κ r hZ hU hk hr hF n z hz hsep hcov


end SphereLib.Internal.Service.lean_service.C2CELLS2_whole_c2_layout_c2_arcs_ar_loops
