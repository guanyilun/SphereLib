import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_far_fa_arc of blueprint POLYCELLS2_pl_core_pc_far -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.ArcInteriorDotBound

noncomputable def arcSin (A B : ℝ) (x : ℝ) : ℝ := A * Real.cos x + B * Real.sin x

theorem hasDerivAt_eq {f : ℝ → ℝ} {d₁ d₂ : ℝ} {x : ℝ} (h : HasDerivAt f d₁ x) (he : d₁ = d₂) :
    HasDerivAt f d₂ x := by rw [← he]; exact h

theorem arcSin_deriv (A B x : ℝ) : HasDerivAt (arcSin A B) (-A * Real.sin x + B * Real.cos x) x := by
  have h : HasDerivAt (fun x => A * Real.cos x + B * Real.sin x) (A * (-Real.sin x) + B * Real.cos x) x :=
    ((Real.hasDerivAt_cos x).const_mul A).add ((Real.hasDerivAt_sin x).const_mul B)
  have h2 : HasDerivAt (arcSin A B) (A * (-Real.sin x) + B * Real.cos x) x := by
    show HasDerivAt (fun x => A * Real.cos x + B * Real.sin x) _ x
    exact h
  exact hasDerivAt_eq h2 (by ring)

theorem arcSin_deriv2 (A B x : ℝ) :
    HasDerivAt (fun x => -A * Real.sin x + B * Real.cos x) (-A * Real.cos x - B * Real.sin x) x := by
  have h : HasDerivAt (fun x => (-A) * Real.sin x + B * Real.cos x)
      ((-A) * Real.cos x + B * (-Real.sin x)) x :=
    ((Real.hasDerivAt_sin x).const_mul (-A)).add ((Real.hasDerivAt_cos x).const_mul B)
  have h2 : HasDerivAt (fun x => -A * Real.sin x + B * Real.cos x)
      ((-A) * Real.cos x + B * (-Real.sin x)) x := by
    show HasDerivAt (fun x => (-A) * Real.sin x + B * Real.cos x) _ x
    exact h
  exact hasDerivAt_eq h2 (by ring)

theorem arcSin_zero (A B : ℝ) : arcSin A B 0 = A := by simp [arcSin]

theorem arcSin_cont (A B : ℝ) : Continuous (arcSin A B) := by
  show Continuous (fun x => A * Real.cos x + B * Real.sin x)
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

theorem arcSin_nonneg (A B L : ℝ) (hL0 : 0 ≤ L) (hLpi : L < Real.pi)
    (hA : 0 ≤ A) (hBL : 0 ≤ A * Real.cos L + B * Real.sin L) :
    ∀ x, 0 ≤ x → x ≤ L → 0 ≤ arcSin A B x := by
  have hf0 : arcSin A B 0 = A := arcSin_zero A B
  have hfL : arcSin A B L = A * Real.cos L + B * Real.sin L := rfl
  have hcont : Continuous (arcSin A B) := arcSin_cont A B
  intro x hx0 hxL
  by_contra hneg
  have hxlt : arcSin A B x < 0 := lt_of_not_ge hneg
  have hne0 : x ≠ 0 := by rintro rfl; rw [hf0] at hxlt; linarith
  have hneL : x ≠ L := by rintro rfl; rw [hfL] at hxlt; linarith
  have hmem1 : (0:ℝ) ∈ Set.Icc (arcSin A B x) (arcSin A B 0) := by
    constructor
    · linarith
    · rw [hf0]; exact hA
  have him1 : (0:ℝ) ∈ (arcSin A B) '' Set.Icc 0 x :=
    intermediate_value_Icc' (show (0:ℝ) ≤ x by linarith) hcont.continuousOn hmem1
  have him1' : ∃ x₁, x₁ ∈ Set.Icc 0 x ∧ arcSin A B x₁ = 0 :=
    (Set.mem_image _ _ _).1 him1
  obtain ⟨x₁, hx₁, hfx₁⟩ := him1' 
  have hmem2 : (0:ℝ) ∈ Set.Icc (arcSin A B x) (arcSin A B L) := by
    constructor
    · linarith
    · rw [hfL]; exact hBL
  have him2 : (0:ℝ) ∈ (arcSin A B) '' Set.Icc x L :=
    intermediate_value_Icc (show x ≤ L by linarith) hcont.continuousOn hmem2
  have him2' : ∃ x₂, x₂ ∈ Set.Icc x L ∧ arcSin A B x₂ = 0 :=
    (Set.mem_image _ _ _).1 him2
  obtain ⟨x₂, hx₂, hfx₂⟩ := him2' 
  have hx₁a : 0 ≤ x₁ := hx₁.1
  have hx₁b : x₁ ≤ x := hx₁.2
  have hx₂a : x ≤ x₂ := hx₂.1
  have hx₂b : x₂ ≤ L := hx₂.2
  have hle12 : x₁ ≤ x₂ := by linarith
  have hne12 : x₁ ≠ x₂ := by
    intro heq
    have hxeq : x = x₁ := by linarith
    have : arcSin A B x = 0 := by rw [hxeq]; exact hfx₁
    linarith
  have hlt12 : x₁ < x₂ := lt_of_le_of_ne hle12 hne12
  have e1 : A * Real.cos x₁ = -B * Real.sin x₁ := by
    have := congrArg id hfx₁
    simp only [arcSin, id_eq] at this
    linarith
  have e2 : A * Real.cos x₂ = -B * Real.sin x₂ := by
    have := congrArg id hfx₂
    simp only [arcSin, id_eq] at this
    linarith
  have e1' : B * Real.sin x₁ = -A * Real.cos x₁ := by linarith
  have e2' : B * Real.sin x₂ = -A * Real.cos x₂ := by linarith
  have hsA : A * Real.sin (x₁ - x₂) = 0 := by
    rw [Real.sin_sub]
    calc A * (Real.sin x₁ * Real.cos x₂ - Real.cos x₁ * Real.sin x₂)
        = (A * Real.cos x₂) * Real.sin x₁ - (A * Real.cos x₁) * Real.sin x₂ := by ring
      _ = (-B * Real.sin x₂) * Real.sin x₁ - (-B * Real.sin x₁) * Real.sin x₂ := by rw [e2, e1]
      _ = 0 := by ring
  have hsB : B * Real.sin (x₁ - x₂) = 0 := by
    rw [Real.sin_sub]
    calc B * (Real.sin x₁ * Real.cos x₂ - Real.cos x₁ * Real.sin x₂)
        = (B * Real.sin x₁) * Real.cos x₂ - (B * Real.sin x₂) * Real.cos x₁ := by ring
      _ = (-A * Real.cos x₁) * Real.cos x₂ - (-A * Real.cos x₂) * Real.cos x₁ := by rw [e1', e2']
      _ = 0 := by ring
  have hsin : Real.sin (x₁ - x₂) = 0 := by
    by_contra hn
    have hA0 : A = 0 := by
      rcases mul_eq_zero.1 hsA with h | h
      · exact h
      · exact absurd h hn
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 hsB with h | h
      · exact h
      · exact absurd h hn
    rw [hA0, hB0] at hxlt
    simp only [arcSin, zero_mul, add_zero] at hxlt
    exact (lt_irrefl _ hxlt)
  have hbd : -Real.pi < x₁ - x₂ ∧ x₁ - x₂ < Real.pi := by constructor <;> linarith
  have : x₁ - x₂ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hbd.1 hbd.2).1 hsin
  linarith

theorem sinusoid_min_le (A B L s : ℝ)
    (hs0 : 0 ≤ s) (hsL : s ≤ L) (hL0 : 0 ≤ L) (hLpi : L < Real.pi)
    (hA : 0 ≤ A) (hBL : 0 ≤ A * Real.cos L + B * Real.sin L) :
    min A (A * Real.cos L + B * Real.sin L) ≤ A * Real.cos s + B * Real.sin s := by
  have hf0 : arcSin A B 0 = A := arcSin_zero A B
  have hfL : arcSin A B L = A * Real.cos L + B * Real.sin L := rfl
  have hnonneg : ∀ x, 0 ≤ x → x ≤ L → 0 ≤ arcSin A B x := arcSin_nonneg A B L hL0 hLpi hA hBL
  have hcont : Continuous (arcSin A B) := arcSin_cont A B
  have hconc : ConcaveOn ℝ (Set.Icc 0 L) (arcSin A B) :=
    concaveOn_of_hasDerivWithinAt2_nonpos
      (convex_Icc 0 L)
      (f' := fun x => -A * Real.sin x + B * Real.cos x)
      (f'' := fun x => -A * Real.cos x - B * Real.sin x)
      hcont.continuousOn
      (fun x _hx => (arcSin_deriv A B x).hasDerivWithinAt)
      (fun x _hx => (arcSin_deriv2 A B x).hasDerivWithinAt)
      (fun x hx => by
        have hxc : x ∈ Set.Icc 0 L := interior_subset hx
        have := hnonneg x hxc.1 hxc.2
        show -A * Real.cos x - B * Real.sin x ≤ 0
        simp only [arcSin] at this
        linarith)
  by_cases hLz : L = 0
  · subst hLz
    have : s = 0 := by linarith
    subst this
    simp [Real.cos_zero, Real.sin_zero]
  · have hLp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
    have ht0 : 0 ≤ s / L := div_nonneg hs0 hL0
    have ht1 : s / L ≤ 1 := (div_le_one hLp).2 hsL
    have hcombo : (1 - s / L) • (0:ℝ) + (s / L) • L = s := by
      simp only [smul_eq_mul]
      have : (1 - s / L) * 0 + (s / L) * L = s / L * L := by ring
      rw [this]
      exact div_mul_cancel₀ s (Ne.symm (ne_of_lt hLp))
    have hchord : (1 - s / L) * A + (s / L) * (A * Real.cos L + B * Real.sin L)
        ≤ A * Real.cos s + B * Real.sin s := by
      have h := hconc.2 (Set.left_mem_Icc.mpr hL0) (Set.right_mem_Icc.mpr hL0)
        (sub_nonneg.mpr ht1) ht0 (show (1 - s / L) + s / L = 1 by ring)
      rw [hcombo] at h
      simp only [smul_eq_mul] at h
      rw [hf0, hfL] at h
      exact h
    have hmin : min A (A * Real.cos L + B * Real.sin L)
        ≤ (1 - s / L) * A + (s / L) * (A * Real.cos L + B * Real.sin L) := by
      have h1 : min A (A * Real.cos L + B * Real.sin L)
          = (1 - s / L) * min A (A * Real.cos L + B * Real.sin L)
            + (s / L) * min A (A * Real.cos L + B * Real.sin L) := by ring
      rw [h1]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)
    linarith

/-! ---------- geometry ---------- -/

theorem dot_zero (w : Fin 3 → ℝ) : w ⬝ᵥ (0 : Fin 3 → ℝ) = 0 := by
  show (∑ i : Fin 3, w i * (0 : Fin 3 → ℝ) i) = 0
  simp

theorem main :
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (i j : Fin (n + 3)) (s : ℝ), 0 ≤ s → s ≤ pgLen n v i →
      min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i)) ≤ pgNrm n v j ⬝ᵥ pgPt n v i s := by
  intro n v hp i j s hs0 hsL
  have hunit : ∀ k : Fin (n + 3), v k ⬝ᵥ v k = 1 := hp.2.1
  have hleft : ∀ (k l : Fin (n + 3)), 0 ≤ Matrix.det ![v k, v (finRotate (n + 3) k), v l] := hp.2.2.1
  have hturn : ∀ k : Fin (n + 3), 0 < Matrix.det ![v k, v (finRotate (n + 3) k),
      v (finRotate (n + 3) (finRotate (n + 3) k))] := hp.2.2.2.1
  have hNrm : ∀ k : Fin (n + 3), pgNrm n v k =
      (Real.sqrt (crossProduct (v k) (v (finRotate (n + 3) k)) ⬝ᵥ crossProduct (v k) (v (finRotate (n + 3) k))))⁻¹ •
        crossProduct (v k) (v (finRotate (n + 3) k)) := fun k => rfl
  have hTng : ∀ k : Fin (n + 3), pgTng n v k = crossProduct (pgNrm n v k) (v k) := fun k => rfl
  have hLen : pgLen n v i = Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := rfl
  have hPt : ∀ t : ℝ, pgPt n v i t = Real.cos t • v i + Real.sin t • pgTng n v i := fun t => rfl
  -- (A) the pairing with the normal is a sinusoid in t
  have hdot : ∀ t : ℝ, pgNrm n v j ⬝ᵥ pgPt n v i t
      = (pgNrm n v j ⬝ᵥ v i) * Real.cos t + (pgNrm n v j ⬝ᵥ pgTng n v i) * Real.sin t := by
    intro t
    rw [hPt t, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  -- (B) c = v i · v(i+1) has |c| < 1
  have hcrosspos : ∀ k : Fin (n + 3), 0 < crossProduct (v k) (v (finRotate (n + 3) k)) ⬝ᵥ
      crossProduct (v k) (v (finRotate (n + 3) k)) := by
    intro k
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v k hturn)
  have hsq : crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ crossProduct (v i) (v (finRotate (n + 3) i))
      = 1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 := by
    rw [cross_dot_cross, hunit i, hunit (finRotate (n + 3) i),
      dotProduct_comm (v i) (v (finRotate (n + 3) i))]
    ring
  have hcsq : (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 < 1 := by
    nlinarith [hcrosspos i, hsq]
  have habs : |v i ⬝ᵥ v (finRotate (n + 3) i)| < 1 :=
    abs_lt_of_sq_lt_sq (show (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 < (1:ℝ) ^ 2 by nlinarith [hcsq])
      (by norm_num)
  have hcneg : -1 < v i ⬝ᵥ v (finRotate (n + 3) i) := by
    rcases le_total 0 (v i ⬝ᵥ v (finRotate (n + 3) i)) with h | h
    · linarith
    · have h2 : -(v i ⬝ᵥ v (finRotate (n + 3) i)) ≤ |v i ⬝ᵥ v (finRotate (n + 3) i)| := neg_le_abs _
      linarith
  have hc1lt : v i ⬝ᵥ v (finRotate (n + 3) i) < 1 := by
    have h2 : v i ⬝ᵥ v (finRotate (n + 3) i) ≤ |v i ⬝ᵥ v (finRotate (n + 3) i)| := le_abs_self _
    linarith
  have hc1 : v i ⬝ᵥ v (finRotate (n + 3) i) ≤ 1 := by linarith
  have hcneg' : -1 ≤ v i ⬝ᵥ v (finRotate (n + 3) i) := by linarith
  -- (C) length facts
  have hL0 : 0 ≤ pgLen n v i := by rw [hLen]; exact Real.arccos_nonneg _
  have hLpi : pgLen n v i < Real.pi := by
    rw [hLen]
    exact Real.arccos_lt_pi.2 hcneg
  have hcosL : Real.cos (pgLen n v i) = v i ⬝ᵥ v (finRotate (n + 3) i) := by
    rw [hLen]
    exact Real.cos_arccos hcneg' hc1
  have hsinL : Real.sin (pgLen n v i) = Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2) := by
    rw [hLen]
    exact Real.sin_arccos _
  have hsqrtne : Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2) ≠ 0 := by
    have h : (0:ℝ) < 1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2 := by nlinarith
    exact Real.sqrt_ne_zero'.mpr h
  -- (D) triple product: (v i × v1) × v i = v1 - c • v i
  have hcross : crossProduct (crossProduct (v i) (v (finRotate (n + 3) i))) (v i)
      = v (finRotate (n + 3) i) - (v i ⬝ᵥ v (finRotate (n + 3) i)) • v i := by
    rw [cross_cross_eq_smul_sub_smul, hunit i, one_smul,
      dotProduct_comm (v (finRotate (n + 3) i)) (v i)]
  -- (E) the tangent
  have hTng2 : pgTng n v i =
      (Real.sqrt (1 - (v i ⬝ᵥ v (finRotate (n + 3) i)) ^ 2))⁻¹ •
        (v (finRotate (n + 3) i) - (v i ⬝ᵥ v (finRotate (n + 3) i)) • v i) := by
    rw [hTng i, hNrm i,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.pf_cross_smul_left,
      hsq, hcross]
  -- (F) the endpoint is the next vertex
  have hptEnd : pgPt n v i (pgLen n v i) = v (finRotate (n + 3) i) := by
    rw [hPt (pgLen n v i), hcosL, hsinL, hTng2, ← mul_smul, mul_inv_cancel₀ hsqrtne, one_smul]
    rw [add_sub_cancel]
  -- (G) both endpoint pairings are nonnegative (det hypothesis)
  have hA : 0 ≤ pgNrm n v j ⬝ᵥ v i := by
    have hd := hleft j i
    have key := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.det_norm_pgNrm n v j (v i) hturn
    rw [key] at hd
    exact nonneg_of_mul_nonneg_right hd (Real.sqrt_pos.mpr (hcrosspos _))
  have hAL : 0 ≤ pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i) := by
    have hd := hleft j (finRotate (n + 3) i)
    have key := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.det_norm_pgNrm n v j
      (v (finRotate (n + 3) i)) hturn
    rw [key] at hd
    exact nonneg_of_mul_nonneg_right hd (Real.sqrt_pos.mpr (hcrosspos _))
  have hBL : 0 ≤ (pgNrm n v j ⬝ᵥ v i) * Real.cos (pgLen n v i)
      + (pgNrm n v j ⬝ᵥ pgTng n v i) * Real.sin (pgLen n v i) := by
    have h := hdot (pgLen n v i)
    rw [hptEnd] at h
    rw [← h]
    exact hAL
  have key : min (pgNrm n v j ⬝ᵥ v i) (pgNrm n v j ⬝ᵥ v (finRotate (n + 3) i))
      = min (pgNrm n v j ⬝ᵥ v i)
        ((pgNrm n v j ⬝ᵥ v i) * Real.cos (pgLen n v i) + (pgNrm n v j ⬝ᵥ pgTng n v i) * Real.sin (pgLen n v i)) := by
    rw [← hdot (pgLen n v i), hptEnd]
  have hs : min (pgNrm n v j ⬝ᵥ v i)
        ((pgNrm n v j ⬝ᵥ v i) * Real.cos (pgLen n v i) + (pgNrm n v j ⬝ᵥ pgTng n v i) * Real.sin (pgLen n v i))
      ≤ (pgNrm n v j ⬝ᵥ v i) * Real.cos s + (pgNrm n v j ⬝ᵥ pgTng n v i) * Real.sin s :=
    sinusoid_min_le _ _ _ _ hs0 hsL hL0 hLpi hA hBL
  rw [key, hdot s]
  exact hs


end SphereLib.Internal.Region.ConvexPolygonCellCondition.ArcInteriorDotBound
