import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Region.RegionShellPlungeLaw
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.ComplementCellCondition
import SphereLib.Internal.Region.UnionCrossingBound
import SphereLib.Internal.Region.SeparatedUnionCellCondition
open Matrix

/-! leaf CAPHOLESLAW_whole of blueprint CAPHOLESLAW -/

namespace SphereLib.Internal.Region.CapWithHolesPlungeLaw.CapWithHolesCountLaw

-- ==== /home/yilung/work/projects/riemann/out/agent-sh/fronts/lean_service/work/CAPHOLESLAW_whole/parts/p1_helpers.lean
theorem unit_sum (c : Fin 3 → ℝ) (hc : c ⬝ᵥ c = 1) : (∑ i : Fin 3, c i ^ 2) = 1 := by
  have h : c ⬝ᵥ c = ∑ i : Fin 3, c i ^ 2 := by simp only [dotProduct, pow_two]
  rw [← hc, h]

theorem arccos_mem (t : ℝ) : (0:ℝ) ≤ Real.arccos t ∧ Real.arccos t ≤ Real.pi :=
  ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩

theorem dot_le_one (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    -(1:ℝ) ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 := by
  have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_abs_le_one x y hx hy
  exact abs_le.mp h

theorem cos_le_arccos (t Θ : ℝ) (ht : -1 ≤ t) (ht1 : t ≤ 1) (hΘ : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi) :
    Real.cos Θ ≤ t ↔ Real.arccos t ≤ Θ := by
  have h1 : Real.cos (Real.arccos t) = t := Real.cos_arccos ht ht1
  constructor
  · intro h
    have h2 : Real.cos Θ ≤ Real.cos (Real.arccos t) := by rw [h1]; exact h
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hΘ, hΘ1⟩ (arccos_mem t)).mp h2
  · intro h
    have h2 : Real.cos Θ ≤ Real.cos (Real.arccos t) :=
      (Real.strictAntiOn_cos.le_iff_ge ⟨hΘ, hΘ1⟩ (arccos_mem t)).mpr h
    rw [h1] at h2
    exact h2

theorem lt_arccos_of_lt_cos (t Θ : ℝ) (ht : -1 ≤ t) (ht1 : t ≤ 1) (hΘ : 0 ≤ Θ) (hΘ1 : Θ ≤ Real.pi)
    (h : t < Real.cos Θ) : Θ < Real.arccos t := by
  have hne : ¬ Real.arccos t ≤ Θ := by
    intro hh
    have := (cos_le_arccos t Θ ht ht1 hΘ hΘ1).mpr hh
    linarith
  linarith [arccos_mem t]

theorem dot_comm2 (x y : Fin 3 → ℝ) : x ⬝ᵥ y = y ⬝ᵥ x :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm x y

-- ==== /home/yilung/work/projects/riemann/out/agent-sh/fronts/lean_service/work/CAPHOLESLAW_whole/parts/p3_sep.lean
-- vector form of the outside-hole separation (from earlier session, proven)
theorem vec_out_hole (x y a b : Fin 3 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (Θ₀ Θi : ℝ) (hΘ₀0 : 0 < Θ₀) (hΘ₀π : Θ₀ ≤ Real.pi) (hΘi0 : 0 ≤ Θi) (hΘiπ : Θi ≤ Real.pi)
    (hout : x ⬝ᵥ a < Real.cos Θ₀) (hin : Real.cos Θi ≤ y ⬝ᵥ b)
    (hgap : Real.arccos (a ⬝ᵥ b) + Θi < Θ₀) :
    Θ₀ - Real.arccos (a ⬝ᵥ b) - Θi ≤ Real.arccos (x ⬝ᵥ y) := by
  have dxy := dot_le_one x y hx hy
  have dxa := dot_le_one x a hx ha
  have dyb := dot_le_one y b hy hb
  have hθ : Θ₀ < Real.arccos (x ⬝ᵥ a) :=
    lt_arccos_of_lt_cos (x ⬝ᵥ a) Θ₀ dxa.1 dxa.2 (le_of_lt hΘ₀0) hΘ₀π hout
  have hi : Real.arccos (y ⬝ᵥ b) ≤ Θi :=
    (cos_le_arccos (y ⬝ᵥ b) Θi dyb.1 dyb.2 hΘi0 hΘiπ).mp hin
  have t1 : Real.arccos (y ⬝ᵥ a) ≤ Real.arccos (y ⬝ᵥ b) + Real.arccos (b ⬝ᵥ a) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle y a b hy ha hb
  rw [dot_comm2 b a] at t1
  have t2 : Real.arccos (x ⬝ᵥ a) ≤ Real.arccos (x ⬝ᵥ y) + Real.arccos (y ⬝ᵥ a) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.arccos_triangle x a y hx ha hy
  linarith

-- set-level: separation between the outer-cap complement and a hole
theorem gapA_sd {k : ℕ} (c₀ : Fin 3 → ℝ) (Θ₀ : ℝ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ)
    (hc₀ : c₀ ⬝ᵥ c₀ = 1) (hunit : ∀ t : Fin k, c t ⬝ᵥ c t = 1)
    (i : Fin k) (p q : ℝ × ℝ)
    (hΘ₀0 : 0 < Θ₀) (hΘ₀π : Θ₀ ≤ Real.pi) (hΘi0 : 0 ≤ Θ i) (hΘiπ : Θ i ≤ Real.pi)
    (hout : SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ < Real.cos Θ₀)
    (hin : Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere q.1 q.2 ⬝ᵥ c i)
    (hgap : Real.arccos (c₀ ⬝ᵥ c i) + Θ i < Θ₀) :
    Θ₀ - Real.arccos (c₀ ⬝ᵥ c i) - Θ i ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 := by
  have h := vec_out_hole (SphereLib.Slepian.toSphere p.1 p.2) (SphereLib.Slepian.toSphere q.1 q.2)
    c₀ (c i)
    (SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.ts_norm p.1 p.2)
    (SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.ts_norm q.1 q.2)
    hc₀ (hunit i) Θ₀ (Θ i) hΘ₀0 hΘ₀π hΘi0 hΘiπ hout hin hgap
  rw [← SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.sd_dot] at h
  exact h

-- ==== /home/yilung/work/projects/riemann/out/agent-sh/fronts/lean_service/work/CAPHOLESLAW_whole/parts/p9_main.lean
theorem main :
    ∀ (k : ℕ) (c₀ : Fin 3 → ℝ) (Θ₀ : ℝ) (c : Fin k → Fin 3 → ℝ) (Θ : Fin k → ℝ),
      c₀ ⬝ᵥ c₀ = 1 → (∀ i, c i ⬝ᵥ c i = 1) → 0 < Θ₀ → Θ₀ < Real.pi → (∀ i, 0 < Θ i) →
      (∀ i, Real.arccos (c₀ ⬝ᵥ c i) + Θ i < Θ₀) →
      (∀ i j, i ≠ j → Θ i + Θ j < Real.arccos (c i ⬝ᵥ c j)) →
      let Ω : Set (ℝ × ℝ) := {p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ ∧
        ∀ i, SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)}
      let P : ℝ := 2 * Real.pi * Real.sin Θ₀ + ∑ i, 2 * Real.pi * Real.sin (Θ i)
      ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro k c₀ Θ₀ c Θ hc₀ hunit hΘ₀0 hΘ₀π hΘpos hIn hSep Ω P hH ε hε0 hε1
  have hΘi : ∀ i : Fin k, 0 < Θ i ∧ Θ i < Real.pi := by
    intro i
    refine ⟨hΘpos i, ?_⟩
    have harc : 0 ≤ Real.arccos (c₀ ⬝ᵥ c i) := Real.arccos_nonneg _
    have h1 := hIn i
    linarith
  have hP0 : 0 < 2 * Real.pi * Real.sin Θ₀ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sin_pos_of_pos_of_lt_pi hΘ₀0 hΘ₀π)
  set A : Set (ℝ × ℝ) := {p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀} with hA
  set Ho : Set (ℝ × ℝ) := {p | ∃ i : Fin k, Real.cos (Θ i) ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i} with hHo
  have hAmeas : MeasurableSet A := by
    rw [hA]
    exact IsClosed.measurableSet
      (isClosed_le continuous_const
        (Continuous.dotProduct SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere continuous_const))
  have hHoMeas : MeasurableSet Ho := by
    rw [hHo]
    exact SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.omegak_meas k c Θ
  obtain ⟨hA_cross, τ₀, C₀, hτ₀, hA_cell⟩ :=
    SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.capvec_main Θ₀ c₀ hc₀ hΘ₀0 hΘ₀π
  have hΩrfl : ({p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ ∧
      ∀ i, SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)}) = Ω := rfl
  have hΩset : (Aᶜ ∪ Ho)ᶜ = {p | Real.cos Θ₀ ≤ SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ ∧
      ∀ i, SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c i < Real.cos (Θ i)} := by
    rw [hA, hHo]
    refine Set.ext fun p => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_not, not_le, not_lt]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- k = 0
    subst hk
    have hsum0 : (∑ i : Fin 0, 2 * Real.pi * Real.sin (Θ i)) = 0 := by simp
    have hPval : P = 2 * Real.pi * Real.sin Θ₀ := by
      show (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin 0, 2 * Real.pi * Real.sin (Θ i)) = _
      rw [hsum0, add_zero]
    have hΩA : Ω = A := by
      rw [← hΩrfl, hA]
      refine Set.ext fun p => ?_
      simp only [Set.mem_setOf_eq]
      constructor <;> intro h
      · exact h.1
      · exact ⟨h, fun i => (Fin.elim0 i)⟩
    have hM : MeasurableSet Ω := by rw [hΩA]; exact hAmeas
    have hPP : 0 < P := by rw [hPval]; exact hP0
    have hcross : SphereLib.Slepian.crossingBound Ω P := by
      rw [hΩA, hPval]; exact hA_cross
    have hcell : SphereLib.Slepian.cellCondition Ω P (|Real.cot Θ₀|) τ₀ C₀ := by
      rw [hΩA, hPval]; exact hA_cell
    exact SphereLib.Internal.Region.RegionShellPlungeLaw.main Ω P (|Real.cot Θ₀|) τ₀ C₀
      hM hPP hτ₀ hcross hcell hH ε hε0 hε1
  · -- 0 < k
    have hsum_pos : 0 < ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i) := by
      refine Finset.sum_pos (fun i _ => ?_) ?_
      · exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (Real.sin_pos_of_pos_of_lt_pi (hΘi i).1 (hΘi i).2)
      · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨hHo_cross, κH, τH, CH, hκH, hτH, hHo_cell⟩ :=
      SphereLib.Internal.Region.SeparatedCapsPlungeLaw.SeparatedCapsCountLaw.union_main k c Θ
        (fun i => hunit i) (fun i => hΘi i) hSep hk
    set gaps : Finset ℝ := (Finset.univ : Finset (Fin k)).image
      (fun i => Θ₀ - Real.arccos (c₀ ⬝ᵥ c i) - Θ i) with hgaps
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hgapsne : gaps.Nonempty := by
      rw [hgaps]; exact Finset.image_nonempty.mpr hne
    set ρ : ℝ := gaps.min' hgapsne with hρ
    have hρpos : 0 < ρ := by
      have hmem : ρ ∈ gaps := Finset.min'_mem _ _
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      rw [← hi]
      have h1 := hIn i
      linarith
    have hρle : ∀ i : Fin k, ρ ≤ Θ₀ - Real.arccos (c₀ ⬝ᵥ c i) - Θ i := by
      intro i
      refine Finset.min'_le _ _ ?_
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hsep_both : ∀ p ∈ (Aᶜ : Set (ℝ × ℝ)), ∀ q ∈ (Ho : Set (ℝ × ℝ)),
        ρ ≤ SphereLib.Slepian.sphereDist p.1 p.2 q.1 q.2 := by
      intro p hp q hq
      rw [hA] at hp
      rw [hHo] at hq
      have hout : SphereLib.Slepian.toSphere p.1 p.2 ⬝ᵥ c₀ < Real.cos Θ₀ :=
        lt_of_not_ge hp
      obtain ⟨i, hqi⟩ := hq
      have hg := gapA_sd c₀ Θ₀ c Θ hc₀ (fun t => hunit t) i p q
        hΘ₀0 (le_of_lt hΘ₀π) (le_of_lt (hΘi i).1) (le_of_lt (hΘi i).2) hout hqi (hIn i)
      have h2 := hρle i
      linarith
    have hAc_cross : SphereLib.Slepian.crossingBound Aᶜ (2 * Real.pi * Real.sin Θ₀) := by
      rw [hA]; exact SphereLib.Internal.Crossing.ComplementCrossingBound.main _ _ hAmeas hA_cross
    have hAc_cell : SphereLib.Slepian.cellCondition Aᶜ (2 * Real.pi * Real.sin Θ₀) (|Real.cot Θ₀|) τ₀ C₀ := by
      rw [hA]; exact SphereLib.Internal.Crossing.ComplementCellCondition.main _ _ _ _ _ hAmeas hA_cell
    have hunion_cross : SphereLib.Slepian.crossingBound (Aᶜ ∪ Ho)
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i)) :=
      SphereLib.Internal.Region.UnionCrossingBound.main Aᶜ Ho
        (2 * Real.pi * Real.sin Θ₀) (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
        hAmeas.compl hHoMeas hAc_cross hHo_cross
    have hunion_cells : ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition (Aᶜ ∪ Ho)
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
        (max (|Real.cot Θ₀|) κH) τ C :=
      SphereLib.Internal.Region.SeparatedUnionCellCondition.main Aᶜ Ho
        (2 * Real.pi * Real.sin Θ₀) (∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
        (|Real.cot Θ₀|) κH τ₀ τH C₀ CH ρ
        hAmeas.compl hHoMeas hP0 hsum_pos (abs_nonneg _) hκH hτ₀ hτH hρpos
        hAc_cross hHo_cross hAc_cell hHo_cell hsep_both
    obtain ⟨τ, C, hτ, hcellU⟩ := hunion_cells
    have hcrossU : SphereLib.Slepian.crossingBound (Aᶜ ∪ Ho)ᶜ
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i)) :=
      SphereLib.Internal.Crossing.ComplementCrossingBound.main (Aᶜ ∪ Ho) _
        (hAmeas.compl.union hHoMeas) hunion_cross
    have hcellUc : SphereLib.Slepian.cellCondition (Aᶜ ∪ Ho)ᶜ
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
        (max (|Real.cot Θ₀|) κH) τ C :=
      SphereLib.Internal.Crossing.ComplementCellCondition.main (Aᶜ ∪ Ho) _ _ _ _
        (hAmeas.compl.union hHoMeas) hcellU
    rw [hΩset, hΩrfl] at hcrossU
    rw [hΩset, hΩrfl] at hcellUc
    have hM : MeasurableSet Ω := by
      rw [← hΩrfl, ← hΩset]; exact (hAmeas.compl.union hHoMeas).compl
    have hPP : 0 < P := by
      show 0 < (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
      exact add_pos hP0 hsum_pos
    have hcross : SphereLib.Slepian.crossingBound Ω
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i)) := hcrossU
    have hcell : SphereLib.Slepian.cellCondition Ω
        (2 * Real.pi * Real.sin Θ₀ + ∑ i : Fin k, 2 * Real.pi * Real.sin (Θ i))
        (max (|Real.cot Θ₀|) κH) τ C := hcellUc
    exact SphereLib.Internal.Region.RegionShellPlungeLaw.main Ω P
      (max (|Real.cot Θ₀|) κH) τ C hM hPP hτ hcross hcell hH ε hε0 hε1



end SphereLib.Internal.Region.CapWithHolesPlungeLaw.CapWithHolesCountLaw
