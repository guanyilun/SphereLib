import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pg_glue of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue

-- ============================================================
-- POLYCELLS2_pg_glue: bookkeeping assembly of the three leaves
-- (layout, split, POLYCROSS) into the polygon cell condition.
-- ============================================================

/-- Dot product of two distinct unit vectors is strictly below 1. -/
theorem gl_dot_lt_one (x y : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hne : x ≠ y) :
    x ⬝ᵥ y < 1 := by
  have hsum : (x - y) ⬝ᵥ (x - y) = ∑ i : Fin 3, (x i - y i) * (x i - y i) := rfl
  have hnn : (0:ℝ) ≤ (x - y) ⬝ᵥ (x - y) := by
    rw [hsum]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hne' : (x - y) ⬝ᵥ (x - y) ≠ 0 := by
    intro h
    have h0 : x - y = 0 := dotProduct_self_eq_zero.mp h
    exact hne (sub_eq_zero.mp h0)
  have hpos : (0:ℝ) < (x - y) ⬝ᵥ (x - y) := lt_of_le_of_ne hnn (Ne.symm hne')
  have hexp : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
    ring
  nlinarith [hexp, hx, hy]

/-- The cyclic shift on `Fin (n + 3)` has no fixed point. -/
theorem gl_rot_ne (n : ℕ) (i : Fin (n + 3)) : finRotate (n + 3) i ≠ i := by
  intro hi
  have hval : ((finRotate (n + 3) i : Fin (n + 3)) : ℕ) = (i : ℕ) := by rw [hi]
  rw [coe_finRotate] at hval
  by_cases hl : i = Fin.last (n + 2)
  · rw [hl] at hval
    simp at hval
  · simp [hl] at hval

theorem main :
  (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
    (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
    (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
    let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
    let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
    ∃ τ C : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < τ →
      ∃ (m e : ℕ) (cell : Fin m → Set (ℝ × ℝ)) (U : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (exc : Fin e → Set (ℝ × ℝ))
        (N : ℕ) (p : Fin N → ℝ × ℝ),
        (∀ i, MeasurableSet (cell i)) ∧ (∀ i, MeasurableSet (exc i)) ∧
        Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧ Pairwise (fun i j => Disjoint (exc i) (exc j)) ∧
        (∀ i j, Disjoint (cell i) (exc j)) ∧
        (∀ i, U i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
        |(m : ℝ) - P / δ| ≤ C ∧ (e : ℝ) ≤ C ∧ (∀ i, SphereLib.Slepian.regionArea (exc i) ≤ C * δ ^ 2) ∧
        (∀ i, SphereLib.Slepian.regionArea (symmDiff (Ω ∩ cell i) (SphereLib.Slepian.rotCell δ 1 (U i))) +
            SphereLib.Slepian.regionArea (symmDiff (Ωᶜ ∩ cell i) (SphereLib.Slepian.rotCell δ (-1) (U i))) ≤ 0) ∧
        (N : ℝ) ≤ C / δ ∧ (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) ∧
        (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
          SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
          ¬ ((∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)) →
          ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ')) →
  (∀ (Ω : Set (ℝ × ℝ)) (P δ : ℝ) (g : ℝ → ℝ) (N : ℕ) (p : Fin N → ℝ × ℝ) (S : Set ((ℝ × ℝ) × (ℝ × ℝ))),
    SphereLib.Slepian.crossingBound Ω P → MeasurableSet Ω → 0 ≤ P → 0 < δ → δ / 2 ≤ Real.pi →
    Measurable g → (∀ u, 0 ≤ g u) → (∃ B, ∀ u, g u ≤ B) →
    (∀ k, 0 < (p k).1 ∧ (p k).1 < Real.pi) →
    (∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ Ω → (θ', φ') ∉ Ω →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 → ((θ, φ), (θ', φ')) ∉ S →
      ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') →
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1:ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1:ℝ)) (θ', φ')) *
          (1 - S.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ'))) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') ≤
      (8 * P / δ + (N : ℝ) * 18 * Real.pi ^ 2) * ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u) →
  (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
    (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
    (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
    let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
    let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
    SphereLib.Slepian.crossingBound Ω P) →
  ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), Function.Injective v → (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i j, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v j]) →
    (∀ i, 0 < Matrix.det ![v i, v (finRotate (n + 3) i), v (finRotate (n + 3) (finRotate (n + 3) i))]) →
    (∃ c : Fin 3 → ℝ, ∀ i, 0 < c ⬝ᵥ v i) →
    let Ω : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
    let P : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))
    ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Ω P 0 τ C := by
  intro hlayout hsplit hcross n v hinj hunit hleft hturn hcone
  classical
  set Om : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]} with hOmdef
  set Pm : ℝ := ∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) with hPmdef
  change ∃ τ C : ℝ, 0 < τ ∧ SphereLib.Slepian.cellCondition Om Pm 0 τ C
  -- ---- facts about the polygon perimeter -------------------------------------
  have hrot : ∀ i : Fin (n + 3), finRotate (n + 3) i ≠ i := gl_rot_ne n
  have hne : ∀ i : Fin (n + 3), v i ≠ v (finRotate (n + 3) i) := by
    intro i h
    exact hrot i (hinj h).symm
  have hdot : ∀ i : Fin (n + 3), v i ⬝ᵥ v (finRotate (n + 3) i) < 1 := by
    intro i
    exact gl_dot_lt_one (v i) (v (finRotate (n + 3) i)) (hunit i) (hunit _) (hne i)
  have hPpos : 0 < ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) := by
    refine Finset.sum_pos (fun i _ => Real.arccos_pos.mpr (hdot i)) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hPnonneg : 0 ≤ ∑ i : Fin (n + 3), Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i)) :=
    Finset.sum_nonneg (fun i _ => Real.arccos_nonneg _)
  -- ---- crossing bound and measurability -------------------------------------
  have hcb : SphereLib.Slepian.crossingBound Om Pm := by
    rw [hOmdef, hPmdef]
    exact hcross n v hunit hleft hturn hcone
  have hcont : ∀ i : Fin (n + 3),
      Continuous (fun p : ℝ × ℝ => Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]) := by
    intro i
    have hc1 : ∀ p : ℝ × ℝ,
        Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]
          = Matrix.det ![SphereLib.Slepian.toSphere p.1 p.2, v i, v (finRotate (n + 3) i)] := by
      intro p
      exact SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic (v i)
        (v (finRotate (n + 3) i)) (SphereLib.Slepian.toSphere p.1 p.2)
    have hc2 : Continuous (fun p : ℝ × ℝ => Matrix.det ![SphereLib.Slepian.toSphere p.1 p.2, v i, v (finRotate (n + 3) i)]) :=
      (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_first_cont (v i)
        (v (finRotate (n + 3) i))).comp SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere
    exact Continuous.congr hc2 (fun p => (hc1 p).symm)
  have hmeas : MeasurableSet Om := by
    rw [hOmdef]
    have hOm : {p : ℝ × ℝ | ∀ i, 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]}
        = ⋂ i : Fin (n + 3),
          {p : ℝ × ℝ | 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hOm]
    refine MeasurableSet.iInter (fun i => ?_)
    exact IsClosed.measurableSet (isClosed_le continuous_const (hcont i))
  -- ---- assemble -------------------------------------------------------------
  obtain ⟨τ0, C0, hτ0, hdata⟩ := hlayout n v hinj hunit hleft hturn hcone
  refine ⟨min τ0 Real.pi, max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm), ?_, ?_⟩
  · exact lt_min hτ0 Real.pi_pos
  · intro δ hδ hδτ g hg hg0 hgB
    have hδ0 : δ < τ0 := lt_of_lt_of_le hδτ (min_le_left τ0 Real.pi)
    obtain ⟨m, e, cell, U, exc, N, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      hdata δ hδ hδ0
    refine ⟨m, e, cell, U, exc, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans h7 (le_max_left C0 _)
    · exact le_trans h8 (le_max_left C0 _)
    · intro i
      exact le_trans (h9 i) (mul_le_mul_of_nonneg_right (le_max_left C0 _) (sq_nonneg δ))
    · intro i
      have hz : max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) * (0:ℝ) * δ ^ 3 = 0 := by ring
      rw [hz]
      exact h10 i
    · -- the crossing integral
      have hI : 0 ≤ ∫ u in (0:ℝ)..Real.pi, g u * u ^ 2 * Real.sin u := by
        refine intervalIntegral.integral_nonneg (le_of_lt Real.pi_pos) ?_
        intro u hu
        exact mul_nonneg (mul_nonneg (hg0 u) (sq_nonneg u)) (Real.sin_nonneg_of_mem_Icc hu)
      have hδpi : δ < Real.pi := lt_of_lt_of_le hδτ (min_le_right τ0 Real.pi)
      have hδhalf : δ / 2 ≤ Real.pi := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        nlinarith [Real.pi_pos, Real.two_le_pi]
      set Sg : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        {q | (∃ i, q.1 ∈ cell i ∧ q.2 ∈ cell i) ∨ (∃ i, q.1 ∈ exc i ∧ q.2 ∈ exc i)} with hSgdef
      have hmask : ∀ (θ φ θ' φ' : ℝ),
          (if (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
            then (0:ℝ) else (1:ℝ)) = 1 - Sg.indicator (fun _ => (1:ℝ)) ((θ, φ), (θ', φ')) := by
        intro θ φ θ' φ'
        by_cases hc : (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
        · simp [hc, hSgdef]
        · simp [hc, hSgdef]
      have hnet : ∀ (θ φ θ' φ' : ℝ), 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi →
          (θ, φ) ∈ Om → (θ', φ') ∉ Om →
          SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
          ((θ, φ), (θ', φ')) ∉ Sg →
          ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by
        intro θ φ θ' φ' a1 a2 a3 a4 a5 a6 a7 a8
        refine h13 θ φ θ' φ' a1 a2 a3 a4 a5 a6 a7 ?_
        intro hc
        refine a8 ?_
        change (∃ i, (θ, φ) ∈ cell i ∧ (θ', φ') ∈ cell i) ∨ (∃ i, (θ, φ) ∈ exc i ∧ (θ', φ') ∈ exc i)
        exact hc
      have hsplit' := hsplit Om Pm δ g N p Sg hcb hmeas hPnonneg hδ hδhalf hg hg0 hgB h12 hnet
      -- bound the split constant by C' * P / δ
      have hNle : (N:ℝ) * δ ≤ C0 := (le_div_iff₀ hδ).mp h11
      have hpow : (0:ℝ) ≤ 18 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      have hA : C0 ≤ max C0 0 := le_max_left C0 0
      have hCA : 8 + 18 * Real.pi ^ 2 * max C0 0 / Pm ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) :=
        le_max_right _ _
      have step1 : (N:ℝ) * 18 * Real.pi ^ 2 * δ ≤ 18 * Real.pi ^ 2 * max C0 0 := by
        have e1 : (N:ℝ) * 18 * Real.pi ^ 2 * δ = 18 * Real.pi ^ 2 * ((N:ℝ) * δ) := by ring
        rw [e1]
        exact le_trans (mul_le_mul_of_nonneg_left hNle hpow) (mul_le_mul_of_nonneg_left hA hpow)
      have step2 : 8 * Pm + (N:ℝ) * 18 * Real.pi ^ 2 * δ ≤ 8 * Pm + 18 * Real.pi ^ 2 * max C0 0 := by
        linarith [step1]
      have step3 : (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) * Pm = 8 * Pm + 18 * Real.pi ^ 2 * max C0 0 := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hPpos)]
      have step4 : 8 * Pm + 18 * Real.pi ^ 2 * max C0 0 ≤
          max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) * Pm := by
        rw [← step3]
        exact mul_le_mul_of_nonneg_right hCA (le_of_lt hPpos)
      have step5 : 8 * Pm + (N:ℝ) * 18 * Real.pi ^ 2 * δ ≤ max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) * Pm :=
        le_trans step2 step4
      have heq : 8 * Pm / δ + (N:ℝ) * 18 * Real.pi ^ 2
          = (8 * Pm + (N:ℝ) * 18 * Real.pi ^ 2 * δ) / δ := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hδ)]
      have hfin : 8 * Pm / δ + (N:ℝ) * 18 * Real.pi ^ 2 ≤
          max C0 (8 + 18 * Real.pi ^ 2 * max C0 0 / Pm) * Pm / δ := by
        rw [heq]
        exact div_le_div_of_nonneg_right step5 (le_of_lt hδ)
      have hgoal := mul_le_mul_of_nonneg_right hfin hI
      -- rewrite the `if` mask into the indicator mask
      simp_rw [hmask]
      exact le_trans hsplit' hgoal


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue
