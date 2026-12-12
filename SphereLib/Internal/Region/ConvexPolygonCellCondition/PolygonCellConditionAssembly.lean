import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_assemble of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly

theorem sig_pair_inj {mm : ℕ} {cnt : Fin mm → ℕ} :
    Function.Injective (fun x : Σ i : Fin mm, Fin (cnt i) => (x.1, ((x.2 : ℕ)))) := by
  intro x y h
  have h1 : x.1 = y.1 := congrArg Prod.fst h
  have h2 : ((x.2 : ℕ)) = ((y.2 : ℕ)) := congrArg Prod.snd h
  cases x with
  | mk i1 v1 =>
    cases y with
    | mk i2 v2 =>
      have hi : i1 = i2 := h1
      subst hi
      have hv : ((v1 : ℕ)) = ((v2 : ℕ)) := h2
      have hv2 : v1 = v2 := Fin.eq_of_val_eq hv
      subst hv2
      rfl

theorem rt_dot (y w : Fin 3 → ℝ) (hunit : y ⬝ᵥ y = 1) (hy2 : |y 2| < 1) :
    SphereLib.Slepian.toSphere (Real.arccos (y 2))
      (Complex.arg (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)) ⬝ᵥ w = y ⬝ᵥ w := by
  have hsum : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = 1 := by
    have h := hunit
    simp only [dotProduct, Fin.sum_univ_three] at h
    nlinarith
  have h2lt : -1 < y 2 ∧ y 2 < 1 := abs_lt.mp hy2
  have hsum2 : 0 < (y 0) ^ 2 + (y 1) ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr hy2))]
  set s : ℝ := Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hsum2
  have hsq : s ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := Real.sq_sqrt (le_of_lt hsum2)
  have hcos2 : Real.cos (Real.arccos (y 2)) = y 2 :=
    Real.cos_arccos (le_of_lt h2lt.1) (le_of_lt h2lt.2)
  have hsin2 : Real.sin (Real.arccos (y 2)) = s := by
    rw [Real.sin_arccos]
    have : (1 : ℝ) - y 2 ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by nlinarith
    rw [this]
  set z : ℂ := (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)
  have hre : z.re = y 0 := by simp [z]
  have him : z.im = y 1 := by simp [z]
  have hnorm : ‖z‖ = s := by
    have h1 : Complex.normSq z = (y 0) ^ 2 + (y 1) ^ 2 := by simp [z, Complex.normSq_add_mul_I]
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h3 : ‖z‖ ^ 2 = s ^ 2 := by rw [← h2, h1]; linarith [hsq]
    have h4 : 0 ≤ ‖z‖ := norm_nonneg z
    have h5 : 0 ≤ s := le_of_lt hs
    nlinarith
  have hz : z ≠ 0 := by
    intro h
    have : ‖z‖ = 0 := by rw [h]; exact norm_zero
    linarith
  have hcos1 : Real.cos (Complex.arg z) = y 0 / s := by rw [Complex.cos_arg hz, hre, hnorm]
  have hsin1 : Real.sin (Complex.arg z) = y 1 / s := by rw [Complex.sin_arg z, him, hnorm]
  have e0 : SphereLib.Slepian.toSphere (Real.arccos (y 2)) (Complex.arg z) 0 = y 0 := by
    unfold SphereLib.Slepian.toSphere
    simp only [Matrix.cons_val_zero]
    rw [hcos1, hsin2]
    field_simp
  have e1 : SphereLib.Slepian.toSphere (Real.arccos (y 2)) (Complex.arg z) 1 = y 1 := by
    unfold SphereLib.Slepian.toSphere
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
    rw [hsin1, hsin2]
    field_simp
  have e2 : SphereLib.Slepian.toSphere (Real.arccos (y 2)) (Complex.arg z) 2 = y 2 := by
    unfold SphereLib.Slepian.toSphere
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact hcos2
  have l1 : SphereLib.Slepian.toSphere (Real.arccos (y 2)) (Complex.arg z) ⬝ᵥ w
      = ∑ i : Fin 3, SphereLib.Slepian.toSphere (Real.arccos (y 2)) (Complex.arg z) i * w i := by
    rfl
  have l2 : y ⬝ᵥ w = ∑ i : Fin 3, y i * w i := by rfl
  rw [l1, l2, Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2]

theorem pt_unit (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hframe : ∀ i c, pgFrame n v i c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    pgPt n v i c ⬝ᵥ pgPt n v i c = 1 := by
  have h : pgFrame n v i c ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (hframe i c)).1
  have h2 : (pgFrame n v i c)ᵀ * pgFrame n v i c = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (R := ℝ) (A := pgFrame n v i c)).mp h
  have h5 : ((pgFrame n v i c)ᵀ * pgFrame n v i c) 0 0 = 1 := by
    rw [h2]
    simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h5
  have h6 : ∀ t : Fin 3, pgFrame n v i c t 0 = pgPt n v i c t := fun _ => rfl
  simp only [h6] at h5
  have h7 : pgPt n v i c ⬝ᵥ pgPt n v i c = ∑ t : Fin 3, pgPt n v i c t * pgPt n v i c t := rfl
  rw [h7]
  exact h5

theorem arccos_mem (t : ℝ) (h : |t| < 1) : 0 < Real.arccos t ∧ Real.arccos t < Real.pi := by
  have h2 : -1 < t ∧ t < 1 := abs_lt.mp h
  exact ⟨Real.arccos_pos.mpr h2.2, Real.arccos_lt_pi.mpr h2.1⟩

noncomputable def myCell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (j : Fin (∑ i : Fin (n + 3), cnt i)) : Set (ℝ × ℝ) :=
  pgCell n v δ R σ (eS.symm j).1 ((eS.symm j).2 : ℕ)

noncomputable def myU (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (j : Fin (∑ i : Fin (n + 3), cnt i)) : Matrix (Fin 3) (Fin 3) ℝ :=
  pgFrame n v (eS.symm j).1 (pgCentre n v δ σ (eS.symm j).1 ((eS.symm j).2 : ℕ))

noncomputable def myY (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ)
    (eT : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    (j : Fin (∑ i : Fin (n + 3), (cnt i + 1))) : Fin 3 → ℝ :=
  pgPt n v (eT.symm j).1 (pgStart n v δ R σ (eT.symm j).1 + (((eT.symm j).2 : ℕ) : ℝ) * δ)

noncomputable def myP {N : ℕ} (y : Fin N → Fin 3 → ℝ) (j : Fin N) : ℝ × ℝ :=
  (Real.arccos ((y j) 2), Complex.arg ((((y j) 0 : ℝ) : ℂ) + (((y j) 1 : ℝ) : ℂ) * Complex.I))

theorem myCell_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (i : Fin (n + 3)) (k : ℕ) (hk : k < cnt i) :
    myCell n v δ R σ cnt eS (eS ⟨i, ⟨k, hk⟩⟩) = pgCell n v δ R σ i k := by
  show pgCell n v δ R σ (eS.symm (eS ⟨i, ⟨k, hk⟩⟩)).1 ((eS.symm (eS ⟨i, ⟨k, hk⟩⟩)).2 : ℕ)
      = pgCell n v δ R σ i k
  rw [Equiv.symm_apply_apply]

theorem myY_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ)
    (eT : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    (i : Fin (n + 3)) (k : ℕ) (hk : k < cnt i + 1) :
    myY n v δ R σ cnt eT (eT ⟨i, ⟨k, hk⟩⟩) = pgPt n v i (pgStart n v δ R σ i + ((k : ℕ) : ℝ) * δ) := by
  show pgPt n v (eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).1
      (pgStart n v δ R σ (eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).1
        + ((((eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).2 : ℕ) : ℝ)) * δ)
      = pgPt n v i (pgStart n v δ R σ i + ((k : ℕ) : ℝ) * δ)
  rw [Equiv.symm_apply_apply]

theorem main :
  ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v → plMask n v → plDisj n v → plFeet n v →
  plCount n v → plPole n v →
  (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ),
    MeasurableSet (pgCell n v δ R σ i k) ∧ MeasurableSet (pgExc n v δ R σ i)) →
  let Ω : Set (ℝ × ℝ) := pgOmega n v
  let P : ℝ := ∑ i, pgLen n v i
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
        ∃ k, SphereLib.Slepian.sphereDist (p k).1 (p k).2 θ φ ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') := by
  intro n v hpoly hframe hmask hdisj hfeet hcount hpole hmeas
  intro Om PP
  obtain ⟨τ1, hτ1, hmask⟩ := hmask
  obtain ⟨τ2, hτ2, hdisj⟩ := hdisj
  obtain ⟨τ3, hτ3, hfeet⟩ := hfeet
  obtain ⟨C0, τ4, hτ4, hcount⟩ := hcount
  obtain ⟨τ5, hτ5, hpole⟩ := hpole
  have hCnat : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨min τ1 (min τ2 (min τ3 (min τ4 τ5))), max C0 ((n + 3 : ℕ) : ℝ) + 1, ?_, ?_⟩
  · exact lt_min hτ1 (lt_min hτ2 (lt_min hτ3 (lt_min hτ4 hτ5)))
  · intro δ hδ0 hδτ
    have dlt1 : δ < τ1 := lt_of_lt_of_le hδτ (min_le_left _ _)
    have dlt2 : δ < τ2 :=
      lt_of_lt_of_le hδτ (le_trans (min_le_right _ _) (min_le_left _ _))
    have dlt3 : δ < τ3 :=
      lt_of_lt_of_le hδτ
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have dlt4 : δ < τ4 :=
      lt_of_lt_of_le hδτ
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have dlt5 : δ < τ5 :=
      lt_of_lt_of_le hδτ
        (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_right _ _))))
    obtain ⟨σ, hsh, hpol⟩ := hpole δ hδ0 dlt5
    set cnt : Fin (n + 3) → ℕ := fun i => pgCount n v δ (pgK n v * δ) i with hcnt
    set eS := (finSigmaFinEquiv : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    set eT := (finSigmaFinEquiv : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    set cellF := myCell n v δ (pgK n v * δ) σ cnt eS
    set UF := myU n v δ σ cnt eS
    set excF : Fin (n + 3) → Set (ℝ × ℝ) := fun i => pgExc n v δ (pgK n v * δ) σ i
    set yv := myY n v δ (pgK n v * δ) σ cnt eT
    set pF := myP yv
    refine ⟨∑ i : Fin (n + 3), cnt i, n + 3, cellF, UF, excF,
      ∑ i : Fin (n + 3), (cnt i + 1), pF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact (hmeas n v δ (pgK n v * δ) σ (eS.symm j).1 ((eS.symm j).2 : ℕ)).1
    · intro j
      exact (hmeas n v δ (pgK n v * δ) σ j 0).2
    · intro a b hab
      have hne : ((eS.symm a).1, ((eS.symm a).2 : ℕ)) ≠ ((eS.symm b).1, ((eS.symm b).2 : ℕ)) := by
        intro hp
        have hinj := sig_pair_inj (mm := n + 3) (cnt := fun i => pgCount n v δ (pgK n v * δ) i)
        have h4 : eS.symm a = eS.symm b := hinj hp
        exact hab (Equiv.injective eS.symm h4)
      have hk1 : ((eS.symm a).2 : ℕ) < pgCount n v δ (pgK n v * δ) (eS.symm a).1 :=
        (eS.symm a).2.isLt
      have hk2 : ((eS.symm b).2 : ℕ) < pgCount n v δ (pgK n v * δ) (eS.symm b).1 :=
        (eS.symm b).2.isLt
      exact (hdisj δ hδ0 dlt2 σ hsh).1 (eS.symm a).1 ((eS.symm a).2 : ℕ)
        (eS.symm b).1 ((eS.symm b).2 : ℕ) hk1 hk2 hne
    · intro a b hab
      exact (hdisj δ hδ0 dlt2 σ hsh).2 a b hab
    · intro a b
      apply Set.disjoint_left.mpr
      intro x hx hx2
      have hx' : x ∈ pgCell n v δ (pgK n v * δ) σ (eS.symm a).1 ((eS.symm a).2 : ℕ) := hx
      have hx2' : x ∈ pgExc n v δ (pgK n v * δ) σ b := hx2
      have hsub : (pgCell n v δ (pgK n v * δ) σ (eS.symm a).1 ((eS.symm a).2 : ℕ))
          ⊆ ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < pgCount n v δ (pgK n v * δ) j),
              pgCell n v δ (pgK n v * δ) σ j k := by
        intro y hy
        refine Set.mem_iUnion.2 ⟨(eS.symm a).1, ?_⟩
        refine Set.mem_iUnion.2 ⟨((eS.symm a).2 : ℕ), ?_⟩
        exact Set.mem_iUnion.2 ⟨(eS.symm a).2.isLt, hy⟩
      have hmem : x ∈ ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < pgCount n v δ (pgK n v * δ) j),
          pgCell n v δ (pgK n v * δ) σ j k := hsub hx'
      exact Set.notMem_of_mem_sdiff hx2' hmem
    · intro j
      exact hframe (eS.symm j).1 (pgCentre n v δ σ (eS.symm j).1 ((eS.symm j).2 : ℕ))
    · have h7 := (hcount δ hδ0 dlt4 σ hsh).1
      have hle : C0 ≤ max C0 ((n + 3 : ℕ) : ℝ) + 1 := by
        have := le_max_left C0 ((n + 3 : ℕ) : ℝ)
        linarith
      exact le_trans h7 hle
    · have hle : ((n + 3 : ℕ) : ℝ) ≤ max C0 ((n + 3 : ℕ) : ℝ) + 1 := by
        have := le_max_right C0 ((n + 3 : ℕ) : ℝ)
        linarith
      exact hle
    · intro j
      have h9 := (hcount δ hδ0 dlt4 σ hsh).2.1 j
      have hle : C0 * δ ^ 2 ≤ (max C0 ((n + 3 : ℕ) : ℝ) + 1) * δ ^ 2 := by
        have h1 : 0 ≤ δ ^ 2 := sq_nonneg δ
        have h2 : C0 ≤ max C0 ((n + 3 : ℕ) : ℝ) + 1 := by
          have := le_max_left C0 ((n + 3 : ℕ) : ℝ)
          linarith
        nlinarith
      exact le_trans h9 hle
    · intro j
      have h10 := hmask δ hδ0 dlt1 σ hsh (eS.symm j).1 ((eS.symm j).2 : ℕ) (eS.symm j).2.isLt
      exact h10
    · have h11 := (hcount δ hδ0 dlt4 σ hsh).2.2
      have hdiv : C0 / δ ≤ (max C0 ((n + 3 : ℕ) : ℝ) + 1) / δ := by
        apply div_le_div_of_nonneg_right
        · have := le_max_left C0 ((n + 3 : ℕ) : ℝ)
          linarith
        · exact le_of_lt hδ0
      exact le_trans h11 hdiv
    · intro k
      have h12 := hpol (eT.symm k).1 ((eT.symm k).2 : ℕ)
        (Nat.lt_succ_iff.mp (eT.symm k).2.isLt)
      exact arccos_mem _ h12
    · intro θ φ θ' φ' hθ0 hθ1 hθ'0 hθ'1 hIn hOut hd Hbad
      have hn2 : ¬ ((∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧
            (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k ∧
            (θ', φ') ∈ pgCell n v δ (pgK n v * δ) σ i k) ∨
          (∃ i, (θ, φ) ∈ pgExc n v δ (pgK n v * δ) σ i ∧
            (θ', φ') ∈ pgExc n v δ (pgK n v * δ) σ i)) := by
        intro hh
        apply Hbad
        cases hh with
        | inl h =>
          obtain ⟨i, k, hk, ha, hb⟩ := h
          left
          refine ⟨eS ⟨i, ⟨k, hk⟩⟩, ?_, ?_⟩
          · show (θ, φ) ∈ myCell n v δ (pgK n v * δ) σ cnt eS (eS ⟨i, ⟨k, hk⟩⟩)
            rw [myCell_eq]
            exact ha
          · show (θ', φ') ∈ myCell n v δ (pgK n v * δ) σ cnt eS (eS ⟨i, ⟨k, hk⟩⟩)
            rw [myCell_eq]
            exact hb
        | inr h =>
          obtain ⟨i, ha, hb⟩ := h
          right
          exact ⟨i, ha, hb⟩
      obtain ⟨i, k, hk, hle⟩ :=
        hfeet δ hδ0 dlt3 σ hsh θ φ θ' φ' hθ0 hθ1 hθ'0 hθ'1 hIn hOut hd hn2
      have hk' : k < pgCount n v δ (pgK n v * δ) i + 1 := Nat.lt_succ_of_le hk
      refine ⟨eT ⟨i, ⟨k, hk'⟩⟩, ?_⟩
      have hyvec : yv (eT ⟨i, ⟨k, hk'⟩⟩)
          = pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + ((k : ℕ) : ℝ) * δ) :=
        myY_eq n v δ (pgK n v * δ) σ cnt eT i k hk'
      have hunit : yv (eT ⟨i, ⟨k, hk'⟩⟩) ⬝ᵥ yv (eT ⟨i, ⟨k, hk'⟩⟩) = 1 := by
        rw [hyvec]
        exact pt_unit n v i (pgStart n v δ (pgK n v * δ) σ i + ((k : ℕ) : ℝ) * δ) hframe
      have hy2 : |(yv (eT ⟨i, ⟨k, hk'⟩⟩)) 2| < 1 := by
        rw [hyvec]
        exact hpol i k hk
      have hsd : SphereLib.Slepian.sphereDist (pF (eT ⟨i, ⟨k, hk'⟩⟩)).1
            (pF (eT ⟨i, ⟨k, hk'⟩⟩)).2 θ φ
          = Real.arccos (yv (eT ⟨i, ⟨k, hk'⟩⟩) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) := by
        rw [SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot]
        congr 1
        exact rt_dot (yv (eT ⟨i, ⟨k, hk'⟩⟩)) (SphereLib.Slepian.toSphere θ φ) hunit hy2
      rw [hsd, hyvec]
      exact hle



end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellConditionAssembly
