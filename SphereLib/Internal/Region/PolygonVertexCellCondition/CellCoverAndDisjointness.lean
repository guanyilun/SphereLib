import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
import SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMeasurability
open Matrix
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs
open SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs

/-! leaf PGCELLS_whole_pn_layout_pn_assemble of blueprint PGCELLS_whole_pn_layout -/

namespace SphereLib.Internal.Region.PolygonVertexCellCondition.CellCoverAndDisjointness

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
    (hframe : ∀ i c, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c
      ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c
      ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c = 1 := by
  have h : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c
      ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (hframe i c)).1
  have h2 : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c)ᵀ
      * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (R := ℝ)
      (A := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c)).mp h
  have h5 : ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c)ᵀ
      * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c) 0 0 = 1 := by
    rw [h2]
    simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h5
  have h6 : ∀ t : Fin 3,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c t 0
        = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c t := fun _ => rfl
  simp only [h6] at h5
  have h7 : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c
        ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c
      = ∑ t : Fin 3, SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c t
          * SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c t := rfl
  rw [h7]
  exact h5

theorem arccos_mem (t : ℝ) (h : |t| < 1) : 0 < Real.arccos t ∧ Real.arccos t < Real.pi := by
  have h2 : -1 < t ∧ t < 1 := abs_lt.mp h
  exact ⟨Real.arccos_pos.mpr h2.2, Real.arccos_lt_pi.mpr h2.1⟩

noncomputable def myCell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (j : Fin (∑ i : Fin (n + 3), cnt i)) : Set (ℝ × ℝ) :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ (eS.symm j).1 ((eS.symm j).2 : ℕ)

noncomputable def myU (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (j : Fin (∑ i : Fin (n + 3), cnt i)) : Matrix (Fin 3) (Fin 3) ℝ :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v (eS.symm j).1
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ (eS.symm j).1 ((eS.symm j).2 : ℕ))

noncomputable def myY (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ)
    (eT : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    (j : Fin (∑ i : Fin (n + 3), (cnt i + 1))) : Fin 3 → ℝ :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v (eT.symm j).1
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ R σ (eT.symm j).1
      + (((eT.symm j).2 : ℕ) : ℝ) * δ)

noncomputable def myP {N : ℕ} (y : Fin N → Fin 3 → ℝ) (j : Fin N) : ℝ × ℝ :=
  (Real.arccos ((y j) 2), Complex.arg ((((y j) 0 : ℝ) : ℂ) + (((y j) 1 : ℝ) : ℂ) * Complex.I))

theorem myCell_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (i : Fin (n + 3)) (k : ℕ) (hk : k < cnt i) :
    myCell n v δ R σ cnt eS (eS ⟨i, ⟨k, hk⟩⟩)
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ i k := by
  show SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ
      (eS.symm (eS ⟨i, ⟨k, hk⟩⟩)).1 ((eS.symm (eS ⟨i, ⟨k, hk⟩⟩)).2 : ℕ)
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ R σ i k
  rw [Equiv.symm_apply_apply]

theorem myY_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ R : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ)
    (eT : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    (i : Fin (n + 3)) (k : ℕ) (hk : k < cnt i + 1) :
    myY n v δ R σ cnt eT (eT ⟨i, ⟨k, hk⟩⟩)
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ R σ i + ((k : ℕ) : ℝ) * δ) := by
  show SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v (eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).1
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ R σ (eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).1
        + ((((eT.symm (eT ⟨i, ⟨k, hk⟩⟩)).2 : ℕ) : ℝ)) * δ)
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ R σ i + ((k : ℕ) : ℝ) * δ)
  rw [Equiv.symm_apply_apply]

/- The foot built from a point `y` of the sphere: its spherical coordinates are at spherical
distance `Real.arccos (y ⬝ᵥ toSphere θ φ)` from `(θ, φ)`. -/
theorem foot_point (y : Fin 3 → ℝ) (hunit : y ⬝ᵥ y = 1) (hy2 : |y 2| < 1)
    (θ φ θ' φ' : ℝ)
    (hle : Real.arccos (y ⬝ᵥ SphereLib.Slepian.toSphere θ φ)
      ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ') :
    SphereLib.Slepian.sphereDist (Real.arccos (y 2))
        (Complex.arg (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)) θ φ
      ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  have hsd : SphereLib.Slepian.sphereDist (Real.arccos (y 2))
        (Complex.arg (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)) θ φ
      = Real.arccos (y ⬝ᵥ SphereLib.Slepian.toSphere θ φ) := by
    rw [SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot]
    congr 1
    exact rt_dot y (SphereLib.Slepian.toSphere θ φ) hunit hy2
  rw [hsd]
  exact hle

/- Pairwise disjointness of the cells, from the `plDisj` first component. -/
theorem cells_disjoint (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (hd : ∀ (i : Fin (n + 3)) (k : ℕ) (j : Fin (n + 3)) (l : ℕ),
      k < cnt i → l < cnt j → (i, k) ≠ (j, l) →
      Disjoint (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j l))
    (a b : Fin (∑ i : Fin (n + 3), cnt i)) (hab : a ≠ b) :
    Disjoint (myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS a)
      (myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS b) := by
  have hne : ((eS.symm a).1, ((eS.symm a).2 : ℕ)) ≠ ((eS.symm b).1, ((eS.symm b).2 : ℕ)) := by
    intro hp
    have hinj := sig_pair_inj (mm := n + 3) (cnt := cnt)
    have h4 : eS.symm a = eS.symm b := hinj hp
    exact hab (Equiv.injective eS.symm h4)
  have hk1 : ((eS.symm a).2 : ℕ) < cnt (eS.symm a).1 := (eS.symm a).2.isLt
  have hk2 : ((eS.symm b).2 : ℕ) < cnt (eS.symm b).1 := (eS.symm b).2.isLt
  exact hd (eS.symm a).1 ((eS.symm a).2 : ℕ) (eS.symm b).1 ((eS.symm b).2 : ℕ) hk1 hk2 hne

/- A cell and an exception are disjoint: the exception is the vertex ball minus all cells. -/
theorem cell_exc_absurd (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (hcnt : ∀ i : Fin (n + 3), cnt i
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i)
    (a : Fin (∑ i : Fin (n + 3), cnt i)) (b : Fin (n + 3)) (x : ℝ × ℝ)
    (hx : x ∈ myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS a)
    (hx2 : x ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ b) : False := by
  have hx' : x ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ (eS.symm a).1 ((eS.symm a).2 : ℕ) := hx
  have hk : ((eS.symm a).2 : ℕ) < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) (eS.symm a).1 :=
    lt_of_lt_of_eq (eS.symm a).2.isLt (hcnt (eS.symm a).1)
  have hsub : (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ (eS.symm a).1 ((eS.symm a).2 : ℕ))
      ⊆ ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) j),
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j k := by
    intro y hy
    refine Set.mem_iUnion.2 ⟨(eS.symm a).1, ?_⟩
    refine Set.mem_iUnion.2 ⟨((eS.symm a).2 : ℕ), ?_⟩
    exact Set.mem_iUnion.2 ⟨hk, hy⟩
  have hmem : x ∈ ⋃ (j : Fin (n + 3)) (k : ℕ) (_ : k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) j),
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j k := hsub hx'
  exact Set.notMem_of_mem_sdiff hx2 hmem

/- A pair held pointwise by one cell (with `k < count i`) or by one exception is held in the
flattened `myCell`/`excF` families, contradicting the assumption that it is not held. -/
theorem not_held (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (cnt : Fin (n + 3) → ℕ) (eS : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    (hcnt : ∀ i : Fin (n + 3), cnt i
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i)
    (θ φ θ' φ' : ℝ)
    (Hbad : ¬ ((∃ i, (θ, φ) ∈ myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS i
            ∧ (θ', φ') ∈ myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS i) ∨
        (∃ i, (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i
          ∧ (θ', φ') ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i))) :
    ¬ ((∃ i k, k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i ∧
          (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k ∧
          (θ', φ') ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) ∨
      (∃ i, (θ, φ) ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i ∧
        (θ', φ') ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i)) := by
  intro hh
  apply Hbad
  cases hh with
  | inl h =>
    obtain ⟨i, k, hk, ha, hb⟩ := h
    have hk' : k < cnt i := lt_of_lt_of_eq hk (hcnt i).symm
    left
    refine ⟨eS ⟨i, ⟨k, hk'⟩⟩, ?_, ?_⟩
    · show (θ, φ) ∈ myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS
        (eS ⟨i, ⟨k, hk'⟩⟩)
      rw [myCell_eq]
      exact ha
    · show (θ', φ') ∈ myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS
        (eS ⟨i, ⟨k, hk'⟩⟩)
      rw [myCell_eq]
      exact hb
  | inr h =>
    obtain ⟨i, ha, hb⟩ := h
    right
    exact ⟨i, ha, hb⟩


/-- `det ![q, v, x]` is the dot product of the cross product `crossProduct q v` with `x`. -/
theorem det_eq_cross_dot (q v x : Fin 3 → ℝ) :
    Matrix.det ![q, v, x] = (crossProduct q v) ⬝ᵥ x := by
  rw [← triple_product_eq_det q v x]
  rw [triple_product_permutation q v x]
  rw [triple_product_permutation v x q]
  exact dotProduct_comm x (crossProduct q v)

/-- A nonzero determinant of `![q, v, w]` forces `crossProduct q v ≠ 0`. -/
theorem cross_ne_zero (q v w : Fin 3 → ℝ) (hdet : Matrix.det ![q, v, w] ≠ 0) :
    crossProduct q v ≠ 0 := by
  intro hw
  apply hdet
  rw [det_eq_cross_dot q v w, hw]
  simp

/-- The contrapositive form of `det_eq_cross_dot` needed to feed `pnFeetG`. -/
theorem det_of_cross_ne (q v x : Fin 3 → ℝ) (h : (crossProduct q v) ⬝ᵥ x ≠ 0) :
    Matrix.det ![q, v, x] ≠ 0 := by
  rw [det_eq_cross_dot q v x]
  exact h

theorem main :
  ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (q : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)),
    (∀ i, v i ⬝ᵥ v i = 1) →
    (∀ i, -1 < v i ⬝ᵥ v (finRotate (n + 3) i) ∧ v i ⬝ᵥ v (finRotate (n + 3) i) < 1) →
    (∀ i, Matrix.det ![q, v i, v (finRotate (n + 3) i)] ≠ 0) →
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plFrame n v →
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnMask n v Ω →
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plDisj n v →
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonLayoutDefs.pnFeetG n v q Ω →
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCount n v →
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plPole n v →
    SphereLib.Internal.Region.PolygonVertexCellCondition.PolygonCellDefs.pnLayoutFeetG Ω
      (∑ i, Real.arccos (v i ⬝ᵥ v (finRotate (n + 3) i))) := by
  intro n v q Ω hunitV hdotV hdetV hframe hmask hdisj hfeet hcount hpole
  have hmeas := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMeasurability.main
  obtain ⟨τ1, hτ1, hmask⟩ := hmask
  obtain ⟨τ2, hτ2, hdisj⟩ := hdisj
  obtain ⟨τ3, hτ3, hfeet⟩ := hfeet
  obtain ⟨C0, τ4, hτ4, hcount⟩ := hcount
  obtain ⟨τ5, hτ5, hpole⟩ := hpole
  refine ⟨n + 3, (fun j => crossProduct q (v j)),
    min τ1 (min τ2 (min τ3 (min τ4 τ5))), max C0 ((n + 3 : ℕ) : ℝ) + 1, ?_, ?_, ?_⟩
  · intro j
    exact cross_ne_zero q (v j) (v (finRotate (n + 3) j)) (hdetV j)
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
    set cnt : Fin (n + 3) → ℕ :=
      fun i => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i with hcnt
    have hcntP : ∀ i : Fin (n + 3), cnt i
      = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i := fun i => congrFun hcnt i
    set eS := (finSigmaFinEquiv : (Σ i : Fin (n + 3), Fin (cnt i)) ≃ Fin (∑ i : Fin (n + 3), cnt i))
    set eT := (finSigmaFinEquiv : (Σ i : Fin (n + 3), Fin (cnt i + 1)) ≃ Fin (∑ i : Fin (n + 3), (cnt i + 1)))
    set cellF := myCell n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eS
    set UF := myU n v δ σ cnt eS
    set excF : Fin (n + 3) → Set (ℝ × ℝ) :=
      fun i => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgExc n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i
    set yv := myY n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eT
    set pF := myP yv
    refine ⟨∑ i : Fin (n + 3), cnt i, n + 3, cellF, UF, excF,
      ∑ i : Fin (n + 3), (cnt i + 1), pF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact (hmeas n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ
        (eS.symm j).1 ((eS.symm j).2 : ℕ)).1
    · intro j
      exact (hmeas n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ j 0).2
    · intro a b hab
      exact cells_disjoint n v δ σ cnt eS
        (fun i k j l => (hdisj δ hδ0 dlt2 σ hsh).1 i k j l) a b hab
    · intro a b hab
      exact (hdisj δ hδ0 dlt2 σ hsh).2 a b hab
    · intro a b
      apply Set.disjoint_left.mpr
      intro x hx hx2
      exact cell_exc_absurd n v δ σ cnt eS hcntP a b x hx hx2
    · intro j
      exact hframe (eS.symm j).1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ (eS.symm j).1
          ((eS.symm j).2 : ℕ))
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
      exact hmask δ hδ0 dlt1 σ hsh (eS.symm j).1 ((eS.symm j).2 : ℕ) (eS.symm j).2.isLt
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
    · intro θ φ θ' φ' hθ0 hθ1 hθ'0 hθ'1 hwθ hwθ' hIn hOut hd Hbad
      have hnθ : ∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ φ] ≠ 0 :=
        fun j => det_of_cross_ne q (v j) (SphereLib.Slepian.toSphere θ φ) (hwθ j)
      have hnθ' : ∀ j, Matrix.det ![q, v j, SphereLib.Slepian.toSphere θ' φ'] ≠ 0 :=
        fun j => det_of_cross_ne q (v j) (SphereLib.Slepian.toSphere θ' φ') (hwθ' j)
      have hn2 := not_held n v δ σ cnt eS hcntP θ φ θ' φ' Hbad
      obtain ⟨i, k, hk, hle⟩ :=
        hfeet δ hδ0 dlt3 σ hsh θ φ θ' φ' hθ0 hθ1 hθ'0 hθ'1 hnθ hnθ' hIn hOut hd hn2
      have hk' : k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i + 1 := Nat.lt_succ_of_le hk
      refine ⟨eT ⟨i, ⟨k, hk'⟩⟩, ?_⟩
      have hyvec : yv (eT ⟨i, ⟨k, hk'⟩⟩)
          = SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ
                (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i + ((k : ℕ) : ℝ) * δ) :=
        myY_eq n v δ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ cnt eT i k hk'
      have hunit : yv (eT ⟨i, ⟨k, hk'⟩⟩) ⬝ᵥ yv (eT ⟨i, ⟨k, hk'⟩⟩) = 1 := by
        rw [hyvec]
        exact pt_unit n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgStart n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i + ((k : ℕ) : ℝ) * δ) hframe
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


end SphereLib.Internal.Region.PolygonVertexCellCondition.CellCoverAndDisjointness
