import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
import SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula
import SphereLib.Internal.Crossing.HemisphereCellCondition
import SphereLib.Internal.Region.CapSliverCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_mask2 of blueprint POLYCELLS2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask

-- POLYCELLS2_pl_mask: machine-checked reduction of the exact-mask leaf to one separation step.
-- scripts/stmt_reduce.lean: pgPoly n v -> (separation) -> plMask n v.  The separation step says
-- that the reference cell of the frame, rotCell delta 1 (pgFrame ...), lies inside pgOmega n v;
-- everything else (the two null arcs) is proved here.

theorem det_cross_dot (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (x : Fin 3 → ℝ) :
    Matrix.det ![v i, v (finRotate (n + 3) i), x] = crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ x := by
  calc Matrix.det ![v i, v (finRotate (n + 3) i), x]
      = v i ⬝ᵥ crossProduct (v (finRotate (n + 3) i)) x := (triple_product_eq_det _ _ _).symm
    _ = v (finRotate (n + 3) i) ⬝ᵥ crossProduct x (v i) := triple_product_permutation _ _ _
    _ = x ⬝ᵥ crossProduct (v i) (v (finRotate (n + 3) i)) := triple_product_permutation _ _ _
    _ = crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ x := dotProduct_comm _ _

theorem cross_ne_zero_of_turn (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3))
    (h : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    crossProduct (v i) (v (finRotate (n + 3) i)) ≠ 0 := by
  intro hz
  have h1 := h i
  have h2 : Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))]
      = crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          v (finRotate (n + 3) (finRotate (n + 3) i)) := det_cross_dot n v i _
  rw [h2] at h1
  rw [hz] at h1
  simp at h1

theorem dot_self_pos_of_ne {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnn : (0 : ℝ) ≤ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
  have hne : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.mp h)
  exact lt_of_le_of_ne hnn (Ne.symm hne)

theorem det_norm_pgNrm (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (x : Fin 3 → ℝ)
    (h : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    Matrix.det ![v i, v (finRotate (n + 3) i), x] =
      Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ crossProduct (v i) (v (finRotate (n + 3) i))) *
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ x) := by
  set w : Fin 3 → ℝ := crossProduct (v i) (v (finRotate (n + 3) i)) with hwdef
  have hw : w ≠ 0 := by
    rw [hwdef]
    exact cross_ne_zero_of_turn n v i h
  have hsq : 0 < w ⬝ᵥ w := dot_self_pos_of_ne hw
  have hsqrt : Real.sqrt (w ⬝ᵥ w) ≠ 0 := Real.sqrt_ne_zero'.mpr hsq
  calc Matrix.det ![v i, v (finRotate (n + 3) i), x] = w ⬝ᵥ x := by rw [hwdef]; exact det_cross_dot n v i x
    _ = Real.sqrt (w ⬝ᵥ w) * (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ x) := by
      have key : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = (Real.sqrt (w ⬝ᵥ w))⁻¹ • w := by
        rw [hwdef]
        rfl
      rw [key, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

theorem frame_col (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ) (j : Fin 3) (θ φ : ℝ) :
    ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c).transpose *ᵥ
        SphereLib.Slepian.toSphere θ φ) j =
      (fun r => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c r j) ⬝ᵥ
        SphereLib.Slepian.toSphere θ φ := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, dotProduct]

theorem frame_col2 (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c θ φ : ℝ) :
    ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c).transpose *ᵥ
        SphereLib.Slepian.toSphere θ φ) 2 =
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere θ φ := by
  have hcol : ∀ j : Fin 3,
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i c j 2 =
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i j := by
    intro j
    rfl
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, hcol, dotProduct]

theorem arcsin_neg_iff (x : ℝ) : Real.arcsin x < 0 ↔ x < 0 := by
  rw [lt_iff_not_ge, lt_iff_not_ge, Real.arcsin_nonneg]

/-- the frame coordinates of the sphere point p in the cell frame -/
noncomputable def yc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ)
    (p : ℝ × ℝ) : Fin 3 → ℝ :=
  (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)).transpose *ᵥ
    SphereLib.Slepian.toSphere p.1 p.2

theorem yc_col (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3))
    (k : ℕ) (j : Fin 3) (p : ℝ × ℝ) :
    yc n v δ σ i k p j =
      (fun r => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r j) ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2 :=
  frame_col n v i (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) j p.1 p.2

theorem yc_col2 (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3))
    (k : ℕ) (p : ℝ × ℝ) :
    yc n v δ σ i k p 2 =
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 := by
  rw [yc_col]
  have h : (fun r => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r 2) =
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i := rfl
  rw [h]

theorem mem_cell_yc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ) :
    (p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) ↔
      (0 < yc n v δ σ i k p 0 ∧
        -(δ / 2) ≤ Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0) ∧
        Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0) < δ / 2 ∧
        |Real.arcsin (yc n v δ σ i k p 2)| < δ) := by
  rfl

theorem mem_rot_yc (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (s : ℝ) (p : ℝ × ℝ) :
    (p ∈ SphereLib.Slepian.rotCell δ s
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) ↔
      (|Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0)| < δ / 2 ∧
        0 < yc n v δ σ i k p 0 ∧
        0 < s * Real.arcsin (yc n v δ σ i k p 2) ∧
        s * Real.arcsin (yc n v δ σ i k p 2) < δ) := by
  rfl

theorem mem_om (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (p : ℝ × ℝ) :
    (p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) ↔
      ∀ j : Fin (n + 3),
        0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), SphereLib.Slepian.toSphere p.1 p.2] :=
  Iff.rfl

theorem regionArea_nonneg (A : Set (ℝ × ℝ)) : 0 ≤ SphereLib.Slepian.regionArea A := by
  unfold SphereLib.Slepian.regionArea
  refine intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ hθ => ?_)
  refine intervalIntegral.integral_nonneg
    (mul_nonneg zero_le_two Real.pi_pos.le) (fun φ hφ => ?_)
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) (θ, φ))
    (Real.sin_nonneg_of_nonneg_of_le_pi (Set.mem_Icc.mp hθ).1 (Set.mem_Icc.mp hθ).2)

theorem gc_meas (a : Fin 3 → ℝ) :
    MeasurableSet {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0} := by
  have h : {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0}
      = (fun p : ℝ × ℝ => a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) ⁻¹' {(0:ℝ)} := by
    ext p
    simp
  rw [h]
  exact MeasurableSet.preimage (measurableSet_singleton (0:ℝ))
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pl_dot a)

theorem gc_null (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0} = 0 := by
  have hsum : (∑ i : Fin 3, a i ^ 2) = 1 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.dot_self_sum a ha
  set q : ℝ × ℝ := SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart a with hqdef
  have hchart : SphereLib.Slepian.toSphere q.1 q.2 = a := by
    rw [hqdef]
    exact SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcChart_sphere a hsum
  set V : Matrix (Fin 3) (Fin 3) ℝ := SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat q.1 q.2
    with hVdef
  have hVmem : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [hVdef]
    exact SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat_SO q.1 q.2
  have hj : ∀ j : Fin 3, V j 2 = a j := by
    intro j
    rw [hVdef]
    show SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat q.1 q.2 j 2 = a j
    simp only [SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarMat, Matrix.of_apply]
    have h3 : SphereLib.Internal.Crossing.PolarCoordinateIntegral.PolarIntegralFormula.polarCols q.1 q.2 2
        = SphereLib.Slepian.toSphere q.1 q.2 := rfl
    rw [h3, hchart]
  have key : ∀ x : Fin 3 → ℝ, a ⬝ᵥ x = (V.transpose *ᵥ x) 2 := by
    intro x
    simp only [Matrix.mulVec, Matrix.transpose, Matrix.of_apply, hj, dotProduct]
  have htau : ∀ p : ℝ × ℝ,
      (V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2
        = Real.cos ((SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau V p).1) := by
    intro p
    rw [← SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_tau_sphere V hVmem p]
    show (SphereLib.Slepian.toSphere _ _) 2 = Real.cos _
    rfl
  have hEq : {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0}
      = (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau V) ⁻¹'
          {q' : ℝ × ℝ | q'.1 = Real.pi / 2} := by
    ext p
    show (a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0) ↔
      ((SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau V p).1 = Real.pi / 2)
    have hzz : (a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0) ↔
        ((V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 = 0) := by
      constructor
      · intro hp
        rw [← key]
        exact hp
      · intro hp
        rw [key]
        exact hp
    have harr : ((V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2 = 0) ↔
        ((SphereLib.Internal.Crossing.RotationInvariantCellCondition.rcTau V p).1 = Real.pi / 2) := by
      constructor
      · intro hp
        have : Real.arccos ((V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2) = Real.pi / 2 :=
          (Real.arccos_eq_pi_div_two).mpr hp
        exact this
      · intro hp
        have : Real.arccos ((V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) 2) = Real.pi / 2 := hp
        exact (Real.arccos_eq_pi_div_two).mp this
    exact hzz.trans harr
  have hA : MeasurableSet {q' : ℝ × ℝ | q'.1 = Real.pi / 2} := by
    have h : {q' : ℝ × ℝ | q'.1 = Real.pi / 2}
        = (fun q' : ℝ × ℝ => q'.1) ⁻¹' {Real.pi / 2} := by
      ext q'
      simp
    rw [h]
    exact continuous_fst.measurable (measurableSet_singleton _)
  have hlines : ∀ θ φ : ℝ, (θ, φ) ∈ ({q' : ℝ × ℝ | q'.1 = Real.pi / 2} : Set (ℝ × ℝ)) →
      θ = Real.pi / 2 ∨ φ = 0 ∨ φ = 0 := by
    intro θ φ hmem
    exact Or.inl hmem
  have hA0 : SphereLib.Slepian.regionArea ({q' : ℝ × ℝ | q'.1 = Real.pi / 2} : Set (ℝ × ℝ)) = 0 :=
    SphereLib.Internal.Crossing.HemisphereCellCondition.regionArea_zero_of_lines
      ({q' : ℝ × ℝ | q'.1 = Real.pi / 2}) 0 0 hlines
  rw [hEq,
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_regionArea V hVmem hA,
    hA0]

theorem regionArea_union_le (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    SphereLib.Slepian.regionArea (A ∪ B) ≤ SphereLib.Slepian.regionArea A + SphereLib.Slepian.regionArea B := by
  have hAB : MeasurableSet (A ∪ B) := hA.union hB
  rw [SphereLib.Internal.Region.CapSliverCrossingBound.cs_area_measure _ hAB,
    SphereLib.Internal.Region.CapSliverCrossingBound.cs_area_measure _ hA,
    SphereLib.Internal.Region.CapSliverCrossingBound.cs_area_measure _ hB]
  exact MeasureTheory.measureReal_union_le
    (μ := SphereLib.Internal.Region.CapSliverCrossingBound.cs_mu) A B

theorem gc_null_ne (a : Fin 3 → ℝ) (ha : a ≠ 0) :
    SphereLib.Slepian.regionArea {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0} = 0 := by
  have hq : 0 < a ⬝ᵥ a := dot_self_pos_of_ne ha
  have hqle : 0 ≤ a ⬝ᵥ a := le_of_lt hq
  have hqne : a ⬝ᵥ a ≠ 0 := ne_of_gt hq
  set b : Fin 3 → ℝ := (Real.sqrt (a ⬝ᵥ a))⁻¹ • a with hbdef
  have hbb : b ⬝ᵥ b = 1 := by
    rw [hbdef, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsqrt : Real.sqrt (a ⬝ᵥ a) ≠ 0 := Real.sqrt_ne_zero'.mpr hq
    field_simp [hsqrt]
    rw [Real.sq_sqrt hqle]
  have hpoint : ∀ p : ℝ × ℝ, (b ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0 ↔
      a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0) := by
    intro p
    have hbb : b ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2
        = (Real.sqrt (a ⬝ᵥ a))⁻¹ * (a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2) := by
      rw [hbdef, smul_dotProduct, smul_eq_mul]
    constructor
    · intro h
      rw [hbb] at h
      have hinv : (Real.sqrt (a ⬝ᵥ a))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hq)
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hinv h
    · intro h
      rw [hbb, h, mul_zero]
  have hEq : {p : ℝ × ℝ | a ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0}
      = {p : ℝ × ℝ | b ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 = 0} := by
    ext p
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
    exact (hpoint p).symm
  rw [hEq]
  exact gc_null b hbb

theorem omega_meas (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) :
    MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) := by
  have h : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v
      = ⋂ j : Fin (n + 3),
        {p : ℝ × ℝ | (0 : ℝ) ≤ Matrix.det ![v j, v (finRotate (n + 3) j),
          SphereLib.Slepian.toSphere p.1 p.2]} := by
    ext p
    rw [Set.mem_iInter, Set.mem_setOf_eq]
    exact mem_om n v p
  rw [h]
  refine MeasurableSet.iInter (fun j => ?_)
  have h2 : {p : ℝ × ℝ | (0 : ℝ) ≤ Matrix.det ![v j, v (finRotate (n + 3) j),
      SphereLib.Slepian.toSphere p.1 p.2]}
      = {p : ℝ × ℝ | (0 : ℝ) ≤ crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
          SphereLib.Slepian.toSphere p.1 p.2} := by
    ext p
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, det_cross_dot n v j (SphereLib.Slepian.toSphere p.1 p.2)]
  rw [h2]
  exact measurableSet_le measurable_const
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pl_dot (crossProduct (v j) (v (finRotate (n + 3) j))))

theorem nrm_facts (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3))
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 1) ∧
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 1) ∧
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ v i = 0) ∧
      (v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0) ∧
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ v i = 0) ∧
      (v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0) := by
  have hw : 0 < crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i)) :=
    dot_self_pos_of_ne (cross_ne_zero_of_turn n v i hturn)
  have key : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i =
      (Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
        crossProduct (v i) (v (finRotate (n + 3) i))))⁻¹ •
        crossProduct (v i) (v (finRotate (n + 3) i)) := rfl
  have hp := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonTangentFrame.pf_nrm_tng (v i)
      (v (finRotate (n + 3) i)) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i)
      (hunit i) hw key
  have hnn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 1 := hp.1
  have hnv : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ v i = 0 := hp.2.1
  have htt : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 1 := by
    show crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) ⬝ᵥ
        crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) = 1
    exact hp.2.2.1
  have htv : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ v i = 0 := by
    show crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) ⬝ᵥ v i = 0
    exact hp.2.2.2.1
  have htn : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i ⬝ᵥ
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0 := by
    show crossProduct (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (v i) ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0
    exact hp.2.2.2.2
  have hvt : v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.v_dot_cross_t n v i
  have hvn : v i ⬝ᵥ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i = 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.nrm_dot_v_zero' n v i
  exact ⟨hnn, htt, htv, hvt, hnv, hvn⟩

theorem col0_sq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c ⬝ᵥ
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c = 1 := by
  have hf := nrm_facts n v i hunit hturn
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.pt_dot n v hunit i c, hf.2.1, one_mul,
    Real.cos_sq_add_sin_sq]

theorem col1_sq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    ((-Real.sin c) • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) ⬝ᵥ
        ((-Real.sin c) • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = 1 := by
  have hf := nrm_facts n v i hunit hturn
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.dot_smul_add (-Real.sin c) (Real.cos c) (v i)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i)]
  rw [hunit i, hf.2.2.2.1, hf.2.2.1, hf.2.1]
  nlinarith [Real.cos_sq_add_sin_sq c]

theorem col0_col1 (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (i : Fin (n + 3)) (c : ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c ⬝ᵥ
        ((-Real.sin c) • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = 0 := by
  have hf := nrm_facts n v i hunit hturn
  show (Real.cos c • v i + Real.sin c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) ⬝ᵥ
      ((-Real.sin c) • v i + Real.cos c • SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i) = 0
  rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonPoleGeometry.dot_smul_add_cross (Real.cos c) (Real.sin c)
      (-Real.sin c) (Real.cos c) (v i) (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i)]
  rw [hunit i, hf.2.2.2.1, hf.2.2.1, hf.2.1]
  nlinarith [Real.cos_sq_add_sin_sq c]

/-- the second null direction: the boundary line arctan(y1/y0) = -delta/2 of the cell -/
noncomputable def a2v (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3))
    (k : ℕ) : Fin 3 → ℝ :=
  (fun r : Fin 3 => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r 1) +
    Real.tan (δ / 2) • (fun r : Fin 3 => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r 0)

theorem a2v_eq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) :
    a2v n v δ σ i k =
      (fun r : Fin 3 => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r 1) +
        Real.tan (δ / 2) • (fun r : Fin 3 => SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k) r 0) :=
  rfl

theorem dot_add_smul_left (u w x : Fin 3 → ℝ) (τ : ℝ) :
    (u + τ • w) ⬝ᵥ x = u ⬝ᵥ x + τ * (w ⬝ᵥ x) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem dot_add_smul_self (u w : Fin 3 → ℝ) (τ : ℝ) :
    (u + τ • w) ⬝ᵥ (u + τ • w) = u ⬝ᵥ u + 2 * τ * (u ⬝ᵥ w) + τ ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  rw [dotProduct_comm w u]
  ring

theorem a2v_dot (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ) :
    a2v n v δ σ i k ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 =
      yc n v δ σ i k p 1 + Real.tan (δ / 2) * yc n v δ σ i k p 0 := by
  rw [a2v_eq, dot_add_smul_left, ← yc_col n v δ σ i k 1 p, ← yc_col n v δ σ i k 0 p]

theorem a2v_sq (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    a2v n v δ σ i k ⬝ᵥ a2v n v δ σ i k = 1 + Real.tan (δ / 2) ^ 2 := by
  set τ : ℝ := Real.tan (δ / 2)
  set c : ℝ := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k
  set X : Fin 3 → ℝ := (-Real.sin c) • v i + Real.cos c •
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgTng n v i
  set Y : Fin 3 → ℝ := SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPt n v i c
  have hX : X ⬝ᵥ X = 1 := col1_sq n v i c hunit hturn
  have hY : Y ⬝ᵥ Y = 1 := col0_sq n v i c hunit hturn
  have hXY : X ⬝ᵥ Y = 0 := by
    rw [dotProduct_comm]
    exact col0_col1 n v i c hunit hturn
  have hform : a2v n v δ σ i k = X + τ • Y := rfl
  rw [hform, dot_add_smul_self, hX, hXY, hY]
  ring

theorem a2v_ne_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))]) :
    a2v n v δ σ i k ≠ 0 := by
  intro h
  have hsq := a2v_sq n v δ σ i k hunit hturn
  rw [h] at hsq
  simp at hsq
  nlinarith [sq_nonneg (Real.tan (δ / 2))]

theorem tan_half_key (δ y0 y1 : ℝ) (hy0 : 0 < y0) (h : Real.arctan (y1 / y0) = -(δ / 2)) :
    y1 + Real.tan (δ / 2) * y0 = 0 := by
  have ht : Real.tan (Real.arctan (y1 / y0)) = y1 / y0 := Real.tan_arctan _
  rw [h] at ht
  rw [Real.tan_neg] at ht
  have hdiv : y1 / y0 = -Real.tan (δ / 2) := by linarith
  have hm2 : y1 = -Real.tan (δ / 2) * y0 := by
    have h1 : y1 = (y1 / y0) * y0 := (div_mul_cancel₀ y1 (ne_of_gt hy0)).symm
    rw [h1, hdiv]
  linarith

theorem mem_gcA (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ) (h : yc n v δ σ i k p 2 = 0) :
    p ∈ {q : ℝ × ℝ | SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Slepian.toSphere q.1 q.2 = 0} := by
  rw [Set.mem_setOf_eq, ← yc_col2 n v δ σ i k p]
  exact h

theorem b1_cell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ)
    (h : p ∈ SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) :
    p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k := by
  rw [mem_rot_yc] at h
  rw [mem_cell_yc]
  rcases h with ⟨h1, h2, h3, h4⟩
  have hA : 0 < Real.arcsin (yc n v δ σ i k p 2) := by
    have : 0 < (1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) := h3
    rw [one_mul] at this
    exact this
  have hAδ : Real.arcsin (yc n v δ σ i k p 2) < δ := by
    have : (1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) < δ := h4
    rw [one_mul] at this
    exact this
  refine ⟨h2, ?_, ?_, ?_⟩
  · exact le_of_lt (neg_lt_of_abs_lt h1)
  · exact lt_of_abs_lt h1
  · rw [abs_of_pos hA]
    exact hAδ

theorem b2_cell (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ)
    (h : p ∈ SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) :
    p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k := by
  rw [mem_rot_yc] at h
  rw [mem_cell_yc]
  rcases h with ⟨h1, h2, h3, h4⟩
  have hA : Real.arcsin (yc n v δ σ i k p 2) < 0 := by
    have : 0 < (-1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) := h3
    nlinarith
  have hAδ : -δ < Real.arcsin (yc n v δ σ i k p 2) := by
    have : (-1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) < δ := h4
    nlinarith
  refine ⟨h2, ?_, ?_, ?_⟩
  · exact le_of_lt (neg_lt_of_abs_lt h1)
  · exact lt_of_abs_lt h1
  · rw [abs_of_neg hA]
    nlinarith

theorem b2_out_om (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (h : p ∈ SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) :
    p ∉ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v := by
  rw [mem_rot_yc] at h
  rcases h with ⟨_, _, h3, _⟩
  have hA : Real.arcsin (yc n v δ σ i k p 2) < 0 := by
    have : 0 < (-1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) := h3
    nlinarith
  have hy2 : yc n v δ σ i k p 2 < 0 := (arcsin_neg_iff _).mp hA
  intro hom
  rw [mem_om] at hom
  have hle := hom i
  have hdn := det_norm_pgNrm n v i (SphereLib.Slepian.toSphere p.1 p.2) hturn
  have hsq : 0 < Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
      crossProduct (v i) (v (finRotate (n + 3) i))) :=
    Real.sqrt_pos.mpr (dot_self_pos_of_ne (cross_ne_zero_of_turn n v i hturn))
  have hdet : Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere p.1 p.2]
      = Real.sqrt (crossProduct (v i) (v (finRotate (n + 3) i)) ⬝ᵥ
          crossProduct (v i) (v (finRotate (n + 3) i))) * yc n v δ σ i k p 2 := by
    rw [hdn, yc_col2]
  rw [hdet] at hle
  nlinarith

theorem cell_split (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ) (p : ℝ × ℝ)
    (h : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) :
    p ∈ SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ∨
    p ∈ SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ∨
    yc n v δ σ i k p 2 = 0 ∨
    Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0) = -(δ / 2) := by
  rw [mem_cell_yc] at h
  rcases h with ⟨hy0, hlo, hhi, hA⟩
  by_cases hy2 : yc n v δ σ i k p 2 = 0
  · exact Or.inr (Or.inr (Or.inl hy2))
  by_cases ht : |Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0)| < δ / 2
  · by_cases hp : 0 < yc n v δ σ i k p 2
    · refine Or.inl ?_
      rw [mem_rot_yc]
      refine ⟨ht, hy0, ?_, ?_⟩
      · rw [one_mul]
        exact Real.arcsin_pos.mpr hp
      · rw [one_mul]
        exact lt_of_abs_lt hA
    · refine Or.inr (Or.inl ?_)
      rw [mem_rot_yc]
      have hy2lt : yc n v δ σ i k p 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) hy2
      have hAneg : Real.arcsin (yc n v δ σ i k p 2) < 0 := (arcsin_neg_iff _).mpr hy2lt
      refine ⟨ht, hy0, ?_, ?_⟩
      · rw [neg_mul, one_mul]
        exact neg_pos.mpr hAneg
      · rw [neg_mul, one_mul]
        have hAδ : -δ < Real.arcsin (yc n v δ σ i k p 2) := neg_lt_of_abs_lt hA
        nlinarith
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hge : δ / 2 ≤ |Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0)| := not_lt.mp ht
    have hle : Real.arctan (yc n v δ σ i k p 1 / yc n v δ σ i k p 0) ≤ -(δ / 2) := by
      rcases le_abs.mp hge with h | h
      · linarith
      · linarith
    exact le_antisymm hle hlo

theorem sd1_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (hsep : SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ⊆
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) :
    SphereLib.Slepian.regionArea
        (symmDiff (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v ∩
            SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
          (SphereLib.Slepian.rotCell δ 1
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) = 0 := by
  set GA : Set (ℝ × ℝ) := {q : ℝ × ℝ | SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Slepian.toSphere q.1 q.2 = 0} with hGA
  set GB : Set (ℝ × ℝ) := {q : ℝ × ℝ | a2v n v δ σ i k ⬝ᵥ
      SphereLib.Slepian.toSphere q.1 q.2 = 0} with hGB
  have hGA0 : SphereLib.Slepian.regionArea GA = 0 := by
    rw [hGA]
    exact gc_null_ne (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (by
      intro h
      have hnn := (nrm_facts n v i hunit hturn).1
      rw [h] at hnn
      simp at hnn)
  have hGB0 : SphereLib.Slepian.regionArea GB = 0 := by
    rw [hGB]
    exact gc_null_ne (a2v n v δ σ i k) (a2v_ne_zero n v δ σ i k hunit hturn)
  have hle : SphereLib.Slepian.regionArea (GA ∪ GB)
      ≤ SphereLib.Slepian.regionArea GA + SphereLib.Slepian.regionArea GB :=
    regionArea_union_le GA GB (gc_meas _) (gc_meas _)
  rw [hGA0, hGB0] at hle
  have hge : 0 ≤ SphereLib.Slepian.regionArea (GA ∪ GB) := regionArea_nonneg (GA ∪ GB)
  have hN : SphereLib.Slepian.regionArea (GA ∪ GB) = 0 := by linarith
  have hsub : symmDiff
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v ∩
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ 1
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))
      ⊆ GA ∪ GB := by
    intro p hp
    simp only [Set.mem_symmDiff] at hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hcell : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k := hp1.2
      have hom : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v := hp1.1
      rcases cell_split n v δ σ i k p hcell with h | h | h | h
      · exact absurd h hp2
      · exact absurd hom (b2_out_om n v δ σ i k p hturn h)
      · rw [hGA, hGB]
        exact Or.inl (mem_gcA n v δ σ i k p h)
      · rw [hGA, hGB]
        refine Or.inr ?_
        rw [Set.mem_setOf_eq]
        have hkey : a2v n v δ σ i k ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 =
            yc n v δ σ i k p 1 + Real.tan (δ / 2) * yc n v δ σ i k p 0 :=
          a2v_dot n v δ σ i k p
        rw [hkey]
        have hy0 : 0 < yc n v δ σ i k p 0 := by
          rw [mem_cell_yc] at hcell
          exact hcell.1
        exact tan_half_key δ (yc n v δ σ i k p 0) (yc n v δ σ i k p 1) hy0 h
    · have hom : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v := hsep hp1
      have hcell : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k :=
        b1_cell n v δ σ i k p hp1
      exact absurd ⟨hom, hcell⟩ hp2
  have hcellM : MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pl_cell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k
  have homM : MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) :=
    omega_meas n v
  have hb1M : MeasurableSet (SphereLib.Slepian.rotCell δ 1
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ 1
  have hNM : MeasurableSet (GA ∪ GB) := (gc_meas _).union (gc_meas _)
  have hsdM : MeasurableSet (symmDiff
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) :=
    (homM.inter hcellM).symmDiff hb1M
  have hmono : SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))))
      ≤ SphereLib.Slepian.regionArea (GA ∪ GB) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono hsub hsdM hNM
  rw [hN] at hmono
  have hnn : 0 ≤ SphereLib.Slepian.regionArea (symmDiff
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) :=
    regionArea_nonneg _
  linarith

theorem sd2_zero (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (δ : ℝ) (σ : Fin (n + 3) → ℝ)
    (i : Fin (n + 3)) (k : ℕ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))])
    (hsep : SphereLib.Slepian.rotCell δ 1
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ⊆
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) :
    SphereLib.Slepian.regionArea
        (symmDiff ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
            SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
          (SphereLib.Slepian.rotCell δ (-1)
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) = 0 := by
  set GA : Set (ℝ × ℝ) := {q : ℝ × ℝ | SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
      SphereLib.Slepian.toSphere q.1 q.2 = 0} with hGA
  set GB : Set (ℝ × ℝ) := {q : ℝ × ℝ | a2v n v δ σ i k ⬝ᵥ
      SphereLib.Slepian.toSphere q.1 q.2 = 0} with hGB
  have hGA0 : SphereLib.Slepian.regionArea GA = 0 := by
    rw [hGA]
    exact gc_null_ne (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i) (by
      intro h
      have hnn := (nrm_facts n v i hunit hturn).1
      rw [h] at hnn
      simp at hnn)
  have hGB0 : SphereLib.Slepian.regionArea GB = 0 := by
    rw [hGB]
    exact gc_null_ne (a2v n v δ σ i k) (a2v_ne_zero n v δ σ i k hunit hturn)
  have hle : SphereLib.Slepian.regionArea (GA ∪ GB)
      ≤ SphereLib.Slepian.regionArea GA + SphereLib.Slepian.regionArea GB :=
    regionArea_union_le GA GB (gc_meas _) (gc_meas _)
  rw [hGA0, hGB0] at hle
  have hge : 0 ≤ SphereLib.Slepian.regionArea (GA ∪ GB) := regionArea_nonneg (GA ∪ GB)
  have hN : SphereLib.Slepian.regionArea (GA ∪ GB) = 0 := by linarith
  have hsub : symmDiff
        ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
        (SphereLib.Slepian.rotCell δ (-1)
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))
      ⊆ GA ∪ GB := by
    intro p hp
    simp only [Set.mem_symmDiff] at hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hcell : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k := hp1.2
      have hom : p ∉ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v := hp1.1
      rcases cell_split n v δ σ i k p hcell with h | h | h | h
      · exact absurd (hsep h) hom
      · exact absurd h hp2
      · rw [hGA, hGB]
        exact Or.inl (mem_gcA n v δ σ i k p h)
      · rw [hGA, hGB]
        refine Or.inr ?_
        rw [Set.mem_setOf_eq]
        have hkey : a2v n v δ σ i k ⬝ᵥ SphereLib.Slepian.toSphere p.1 p.2 =
            yc n v δ σ i k p 1 + Real.tan (δ / 2) * yc n v δ σ i k p 0 :=
          a2v_dot n v δ σ i k p
        rw [hkey]
        have hy0 : 0 < yc n v δ σ i k p 0 := by
          rw [mem_cell_yc] at hcell
          exact hcell.1
        exact tan_half_key δ (yc n v δ σ i k p 0) (yc n v δ σ i k p 1) hy0 h
    · refine absurd (?_ : p ∈ (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) hp2
      exact Set.mem_inter (b2_out_om n v δ σ i k p hturn hp1) (b2_cell n v δ σ i k p hp1)
  have hcellM : MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.pl_cell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k
  have homM : MeasurableSet (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) :=
    omega_meas n v
  have hb2M : MeasurableSet (SphereLib.Slepian.rotCell δ (-1)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))) :=
    SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_rotCell_meas δ (-1)
  have hNM : MeasurableSet (GA ∪ GB) := (gc_meas _).union (gc_meas _)
  have hsdM : MeasurableSet (symmDiff
      ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) :=
    (homM.compl.inter hcellM).symmDiff hb2M
  have hmono : SphereLib.Slepian.regionArea (symmDiff
      ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k))))
      ≤ SphereLib.Slepian.regionArea (GA ∪ GB) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellAreaCount.regionArea_mono hsub hsdM hNM
  rw [hN] at hmono
  have hnn : 0 ≤ SphereLib.Slepian.regionArea (symmDiff
      ((SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v)ᶜ ∩
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k)
      (SphereLib.Slepian.rotCell δ (-1)
        (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
          (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)))) :=
    regionArea_nonneg _
  linarith

theorem plMask_of_hsep (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hpoly : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v)
    (hsep : ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < τ₁ →
      ∀ (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ),
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
        k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i →
        SphereLib.Slepian.rotCell δ 1
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ⊆
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plMask n v := by
  obtain ⟨τ₁, hτ₁, hsep⟩ := hsep
  have hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1 := hpoly.2.1
  have hturn : ∀ i : Fin (n + 3), 0 < Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))] := hpoly.2.2.2.1
  refine ⟨min τ₁ 1, lt_min hτ₁ one_pos, ?_⟩
  intro δ hδ0 hδ1 σ hσ i k hk
  have hδτ : δ < τ₁ := lt_of_lt_of_le hδ1 (min_le_left τ₁ 1)
  have h1 := sd1_zero n v δ σ i k hunit hturn (hsep δ hδ0 hδτ σ i k hσ hk)
  have h2 := sd2_zero n v δ σ i k hunit hturn (hsep δ hδ0 hδτ σ i k hσ hk)
  rw [h1, h2]
  norm_num

/-! ## plCore ⇒ hsep, closing the one gap of the earlier attempt

Inside a cell, `plCore` says the cell's own normal `pgNrm i` pairs with the point *strictly less*
than every other edge's normal does.  A point of `rotCell δ 1 (pgFrame i (pgCentre i k))` lies in the
cell (`b1_cell`) and has `yc … p 2 = pgNrm i ⬝ᵥ toSphere p.1 p.2 > 0`.  Hence every `pgNrm j ⬝ᵥ x > 0`,
so every edge determinant `√(cross·cross)·(pgNrm j ⬝ᵥ x) > 0`, i.e. the point lies in `pgOmega`.  This
is exactly the missing separation `hsep`. -/

theorem hsep_of_plCore (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hpoly : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v)
    (hcore : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCore n v) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < τ₁ →
      ∀ (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ),
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgShift n δ σ →
        k < SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCount n v δ
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) i →
        SphereLib.Slepian.rotCell δ 1
            (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgFrame n v i
              (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCentre n v δ σ i k)) ⊆
          SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgOmega n v := by
  have hturn : ∀ j : Fin (n + 3), 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))] := hpoly.2.2.2.1
  obtain ⟨τ₀, hτ₀, hcore'⟩ := hcore
  refine ⟨τ₀, hτ₀, ?_⟩
  intro δ hδ0 hδ1 σ i k hσ hk p hp
  have hcell : p ∈ SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgCell n v δ
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgK n v * δ) σ i k :=
    b1_cell n v δ σ i k p hp
  have hy2pos : (0:ℝ) < yc n v δ σ i k p 2 := by
    have h4 : (0:ℝ) < (1:ℝ) * Real.arcsin (yc n v δ σ i k p 2) :=
      ((mem_rot_yc n v δ σ i k 1 p).mp hp).2.2.1
    rw [one_mul] at h4
    exact Real.arcsin_pos.mp h4
  have hi : (0:ℝ) <
      SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2 := by
    rw [← yc_col2 n v δ σ i k p]
    exact hy2pos
  rw [mem_om n v p]
  intro j
  have hdn := det_norm_pgNrm n v j (SphereLib.Slepian.toSphere p.1 p.2) hturn
  rw [hdn]
  by_cases hj : j = i
  · subst hj
    exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hi)
  · have hlt : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v i ⬝ᵥ
        SphereLib.Slepian.toSphere p.1 p.2 <
        SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgNrm n v j ⬝ᵥ
          SphereLib.Slepian.toSphere p.1 p.2 :=
      hcore' δ hδ0 hδ1 σ hσ i k hk p.1 p.2 hcell j hj
    exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (lt_trans hi hlt))

theorem main (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hpoly : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.pgPoly n v)
    (hcore : SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plCore n v) :
    SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs.plMask n v :=
  plMask_of_hsep n v hpoly (hsep_of_plCore n v hpoly hcore)


end SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
