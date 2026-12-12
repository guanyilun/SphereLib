import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
import SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
import SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
open Matrix
open SphereLib.Internal.Region.C2DomainCellCondition.BoundaryCellDefs
open SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs
open SphereLib.Internal.Region.C2DomainCellCondition.MaskDefs

/-! leaf C2CELLS2_whole_c2_layout_c2_mask_mk_lower of blueprint C2CELLS2_whole_c2_layout_c2_mask -/

namespace SphereLib.Internal.Region.C2DomainCellCondition.BoundaryGradientLowerBound

-- Leaf C2CELLS2_whole_c2_layout_c2_mask_mk_lower: l ≤ c2Gs f z on Z.
-- On Z, transversality gives unit v ⊥ z with l ≤ fderiv f z v = c2Grad f z ⬝ᵥ v;
-- v ⊥ z kills the normal part of c2Grad, and Cauchy–Schwarz bounds the rest by c2Gs f z.

theorem grad_dot (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ) :
    fderiv ℝ f z v
      = dotProduct (SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Grad f z) v := by
  have h3 := SphereLib.Internal.Region.C2DomainCrossingBound.lin_apply3 (fderiv ℝ f z) v
  change fderiv ℝ f z v = dotProduct (fun i : Fin 3 => fderiv ℝ f z (Pi.single i 1)) v
  rw [h3]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem dot_cs (t v : Fin 3 → ℝ) (hv : dotProduct v v = 1) :
    dotProduct t v ≤ Real.sqrt (dotProduct t t) := by
  have h := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.cs3 t v
  rw [hv, mul_one] at h
  have h2 : |dotProduct t v| ≤ Real.sqrt (dotProduct t t) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  exact le_trans (le_abs_self (dotProduct t v)) h2

theorem tangential_le (g z v : Fin 3 → ℝ) (hv : dotProduct v v = 1)
    (hvp : dotProduct v z = 0) :
    dotProduct g v
      ≤ Real.sqrt (dotProduct (g - dotProduct g z • z) (g - dotProduct g z • z)) := by
  have hzv : dotProduct z v = 0 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_comm]
    exact hvp
  have ht : dotProduct (g - dotProduct g z • z) v = dotProduct g v := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_sub_left,
        SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_smul_left,
        hzv, mul_zero, sub_zero]
  have hcs := dot_cs (g - dotProduct g z • z) v hv
  calc dotProduct g v = dotProduct (g - dotProduct g z • z) v := ht.symm
    _ ≤ Real.sqrt (dotProduct (g - dotProduct g z • z) (g - dotProduct g z • z)) := hcs

theorem main :
    ∀ (f : (Fin 3 → ℝ) → ℝ) (A B l P : ℝ), ContDiff ℝ 2 f → 0 < l →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v w : Fin 3 → ℝ, v ⬝ᵥ v = 1 → w ⬝ᵥ w = 1 →
      |fderiv ℝ f x v| ≤ B ∧ |iteratedFDeriv ℝ 2 f x ![v, w]| ≤ A) →
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v) →
    ∀ z ∈ {x : Fin 3 → ℝ | x ⬝ᵥ x = 1 ∧ f x = 0}, l ≤ c2Gs f z := by
  intro f A B l P _ _ _ htr z hz
  have hzz : z ⬝ᵥ z = 1 ∧ f z = 0 := hz
  obtain ⟨hzu, hfz⟩ := hzz
  obtain ⟨v, hvn, hvp, hlv⟩ := htr z hzu hfz
  have hg := grad_dot f z v
  set g := SphereLib.Internal.Region.C2DomainCellCondition.LevelSetGeometryDefs.c2Grad f z
  have ht := tangential_le g z v hvn hvp
  calc l ≤ fderiv ℝ f z v := hlv
    _ = dotProduct g v := hg
    _ ≤ Real.sqrt (dotProduct (g - dotProduct g z • z) (g - dotProduct g z • z)) := ht
    _ = c2Gs f z := rfl


end SphereLib.Internal.Region.C2DomainCellCondition.BoundaryGradientLowerBound
