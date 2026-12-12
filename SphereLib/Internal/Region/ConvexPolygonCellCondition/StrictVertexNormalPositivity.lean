import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_core_pc_far_fa_strict of blueprint POLYCELLS2_pl_core_pc_far -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.StrictVertexNormalPositivity

theorem det_self_left (a b : Fin 3 → ℝ) : Matrix.det ![a, a, b] = 0 := by
  rw [← triple_product_eq_det a a b]
  exact dot_self_cross a b

theorem det_self_mid (a b : Fin 3 → ℝ) : Matrix.det ![a, b, a] = 0 := by
  rw [← triple_product_eq_det a b a]
  exact dot_cross_self b a

theorem det_self_right (a b : Fin 3 → ℝ) : Matrix.det ![a, b, b] = 0 := by
  rw [← triple_product_eq_det a b b, cross_self b]
  simp

theorem det_slot3 (x y p q : Fin 3 → ℝ) (a b : ℝ) :
    Matrix.det ![x, y, a • p + b • q] = a * Matrix.det ![x, y, p] + b * Matrix.det ![x, y, q] := by
  rw [← triple_product_eq_det x y (a • p + b • q), ← triple_product_eq_det x y p,
    ← triple_product_eq_det x y q]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det_slot1 (p q y z : Fin 3 → ℝ) (a b : ℝ) :
    Matrix.det ![a • p + b • q, y, z] = a * Matrix.det ![p, y, z] + b * Matrix.det ![q, y, z] := by
  rw [← triple_product_eq_det (a • p + b • q) y z, ← triple_product_eq_det p y z,
    ← triple_product_eq_det q y z]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem det_slot2 (x p q z : Fin 3 → ℝ) (a b : ℝ) :
    Matrix.det ![x, a • p + b • q, z] = a * Matrix.det ![x, p, z] + b * Matrix.det ![x, q, z] := by
  rw [← triple_product_eq_det x (a • p + b • q) z, ← triple_product_eq_det x p z,
    ← triple_product_eq_det x q z]
  simp only [Matrix.vec3_dotProduct, cross_apply]
  dsimp only [Matrix.cons_val]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem cross_ne_of_unit {p q : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hne : p ≠ q) (hneg : p ≠ -q) : crossProduct p q ≠ 0 := by
  have h1 : p ⬝ᵥ q < 1 := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one hp hq hne
  have h2 : (-q) ⬝ᵥ (-q) = 1 := by rw [neg_dotProduct_neg, hq]
  have h3 : p ⬝ᵥ -q < 1 := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.dot_ne_one hp h2 hneg
  have h4 : p ⬝ᵥ -q = -(p ⬝ᵥ q) := dotProduct_neg p q
  have h5 : -(p ⬝ᵥ q) < 1 := by rw [← h4]; exact h3
  have hlt : (p ⬝ᵥ q) ^ 2 < 1 := by nlinarith
  have hkey : (crossProduct p q) ⬝ᵥ (crossProduct p q) = 1 - (p ⬝ᵥ q) ^ 2 := by
    rw [cross_dot_cross p q p q, hp, hq, dotProduct_comm q p]
    ring
  have hpos : 0 < (crossProduct p q) ⬝ᵥ (crossProduct p q) := by rw [hkey]; nlinarith
  intro hz
  rw [hz] at hpos
  simp at hpos

theorem mem_span2 (p q w u : Fin 3 → ℝ) (hD : 0 < Matrix.det ![p, q, w])
    (hu : Matrix.det ![p, q, u] = 0) : ∃ s t : ℝ, u = s • p + t • q := by
  have hD0 : Matrix.det ![p, q, w] ≠ 0 := ne_of_gt hD
  have key : ∀ j : Fin 3, Matrix.det ![p, q, w] * u j
      = Matrix.det ![u, q, w] * p j + Matrix.det ![p, u, w] * q j + Matrix.det ![p, q, u] * w j :=
    fun j => SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_cramer_row p q w u j
  refine ⟨Matrix.det ![u, q, w] / Matrix.det ![p, q, w],
    Matrix.det ![p, u, w] / Matrix.det ![p, q, w], ?_⟩
  funext j
  have hj := SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_solve3 hD0 (key j)
  rw [hu, zero_div, zero_mul, add_zero] at hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact hj

theorem det3_span_zero (p q w : Fin 3 → ℝ) (hD : 0 < Matrix.det ![p, q, w])
    (u₁ u₂ u₃ : Fin 3 → ℝ) (h₁ : Matrix.det ![p, q, u₁] = 0) (h₂ : Matrix.det ![p, q, u₂] = 0)
    (h₃ : Matrix.det ![p, q, u₃] = 0) : Matrix.det ![u₁, u₂, u₃] = 0 := by
  obtain ⟨s₁, t₁, r₁⟩ := mem_span2 p q w u₁ hD h₁
  obtain ⟨s₂, t₂, r₂⟩ := mem_span2 p q w u₂ hD h₂
  obtain ⟨s₃, t₃, r₃⟩ := mem_span2 p q w u₃ hD h₃
  simp only [r₁, r₂, r₃]
  simp only [det_slot1, det_slot2, det_slot3]
  simp only [det_self_left, det_self_mid, det_self_right, mul_zero, add_zero]

lemma swap_repr1 (x y z : Fin 3 → ℝ) (s t : ℝ) (hs : 0 < s) (ht : t < 0)
    (h : z = s • x + t • y) : ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ x = β • z + γ • y := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have key : ∀ i : Fin 3, x i * s = z i - t * y i := by
    intro i
    have hi : z i = s * x i + t * y i := by
      rw [h]
      simp [smul_eq_mul]
    rw [hi]
    ring
  refine ⟨1 / s, -t / s, one_div_pos.mpr hs, div_pos (neg_pos.mpr ht) hs, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h4 : x i = (z i - t * y i) / s := eq_div_of_mul_eq hs0 (key i)
  rw [h4]
  field_simp [hs0]
  nlinarith

lemma swap_repr2 (x y z : Fin 3 → ℝ) (s t : ℝ) (hs : s < 0) (ht : 0 < t)
    (h : z = s • x + t • y) : ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ y = β • z + γ • x := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have key : ∀ i : Fin 3, y i * t = z i - s * x i := by
    intro i
    have hi : z i = s * x i + t * y i := by
      rw [h]
      simp [smul_eq_mul]
    rw [hi]
    ring
  refine ⟨1 / t, -s / t, one_div_pos.mpr ht, div_pos (neg_pos.mpr hs) ht, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h4 : y i = (z i - s * x i) / t := eq_div_of_mul_eq ht0 (key i)
  rw [h4]
  field_simp [ht0]
  nlinarith

theorem core_false (N : ℕ) (v : Fin N → Fin 3 → ℝ)
    (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (hleft : ∀ i k : Fin N, 0 ≤ Matrix.det ![v i, v (finRotate N i), v k])
    (hturn : ∀ i : Fin N, 0 < Matrix.det ![v i, v (finRotate N i), v (finRotate N (finRotate N i))])
    (hinj : Function.Injective v)
    (hanti : ∀ a b : Fin N, v a ≠ - v b)
    (a b c : Fin N) (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (_hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c)
    (hrep : v a = β • v b + γ • v c) : False := by
  have hbc' : v b ≠ v c := fun h => hbc (hinj h)
  have hne : v b ≠ - v c := hanti b c
  have hcross : crossProduct (v b) (v c) ≠ 0 :=
    cross_ne_of_unit (hunit b) (hunit c) hbc' hne
  have hD : 0 < Matrix.det ![v b, v c, crossProduct (v b) (v c)] := by
    rw [← SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.dot_cross_det (v b) (v c) (crossProduct (v b) (v c))]
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hcross
  have hz0 : Matrix.det ![v a, v (finRotate N a), v a] = 0 := det_self_mid (v a) (v (finRotate N a))
  have hexp : Matrix.det ![v a, v (finRotate N a), v a]
      = β * Matrix.det ![v a, v (finRotate N a), v b] + γ * Matrix.det ![v a, v (finRotate N a), v c] := by
    have key : Matrix.det ![v a, v (finRotate N a), v a]
        = Matrix.det ![v a, v (finRotate N a), β • v b + γ • v c] :=
      congrArg (fun z : Fin 3 → ℝ => Matrix.det ![v a, v (finRotate N a), z]) hrep
    rw [key]
    exact det_slot3 (v a) (v (finRotate N a)) (v b) (v c) β γ
  have hsum : β * Matrix.det ![v a, v (finRotate N a), v b] + γ * Matrix.det ![v a, v (finRotate N a), v c] = 0 := by
    rw [← hexp]
    exact hz0
  have hA1 : 0 ≤ Matrix.det ![v a, v (finRotate N a), v b] := hleft a b
  have hA2 : 0 ≤ Matrix.det ![v a, v (finRotate N a), v c] := hleft a c
  have p1 : 0 ≤ β * Matrix.det ![v a, v (finRotate N a), v b] := mul_nonneg (le_of_lt hβ) hA1
  have p2 : 0 ≤ γ * Matrix.det ![v a, v (finRotate N a), v c] := mul_nonneg (le_of_lt hγ) hA2
  have z1 : β * Matrix.det ![v a, v (finRotate N a), v b] = 0 := by linarith
  have z2 : γ * Matrix.det ![v a, v (finRotate N a), v c] = 0 := by linarith
  have hdet_ab : Matrix.det ![v a, v (finRotate N a), v b] = 0 :=
    (mul_eq_zero.mp z1).elim (fun h => absurd h (ne_of_gt hβ)) id
  have hdet_ac : Matrix.det ![v a, v (finRotate N a), v c] = 0 :=
    (mul_eq_zero.mp z2).elim (fun h => absurd h (ne_of_gt hγ)) id
  have he1 : Matrix.det ![v a, v (finRotate N a), v b]
      = β * Matrix.det ![v b, v (finRotate N a), v b] + γ * Matrix.det ![v c, v (finRotate N a), v b] := by
    rw [hrep]
    exact det_slot1 (v b) (v c) (v (finRotate N a)) (v b) β γ
  have hzb : Matrix.det ![v b, v (finRotate N a), v b] = 0 := det_self_mid (v b) (v (finRotate N a))
  rw [hzb, mul_zero, zero_add] at he1
  rw [hdet_ab] at he1
  have hgm : Matrix.det ![v c, v (finRotate N a), v b] = 0 := by
    have hz : γ * Matrix.det ![v c, v (finRotate N a), v b] = 0 := he1.symm
    exact (mul_eq_zero.mp hz).elim (fun h => absurd h (ne_of_gt hγ)) id
  have hcyc : Matrix.det ![v c, v (finRotate N a), v b]
      = Matrix.det ![v b, v c, v (finRotate N a)] :=
    SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic (v c) (v (finRotate N a)) (v b)
  have hsp : Matrix.det ![v b, v c, v (finRotate N a)] = 0 := by rw [← hcyc]; exact hgm
  have hrot : finRotate N ((finRotate N).symm a) = a := Equiv.apply_symm_apply (finRotate N) a
  have hB1 : 0 ≤ Matrix.det ![v ((finRotate N).symm a), v a, v b] := by
    have h := hleft ((finRotate N).symm a) b
    rw [hrot] at h
    exact h
  have hB2 : 0 ≤ Matrix.det ![v ((finRotate N).symm a), v a, v c] := by
    have h := hleft ((finRotate N).symm a) c
    rw [hrot] at h
    exact h
  have hz0' : Matrix.det ![v ((finRotate N).symm a), v a, v a] = 0 := det_self_right (v ((finRotate N).symm a)) (v a)
  have hexp' : Matrix.det ![v ((finRotate N).symm a), v a, v a]
      = β * Matrix.det ![v ((finRotate N).symm a), v a, v b] + γ * Matrix.det ![v ((finRotate N).symm a), v a, v c] := by
    have key' : Matrix.det ![v ((finRotate N).symm a), v a, v a]
        = Matrix.det ![v ((finRotate N).symm a), v a, β • v b + γ • v c] :=
      congrArg (fun z : Fin 3 → ℝ => Matrix.det ![v ((finRotate N).symm a), v a, z]) hrep
    rw [key']
    exact det_slot3 (v ((finRotate N).symm a)) (v a) (v b) (v c) β γ
  have hsum' : β * Matrix.det ![v ((finRotate N).symm a), v a, v b] + γ * Matrix.det ![v ((finRotate N).symm a), v a, v c] = 0 := by
    rw [← hexp']
    exact hz0'
  have q1 : 0 ≤ β * Matrix.det ![v ((finRotate N).symm a), v a, v b] := mul_nonneg (le_of_lt hβ) hB1
  have q2 : 0 ≤ γ * Matrix.det ![v ((finRotate N).symm a), v a, v c] := mul_nonneg (le_of_lt hγ) hB2
  have y1 : β * Matrix.det ![v ((finRotate N).symm a), v a, v b] = 0 := by linarith
  have y2 : γ * Matrix.det ![v ((finRotate N).symm a), v a, v c] = 0 := by linarith
  have hdet_b1 : Matrix.det ![v ((finRotate N).symm a), v a, v b] = 0 :=
    (mul_eq_zero.mp y1).elim (fun h => absurd h (ne_of_gt hβ)) id
  have hdet_b2 : Matrix.det ![v ((finRotate N).symm a), v a, v c] = 0 :=
    (mul_eq_zero.mp y2).elim (fun h => absurd h (ne_of_gt hγ)) id
  have he2 : Matrix.det ![v ((finRotate N).symm a), v a, v c]
      = β * Matrix.det ![v ((finRotate N).symm a), v b, v c] + γ * Matrix.det ![v ((finRotate N).symm a), v c, v c] := by
    rw [hrep]
    exact det_slot2 (v ((finRotate N).symm a)) (v b) (v c) (v c) β γ
  have hzc : Matrix.det ![v ((finRotate N).symm a), v c, v c] = 0 := det_self_right (v ((finRotate N).symm a)) (v c)
  rw [hzc, mul_zero, add_zero] at he2
  rw [hdet_b2] at he2
  have hbc2 : Matrix.det ![v ((finRotate N).symm a), v b, v c] = 0 := by
    have hz : β * Matrix.det ![v ((finRotate N).symm a), v b, v c] = 0 := he2.symm
    exact (mul_eq_zero.mp hz).elim (fun h => absurd h (ne_of_gt hβ)) id
  have hc1 : Matrix.det ![v c, v ((finRotate N).symm a), v b]
      = Matrix.det ![v ((finRotate N).symm a), v b, v c] :=
    (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic (v ((finRotate N).symm a)) (v b) (v c)).symm
  have hc2 : Matrix.det ![v b, v c, v ((finRotate N).symm a)]
      = Matrix.det ![v c, v ((finRotate N).symm a), v b] :=
    (SphereLib.Internal.Crossing.PolygonEdgeCrossingBound.PolygonCrossingAssembly.pg_det_cyclic (v c) (v ((finRotate N).symm a)) (v b)).symm
  have hsp_prev : Matrix.det ![v b, v c, v ((finRotate N).symm a)] = 0 := by
    rw [hc2, hc1]
    exact hbc2
  have hsp_a : Matrix.det ![v b, v c, v a] = 0 := by
    rw [hrep, det_slot3]
    simp only [det_self_mid, det_self_right, mul_zero, add_zero]
  have hall : Matrix.det ![v ((finRotate N).symm a), v a, v (finRotate N a)] = 0 :=
    det3_span_zero (v b) (v c) (crossProduct (v b) (v c)) hD
      (v ((finRotate N).symm a)) (v a) (v (finRotate N a)) hsp_prev hsp_a hsp
  have ht := hturn ((finRotate N).symm a)
  rw [hrot] at ht
  rw [hall] at ht
  exact (lt_irrefl (0 : ℝ)) ht

theorem main (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (hp : pgPoly n v)
    (j m : Fin (n + 3)) (h1 : m ≠ j) (h2 : m ≠ finRotate (n + 3) j) :
    0 < pgNrm n v j ⬝ᵥ v m := by
  have hinj : Function.Injective v := hp.1
  have hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1 := hp.2.1
  have hleft : ∀ i k : Fin (n + 3), 0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), v k] := hp.2.2.1
  have hturn : ∀ i : Fin (n + 3), 0 < Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))] := hp.2.2.2.1
  obtain ⟨c, hc⟩ := hp.2.2.2.2
  have hanti : ∀ a b : Fin (n + 3), v a ≠ - v b := by
    intro a b hab
    have hca : 0 < c ⬝ᵥ v a := hc a
    have hcb : 0 < c ⬝ᵥ v b := hc b
    rw [hab, dotProduct_neg] at hca
    linarith
  have hjrot : j ≠ finRotate (n + 3) j :=
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCrossingCellGlue.gl_rot_ne n j).symm
  have hcross : crossProduct (v j) (v (finRotate (n + 3) j)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v j hturn
  have hsq : 0 < Real.sqrt (crossProduct (v j) (v (finRotate (n + 3) j)) ⬝ᵥ
      crossProduct (v j) (v (finRotate (n + 3) j))) :=
    Real.sqrt_pos.mpr (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.dot_self_pos_of_ne hcross)
  have hnorm := SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.det_norm_pgNrm n v j (v m) hturn
  by_contra hgt
  have hdet : Matrix.det ![v j, v (finRotate (n + 3) j), v m] = 0 := by
    by_contra hd
    have hlt : (0:ℝ) < Matrix.det ![v j, v (finRotate (n + 3) j), v m] :=
      lt_of_le_of_ne (hleft j m) (Ne.symm hd)
    rw [hnorm] at hlt
    exact hgt (pos_of_mul_pos_right hlt (le_of_lt hsq))
  have hD : 0 < Matrix.det ![v j, v (finRotate (n + 3) j),
      v (finRotate (n + 3) (finRotate (n + 3) j))] := hturn j
  obtain ⟨s, t, hst⟩ := mem_span2 (v j) (v (finRotate (n + 3) j))
      (v (finRotate (n + 3) (finRotate (n + 3) j))) (v m) hD hdet
  have hdot : c ⬝ᵥ v m = s * (c ⬝ᵥ v j) + t * (c ⬝ᵥ v (finRotate (n + 3) j)) := by
    rw [hst, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcx : 0 < c ⬝ᵥ v j := hc j
  have hcy : 0 < c ⬝ᵥ v (finRotate (n + 3) j) := hc _
  have hcz : 0 < c ⬝ᵥ v m := hc m
  have hnt : ¬ (s ≤ 0 ∧ t ≤ 0) := by
    rintro ⟨hs, ht⟩
    have p1 : s * (c ⬝ᵥ v j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (le_of_lt hcx)
    have p2 : t * (c ⬝ᵥ v (finRotate (n + 3) j)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (le_of_lt hcy)
    linarith
  have hcoef : ∀ (x z : Fin 3 → ℝ) (r : ℝ), x ⬝ᵥ x = 1 → z ⬝ᵥ z = 1 → z = r • x → r * r = 1 := by
    intro x z r hx hz h
    rw [h] at hz
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hz
    rw [hx] at hz
    nlinarith
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · exact absurd ⟨le_of_lt hs, le_of_lt ht⟩ hnt
    · exfalso
      subst ht
      have hz0 : v m = s • v j := by rw [hst, zero_smul, add_zero]
      have hzz := hcoef (v j) (v m) s (hunit j) (hunit m) hz0
      rcases mul_self_eq_one_iff.mp hzz with hs1 | hs1
      · exact h1 (hinj (by rw [hz0, hs1, one_smul]))
      · exact hanti m j (by rw [hz0, hs1, neg_one_smul])
    · obtain ⟨β, γ, hβ, hγ, hrep⟩ := swap_repr2 (v j) (v (finRotate (n + 3) j)) (v m) s t hs ht hst
      exact core_false (n + 3) v hunit hleft hturn hinj hanti
        (finRotate (n + 3) j) m j β γ hβ hγ h2.symm (Ne.symm hjrot) h1 hrep
  · exfalso
    subst hs
    have hz0 : v m = t • v (finRotate (n + 3) j) := by rw [hst, zero_smul, zero_add]
    have hzz := hcoef (v (finRotate (n + 3) j)) (v m) t (hunit _) (hunit m) hz0
    rcases mul_self_eq_one_iff.mp hzz with ht1 | ht1
    · exact h2 (hinj (by rw [hz0, ht1, one_smul]))
    · exact hanti m (finRotate (n + 3) j) (by rw [hz0, ht1, neg_one_smul])
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · obtain ⟨β, γ, hβ, hγ, hrep⟩ := swap_repr1 (v j) (v (finRotate (n + 3) j)) (v m) s t hs ht hst
      exact core_false (n + 3) v hunit hleft hturn hinj hanti
        j m (finRotate (n + 3) j) β γ hβ hγ h1.symm hjrot h2 hrep
    · exfalso
      subst ht
      have hz0 : v m = s • v j := by rw [hst, zero_smul, add_zero]
      have hzz := hcoef (v j) (v m) s (hunit j) (hunit m) hz0
      rcases mul_self_eq_one_iff.mp hzz with hs1 | hs1
      · exact h1 (hinj (by rw [hz0, hs1, one_smul]))
      · exact hanti m j (by rw [hz0, hs1, neg_one_smul])
    · exact core_false (n + 3) v hunit hleft hturn hinj hanti
        m j (finRotate (n + 3) j) s t hs ht h1 h2 hjrot hst


end SphereLib.Internal.Region.ConvexPolygonCellCondition.StrictVertexNormalPositivity
