import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs
import SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness
import SphereLib.Internal.Region.C2DomainCrossingBound
import SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness
import SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask
open Matrix
open SphereLib.Internal.Region.ConvexPolygonCellCondition.Defs

/-! leaf POLYCELLS2_pl_feet2_pf_cases2_fc_in of blueprint POLYCELLS2_pl_feet2_pf_cases2 -/

namespace SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound

-- proof.lean : POLYCELLS2_pl_feet2_pf_cases2_fc_in
-- Statement (the leaf `fc_in` of blueprint node POLYCELLS2_pl_feet2_pf_cases2):
-- given the five inputs (plFrame; the cell frame coordinates; the foot estimate fc_foot;
-- the longitude estimate fc_lon; the cell test fc_cell), prove that every unmasked short
-- crossing pair starting in a cell (j,k) has a foot pgPt j (start + k' δ), k' ≤ count,
-- within 3 * sphereDist of x = toSphere θ φ.
--
-- Proof plan (the "x in a cell" case of the blueprint):
--   x in cell (j,k); y ∉ pgOmega gives an edge m with N_m·y < 0, so N_m·x < d
--   (|x − y| ≤ d by chord ≤ arc); plCore gives N_j·x < N_m·x (or m = j), and x ∈ pgOmega
--   gives 0 ≤ N_j·x; hence 0 ≤ N_j·x < d.  With x = cos h • e(s) + sin h • N_j from the
--   cell frame coordinates (|s − C| ≤ δ/2, |h| < δ) one has sin h = N_j·x, so
--   |h| ≤ (24/23) d.  Case A: d ≥ δ/3 — the nearer cell end t ∈ {C − δ/2, C + δ/2}
--   has |s − t| ≤ δ/2 ≤ 1.5 d and fc_foot gives arccos ≤ 1.5 d + (24/23) d ≤ 3 d.  Case B:
--   d < δ/3 — write y = cos h' • e(s + t') + sin h' • N_j with |h'| ≤ (24/23)|c| ≤ 2(24/23) d
--   and |t'| ≤ (32/23) d; y ∉ cell (j,k) (unmasked) and |h'| < δ force by fc_cell that
--   s + t' is outside the cell interval; a cell end t lies between s and s + t',
--   |s − t| ≤ |t'|, and fc_foot gives arccos ≤ (56/23) d ≤ 3 d.

-- ===================== small analytic bounds =====================

theorem sin_ge_23 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) : (23 / 24 : ℝ) * x ≤ Real.sin x :=
  SphereLib.Internal.Region.ConvexPolygonCellCondition.AlongEdgeDistanceBound.sin_ge_23_24 x hx hx2

theorem arcsin_le_2423 (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 23 / 48) :
    Real.arcsin x ≤ 24 / 23 * x := by
  have hy : 0 ≤ (24 / 23 : ℝ) * x := by positivity
  have hy2 : (24 / 23 : ℝ) * x ≤ 1 / 2 := by
    have hmul : (24 / 23 : ℝ) * x ≤ (24 / 23) * (23 / 48) :=
      mul_le_mul_of_nonneg_left hx2 (by norm_num)
    have hcalc : (24 / 23 : ℝ) * (23 / 48) = 1 / 2 := by norm_num
    linarith
  have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · linarith
    · have : (23 / 48 : ℝ) ≤ 1 := by norm_num
      linarith
  have hyc : ((24 / 23 : ℝ) * x) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · have h1 : (0:ℝ) ≤ (24 / 23) * x := by positivity
      have h2 : -(Real.pi / 2) ≤ (0:ℝ) := by
        have hpi := Real.pi_pos
        linarith
      linarith
    · have hpi3 := Real.pi_gt_three
      linarith
  rw [Real.arcsin_le_iff_le_sin hmem hyc]
  have h := sin_ge_23 ((24 / 23 : ℝ) * x) hy hy2
  have heq : (23 / 24 : ℝ) * (24 / 23 * x) = x := by ring
  linarith

theorem abs_arcsin_le_2423 (x : ℝ) (hx : |x| ≤ 23 / 48) :
    |Real.arcsin x| ≤ 24 / 23 * |x| := by
  rcases le_total 0 x with h | h
  · have h1 : (0:ℝ) ≤ Real.arcsin x := Real.arcsin_nonneg.mpr h
    have hx' : x ≤ 23 / 48 := by rw [abs_of_nonneg h] at hx; exact hx
    rw [abs_of_nonneg h, abs_of_nonneg h1]
    exact arcsin_le_2423 x h hx'
  · have hnx : 0 ≤ -x := by linarith
    have h1 : (0:ℝ) ≤ Real.arcsin (-x) := Real.arcsin_nonneg.mpr hnx
    have hx' : -x ≤ 23 / 48 := by rw [abs_of_nonpos h] at hx; exact hx
    have hkey := arcsin_le_2423 (-x) hnx hx'
    have heq : |Real.arcsin x| = Real.arcsin (-x) := by
      rw [← abs_neg (Real.arcsin x), ← Real.arcsin_neg x, abs_of_nonneg h1]
    rw [abs_of_nonpos h, heq]
    exact hkey

theorem cos_ge_one_sub_half_sq (h : ℝ) : 1 - h ^ 2 / 2 ≤ Real.cos h :=
  Real.one_sub_sq_div_two_le_cos (x := h)

theorem abs_sq_le (x M : ℝ) (hM : 0 ≤ M) (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 :=
  sq_le_sq.mpr (by rwa [abs_of_nonneg hM])

theorem mul_div_self (a ρ : ℝ) (hρ : ρ ≠ 0) : ρ * (a / ρ) = a := by
  rw [mul_comm]
  exact div_mul_cancel₀ a hρ

theorem sq_div_id (a b c ρ : ℝ) (hρsq : ρ ^ 2 = 1 - c ^ 2) (hρ : 0 < ρ)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) : 1 - (b / ρ) ^ 2 = (a / ρ) ^ 2 := by
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  rw [div_pow, div_pow]
  field_simp [hρne]
  nlinarith [hρsq, hsq]

theorem sqrt_decomp (a b c ρ : ℝ) (hρsq : ρ ^ 2 = 1 - c ^ 2) (hρ : 0 < ρ)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ha : 0 ≤ a) :
    Real.sqrt (1 - (b / ρ) ^ 2) = a / ρ := by
  rw [sq_div_id a b c ρ hρsq hρ hsq]
  exact Real.sqrt_sq (div_nonneg ha (le_of_lt hρ))

-- ===================== edge frame facts =====================

-- e(s + t) = cos t • e(s) + sin t • dir(s)
theorem pt_add (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ) (j : Fin (n + 3)) (s t : ℝ) :
    pgPt n v j (s + t) = Real.cos t • pgPt n v j s +
      Real.sin t • (-Real.sin s • v j + Real.cos s • pgTng n v j) := by
  have hPt : pgPt n v j s = Real.cos s • v j + Real.sin s • pgTng n v j := rfl
  have hPt2 : pgPt n v j (s + t)
      = Real.cos (s + t) • v j + Real.sin (s + t) • pgTng n v j := rfl
  rw [hPt, hPt2]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.cos_add, Real.sin_add]
  ring

-- a unit vector admits frame coordinates near the edge point
theorem y_decomp (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ)
    (hunit : ∀ i : Fin (n + 3), v i ⬝ᵥ v i = 1)
    (hturn : ∀ i : Fin (n + 3), 0 < Matrix.det ![v i, v (finRotate (n + 3) i),
      v (finRotate (n + 3) (finRotate (n + 3) i))])
    (hframe : plFrame n v)
    (j : Fin (n + 3)) (s : ℝ) (y : Fin 3 → ℝ) (hy : y ⬝ᵥ y = 1) :
    ∀ (a b c : ℝ), a = pgPt n v j s ⬝ᵥ y →
      b = (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ y →
      c = pgNrm n v j ⬝ᵥ y →
      (3 : ℝ) / 4 ≤ a → |b| ≤ 1 / 20 → |c| ≤ 1 / 20 →
      ∃ t' h', y = Real.cos h' • pgPt n v j (s + t') + Real.sin h' • pgNrm n v j ∧
        |h'| ≤ 24 / 23 * |c| ∧ |t'| ≤ 32 / 23 * |b| := by
  intro a b c ha hb hc ha34 hbb hcc
  -- frame coordinates of y at s
  have hco := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.fcs_frame_coords n v j s y
  have h0 : ((pgFrame n v j s).transpose *ᵥ y) 0 = a := hco.1.trans ha.symm
  have h1 : ((pgFrame n v j s).transpose *ᵥ y) 1 = b := hco.2.1.trans hb.symm
  have h2 : ((pgFrame n v j s).transpose *ᵥ y) 2 = c := hco.2.2.trans hc.symm
  -- unit norm gives a^2 + b^2 + c^2 = 1
  have hnorm := SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.fc_norm n v j s hframe y hy
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have hh := hnorm
    simp only [dotProduct] at hh
    rw [Fin.sum_univ_three] at hh
    rw [h0, h1, h2] at hh
    have e1 : a ^ 2 = a * a := by ring
    have e2 : b ^ 2 = b * b := by ring
    have e3 : c ^ 2 = c * c := by ring
    nlinarith
  -- expansion y = a • e(s) + b • dir(s) + c • N
  have hexp := SphereLib.Internal.Region.ConvexPolygonCellCondition.CellFrameCoordinates.fc_exp n v j s hframe y
  rw [h0, h1, h2] at hexp
  have ha_pos : 0 < a := by linarith
  have hρpos : (0:ℝ) < Real.sqrt (1 - c ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    have h1' : 0 < a * a := mul_pos ha_pos ha_pos
    nlinarith
  have hρne : Real.sqrt (1 - c ^ 2) ≠ 0 := ne_of_gt hρpos
  have hρsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hsq])
  have hcos_h : Real.cos (Real.arcsin c) = Real.sqrt (1 - c ^ 2) := Real.cos_arcsin c
  have hcc1 : |c| ≤ 1 := by
    have : (1 / 20 : ℝ) ≤ 1 := by norm_num
    linarith
  have hccin : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hcc1
  have hsin_h : Real.sin (Real.arcsin c) = c := Real.sin_arcsin hccin.1 hccin.2
  have hρge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - c ^ 2) := by
    have h1' : a ^ 2 ≤ 1 - c ^ 2 := by nlinarith
    have h2' : Real.sqrt (a ^ 2) ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_le_sqrt h1'
    have h3' : Real.sqrt (a ^ 2) = a := Real.sqrt_sq (le_of_lt ha_pos)
    linarith
  have hbsq : b ^ 2 ≤ 1 - c ^ 2 := by nlinarith
  have hbρ : |b| ≤ Real.sqrt (1 - c ^ 2) := by
    have : |b| ^ 2 ≤ 1 - c ^ 2 := by rwa [sq_abs]
    exact (Real.le_sqrt (abs_nonneg b) (by nlinarith)).mpr this
  have hdiv : |b / Real.sqrt (1 - c ^ 2)| = |b| / Real.sqrt (1 - c ^ 2) := by
    rw [abs_div, abs_of_nonneg (le_of_lt hρpos)]
  have hwabs : |b / Real.sqrt (1 - c ^ 2)| ≤ 23 / 48 := by
    have h1' : |b| / Real.sqrt (1 - c ^ 2) ≤ (1 / 20) / Real.sqrt (1 - c ^ 2) :=
      div_le_div_of_nonneg_right hbb (le_of_lt hρpos)
    have h2' : (1 / 20 : ℝ) / Real.sqrt (1 - c ^ 2) ≤ (1 / 20) / (3 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3' : (1 / 20 : ℝ) / (3 / 4) ≤ 23 / 48 := by norm_num
    rw [hdiv]
    linarith
  have hbw := abs_le.mp hwabs
  have hblo : -(1:ℝ) ≤ b / Real.sqrt (1 - c ^ 2) := by linarith [hbw.1]
  have hbhi : b / Real.sqrt (1 - c ^ 2) ≤ 1 := by linarith [hbw.2]
  -- trig values of t' = arcsin (b / rho)
  have hsin_t : Real.sin (Real.arcsin (b / Real.sqrt (1 - c ^ 2))) = b / Real.sqrt (1 - c ^ 2) :=
    Real.sin_arcsin hblo hbhi
  have hcos_t : Real.cos (Real.arcsin (b / Real.sqrt (1 - c ^ 2)))
      = Real.sqrt (1 - (b / Real.sqrt (1 - c ^ 2)) ^ 2) :=
    Real.cos_arcsin (b / Real.sqrt (1 - c ^ 2))
  have hkey : Real.sqrt (1 - (b / Real.sqrt (1 - c ^ 2)) ^ 2) = a / Real.sqrt (1 - c ^ 2) :=
    sqrt_decomp a b c (Real.sqrt (1 - c ^ 2)) hρsq hρpos hsq (le_of_lt ha_pos)
  -- cancellation identities
  have hca : Real.sqrt (1 - c ^ 2) * (a / Real.sqrt (1 - c ^ 2)) = a := mul_div_self a _ hρne
  have hcb : Real.sqrt (1 - c ^ 2) * (b / Real.sqrt (1 - c ^ 2)) = b := mul_div_self b _ hρne
  -- the decomposition
  have hc1 : Real.cos (Real.arcsin c) * Real.cos (Real.arcsin (b / Real.sqrt (1 - c ^ 2))) = a := by
    rw [hcos_h, hcos_t, hkey]
    exact hca
  have hc2 : Real.cos (Real.arcsin c) * Real.sin (Real.arcsin (b / Real.sqrt (1 - c ^ 2))) = b := by
    rw [hcos_h, hsin_t]
    exact hcb
  refine ⟨Real.arcsin (b / Real.sqrt (1 - c ^ 2)), Real.arcsin c, ?_, ?_, ?_⟩
  · have hpt := pt_add n v j s (Real.arcsin (b / Real.sqrt (1 - c ^ 2)))
    rw [hexp, hpt]
    simp only [smul_add, smul_smul]
    have hv : Real.cos (Real.arcsin c) *
        (Real.sin (Real.arcsin (b / Real.sqrt (1 - c ^ 2))) * -Real.sin s)
        = b * -Real.sin s := by rw [← mul_assoc, hc2]
    have hw : Real.cos (Real.arcsin c) *
        (Real.sin (Real.arcsin (b / Real.sqrt (1 - c ^ 2))) * Real.cos s)
        = b * Real.cos s := by rw [← mul_assoc, hc2]
    rw [hc1, hv, hw, hsin_h]
  · have hcc2 : |c| ≤ 23 / 48 := by
      have : (1 / 20 : ℝ) ≤ 23 / 48 := by norm_num
      linarith
    exact abs_arcsin_le_2423 c hcc2
  · have h1''' := abs_arcsin_le_2423 (b / Real.sqrt (1 - c ^ 2)) hwabs
    rw [hdiv] at h1'''
    have h3''' : |b| / Real.sqrt (1 - c ^ 2) ≤ (4 / 3) * |b| := by
      have k1 : |b| / Real.sqrt (1 - c ^ 2) ≤ |b| / (3 / 4) :=
        div_le_div_of_nonneg_left (abs_nonneg b) (by norm_num) (by linarith)
      have k2 : |b| / (3 / 4 : ℝ) = (4 / 3) * |b| := by ring
      linarith
    have h4''' : (24 / 23 : ℝ) * (|b| / Real.sqrt (1 - c ^ 2)) ≤ (24 / 23) * ((4 / 3) * |b|) :=
      mul_le_mul_of_nonneg_left h3''' (by norm_num)
    have h5''' : (24 / 23 : ℝ) * ((4 / 3) * |b|) = 32 / 23 * |b| := by ring
    linarith

-- |(x − y) ⬝ w| ≤ d whenever w is a unit vector and the chord |x − y| ≤ d
theorem dot_chord_le (x y w : Fin 3 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hw : w ⬝ᵥ w = 1) (hchord : Real.sqrt ((x - y) ⬝ᵥ (x - y)) ≤ d) :
    |(x - y) ⬝ᵥ w| ≤ d := by
  have hnn : (0:ℝ) ≤ (x - y) ⬝ᵥ (x - y) := by
    show 0 ≤ ∑ i : Fin 3, (x - y) i * (x - y) i
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg ((x - y) i))
  have hsq2 : ((x - y) ⬝ᵥ (x - y)) ≤ d ^ 2 := (Real.sqrt_le_iff.mp hchord).2
  have hcs : ((x - y) ⬝ᵥ w) ^ 2 ≤ ((x - y) ⬝ᵥ (x - y)) * (w ⬝ᵥ w) :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellDisjointness.cs3 (x - y) w
  rw [hw, mul_one] at hcs
  have htot : ((x - y) ⬝ᵥ w) ^ 2 ≤ d ^ 2 := le_trans hcs hsq2
  have h1 : |(x - y) ⬝ᵥ w| ≤ |d| := sq_le_sq.mp htot
  rwa [abs_of_nonneg hd] at h1

-- a cell end sits between s and s + t' whenever s + t' leaves the cell
theorem end_bound_right (s C δ t' : ℝ) (hs : |s - C| ≤ δ / 2) (hu : δ / 2 ≤ (s + t') - C) :
    |s - (C + δ / 2)| ≤ |t'| := by
  have h1 : s - (C + δ / 2) ≤ 0 := by linarith [abs_le.mp hs]
  have h2 : 0 ≤ t' := by linarith [abs_le.mp hs]
  rw [abs_of_nonpos h1, abs_of_nonneg h2]
  linarith

theorem end_bound_left (s C δ t' : ℝ) (hs : |s - C| ≤ δ / 2) (hu : (s + t') - C < -(δ / 2)) :
    |s - (C - δ / 2)| ≤ |t'| := by
  have h1 : 0 ≤ s - (C - δ / 2) := by linarith [abs_le.mp hs]
  have h2 : t' ≤ 0 := by linarith [abs_le.mp hs]
  rw [abs_of_nonneg h1, abs_of_nonpos h2]
  linarith


theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := abs_sub a b

-- ===================== the leaf =====================
theorem main :
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plFrame n v →
    ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (i : Fin (n + 3)) (k : ℕ) (θ φ : ℝ), 0 < δ →
      (θ, φ) ∈ pgCell n v δ R σ i k →
      ∃ s h : ℝ, |s - (pgStart n v δ R σ i + ((k : ℝ) + 1 / 2) * δ)| ≤ δ / 2 ∧ |h| < δ ∧
        SphereLib.Slepian.toSphere θ φ = Real.cos h • pgPt n v i s + Real.sin h • pgNrm n v i) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h t : ℝ),
      Real.arccos (pgPt n v j t ⬝ᵥ (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j)) ≤ |s - t| + |h|) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (j : Fin (n + 3)) (s h s' h' : ℝ), |s - s'| ≤ 1 → |h| ≤ 1 / 4 → |h'| ≤ 1 / 4 →
      |s - s'| ≤ 11 / 10 * Real.arccos ((Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) ⬝ᵥ (Real.cos h' • pgPt n v j s' + Real.sin h' • pgNrm n v j))) →
    (∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → ∀ (δ R : ℝ) (σ : Fin (n + 3) → ℝ) (j : Fin (n + 3)) (k : ℕ) (s h θ φ : ℝ), 0 < δ → δ < 1 →
      |h| < 1 → |s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 →
      SphereLib.Slepian.toSphere θ φ = (Real.cos h • pgPt n v j s + Real.sin h • pgNrm n v j) →
      ((θ, φ) ∈ pgCell n v δ R σ j k ↔
        (-(δ / 2) ≤ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) ∧ s - (pgStart n v δ R σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h| < δ))) →
    ∀ (n : ℕ) (v : Fin (n + 3) → Fin 3 → ℝ), pgPoly n v → plCore n v →
    ∃ τ₀ > 0, ∀ δ, 0 < δ → δ < τ₀ → ∀ σ, pgShift n δ σ →
    ∀ θ φ θ' φ' : ℝ, 0 ≤ θ → θ ≤ Real.pi → 0 ≤ θ' → θ' ≤ Real.pi → (θ, φ) ∈ pgOmega n v → (θ', φ') ∉ pgOmega n v →
      SphereLib.Slepian.sphereDist θ φ θ' φ' < δ / 2 →
      ¬ (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k ∧ (θ', φ') ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      (∃ i k, k < pgCount n v δ (pgK n v * δ) i ∧ (θ, φ) ∈ pgCell n v δ (pgK n v * δ) σ i k) →
      ∃ i k, k ≤ pgCount n v δ (pgK n v * δ) i ∧
        Real.arccos (pgPt n v i (pgStart n v δ (pgK n v * δ) σ i + (k : ℝ) * δ) ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ 3 * SphereLib.Slepian.sphereDist θ φ θ' φ' := by
  intro hH1 hH2 hH3 _hH4 hH5 n v hpoly hcore
  have hpoly' := hpoly
  obtain ⟨_, huni, _, hturn, _⟩ := hpoly'
  have hframe : plFrame n v := hH1 n v hpoly
  obtain ⟨τc, hτc0, hcoreall⟩ := hcore
  refine ⟨min τc (1 / 20), lt_min hτc0 (by norm_num), ?_⟩
  intro δ hδ0 hδlt σ hσ θ φ θ' φ' hθ0 hθπ hθ'0 hθ'π hinΩ houtΩ hdists noShared hasCell
  have hδc : δ < τc := lt_of_lt_of_le hδlt (min_le_left τc (1 / 20))
  have hδ20 : δ < 1 / 20 := lt_of_lt_of_le hδlt (min_le_right τc (1 / 20))
  have hδ1 : δ < 1 := lt_trans hδ20 (by norm_num)
  obtain ⟨j, k, hklt, hxmem⟩ := hasCell
  -- cell coordinates of x = toSphere θ φ
  obtain ⟨s, h, hsC, hhd, hxde⟩ := hH2 n v hpoly hframe δ (pgK n v * δ) σ j k θ φ hδ0 hxmem
  set d := SphereLib.Slepian.sphereDist θ φ θ' φ' with hdeq
  have hdists' : d < δ / 2 := by rw [hdeq]; exact hdists
  have hd0 : 0 ≤ d := by
    rw [hdeq, SphereLib.Internal.Region.C2DomainCrossingBound.sphereDist_eq_arccos_dot θ φ θ' φ']
    exact Real.arccos_nonneg _
  have hd40 : d ≤ 1 / 40 := by linarith
  -- chord bound
  have hchord : Real.sqrt ((SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ
      (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')) ≤ d := by
    rw [hdeq]
    exact SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.chord_le_arc θ φ θ' φ'
  have hdw : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 →
      |(SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') ⬝ᵥ w| ≤ d := by
    intro w hw
    exact dot_chord_le (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') w d hd0 hw hchord
  -- y = toSphere θ' φ' is outside the polygon: some edge has negative determinant
  have hnoall : ¬ ∀ i : Fin (n + 3),
      0 ≤ Matrix.det ![v i, v (finRotate (n + 3) i), SphereLib.Slepian.toSphere θ' φ'] := by
    intro hall
    exact houtΩ ((SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_om n v (θ', φ')).mpr hall)
  obtain ⟨m, hm⟩ := not_forall.mp hnoall
  have hdm : Matrix.det ![v m, v (finRotate (n + 3) m), SphereLib.Slepian.toSphere θ' φ'] < 0 :=
    lt_of_not_ge hm
  -- N_m ⬝ y < 0
  have hcr_ne : crossProduct (v m) (v (finRotate (n + 3) m)) ≠ 0 :=
    SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.cross_ne_zero_of_turn n v m hturn
  have hfpos : (0:ℝ) < (Real.sqrt (crossProduct (v m) (v (finRotate (n + 3) m)) ⬝ᵥ
      crossProduct (v m) (v (finRotate (n + 3) m))))⁻¹ := by
    refine inv_pos_of_pos ?_
    exact Real.sqrt_pos.mpr (SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.dot_self_pos hcr_ne)
  have hNmy : pgNrm n v m ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' < 0 := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v m
      (SphereLib.Slepian.toSphere θ' φ')]
    exact mul_neg_of_pos_of_neg hfpos hdm
  -- N_m ⬝ x < d
  have hNm_x : pgNrm n v m ⬝ᵥ SphereLib.Slepian.toSphere θ φ < d := by
    have key : pgNrm n v m ⬝ᵥ SphereLib.Slepian.toSphere θ φ -
        pgNrm n v m ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
        = pgNrm n v m ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') := by
      rw [dotProduct_sub]
    have hle := hdw (pgNrm n v m)
      (SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_self n v m hcr_ne)
    have hle' : |pgNrm n v m ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')| ≤ d := by
      rw [dotProduct_comm]; exact hle
    have hbd := abs_le.mp hle'
    have hNmy' : pgNrm n v m ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' < 0 := hNmy
    linarith
  -- N_j ⬝ x < d (plCore) and 0 ≤ N_j ⬝ x (x in the polygon)
  have hNm_x' : pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ < d := by
    rcases eq_or_ne m j with hmj | hmj
    · rw [hmj] at hNm_x
      exact hNm_x
    · have hlt := hcoreall δ hδ0 hδc σ hσ j k hklt θ φ hxmem m hmj
      linarith
  have hdetj : 0 ≤ Matrix.det ![v j, v (finRotate (n + 3) j), SphereLib.Slepian.toSphere θ φ] :=
    (SphereLib.Internal.Region.ConvexPolygonCellCondition.PolygonCellMask.mem_om n v (θ, φ)).mp hinΩ j
  have hNjx0 : 0 ≤ pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ := by
    rw [SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorExteriorDistanceWitness.pgNrm_dot n v j
      (SphereLib.Slepian.toSphere θ φ)]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hdetj
  -- frame data of edge j
  have hfd := SphereLib.Internal.Region.ConvexPolygonCellCondition.FootpointCellCoordinates.fcs_frame_dots n v huni hturn j
  have hfd0 := hfd s s s
  have hPP : pgPt n v j s ⬝ᵥ pgPt n v j s = 1 := by
    rw [hfd0.1, sub_self, Real.cos_zero]
  have hPN : pgPt n v j s ⬝ᵥ pgNrm n v j = 0 := hfd0.2.2.1
  have hNP : pgNrm n v j ⬝ᵥ pgPt n v j s = 0 := by rw [dotProduct_comm]; exact hPN
  have hNN : pgNrm n v j ⬝ᵥ pgNrm n v j = 1 := hfd0.2.2.2.2
  have hDP : (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ pgPt n v j s = 0 := by
    have h := hfd0.2.1
    rw [dotProduct_comm]
    rwa [sub_self, Real.sin_zero] at h
  have hDN : (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ pgNrm n v j = 0 := hfd0.2.2.2.1
  -- the edge direction equals the edge point a quarter turn later
  have hdir : pgPt n v j (s + Real.pi / 2) = -Real.sin s • v j + Real.cos s • pgTng n v j := by
    have hpt := pt_add n v j s (Real.pi / 2)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at hpt
    exact hpt
  have hDunit : (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ
      (-Real.sin s • v j + Real.cos s • pgTng n v j) = 1 := by
    rw [← hdir]
    have h := (hfd (s + Real.pi / 2) (s + Real.pi / 2) (s + Real.pi / 2)).1
    rw [h, sub_self, Real.cos_zero]
  -- dots of x at the frame (j, s)
  have hNsin : pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ = Real.sin h := by
    rw [hxde, dotProduct_add, dotProduct_smul, dotProduct_smul, hNP, hNN]
    ring
  have hPcos : pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ φ = Real.cos h := by
    rw [hxde, dotProduct_add, dotProduct_smul, dotProduct_smul, hPP, hPN]
    ring
  have hDzero : (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 0 := by
    rw [hxde, dotProduct_add, dotProduct_smul, dotProduct_smul, hDP, hDN]
    ring
  -- |sin h| ≤ d and |h| ≤ (24/23) d
  have hsin_bnd : |Real.sin h| ≤ d := by
    rw [← hNsin, abs_of_nonneg hNjx0]
    exact le_of_lt hNm_x'
  have hsin_sm : |Real.sin h| ≤ 23 / 48 := by
    have : (1 / 40 : ℝ) ≤ 23 / 48 := by norm_num
    linarith
  have hhbnd : |h| ≤ 24 / 23 * d := by
    have habs : |h| < Real.pi / 2 := by
      have k1 : |h| < 1 / 20 := lt_of_lt_of_le hhd (le_of_lt hδ20)
      have k2 : (1 / 20 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      exact lt_trans k1 k2
    have hlo : -(Real.pi / 2) ≤ h := (abs_lt.mp habs).1.le
    have hhi : h ≤ Real.pi / 2 := (abs_lt.mp habs).2.le
    have harc : Real.arcsin (Real.sin h) = h := Real.arcsin_sin hlo hhi
    have h1 := abs_arcsin_le_2423 (Real.sin h) hsin_sm
    rw [harc] at h1
    linarith
  have hhh : |h| ≤ 1 / 20 := by
    have h1 : (24 / 23 : ℝ) * d ≤ (24 / 23) * (1 / 40) :=
      mul_le_mul_of_nonneg_left hd40 (by norm_num)
    have h2 : (24 / 23 : ℝ) * (1 / 40) ≤ 1 / 20 := by norm_num
    linarith
  -- the foot estimate at any t
  have hfoot : ∀ t : ℝ,
      Real.arccos (pgPt n v j t ⬝ᵥ SphereLib.Slepian.toSphere θ φ) ≤ |s - t| + |h| := by
    intro t
    rw [hxde]
    exact hH3 n v hpoly j s h t
  -- case analysis on d
  by_cases hA : δ / 3 ≤ d
  · -- Case A: the nearer cell end is a good foot
    have hA' : δ / 2 ≤ 3 / 2 * d := by linarith
    by_cases hsC0 : pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ ≤ s
    · -- right end: foot pgStart + (k+1) δ
      refine ⟨j, k + 1, Nat.succ_le_of_lt hklt, ?_⟩
      have hT : pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ
          = pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ + δ / 2 := by
        rw [Nat.cast_add_one k]
        ring
      have hst : |s - (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)| ≤ δ / 2 := by
        rw [hT]
        have h1 : s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ + δ / 2)
            = (s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)) - δ / 2 := by ring
        rw [h1, abs_of_nonpos (by linarith [abs_le.mp hsC])]
        linarith [abs_le.mp hsC]
      have hsum : |s - (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)| + |h| ≤ 3 * d := by
        linarith
      exact le_trans (hfoot (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)) hsum
    · -- left end: foot pgStart + k δ
      refine ⟨j, k, le_of_lt hklt, ?_⟩
      have hst : |s - (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)| ≤ δ / 2 := by
        have h1 : s - (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)
            = (s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)) + δ / 2 := by ring
        rw [h1, abs_of_nonneg (by linarith [abs_le.mp hsC])]
        linarith [abs_le.mp hsC]
      have hsum : |s - (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)| + |h| ≤ 3 * d := by
        linarith
      exact le_trans (hfoot (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)) hsum
  · -- Case B: d < δ / 3
    have hB : d < δ / 3 := lt_of_not_ge hA
    -- dots of y = toSphere θ' φ' along the frame of edge j
    have hbnd : |(-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'| ≤ d := by
      have key : (-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
          = - ((-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ
              (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')) := by
        rw [dotProduct_sub, hDzero]
        ring
      rw [key, abs_neg, dotProduct_comm]
      exact hdw (-Real.sin s • v j + Real.cos s • pgTng n v j) hDunit
    have hAsin : |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ| ≤ d := by
      rw [hNsin]
      exact hsin_bnd
    have hcnd : |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'| ≤ 2 * d := by
      have key : pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
          = pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ -
            pgNrm n v j ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') := by
        rw [dotProduct_sub]
        ring
      have hBnd : |pgNrm n v j ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')| ≤ d := by
        rw [dotProduct_comm]
        exact hdw (pgNrm n v j) hNN
      rw [key]
      have h3 : |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ -
          pgNrm n v j ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')|
          ≤ |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ φ| +
            |pgNrm n v j ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')| :=
        abs_sub_le' _ _
      linarith
    have hPnd : (3 / 4 : ℝ) ≤ pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' := by
      have key : pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
          = Real.cos h -
            pgPt n v j s ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ') := by
        have hs : pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ φ
            = pgPt n v j s ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')
              + pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' := by
          rw [← dotProduct_add]
          congr 1
          exact (sub_add_cancel _ _).symm
        linarith
      rw [key]
      have hle : |pgPt n v j s ⬝ᵥ (SphereLib.Slepian.toSphere θ φ - SphereLib.Slepian.toSphere θ' φ')| ≤ d := by
        rw [dotProduct_comm]
        exact hdw (pgPt n v j s) hPP
      have hcos : (1 - (1 / 20) ^ 2 / 2 : ℝ) ≤ Real.cos h := by
        have h1 : h ^ 2 ≤ (1 / 20) ^ 2 := abs_sq_le h (1 / 20) (by norm_num) hhh
        linarith [cos_ge_one_sub_half_sq h]
      have hgr : (3 / 4 : ℝ) ≤ 1 - (1 / 20) ^ 2 / 2 - 1 / 40 := by norm_num
      linarith [abs_le.mp hle]
    -- decompose y along the frame of edge j
    have hbnd' : |(-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'|
        ≤ 1 / 20 := by linarith [hbnd, hd40]
    have hcnd' : |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'| ≤ 1 / 20 := by
      linarith [hcnd, hd40]
    obtain ⟨t', h', hyde, hh'c, ht'c⟩ :=
      y_decomp n v huni hturn hframe j s (SphereLib.Slepian.toSphere θ' φ')
        (SphereLib.Internal.Region.C2DomainCrossingBound.toSphere_norm θ' φ')
        (pgPt n v j s ⬝ᵥ SphereLib.Slepian.toSphere θ' φ')
        ((-Real.sin s • v j + Real.cos s • pgTng n v j) ⬝ᵥ SphereLib.Slepian.toSphere θ' φ')
        (pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') rfl rfl rfl hPnd hbnd' hcnd'

    have ht' : |t'| ≤ 32 / 23 * d :=
      le_trans ht'c (mul_le_mul_of_nonneg_left hbnd (by norm_num))
    have hh' : |h'| ≤ 48 / 23 * d := by
      have h1 : (24 / 23 : ℝ) * |pgNrm n v j ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'|
          ≤ (24 / 23) * (2 * d) := mul_le_mul_of_nonneg_left hcnd (by norm_num)
      have h2 : (24 / 23 : ℝ) * (2 * d) = (48 / 23) * d := by ring
      linarith
    have hh'1 : |h'| < 1 := by
      have h1 : (48 / 23 : ℝ) * d ≤ (48 / 23) * (1 / 40) :=
        mul_le_mul_of_nonneg_left hd40 (by norm_num)
      have h2 : (48 / 23 : ℝ) * (1 / 40) < 1 := by norm_num
      linarith
    have hh'δ : |h'| < δ := by
      have h1 : (48 / 23 : ℝ) * d < (48 / 23) * (δ / 3) := mul_lt_mul_of_pos_left hB (by norm_num)
      have h2 : (48 / 23 : ℝ) * (δ / 3) = (16 / 23) * δ := by ring
      have h3 : (16 / 23 : ℝ) * δ < δ := by nlinarith [hδ0]
      linarith
    -- y is not in the cell (j, k)
    have hynot : (θ', φ') ∉ pgCell n v δ (pgK n v * δ) σ j k := by
      intro hyin
      exact noShared ⟨j, k, hklt, hxmem, hyin⟩
    -- fc_cell at (s + t', h')
    have hsu1 : |s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| < 1 := by
      have h1 : s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)
          = (s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)) + t' := by ring
      rw [h1]
      have h2 : |t'| ≤ 32 / 23 * (1 / 40) :=
        le_trans ht' (mul_le_mul_of_nonneg_left hd40 (by norm_num))
      have h3 : (32 / 23 : ℝ) * (1 / 40) < 1 := by norm_num
      have h4 : (1 / 40 : ℝ) ≤ 23 / 48 := by norm_num
      have h5 : |s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| ≤ 1 / 40 := by
        have : δ / 2 ≤ 1 / 40 := by linarith
        linarith
      have h6 : |(s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)) + t'|
          ≤ |s - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)| + |t'| := abs_add_le _ _
      linarith
    have hyde' : SphereLib.Slepian.toSphere θ' φ'
        = Real.cos h' • pgPt n v j (s + t') + Real.sin h' • pgNrm n v j := hyde
    have hfc := hH5 n v hpoly δ (pgK n v * δ) σ j k (s + t') h' θ' φ' hδ0 hδ1 hh'1 hsu1 hyde'
    have hnd : ¬ (-(δ / 2) ≤ s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)
        ∧ s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2 ∧ |h'| < δ) :=
      mt hfc.mpr hynot
    have hnd' : ¬ (-(δ / 2) ≤ s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ)
        ∧ s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < δ / 2) := by
      intro H
      exact hnd ⟨H.1, H.2, hh'δ⟩
    have hdis : s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < -(δ / 2)
        ∨ δ / 2 ≤ s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) := by
      by_cases hu : s + t' - (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) < -(δ / 2)
      · exact Or.inl hu
      · exact Or.inr (not_lt.mp (fun hh => hnd' ⟨not_lt.mp hu, hh⟩))
    rcases hdis with hB1 | hB2
    · -- s + t' before the left end: foot pgStart + k δ
      refine ⟨j, k, le_of_lt hklt, ?_⟩
      have hT0 : pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ - δ / 2
          = pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ := by ring
      have hst : |s - (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)| ≤ |t'| := by
        rw [← hT0]
        exact end_bound_left s (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) δ t' hsC hB1
      have hsum : |s - (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)| + |h| ≤ 3 * d := by
        linarith
      exact le_trans (hfoot (pgStart n v δ (pgK n v * δ) σ j + (k : ℝ) * δ)) hsum
    · -- s + t' beyond the right end: foot pgStart + (k+1) δ
      refine ⟨j, k + 1, Nat.succ_le_of_lt hklt, ?_⟩
      have hT : pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ
          = pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ + δ / 2 := by
        rw [Nat.cast_add_one k]
        ring
      have hst : |s - (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)| ≤ |t'| := by
        rw [hT]
        exact end_bound_right s (pgStart n v δ (pgK n v * δ) σ j + ((k : ℝ) + 1 / 2) * δ) δ t' hsC hB2
      have hsum : |s - (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)| + |h| ≤ 3 * d := by
        linarith
      exact le_trans (hfoot (pgStart n v δ (pgK n v * δ) σ j + (((k + 1 : ℕ) : ℝ)) * δ)) hsum


end SphereLib.Internal.Region.ConvexPolygonCellCondition.InteriorFootpointBound
