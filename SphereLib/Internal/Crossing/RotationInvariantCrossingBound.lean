import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.CrossingWeightedMassBound
open Matrix

/-! leaf ROTCROSS_whole of blueprint ROTCROSS -/

namespace SphereLib.Internal.Crossing.RotationInvariantCrossingBound

-- ROTCROSS_whole: crossingBound is preserved by rotating the region by an SO(3) matrix.
-- step 1: algebraic helpers

theorem ts_val_zero (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 0 = Real.sin θ * Real.cos φ := by
  simp [SphereLib.Slepian.toSphere]

theorem ts_val_one (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 1 = Real.sin θ * Real.sin φ := by
  simp [SphereLib.Slepian.toSphere]

theorem ts_val_two (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ 2 = Real.cos θ := by
  simp [SphereLib.Slepian.toSphere]

theorem ts_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ'
      = Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  show (∑ i : Fin 3, SphereLib.Slepian.toSphere θ φ i * SphereLib.Slepian.toSphere θ' φ' i) = _
  rw [Fin.sum_univ_three]
  rw [ts_val_zero, ts_val_one, ts_val_two, ts_val_zero θ' φ', ts_val_one θ' φ', ts_val_two θ' φ']
  rw [Real.cos_sub]
  ring

theorem dot_rot (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V * V.transpose = 1) (x y : Fin 3 → ℝ) :
    (V.transpose *ᵥ x) ⬝ᵥ (V.transpose *ᵥ y) = x ⬝ᵥ y := by
  have h1 : (V.transpose *ᵥ x) ⬝ᵥ (V.transpose *ᵥ y) = ((V.transpose *ᵥ x) ᵥ* V.transpose) ⬝ᵥ y :=
    Matrix.dotProduct_mulVec (V.transpose *ᵥ x) V.transpose y
  have h2 : (V.transpose *ᵥ x) ᵥ* V.transpose = V *ᵥ (V.transpose *ᵥ x) :=
    Matrix.vecMul_transpose V (V.transpose *ᵥ x)
  have h3 : V *ᵥ (V.transpose *ᵥ x) = (V * V.transpose) *ᵥ x :=
    Matrix.mulVec_mulVec x V V.transpose
  rw [h1, h2, h3, hV, Matrix.one_mulVec]

theorem sd_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ'
      = Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') := by
  rw [ts_dot]
  show SphereLib.Slepian.sphereDist θ φ θ' φ' = Real.arccos _
  rfl
-- step 2: generic helpers for the 4-fold integral and rotation

theorem kmeas_left {K : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2)) (a : Fin 3 → ℝ) :
    Measurable (fun z : Fin 3 → ℝ => K a z) := by
  have h : (fun z : Fin 3 → ℝ => K a z)
      = (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2) ∘ (fun z : Fin 3 → ℝ => (a, z)) := by
    funext z; rfl
  rw [h]
  exact hKm.comp (Measurable.prod measurable_const measurable_id)

theorem kmeas_right {K : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2)) (b : Fin 3 → ℝ) :
    Measurable (fun z : Fin 3 → ℝ => K z b) := by
  have h : (fun z : Fin 3 → ℝ => K z b)
      = (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2) ∘ (fun z : Fin 3 → ℝ => (z, b)) := by
    funext z; rfl
  rw [h]
  exact hKm.comp (Measurable.prod measurable_id measurable_const)

theorem so3_transpose (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    V.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h1 : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := (Matrix.mem_specialOrthogonalGroup_iff (A := V).mp hV).1
  have h2 : V.transpose * V = 1 := (Matrix.mem_orthogonalGroup_iff' (A := V)).mp h1
  have h3 : V.transpose ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (A := V.transpose)).mpr (by rw [Matrix.transpose_transpose]; exact h2)
  have h4 : V.transpose.det = 1 := by
    rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff (A := V).mp hV).2
  exact Matrix.mem_specialOrthogonalGroup_iff (A := V.transpose).mpr ⟨h3, h4⟩

theorem so3_dot (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : Fin 3 → ℝ) : (V.transpose *ᵥ x) ⬝ᵥ (V.transpose *ᵥ y) = x ⬝ᵥ y :=
  dot_rot V (Matrix.mem_orthogonalGroup_iff (A := V).mp (Matrix.mem_specialOrthogonalGroup_iff (A := V).mp hV).1) x y

theorem int4_congr_inner (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ θ φ, (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ')
              = (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ')) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), F θ φ θ' φ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), G θ φ θ' φ') := by
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  exact h θ φ

theorem k4_meas {K : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2))
    (f g : (ℝ × ℝ) × (ℝ × ℝ) → Fin 3 → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => K (f w) (g w) * Real.sin w.1.1 * Real.sin w.2.1) := by
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => K (f w) (g w)) := by
    have h : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => K (f w) (g w))
        = (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2)
            ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (f w, g w)) := by
      funext w; rfl
    rw [h]
    exact hKm.comp (Measurable.prod hf hg)
  exact (h1.mul (by fun_prop : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1)).mul
    (by fun_prop : Measurable fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1)

theorem kabs_bound {K : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y, |K x y| ≤ B) (x y : Fin 3 → ℝ) (θ θ' : ℝ) :
    |K x y * Real.sin θ * Real.sin θ'| ≤ B := by
  have e : |K x y * Real.sin θ * Real.sin θ'|
      = |K x y| * |Real.sin θ| * |Real.sin θ'| := by rw [abs_mul, abs_mul]
  rw [e]
  have p : |Real.sin θ| * |Real.sin θ'| ≤ 1 := by
    have := mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ') (abs_nonneg _)
      (by linarith [Real.abs_sin_le_one θ])
    simpa using this
  have h1 : |K x y| * (|Real.sin θ| * |Real.sin θ'|) ≤ B * 1 :=
    mul_le_mul (hB x y) p (by positivity) hB0
  have h2 : |K x y| * (|Real.sin θ| * |Real.sin θ'|)
      = |K x y| * |Real.sin θ| * |Real.sin θ'| := by ring
  rw [h2] at h1
  simpa using h1

theorem abs3_le {a b c M : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ M) (hM : 0 ≤ M) :
    |a * b * c| ≤ M := by
  have e : |a * b * c| = |a| * (|b| * |c|) := by rw [abs_mul, abs_mul, mul_assoc]
  rw [e]
  have hbc : |b| * |c| ≤ 1 * M :=
    mul_le_mul hb hc (abs_nonneg c) (by linarith [abs_nonneg b])
  have htot : |a| * (|b| * |c|) ≤ 1 * (1 * M) :=
    mul_le_mul ha hbc (by positivity) (by linarith [abs_nonneg a])
  simpa using htot

theorem ind3_bound (E : Set (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    |E.indicator (fun _ => (1:ℝ)) x| ≤ 1 ∧ |(1:ℝ) - E.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx (fun _ => (1:ℝ))]
    constructor <;> norm_num
  · rw [Set.indicator_of_notMem hx (fun _ => (1:ℝ))]
    constructor <;> norm_num
-- step 3: the double rotation lemma for the 4-fold crossing integral

theorem sphrot_pair (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (G : (Fin 3 → ℝ) → ℝ) (hGm : Measurable G) (hGb : ∃ C, ∀ x, |G x| ≤ C) (c : ℝ) :
    (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        G (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') * c * Real.sin θ') =
    (∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        G (SphereLib.Slepian.toSphere θ' φ') * c * Real.sin θ') := by
  obtain ⟨C, hC⟩ := hGb
  have hGm2 : Measurable (fun z : Fin 3 → ℝ => G z * c) := hGm.mul measurable_const
  have hGb2 : ∃ D, ∀ z : Fin 3 → ℝ, |G z * c| ≤ D := by
    refine ⟨C * |c|, fun z => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg c)
  exact SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.main V.transpose (fun z : Fin 3 → ℝ => G z * c)
    (so3_transpose V hV) hGm2 hGb2

theorem int4_rot (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (K : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => K w.1 w.2))
    (hKb : ∃ B, ∀ x y, |K x y| ≤ B) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') *
          Real.sin θ * Real.sin θ') =
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        K (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
          Real.sin θ * Real.sin θ') := by
  obtain ⟨B, hB⟩ := hKb
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have hfm : Measurable (fun p : ℝ × ℝ => V.transpose *ᵥ SphereLib.Slepian.toSphere p.1 p.2) :=
    ((continuous_const : Continuous (fun _ : ℝ × ℝ => V.transpose)).matrix_mulVec
      SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere).measurable
  have hgm : Measurable (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) :=
    SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere.measurable
  -- step 1: rotate the inner point back to the identity
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ * Real.sin θ') :=
    int4_congr_inner
      (fun θ φ θ' φ' => K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ)
        (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') * Real.sin θ * Real.sin θ')
      (fun θ φ θ' φ' => K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ)
        (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ * Real.sin θ')
      (fun θ φ => sphrot_pair V hV (fun z => K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) z)
        (kmeas_left hKm (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ))
        ⟨B, fun z => hB _ z⟩ (Real.sin θ))
  -- step 2: swap the two chart blocks
  have h2a : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ' * Real.sin θ) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_swap4
      (fun θ φ θ' φ' => K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ)
        (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ * Real.sin θ')
      (by
        show Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere w.1.1 w.1.2)
            (SphereLib.Slepian.toSphere w.2.1 w.2.2) *
            Real.sin w.1.1 * Real.sin w.2.1)
        exact k4_meas hKm (fun w : (ℝ × ℝ) × (ℝ × ℝ) => V.transpose *ᵥ SphereLib.Slepian.toSphere w.1.1 w.1.2)
          (fun w : (ℝ × ℝ) × (ℝ × ℝ) => SphereLib.Slepian.toSphere w.2.1 w.2.2)
          (hfm.comp measurable_fst) (hgm.comp measurable_snd))
      B
      (fun θ φ θ' φ' => kabs_bound hB0 hB
        (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') θ θ')
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ * Real.sin θ') :=
    h2a.trans (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr
      (fun θ φ θ' φ' => mul_right_comm
        (K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ))
        (Real.sin θ') (Real.sin θ)))
  -- step 3: rotate the inner point back to the identity (second slot)
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ * Real.sin θ') :=
    int4_congr_inner
      (fun θ φ θ' φ' => K (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ')
        (SphereLib.Slepian.toSphere θ φ) * Real.sin θ * Real.sin θ')
      (fun θ φ θ' φ' => K (SphereLib.Slepian.toSphere θ' φ')
        (SphereLib.Slepian.toSphere θ φ) * Real.sin θ * Real.sin θ')
      (fun θ φ => sphrot_pair V hV (fun z => K z (SphereLib.Slepian.toSphere θ φ))
        (kmeas_right hKm (SphereLib.Slepian.toSphere θ φ))
        ⟨B, fun z => hB z _⟩ (Real.sin θ))
  -- step 4: swap back
  have h4a : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ' * Real.sin θ) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_swap4
      (fun θ φ θ' φ' => K (SphereLib.Slepian.toSphere θ' φ')
        (SphereLib.Slepian.toSphere θ φ) * Real.sin θ * Real.sin θ')
      (by
        show Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          K (SphereLib.Slepian.toSphere w.2.1 w.2.2)
            (SphereLib.Slepian.toSphere w.1.1 w.1.2) *
            Real.sin w.1.1 * Real.sin w.2.1)
        exact k4_meas hKm (fun w : (ℝ × ℝ) × (ℝ × ℝ) => SphereLib.Slepian.toSphere w.2.1 w.2.2)
          (fun w : (ℝ × ℝ) × (ℝ × ℝ) => SphereLib.Slepian.toSphere w.1.1 w.1.2)
          (hgm.comp measurable_snd) (hgm.comp measurable_fst))
      B
      (fun θ φ θ' φ' => kabs_bound hB0 hB
        (SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) θ θ')
  have h4 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (SphereLib.Slepian.toSphere θ' φ') (SphereLib.Slepian.toSphere θ φ) *
            Real.sin θ * Real.sin θ')
      = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          K (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ') *
            Real.sin θ * Real.sin θ') :=
    h4a.trans (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr
      (fun θ φ θ' φ' => mul_right_comm
        (K (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ'))
        (Real.sin θ') (Real.sin θ)))
  exact h1.trans (h2.trans (h3.trans h4))
-- step 4: pointwise identities and the main theorem

theorem ind_pre (E : Set (Fin 3 → ℝ)) (θ φ : ℝ) :
    ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator (fun _ => (1:ℝ)) (θ, φ)
      = E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) := by
  by_cases hx : SphereLib.Slepian.toSphere θ φ ∈ E
  · have hmem : (θ, φ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E} : Set (ℝ × ℝ)) := by
      show SphereLib.Slepian.toSphere (θ, φ).1 (θ, φ).2 ∈ E
      exact hx
    rw [Set.indicator_of_mem hmem (fun _ => (1:ℝ)), Set.indicator_of_mem hx (fun _ => (1:ℝ))]
  · have hmem : (θ, φ) ∉ ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E} : Set (ℝ × ℝ)) := by
      intro hh
      exact hx hh
    rw [Set.indicator_of_notMem hmem (fun _ => (1:ℝ)), Set.indicator_of_notMem hx (fun _ => (1:ℝ))]

theorem ind_pre_rot (E : Set (Fin 3 → ℝ)) (V : Matrix (Fin 3) (Fin 3) ℝ) (θ φ : ℝ) :
    ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ, φ)
      = E.indicator (fun _ => (1:ℝ)) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) := by
  by_cases hx : V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ ∈ E
  · have hmem : (θ, φ) ∈ ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}} : Set (ℝ × ℝ)) := by
      show SphereLib.Slepian.toSphere (θ, φ).1 (θ, φ).2 ∈ {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}
      exact hx
    rw [Set.indicator_of_mem hmem (fun _ => (1:ℝ)), Set.indicator_of_mem hx (fun _ => (1:ℝ))]
  · have hmem : (θ, φ) ∉ ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}} : Set (ℝ × ℝ)) := by
      intro hh
      exact hx hh
    rw [Set.indicator_of_notMem hmem (fun _ => (1:ℝ)), Set.indicator_of_notMem hx (fun _ => (1:ℝ))]

theorem cross_pt (E : Set (Fin 3 → ℝ)) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) :
    ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator (fun _ => (1:ℝ)) (θ, φ) *
      (1 - ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' =
    E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
      (1 - E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ' φ')) *
      g (Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ')) *
      Real.sin θ * Real.sin θ' := by
  rw [ind_pre E θ φ, ind_pre E θ' φ']
  have hg1 : SphereLib.Slepian.sphereDist θ φ θ' φ'
      = Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') :=
    sd_dot θ φ θ' φ'
  rw [hg1]

theorem cross_pt_rot (E : Set (Fin 3 → ℝ)) (V : Matrix (Fin 3) (Fin 3) ℝ)
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (g : ℝ → ℝ) (θ φ θ' φ' : ℝ) :
    ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ, φ) *
      (1 - ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
        {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ' =
    E.indicator (fun _ => (1:ℝ)) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) *
      (1 - E.indicator (fun _ => (1:ℝ)) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ')) *
      g (Real.arccos ((V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) ⬝ᵥ
        (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ'))) * Real.sin θ * Real.sin θ' := by
  rw [ind_pre_rot E V θ φ, ind_pre_rot E V θ' φ']
  have hg1 : SphereLib.Slepian.sphereDist θ φ θ' φ'
      = Real.arccos ((V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) ⬝ᵥ
          (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ')) := by
    rw [sd_dot, so3_dot V hV]
  rw [hg1]

theorem main : ∀ (E : Set (Fin 3 → ℝ)) (V : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ), MeasurableSet E →
  V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
  let pre : Set (Fin 3 → ℝ) → Set (ℝ × ℝ) := fun E => {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}
  let rot : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun E => {x | V.transpose *ᵥ x ∈ E}
  SphereLib.Slepian.crossingBound (pre E) P → SphereLib.Slepian.crossingBound (pre (rot E)) P := by
  intro E V P hE hV pre rot hcb g hgM hg0 hgB
  obtain ⟨Bg, hBg⟩ := hgB
  have hBg0 : 0 ≤ Bg := le_trans (hg0 0) (hBg 0)
  -- measurability and bounds of the crossing kernel K x y = 1_E x (1 - 1_E y) g(arccos (x.y))
  have hindm : Measurable (E.indicator (fun _ : Fin 3 → ℝ => (1:ℝ))) :=
    Measurable.indicator (f := fun _ : Fin 3 → ℝ => (1:ℝ)) (s := E) measurable_const hE
  have hKm : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      E.indicator (fun _ => (1:ℝ)) w.1 * (1 - E.indicator (fun _ => (1:ℝ)) w.2) *
        g (Real.arccos (w.1 ⬝ᵥ w.2))) := by
    have a1 : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => E.indicator (fun _ => (1:ℝ)) w.1) :=
      hindm.comp measurable_fst
    have a2 : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (1:ℝ) - E.indicator (fun _ => (1:ℝ)) w.2) :=
      measurable_const.sub (hindm.comp measurable_snd)
    have a3 : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => Real.arccos (w.1 ⬝ᵥ w.2)) := by
      have hd : Measurable (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => w.1 ⬝ᵥ w.2) := by fun_prop
      have h : (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => Real.arccos (w.1 ⬝ᵥ w.2))
          = Real.arccos ∘ (fun w : (Fin 3 → ℝ) × (Fin 3 → ℝ) => w.1 ⬝ᵥ w.2) := by funext w; rfl
      rw [h]; exact Real.continuous_arccos.measurable.comp hd
    exact (a1.mul a2).mul (hgM.comp a3)
  have hKb : ∃ B, ∀ x y, |E.indicator (fun _ => (1:ℝ)) x * (1 - E.indicator (fun _ => (1:ℝ)) y) *
      g (Real.arccos (x ⬝ᵥ y))| ≤ B := by
    refine ⟨Bg, fun x y => ?_⟩
    exact abs3_le (ind3_bound E x).1 (ind3_bound E y).2
      (by rw [abs_of_nonneg (hg0 _)]; exact hBg _) hBg0
  have hrot := int4_rot V hV
    (fun x y => E.indicator (fun _ => (1:ℝ)) x * (1 - E.indicator (fun _ => (1:ℝ)) y) *
      g (Real.arccos (x ⬝ᵥ y))) hKm hKb
  have hfinal : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
          ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
              {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ, φ) *
            (1 - ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
              {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
            g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      ≤ 4 * P * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u := by
    calc (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
            ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
                {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ, φ) *
              (1 - ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈
                {x : Fin 3 → ℝ | V.transpose *ᵥ x ∈ E}}).indicator (fun _ => (1:ℝ)) (θ', φ')) *
              g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
        = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
              E.indicator (fun _ => (1:ℝ)) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) *
                (1 - E.indicator (fun _ => (1:ℝ)) (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ')) *
                g (Real.arccos ((V.transpose *ᵥ SphereLib.Slepian.toSphere θ φ) ⬝ᵥ
                  (V.transpose *ᵥ SphereLib.Slepian.toSphere θ' φ'))) * Real.sin θ * Real.sin θ') :=
          SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr (cross_pt_rot E V hV g)
      _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
              E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ φ) *
                (1 - E.indicator (fun _ => (1:ℝ)) (SphereLib.Slepian.toSphere θ' φ')) *
                g (Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ')) *
                Real.sin θ * Real.sin θ') := hrot
      _ = (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
              ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator (fun _ => (1:ℝ)) (θ, φ) *
                (1 - ({p : ℝ × ℝ | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}).indicator
                  (fun _ => (1:ℝ)) (θ', φ')) *
                g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') :=
          (SphereLib.Internal.Crossing.CrossingWeightedMassBound.cm_int4_congr (cross_pt E g)).symm
      _ ≤ 4 * P * ∫ u in (0 : ℝ)..Real.pi, g u * u * Real.sin u :=
          hcb g hgM hg0 ⟨Bg, hBg⟩
  exact hfinal


end SphereLib.Internal.Crossing.RotationInvariantCrossingBound
