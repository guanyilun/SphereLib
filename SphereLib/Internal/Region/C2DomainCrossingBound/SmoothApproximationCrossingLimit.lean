import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
import SphereLib.Internal.Crossing.ComplementCrossingBound
import SphereLib.Internal.Crossing.RotationInvariantCrossingBound
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2_limit of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit


/-! # helper definitions: the 4-variable integrand and its flattened form -/

noncomputable abbrev c2μ : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) Real.pi)).prod
    (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi)))

noncomputable def c2F (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ := fun θ φ θ' φ' =>
  g (SphereLib.Slepian.sphereDist θ φ θ' φ') * |h (θ, φ) - h (θ', φ')| * Real.sin θ * Real.sin θ'

noncomputable def c2W (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun w =>
  g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) * |h w.1 - h w.2| * Real.sin w.1.1 * Real.sin w.2.1

lemma c2F_eq (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x y : ℝ × ℝ) :
    c2F h g x.1 x.2 y.1 y.2 = c2W h g (x, y) := rfl

lemma c2W_def (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (x y : ℝ × ℝ) :
    c2W h g (x, y) =
      g (SphereLib.Slepian.sphereDist x.1 x.2 y.1 y.2) * |h x - h y| * Real.sin x.1 * Real.sin y.1 := rfl

lemma c2Pair_eq (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) : c2Pair h g =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi), c2F h g θ φ θ' φ' := rfl

lemma c2W_meas {h : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hh : Measurable h) (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2F h g w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hd : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_dist_meas
  have h1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => h (w.1.1, w.1.2)) := hh.comp (by fun_prop)
  have h2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => h (w.2.1, w.2.2)) := hh.comp (by fun_prop)
  have h3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      |h (w.1.1, w.1.2) - h (w.2.1, w.2.2)|) := (h1.sub h2).abs
  have h4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2)) := hg.comp hd
  have h5 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
  have h6 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
  exact (((h4.mul h3).mul h5).mul h6)

lemma c2W_bound {h : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ}
    (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (hg0 : ∀ t, 0 ≤ g t) (hgM : ∀ t, g t ≤ M) :
    ∀ θ φ θ' φ', |c2F h g θ φ θ' φ'| ≤ M := by
  intro θ φ θ' φ'
  show |g (SphereLib.Slepian.sphereDist θ φ θ' φ') * |h (θ, φ) - h (θ', φ')| * Real.sin θ * Real.sin θ'| ≤ M
  have hM0 : 0 ≤ M := le_trans (hg0 0) (hgM 0)
  have hgabs : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| ≤ M := by
    rw [abs_of_nonneg (hg0 _)]
    exact hgM _
  have hdiff : |h (θ, φ) - h (θ', φ')| ≤ 1 := by
    have a := h0 (θ, φ)
    have b := h1 (θ, φ)
    have c := h0 (θ', φ')
    have d := h1 (θ', φ')
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : |Real.sin θ'| ≤ 1 := Real.abs_sin_le_one θ'
  have habs : |g (SphereLib.Slepian.sphereDist θ φ θ' φ') * |h (θ, φ) - h (θ', φ')| * Real.sin θ * Real.sin θ'|
      = |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| * |h (θ, φ) - h (θ', φ')| * |Real.sin θ| * |Real.sin θ'| := by
    rw [abs_mul, abs_mul, abs_mul, abs_abs]
  rw [habs]
  have e1 : |h (θ, φ) - h (θ', φ')| * |Real.sin θ| ≤ 1 := by
    have := mul_le_mul hdiff hs1 (abs_nonneg _) (by linarith [abs_nonneg (h (θ, φ) - h (θ', φ'))])
    simpa using this
  have e2 : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| * (|h (θ, φ) - h (θ', φ')| * |Real.sin θ|) ≤ M := by
    have := mul_le_mul hgabs e1 (by positivity : (0:ℝ) ≤ |h (θ, φ) - h (θ', φ')| * |Real.sin θ|)
      (by linarith)
    simpa [mul_assoc] using this
  have e3 : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| * (|h (θ, φ) - h (θ', φ')| * |Real.sin θ|) * |Real.sin θ'| ≤ M := by
    have := mul_le_mul e2 hs2 (abs_nonneg _) hM0
    simpa [mul_assoc] using this
  have rearr : |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| * |h (θ, φ) - h (θ', φ')| * |Real.sin θ| * |Real.sin θ'|
      = |g (SphereLib.Slepian.sphereDist θ φ θ' φ')| * (|h (θ, φ) - h (θ', φ')| * |Real.sin θ|) * |Real.sin θ'| := by
    ring
  rw [rearr]
  exact e3

/-- `c2Pair h g` as a single integral over the doubled box measure. -/
lemma c2Pair_prod (h : ℝ × ℝ → ℝ) (g : ℝ → ℝ) {M : ℝ}
    (hh : Measurable h) (hg : Measurable g)
    (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (hg0 : ∀ t, 0 ≤ g t) (hgM : ∀ t, g t ≤ M) :
    c2Pair h g = ∫ w : (ℝ × ℝ) × (ℝ × ℝ), c2W h g w ∂(MeasureTheory.Measure.prod c2μ c2μ) := by
  have hM4 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2F h g w.1.1 w.1.2 w.2.1 w.2.2) :=
    c2W_meas hh hg
  have hB4 : ∀ θ φ θ' φ', |c2F h g θ φ θ' φ'| ≤ M := c2W_bound h0 h1 hg0 hgM
  have hiter := SphereLib.Internal.Crossing.ComplementCrossingBound.comp_iter4 (c2F h g) hM4 M hB4
  rw [c2Pair_eq h g, hiter]
  have hInt : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2F h g w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod c2μ c2μ) :=
    SphereLib.Internal.Crossing.ComplementCrossingBound.comp_box4 (c2F h g) hM4 M hB4
  have hp := MeasureTheory.integral_prod
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2F h g w.1.1 w.1.2 w.2.1 w.2.2) hInt
  exact hp.symm

/-! # pointwise convergence of the smoothed indicator -/

lemma c2Smooth_eq (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (y : Fin 3 → ℝ) :
    c2Smooth f ε y = Real.smoothTransition (f y / ε + 1 / 2) := rfl

lemma c2_ind_eq (f : (Fin 3 → ℝ) → ℝ) (x : ℝ × ℝ) (h : 0 ≤ f (SphereLib.Slepian.toSphere x.1 x.2)) :
    ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ))) x = 1 :=
  Set.indicator_of_mem h (fun _ => (1:ℝ))

lemma c2_ind_eq_zero (f : (Fin 3 → ℝ) → ℝ) (x : ℝ × ℝ)
    (h : ¬ 0 ≤ f (SphereLib.Slepian.toSphere x.1 x.2)) :
    ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ))) x = 0 :=
  Set.indicator_of_notMem h (fun _ => (1:ℝ))

/-- Where `f` does not vanish, the smoothed indicator is eventually equal to the indicator. -/
lemma c2Smooth_eventually {f : (Fin 3 → ℝ) → ℝ} {x : ℝ × ℝ}
    (hfx : f (SphereLib.Slepian.toSphere x.1 x.2) ≠ 0) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      c2Smooth f ε (SphereLib.Slepian.toSphere x.1 x.2) =
        ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ))) x := by
  rcases lt_or_gt_of_ne hfx with hlt | hgt
  · -- f x < 0 : the smoothed indicator is 0 for small ε > 0
    refine mem_nhdsWithin.mpr ⟨Set.Iio (-2 * f (SphereLib.Slepian.toSphere x.1 x.2)), ?_, ?_, ?_⟩
    · exact isOpen_Iio
    · simp only [Set.mem_Iio]
      linarith
    · intro ε hε
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi] at hε
      rcases hε with ⟨hε, hε0⟩
      simp only [Set.mem_ofPred_eq]
      have harg : f (SphereLib.Slepian.toSphere x.1 x.2) / ε + 1 / 2 < 0 := by
        have hdiv : f (SphereLib.Slepian.toSphere x.1 x.2) / ε < -1 / 2 :=
          (div_lt_iff₀ hε0).2 (by linarith)
        linarith
      rw [c2Smooth_eq f ε (SphereLib.Slepian.toSphere x.1 x.2),
        Real.smoothTransition.zero_of_nonpos (le_of_lt harg)]
      exact (c2_ind_eq_zero f x (by linarith)).symm
  · -- 0 < f x : the smoothed indicator is 1 for small ε > 0
    refine mem_nhdsWithin.mpr ⟨Set.Iio (2 * f (SphereLib.Slepian.toSphere x.1 x.2)), ?_, ?_, ?_⟩
    · exact isOpen_Iio
    · simp only [Set.mem_Iio]
      linarith
    · intro ε hε
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi] at hε
      rcases hε with ⟨hε, hε0⟩
      simp only [Set.mem_ofPred_eq]
      have harg : 1 < f (SphereLib.Slepian.toSphere x.1 x.2) / ε + 1 / 2 := by
        have hdiv : (1:ℝ) / 2 < f (SphereLib.Slepian.toSphere x.1 x.2) / ε :=
          (lt_div_iff₀ hε0).2 (by linarith)
        linarith
      rw [c2Smooth_eq f ε (SphereLib.Slepian.toSphere x.1 x.2),
        Real.smoothTransition.one_of_one_le (le_of_lt harg)]
      exact (c2_ind_eq f x (by linarith)).symm

/-- Pointwise convergence of the flattened integrand where both arguments avoid the zero set. -/
lemma c2W_conv {f : (Fin 3 → ℝ) → ℝ} {g : ℝ → ℝ} (w : (ℝ × ℝ) × (ℝ × ℝ))
    (hw : f (SphereLib.Slepian.toSphere w.1.1 w.1.2) ≠ 0 ∧
          f (SphereLib.Slepian.toSphere w.2.1 w.2.2) ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ => c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
        (fun _ => (1:ℝ))) g w)) := by
  have h1 := c2Smooth_eventually (f := f) (x := w.1) hw.1
  have h2 := c2Smooth_eventually (f := f) (x := w.2) hw.2
  have hev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w =
        c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
          (fun _ => (1:ℝ))) g w := by
    filter_upwards [h1, h2] with ε e1 e2
    show g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) *
        |c2Smooth f ε (SphereLib.Slepian.toSphere w.1.1 w.1.2) -
          c2Smooth f ε (SphereLib.Slepian.toSphere w.2.1 w.2.2)| *
        Real.sin w.1.1 * Real.sin w.2.1 =
      g (SphereLib.Slepian.sphereDist w.1.1 w.1.2 w.2.1 w.2.2) *
        |({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
            (fun _ => (1:ℝ))) w.1 -
          ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
            (fun _ => (1:ℝ))) w.2| *
        Real.sin w.1.1 * Real.sin w.2.1
    rw [e1, e2]
  have hev' : (fun _ : ℝ => c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
        (fun _ => (1:ℝ))) g w)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w) :=
    hev.mono (fun ε e => e.symm)
  exact Filter.Tendsto.congr' hev' tendsto_const_nhds

/-! # chart vectors: values, derivatives and dot products -/

noncomputable def tsθv (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

noncomputable def tsφv (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0]

lemma tsθv_val_zero (θ φ : ℝ) : tsθv θ φ 0 = Real.cos θ * Real.cos φ := by
  simp [tsθv]
lemma tsθv_val_one (θ φ : ℝ) : tsθv θ φ 1 = Real.cos θ * Real.sin φ := by
  simp [tsθv]
lemma tsθv_val_two (θ φ : ℝ) : tsθv θ φ 2 = -Real.sin θ := by
  simp [tsθv]
lemma tsφv_val_zero (θ φ : ℝ) : tsφv θ φ 0 = -Real.sin θ * Real.sin φ := by
  simp [tsφv]
lemma tsφv_val_one (θ φ : ℝ) : tsφv θ φ 1 = Real.sin θ * Real.cos φ := by
  simp [tsφv]
lemma tsφv_val_two (θ φ : ℝ) : tsφv θ φ 2 = (0:ℝ) := by
  simp [tsφv]

lemma ts_toSphere_eq (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

-- dot products
lemma ts_dot_ts (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 := by
  rw [Matrix.vec3_dotProduct,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two]
  linear_combination
    (Real.sin θ ^ 2) * (Real.sin_sq_add_cos_sq φ) + (Real.sin_sq_add_cos_sq θ)

lemma tsθ_dot_tsθ (θ φ : ℝ) : tsθv θ φ ⬝ᵥ tsθv θ φ = 1 := by
  rw [Matrix.vec3_dotProduct, tsθv_val_zero, tsθv_val_one, tsθv_val_two]
  linear_combination
    (Real.cos θ ^ 2) * (Real.sin_sq_add_cos_sq φ) + (Real.sin_sq_add_cos_sq θ)

lemma tsφ_dot_tsφ (θ φ : ℝ) : tsφv θ φ ⬝ᵥ tsφv θ φ = Real.sin θ ^ 2 := by
  rw [Matrix.vec3_dotProduct, tsφv_val_zero, tsφv_val_one, tsφv_val_two]
  linear_combination (Real.sin θ ^ 2) * (Real.sin_sq_add_cos_sq φ)

lemma ts_dot_tsθ (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ tsθv θ φ = 0 := by
  rw [Matrix.vec3_dotProduct,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two,
    tsθv_val_zero, tsθv_val_one, tsθv_val_two]
  linear_combination (Real.sin θ * Real.cos θ) * (Real.sin_sq_add_cos_sq φ)

lemma ts_dot_tsφ (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ tsφv θ φ = 0 := by
  rw [Matrix.vec3_dotProduct,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
    SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two,
    tsφv_val_zero, tsφv_val_one, tsφv_val_two]
  ring

lemma tsθ_dot_tsφ (θ φ : ℝ) : tsθv θ φ ⬝ᵥ tsφv θ φ = 0 := by
  rw [Matrix.vec3_dotProduct, tsθv_val_zero, tsθv_val_one, tsθv_val_two,
    tsφv_val_zero, tsφv_val_one, tsφv_val_two]
  ring
/-! # resolution of the identity in the chart frame -/

/-- Coordinate identity (denominator cleared): resolution of the identity in the
chart frame `toSphere, tsθv, tsφv`. -/
lemma ts_coord (θ φ : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    v i * Real.sin θ ^ 2 =
      (v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * SphereLib.Slepian.toSphere θ φ i * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsθv θ φ) * tsθv θ φ i * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsφv θ φ) * tsφv θ φ i := by
  fin_cases i
  · show v 0 * Real.sin θ ^ 2 =
      (v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * SphereLib.Slepian.toSphere θ φ 0 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsθv θ φ) * tsθv θ φ 0 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsφv θ φ) * tsφv θ φ 0
    rw [Matrix.vec3_dotProduct,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two,
      Matrix.vec3_dotProduct, tsθv_val_zero, tsθv_val_one, tsθv_val_two,
      Matrix.vec3_dotProduct, tsφv_val_zero, tsφv_val_one, tsφv_val_two]
    linear_combination
      -((v 0 * Real.sin θ ^ 2 * Real.cos φ ^ 2 + v 1 * Real.sin θ ^ 2 * Real.sin φ * Real.cos φ) *
        (Real.sin_sq_add_cos_sq θ)) -
      (v 0 * Real.sin θ ^ 2) * (Real.sin_sq_add_cos_sq φ)
  · show v 1 * Real.sin θ ^ 2 =
      (v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * SphereLib.Slepian.toSphere θ φ 1 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsθv θ φ) * tsθv θ φ 1 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsφv θ φ) * tsφv θ φ 1
    rw [Matrix.vec3_dotProduct,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two,
      Matrix.vec3_dotProduct, tsθv_val_zero, tsθv_val_one, tsθv_val_two,
      Matrix.vec3_dotProduct, tsφv_val_zero, tsφv_val_one, tsφv_val_two]
    linear_combination
      -((v 0 * Real.sin θ ^ 2 * Real.sin φ * Real.cos φ + v 1 * Real.sin θ ^ 2 * Real.sin φ ^ 2) *
        (Real.sin_sq_add_cos_sq θ)) -
      (v 1 * Real.sin θ ^ 2) * (Real.sin_sq_add_cos_sq φ)
  · show v 2 * Real.sin θ ^ 2 =
      (v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * SphereLib.Slepian.toSphere θ φ 2 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsθv θ φ) * tsθv θ φ 2 * Real.sin θ ^ 2 +
      (v ⬝ᵥ tsφv θ φ) * tsφv θ φ 2
    rw [Matrix.vec3_dotProduct,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_zero,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_one,
      SphereLib.Internal.Crossing.RotationInvariantCrossingBound.ts_val_two,
      Matrix.vec3_dotProduct, tsθv_val_zero, tsθv_val_one, tsθv_val_two,
      Matrix.vec3_dotProduct, tsφv_val_zero, tsφv_val_one, tsφv_val_two]
    linear_combination -((v 2 * Real.sin θ ^ 2) * (Real.sin_sq_add_cos_sq θ))

lemma ts_vec_id (θ φ : ℝ) (v : Fin 3 → ℝ) :
    (Real.sin θ ^ 2) • v =
      ((v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ ^ 2) • SphereLib.Slepian.toSphere θ φ +
      ((v ⬝ᵥ tsθv θ φ) * Real.sin θ ^ 2) • tsθv θ φ +
      (v ⬝ᵥ tsφv θ φ) • tsφv θ φ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := ts_coord θ φ v i
  linarith

/-- Apply the resolution of the identity to a linear functional: the value on `v` is
determined by the values on the chart tangents and on the position vector. -/
lemma ts_lm_split (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (θ φ : ℝ) (v : Fin 3 → ℝ) :
    (Real.sin θ ^ 2) * L v =
      (v ⬝ᵥ SphereLib.Slepian.toSphere θ φ) * Real.sin θ ^ 2 * L (SphereLib.Slepian.toSphere θ φ) +
      (v ⬝ᵥ tsθv θ φ) * Real.sin θ ^ 2 * L (tsθv θ φ) +
      (v ⬝ᵥ tsφv θ φ) * L (tsφv θ φ) := by
  have h := ts_vec_id θ φ v
  have hL := congrArg L h
  simp only [map_add, map_smul, smul_eq_mul] at hL
  exact hL

/-- If a linear functional vanishes on both chart tangents and `v` is tangent to the sphere
at `toSphere θ φ`, then it vanishes on `v` (when `sin θ ≠ 0`). -/
lemma ts_lm_zero (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (θ φ : ℝ) (v : Fin 3 → ℝ)
    (hs : Real.sin θ ≠ 0) (hvx : v ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 0)
    (hθ : L (tsθv θ φ) = 0) (hφ : L (tsφv θ φ) = 0) :
    L v = 0 := by
  have h := ts_lm_split L θ φ v
  rw [hvx, hθ, hφ] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  have hs2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hs
  exact (mul_eq_zero.mp h).resolve_left hs2

/-! # derivatives of the chart curves, chain rule, and transversality -/

lemma tsθ_curve (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => SphereLib.Slepian.toSphere t φ) (tsθv θ φ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => Real.sin t * Real.cos φ) (Real.cos θ * Real.cos φ) θ
    exact (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · show HasDerivAt (fun t : ℝ => Real.sin t * Real.sin φ) (Real.cos θ * Real.sin φ) θ
    exact (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · show HasDerivAt (fun t : ℝ => Real.cos t) (-Real.sin θ) θ
    exact Real.hasDerivAt_cos θ

lemma tsφ_curve (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => SphereLib.Slepian.toSphere θ t) (tsφv θ φ) φ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => Real.sin θ * Real.cos t) (Real.sin θ * -Real.sin φ) φ
    exact (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · show HasDerivAt (fun t : ℝ => Real.sin θ * Real.sin t) (Real.sin θ * Real.cos φ) φ
    exact (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · show HasDerivAt (fun _ : ℝ => Real.cos θ) (0:ℝ) φ
    exact hasDerivAt_const φ (Real.cos θ)

/-- Chain rule for the `θ`-section. -/
lemma sec_deriv_theta {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => f (SphereLib.Slepian.toSphere t φ))
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsθv θ φ)) θ := by
  have hdiff : DifferentiableAt ℝ f (SphereLib.Slepian.toSphere θ φ) :=
    (hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hd : HasFDerivAt f (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ))
      (SphereLib.Slepian.toSphere θ φ) := hdiff.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => SphereLib.Slepian.toSphere t φ) (tsθv θ φ) θ :=
    tsθ_curve θ φ
  exact HasFDerivAt.comp_hasDerivAt θ hd hc

/-- Chain rule for the `φ`-section. -/
lemma sec_deriv_phi {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => f (SphereLib.Slepian.toSphere θ t))
      (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsφv θ φ)) φ := by
  have hdiff : DifferentiableAt ℝ f (SphereLib.Slepian.toSphere θ φ) :=
    (hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hd : HasFDerivAt f (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ))
      (SphereLib.Slepian.toSphere θ φ) := hdiff.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => SphereLib.Slepian.toSphere θ t) (tsφv θ φ) φ :=
    tsφ_curve θ φ
  exact HasFDerivAt.comp_hasDerivAt φ hd hc

lemma sec_deriv_theta_eq {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    deriv (fun t : ℝ => f (SphereLib.Slepian.toSphere t φ)) θ =
      fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsθv θ φ) :=
  (sec_deriv_theta hf θ φ).deriv

lemma sec_deriv_phi_eq {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    deriv (fun t : ℝ => f (SphereLib.Slepian.toSphere θ t)) φ =
      fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsφv θ φ) :=
  (sec_deriv_phi hf θ φ).deriv

/-- Transversality: at a zero in the chart interior, at least one chart derivative is nonzero. -/
lemma trans_partial (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hl : 0 < l)
    (htr : ∀ (x : Fin 3 → ℝ), x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (θ φ : ℝ) (hθ : 0 < θ) (hθπ : θ < Real.pi) (hz : f (SphereLib.Slepian.toSphere θ φ) = 0) :
    fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsθv θ φ) ≠ 0 ∨
      fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) (tsφv θ φ) ≠ 0 := by
  have hx : SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 :=
    ts_dot_ts θ φ
  obtain ⟨v, hv1, hv2, hv3⟩ := htr (SphereLib.Slepian.toSphere θ φ) hx hz
  by_contra h
  push_neg at h
  have hs : Real.sin θ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_mem_Ioo ⟨hθ, hθπ⟩)
  have key : fderiv ℝ f (SphereLib.Slepian.toSphere θ φ) v = 0 :=
    ts_lm_zero (fderiv ℝ f (SphereLib.Slepian.toSphere θ φ)) θ φ v hs hv2 h.1 h.2
  linarith

/-! # zeros of one-variable sections are countable; the zero set is null -/

/-- The zeros of a `C²` one-variable function at which the derivative does not vanish
form a countable set. -/
lemma countable_zeros {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    {t | u t = 0 ∧ deriv u t ≠ 0}.Countable := by
  have hcont : Continuous (deriv u) :=
    ContDiff.continuous_deriv hu (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have huc : Continuous u :=
    (hu.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).continuous
  have hdisc : IsDiscrete {t | u t = 0 ∧ deriv u t ≠ 0} := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    rcases hy with ⟨hy0, hyd⟩
    rcases lt_or_gt_of_ne hyd with hlt | hgt
    · have hcontAt : ContinuousAt (deriv u) y := hcont.continuousAt
      rw [Metric.continuousAt_iff] at hcontAt
      obtain ⟨δ, hδ, hδ'⟩ := hcontAt (-(deriv u y) / 2) (by linarith)
      refine ⟨Set.Ioo (y - δ) (y + δ), isOpen_Ioo, ?_⟩
      have hyin : y ∈ Set.Ioo (y - δ) (y + δ) := by constructor <;> linarith
      have hanti : StrictAntiOn u (Set.Ioo (y - δ) (y + δ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (y - δ) (y + δ)) huc.continuousOn ?_
        intro z hz
        simp only [interior_Ioo, Set.mem_Ioo] at hz
        have hdist : dist z y < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hz' : |deriv u z - deriv u y| < -(deriv u y) / 2 := by
          simpa [Real.dist_eq] using hδ' hdist
        have hz'' : deriv u z - deriv u y < -(deriv u y) / 2 := (abs_lt.mp hz').2
        linarith
      have hEq : Set.Ioo (y - δ) (y + δ) ∩ {t | u t = 0 ∧ deriv u t ≠ 0} = {y} := by
        apply Set.Subset.antisymm
        · intro z hz
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
          rcases hz with ⟨⟨hz1, hz2⟩, hzu, _⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hltz | hgtz
          · have key := hanti ⟨hz1, hz2⟩ hyin hltz
            linarith
          · have key := hanti hyin ⟨hz1, hz2⟩ hgtz
            linarith
        · intro z hz
          simp only [Set.mem_singleton_iff] at hz
          subst hz
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
          exact ⟨⟨by linarith, by linarith⟩, hy0, hyd⟩
      exact hEq
    · have hcontAt : ContinuousAt (deriv u) y := hcont.continuousAt
      rw [Metric.continuousAt_iff] at hcontAt
      obtain ⟨δ, hδ, hδ'⟩ := hcontAt ((deriv u y) / 2) (by linarith)
      refine ⟨Set.Ioo (y - δ) (y + δ), isOpen_Ioo, ?_⟩
      have hyin : y ∈ Set.Ioo (y - δ) (y + δ) := by constructor <;> linarith
      have hmono : StrictMonoOn u (Set.Ioo (y - δ) (y + δ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo (y - δ) (y + δ)) huc.continuousOn ?_
        intro z hz
        simp only [interior_Ioo, Set.mem_Ioo] at hz
        have hdist : dist z y < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hz' : |deriv u z - deriv u y| < deriv u y / 2 := by
          simpa [Real.dist_eq] using hδ' hdist
        have hz'' : -(deriv u y / 2) < deriv u z - deriv u y := (abs_lt.mp hz').1
        linarith
      have hEq : Set.Ioo (y - δ) (y + δ) ∩ {t | u t = 0 ∧ deriv u t ≠ 0} = {y} := by
        apply Set.Subset.antisymm
        · intro z hz
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
          rcases hz with ⟨⟨hz1, hz2⟩, hzu, _⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hltz | hgtz
          · have key := hmono ⟨hz1, hz2⟩ hyin hltz
            linarith
          · have key := hmono hyin ⟨hz1, hz2⟩ hgtz
            linarith
        · intro z hz
          simp only [Set.mem_singleton_iff] at hz
          subst hz
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
          exact ⟨⟨by linarith, by linarith⟩, hy0, hyd⟩
      exact hEq
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc

/-- The `φ`-derivative of a function on `ℝ × ℝ`, as a `deriv` of a section. -/
lemma deriv_sec2 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    deriv (fun s : ℝ => F (p.1, s)) p.2 = fderiv ℝ F p (0, 1) := by
  have hd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => (p.1, s)) ((0:ℝ), (1:ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h := HasFDerivAt.comp_hasDerivAt p.2 hd hc
  exact h.deriv

/-- The `θ`-derivative of a function on `ℝ × ℝ`, as a `deriv` of a section. -/
lemma deriv_sec1 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    deriv (fun t : ℝ => F (t, p.2)) p.1 = fderiv ℝ F p (1, 0) := by
  have hd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => (t, p.2)) ((1:ℝ), (0:ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h := HasFDerivAt.comp_hasDerivAt p.1 hd hc
  exact h.deriv

lemma cont_sec2 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (fun p : ℝ × ℝ => deriv (fun s : ℝ => F (p.1, s)) p.2) := by
  have h := ContDiff.continuous_fderiv hF (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1)) :=
    h.clm_apply (continuous_const : Continuous fun _ : ℝ × ℝ => ((0:ℝ), (1:ℝ)))
  exact h2.congr (fun p => (deriv_sec2 hF p).symm)

lemma cont_sec1 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => F (t, p.2)) p.1) := by
  have h := ContDiff.continuous_fderiv hF (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have h2 : Continuous (fun p : ℝ × ℝ => fderiv ℝ F p (1, 0)) :=
    h.clm_apply (continuous_const : Continuous fun _ : ℝ × ℝ => ((1:ℝ), (0:ℝ)))
  exact h2.congr (fun p => (deriv_sec1 hF p).symm)

lemma zeroA_null {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    MeasureTheory.volume.prod MeasureTheory.volume
      {p : ℝ × ℝ | F p = 0 ∧ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0} = 0 := by
  have hZ : MeasurableSet {p : ℝ × ℝ | F p = 0} :=
    (isClosed_eq hF.continuous continuous_const).measurableSet
  have hne : MeasurableSet {p : ℝ × ℝ | deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0} := by
    have h : {p : ℝ × ℝ | deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0}
        = {p : ℝ × ℝ | deriv (fun s : ℝ => F (p.1, s)) p.2 = 0}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [h]
    exact (isClosed_eq (cont_sec2 hF) continuous_const).measurableSet.compl
  have hA : MeasurableSet {p : ℝ × ℝ | F p = 0 ∧ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0} :=
    hZ.inter hne
  refine MeasureTheory.Measure.measure_prod_null_of_ae_null hA ?_
  refine MeasureTheory.ae_of_all _ (fun x => ?_)
  show (MeasureTheory.volume : MeasureTheory.Measure ℝ) ((Prod.mk x) ⁻¹'
    {p : ℝ × ℝ | F p = 0 ∧ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0}) = 0
  have hsec : (Prod.mk x) ⁻¹' {p : ℝ × ℝ | F p = 0 ∧ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0}
      = {t : ℝ | F (x, t) = 0 ∧ deriv (fun s : ℝ => F (x, s)) t ≠ 0} := rfl
  rw [hsec]
  exact Set.Countable.measure_zero
    (countable_zeros (hF.comp (contDiff_const.prodMk contDiff_id)))
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)

lemma zeroB_sec {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (x : ℝ) :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      ((Prod.mk x) ⁻¹' (Prod.swap ⁻¹'
        {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0})) = 0 := by
  have hsec : (Prod.mk x) ⁻¹' (Prod.swap ⁻¹'
        {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0})
      = {t : ℝ | F (t, x) = 0 ∧ deriv (fun s : ℝ => F (s, x)) t ≠ 0} := rfl
  rw [hsec]
  exact Set.Countable.measure_zero
    (countable_zeros (hF.comp (contDiff_id.prodMk contDiff_const)))
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)

lemma zeroB_null {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    MeasureTheory.volume.prod MeasureTheory.volume
      {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0} = 0 := by
  have hZ : MeasurableSet {p : ℝ × ℝ | F p = 0} :=
    (isClosed_eq hF.continuous continuous_const).measurableSet
  have hne : MeasurableSet {p : ℝ × ℝ | deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0} := by
    have h : {p : ℝ × ℝ | deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0}
        = {p : ℝ × ℝ | deriv (fun t : ℝ => F (t, p.2)) p.1 = 0}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [h]
    exact (isClosed_eq (cont_sec1 hF) continuous_const).measurableSet.compl
  have hB : MeasurableSet {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0} :=
    hZ.inter hne
  have happly : MeasureTheory.volume.prod MeasureTheory.volume
      {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0}
      = ∫⁻ y, (MeasureTheory.volume : MeasureTheory.Measure ℝ)
          ((fun x : ℝ => (x, y)) ⁻¹'
            {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0})
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.Measure.prod_apply_symm hB
  rw [happly]
  have hsec : ∀ y : ℝ, (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      ((fun x : ℝ => (x, y)) ⁻¹'
        {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0}) = 0 := by
    intro y
    have h : ((fun x : ℝ => (x, y)) ⁻¹'
        {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0})
        = {x : ℝ | F (x, y) = 0 ∧ deriv (fun t : ℝ => F (t, y)) x ≠ 0} := rfl
    rw [h]
    exact Set.Countable.measure_zero
      (countable_zeros (hF.comp (contDiff_id.prodMk contDiff_const)))
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  simp_rw [hsec]
  exact MeasureTheory.lintegral_zero
/-- The zero set of a transverse function, restricted to the closed strip `0 ≤ θ ≤ π`,
is null for area. -/
lemma zero_set_null {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (htr : ∀ p : ℝ × ℝ, F p = 0 → 0 < p.1 → p.1 < Real.pi →
      deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0 ∨ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0) :
    MeasureTheory.volume.prod MeasureTheory.volume
      {p : ℝ × ℝ | F p = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ Real.pi} = 0 := by
  have hsub : {p : ℝ × ℝ | F p = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ Real.pi} ⊆
      {p : ℝ × ℝ | F p = 0 ∧ deriv (fun s : ℝ => F (p.1, s)) p.2 ≠ 0} ∪
      {p : ℝ × ℝ | F p = 0 ∧ deriv (fun t : ℝ => F (t, p.2)) p.1 ≠ 0} ∪
      {p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.1 = Real.pi} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    rcases hp with ⟨hz, hle0, hleπ⟩
    by_cases h0 : p.1 = 0
    · tauto
    · by_cases hπ : p.1 = Real.pi
      · tauto
      · have h1 : 0 < p.1 := lt_of_le_of_ne hle0 (Ne.symm h0)
        have h2 : p.1 < Real.pi := lt_of_le_of_ne hleπ hπ
        rcases htr p hz h1 h2 with hd | hd
        · tauto
        · tauto
  refine MeasureTheory.measure_mono_null hsub ?_
  have hA := zeroA_null hF
  have hB := zeroB_null hF
  have hL0 : MeasureTheory.volume.prod MeasureTheory.volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
    have h : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [h, MeasureTheory.Measure.prod_prod]
    simp
  have hLπ : MeasureTheory.volume.prod MeasureTheory.volume {p : ℝ × ℝ | p.1 = Real.pi} = 0 := by
    have h : {p : ℝ × ℝ | p.1 = Real.pi} = ({Real.pi} : Set ℝ) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [h, MeasureTheory.Measure.prod_prod]
    simp
  exact MeasureTheory.measure_union_null
    (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hA hB) hL0) hLπ

/-! # smoothness of the chart, transversality transfer, and nullity on the box -/

lemma ts_smooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2) := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sin p.1 * Real.cos p.2)
    exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sin p.1 * Real.sin p.2)
    exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.cos p.1)
    exact Real.contDiff_cos.comp contDiff_fst

lemma F_smooth (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2)) :=
  hf.comp (ts_smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ ⊤))

lemma F_meas (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Measurable (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2)) :=
  (F_smooth f hf).continuous.measurable

/-- Transversality transfers from the sphere to the chart partials. -/
lemma F_trans (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hf : ContDiff ℝ 2 f) :
    ∀ p : ℝ × ℝ, f (SphereLib.Slepian.toSphere p.1 p.2) = 0 → 0 < p.1 → p.1 < Real.pi →
      deriv (fun t : ℝ => f (SphereLib.Slepian.toSphere t p.2)) p.1 ≠ 0 ∨
      deriv (fun s : ℝ => f (SphereLib.Slepian.toSphere p.1 s)) p.2 ≠ 0 := by
  intro p hFp hp0 hpπ
  have htp := trans_partial f l hl htr p.1 p.2 hp0 hpπ hFp
  cases htp with
  | inl h =>
    refine Or.inl ?_
    rw [sec_deriv_theta_eq hf p.1 p.2]
    exact h
  | inr h =>
    refine Or.inr ?_
    rw [sec_deriv_phi_eq hf p.1 p.2]
    exact h

/-- The zero set in the closed strip `0 ≤ θ ≤ π` is null. -/
lemma zero_strip_null (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hf : ContDiff ℝ 2 f) :
    MeasureTheory.volume.prod MeasureTheory.volume
      {p : ℝ × ℝ | f (SphereLib.Slepian.toSphere p.1 p.2) = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ Real.pi} = 0 := by
  exact zero_set_null (F_smooth f hf) (F_trans f l hl htr hf)

/-- The zero set has `c2μ` measure zero (it is confined to the box inside the strip). -/
lemma c2μ_zero (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hf : ContDiff ℝ 2 f) :
    c2μ {p : ℝ × ℝ | f (SphereLib.Slepian.toSphere p.1 p.2) = 0} = 0 := by
  have hrestrict : c2μ = (MeasureTheory.Measure.prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).restrict
      (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc (0:ℝ) (2 * Real.pi)) :=
    MeasureTheory.Measure.prod_restrict (Set.Ioc (0:ℝ) Real.pi)
      (Set.Ioc (0:ℝ) (2 * Real.pi))
  set Z : Set (ℝ × ℝ) := {p : ℝ × ℝ | f (SphereLib.Slepian.toSphere p.1 p.2) = 0} with hZ
  have hZm : MeasurableSet Z := (isClosed_eq (F_smooth f hf).continuous
    continuous_const).measurableSet
  have happly : c2μ Z = (MeasureTheory.Measure.prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (Z ∩
      (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc (0:ℝ) (2 * Real.pi))) := by
    rw [hrestrict]
    exact MeasureTheory.Measure.restrict_apply hZm
  rw [happly]
  have hsub : Z ∩ (Set.Ioc (0:ℝ) Real.pi ×ˢ Set.Ioc (0:ℝ) (2 * Real.pi)) ⊆
      {p : ℝ × ℝ | f (SphereLib.Slepian.toSphere p.1 p.2) = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ Real.pi} := by
    intro p hp
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq] at hp ⊢
    rcases hp with ⟨hz, ⟨hθ, _⟩, _⟩
    exact ⟨hz, by linarith, by linarith⟩
  have hnull := zero_strip_null f l hl htr hf
  exact le_antisymm (le_trans (MeasureTheory.measure_mono hsub) hnull.le) bot_le

/-! # measurability/bounds for `c2W`, nullity of the bad set, and the final assembly -/

lemma c2W_meas' {h : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hh : Measurable h) (hg : Measurable g) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2W h g w) := by
  have heq : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2W h g w)
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2F h g w.1.1 w.1.2 w.2.1 w.2.2) := by
    funext w
    exact (congrArg (c2W h g) (Prod.eta w)).symm.trans (c2F_eq h g w.1 w.2).symm
  rw [heq]
  exact c2W_meas hh hg

lemma c2W_bound' {h : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {M : ℝ}
    (h0 : ∀ p, 0 ≤ h p) (h1 : ∀ p, h p ≤ 1) (hg0 : ∀ t, 0 ≤ g t) (hgM : ∀ t, g t ≤ M)
    (w : (ℝ × ℝ) × (ℝ × ℝ)) : |c2W h g w| ≤ M := by
  have heq : c2W h g w = c2F h g w.1.1 w.1.2 w.2.1 w.2.2 :=
    (congrArg (c2W h g) (Prod.eta w)).symm.trans (c2F_eq h g w.1 w.2).symm
  rw [heq]
  exact c2W_bound h0 h1 hg0 hgM w.1.1 w.1.2 w.2.1 w.2.2

lemma c2Smooth_nonneg (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (y : Fin 3 → ℝ) :
    0 ≤ c2Smooth f ε y := by
  rw [c2Smooth_eq f ε y]
  exact Real.smoothTransition.nonneg _

lemma c2Smooth_le_one (f : (Fin 3 → ℝ) → ℝ) (ε : ℝ) (y : Fin 3 → ℝ) :
    c2Smooth f ε y ≤ 1 := by
  rw [c2Smooth_eq f ε y]
  exact Real.smoothTransition.le_one _

lemma c2Smooth_cont (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => f (SphereLib.Slepian.toSphere p.1 p.2) / ε + 1 / 2) :=
    ((F_smooth f hf).continuous.div_const ε).add continuous_const
  have h2 : Continuous (fun p : ℝ × ℝ =>
      Real.smoothTransition (f (SphereLib.Slepian.toSphere p.1 p.2) / ε + 1 / 2)) :=
    Real.smoothTransition.continuous.comp h1
  exact h2.congr (fun p => (c2Smooth_eq f ε (SphereLib.Slepian.toSphere p.1 p.2)).symm)

lemma c2Smooth_meas (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) :=
  (c2Smooth_cont f hf ε).measurable

lemma c2χ_nonneg (f : (Fin 3 → ℝ) → ℝ) (p : ℝ × ℝ) :
    0 ≤ ({q : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere q.1 q.2)}.indicator
      (fun _ => (1:ℝ))) p := by
  rw [Set.indicator_apply]
  split_ifs with h
  · exact zero_le_one
  · exact le_refl 0

lemma c2χ_le_one (f : (Fin 3 → ℝ) → ℝ) (p : ℝ × ℝ) :
    ({q : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere q.1 q.2)}.indicator
      (fun _ => (1:ℝ))) p ≤ 1 := by
  rw [Set.indicator_apply]
  split_ifs with h
  · exact le_refl 1
  · exact zero_le_one

lemma c2χ_meas (f : (Fin 3 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Measurable ({q : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere q.1 q.2)}.indicator
      (fun _ => (1:ℝ))) := by
  have hs : MeasurableSet {q : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere q.1 q.2)} :=
    (isClosed_le continuous_const (F_smooth f hf).continuous).measurableSet
  exact (measurable_const : Measurable (fun _ : ℝ × ℝ => (1:ℝ))).indicator hs

/-- The DCT bad set `f(toSphere w.1)=0 ∨ f(toSphere w.2)=0` has `c2μ.prod c2μ` measure zero. -/
lemma c2_bad_null (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) (hl : 0 < l)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hf : ContDiff ℝ 2 f) :
    (MeasureTheory.Measure.prod c2μ c2μ) {w : (ℝ × ℝ) × (ℝ × ℝ) |
      f (SphereLib.Slepian.toSphere w.1.1 w.1.2) = 0 ∨
      f (SphereLib.Slepian.toSphere w.2.1 w.2.2) = 0} = 0 := by
  set Z : Set (ℝ × ℝ) := {p : ℝ × ℝ | f (SphereLib.Slepian.toSphere p.1 p.2) = 0} with hZ
  have hz : c2μ Z = 0 := c2μ_zero f l hl htr hf
  have hN1 : {w : (ℝ × ℝ) × (ℝ × ℝ) | f (SphereLib.Slepian.toSphere w.1.1 w.1.2) = 0}
      = Z ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, hZ]
  have hN2 : {w : (ℝ × ℝ) × (ℝ × ℝ) | f (SphereLib.Slepian.toSphere w.2.1 w.2.2) = 0}
      = (Set.univ : Set (ℝ × ℝ)) ×ˢ Z := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, hZ]
  have hm1 : (MeasureTheory.Measure.prod c2μ c2μ)
      {w : (ℝ × ℝ) × (ℝ × ℝ) | f (SphereLib.Slepian.toSphere w.1.1 w.1.2) = 0} = 0 := by
    rw [hN1, MeasureTheory.Measure.prod_prod, hz]
    exact zero_mul _
  have hm2 : (MeasureTheory.Measure.prod c2μ c2μ)
      {w : (ℝ × ℝ) × (ℝ × ℝ) | f (SphereLib.Slepian.toSphere w.2.1 w.2.2) = 0} = 0 := by
    rw [hN2, MeasureTheory.Measure.prod_prod, hz]
    exact mul_zero _
  refine MeasureTheory.measure_union_null hm1 hm2

theorem main (f : (Fin 3 → ℝ) → ℝ) (B l : ℝ) (g : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hl : 0 < l)
    (hB : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → |fderiv ℝ f x v| ≤ B)
    (htr : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 → f x = 0 →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ x = 0 ∧ l ≤ fderiv ℝ f x v)
    (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (hgM : ∃ M, ∀ t, g t ≤ M) :
    Filter.Tendsto (fun ε : ℝ => c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
        (fun _ => (1 : ℝ))) g)) := by
  obtain ⟨M, hM⟩ := hgM
  have hbad : (MeasureTheory.Measure.prod c2μ c2μ) {w : (ℝ × ℝ) × (ℝ × ℝ) |
      f (SphereLib.Slepian.toSphere w.1.1 w.1.2) = 0 ∨
      f (SphereLib.Slepian.toSphere w.2.1 w.2.2) = 0} = 0 := c2_bad_null f l hl htr hf
  have hlim : ∀ᵐ w ∂(MeasureTheory.Measure.prod c2μ c2μ),
      Filter.Tendsto (fun ε : ℝ => c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
          (fun _ => (1:ℝ))) g w)) := by
    have hae : ∀ᵐ w ∂(MeasureTheory.Measure.prod c2μ c2μ),
        ¬ (f (SphereLib.Slepian.toSphere w.1.1 w.1.2) = 0 ∨
          f (SphereLib.Slepian.toSphere w.2.1 w.2.2) = 0) :=
      MeasureTheory.ae_iff.mpr (by simpa only [not_not] using hbad)
    filter_upwards [hae] with w hw
    exact c2W_conv w (not_or.mp hw)
  have hF_meas : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      MeasureTheory.AEStronglyMeasurable
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w)
        (MeasureTheory.Measure.prod c2μ c2μ) :=
    Filter.Eventually.of_forall (fun ε =>
      (c2W_meas' (c2Smooth_meas f hf ε) hg).stronglyMeasurable.aestronglyMeasurable)
  have h_bound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ w ∂(MeasureTheory.Measure.prod c2μ c2μ),
        ‖c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro ε
    apply MeasureTheory.ae_of_all
    intro w
    rw [Real.norm_eq_abs]
    exact c2W_bound'
      (fun p => c2Smooth_nonneg f ε (SphereLib.Slepian.toSphere p.1 p.2))
      (fun p => c2Smooth_le_one f ε (SphereLib.Slepian.toSphere p.1 p.2)) hg0 hM w
  have hbound_int : MeasureTheory.Integrable (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => M)
      (MeasureTheory.Measure.prod c2μ c2μ) :=
    MeasureTheory.integrable_const_iff.mpr (Or.inr (by infer_instance))
  have hT : Filter.Tendsto
      (fun ε : ℝ => ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
        c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w
          ∂(MeasureTheory.Measure.prod c2μ c2μ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ w : (ℝ × ℝ) × (ℝ × ℝ),
        c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ))) g w
          ∂(MeasureTheory.Measure.prod c2μ c2μ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => M) hF_meas h_bound hbound_int hlim
  have hconv : (fun ε : ℝ => c2Pair (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g)
      = (fun ε : ℝ => ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          c2W (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g w
            ∂(MeasureTheory.Measure.prod c2μ c2μ)) :=
    funext (fun ε => c2Pair_prod (fun p => c2Smooth f ε (SphereLib.Slepian.toSphere p.1 p.2)) g
      (c2Smooth_meas f hf ε) hg
      (fun p => c2Smooth_nonneg f ε (SphereLib.Slepian.toSphere p.1 p.2))
      (fun p => c2Smooth_le_one f ε (SphereLib.Slepian.toSphere p.1 p.2)) hg0 hM)
  have hχeq : c2Pair ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator
      (fun _ => (1:ℝ))) g
      = ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
          c2W ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ))) g w
            ∂(MeasureTheory.Measure.prod c2μ c2μ) :=
    c2Pair_prod ({p : ℝ × ℝ | 0 ≤ f (SphereLib.Slepian.toSphere p.1 p.2)}.indicator (fun _ => (1:ℝ)))
      g (c2χ_meas f hf) hg (c2χ_nonneg f) (c2χ_le_one f) hg0 hM
  rw [← hχeq] at hT
  rw [hconv]
  exact hT


end SphereLib.Internal.Region.C2DomainCrossingBound.SmoothApproximationCrossingLimit
