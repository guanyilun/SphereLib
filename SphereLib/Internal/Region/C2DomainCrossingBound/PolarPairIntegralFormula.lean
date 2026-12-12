import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
import SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion
import SphereLib.Internal.Crossing.PolarCoordinateIntegral
import SphereLib.Internal.Crossing.CapStripIntegralBound
import SphereLib.Internal.CapLaw.ZonalRadialization.ParameterMeasurability
import SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange
import SphereLib.Internal.Crossing.RotationInvariantCellCondition
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2p_assembly of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula

theorem toSphere_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ' =
      Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ' * Real.cos (φ - φ') := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_sub]
  ring

theorem toSphere_norm (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hφ : Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1 := by
    rw [← Real.cos_sq_add_sin_sq φ]
    ring
  have key : Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ)
      + Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ)
      = Real.sin θ * Real.sin θ * (Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ) := by ring
  rw [key, hφ, mul_one, ← sq, ← sq]
  exact Real.sin_sq_add_cos_sq θ

theorem sphereDist_eq_arccos_dot (θ φ θ' φ' : ℝ) :
    SphereLib.Slepian.sphereDist θ φ θ' φ' =
      Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ' φ') := by
  unfold SphereLib.Slepian.sphereDist
  rw [toSphere_dot]
theorem c2p_dot_x_e1 (θ₀ φ₀ : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] = 0 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (Real.sin θ₀ * Real.cos θ₀) * Real.cos_sq_add_sin_sq φ₀

theorem c2p_dot_x_e2 (θ₀ φ₀ : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 0 := by
  unfold SphereLib.Slepian.toSphere
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem c2p_dot_e1_e1 (θ₀ φ₀ : ℝ) :
    (![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] :
      Fin 3 → ℝ) ⬝ᵥ ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (Real.cos θ₀ ^ 2) * Real.cos_sq_add_sin_sq φ₀ + Real.sin_sq_add_cos_sq θ₀

theorem c2p_dot_e2_e2 (_θ₀ φ₀ : ℝ) :
    (![-Real.sin φ₀, Real.cos φ₀, 0] : Fin 3 → ℝ) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination Real.cos_sq_add_sin_sq φ₀

theorem c2p_dot_e1_e2 (θ₀ φ₀ : ℝ) :
    (![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀, -Real.sin θ₀] :
      Fin 3 → ℝ) ⬝ᵥ ![-Real.sin φ₀, Real.cos φ₀, 0] = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The polar (great-circle) point used by POLARANY, seen from the pole `toSphere θ₀ φ₀`:
its inner product with the pole is `cos d`, so the geodesic distance from the pole is `d`. -/
theorem c2p_polar_dot (θ₀ φ₀ d a : ℝ) :
    (SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      (Real.cos d • SphereLib.Slepian.toSphere θ₀ φ₀ +
        Real.sin d • (Real.cos a • ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀,
              -Real.sin θ₀]
          + Real.sin a • ![-Real.sin φ₀, Real.cos φ₀, 0])) = Real.cos d := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [toSphere_norm, c2p_dot_x_e1, c2p_dot_x_e2]
  ring

theorem c2p_polar_arccos (θ₀ φ₀ d a : ℝ) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    Real.arccos ((SphereLib.Slepian.toSphere θ₀ φ₀) ⬝ᵥ
      (Real.cos d • SphereLib.Slepian.toSphere θ₀ φ₀ +
        Real.sin d • (Real.cos a • ![Real.cos θ₀ * Real.cos φ₀, Real.cos θ₀ * Real.sin φ₀,
              -Real.sin θ₀]
          + Real.sin a • ![-Real.sin φ₀, Real.cos φ₀, 0]))) = d := by
  rw [c2p_polar_dot, Real.arccos_cos hd0 hdπ]
theorem c2p_ftc (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (x v : Fin 3 → ℝ) (r : ℝ)
    (hr : 0 ≤ r) :
    |u (Real.cos r • x + Real.sin r • v) - u x| ≤
      ∫ s in (0:ℝ)..r,
        |fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| := by
  have hg : ∀ s, HasDerivAt (fun t => Real.cos t • x + Real.sin t • v)
      (-Real.sin s • x + Real.cos s • v) s := fun s =>
    ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const v)
  have hgc : Continuous (fun t : ℝ => Real.cos t • x + Real.sin t • v) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hgc' : Continuous (fun t : ℝ => -Real.sin t • x + Real.cos t • v) :=
    ((Real.continuous_sin.neg).smul continuous_const).add
      (Real.continuous_cos.smul continuous_const)
  have hfd : ∀ s, HasFDerivAt u (fderiv ℝ u (Real.cos s • x + Real.sin s • v))
      (Real.cos s • x + Real.sin s • v) := fun s =>
    (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hcomp : ∀ s, HasDerivAt (fun t => u (Real.cos t • x + Real.sin t • v))
      (fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)) s := by
    intro s
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => Real.cos t • x + Real.sin t • v)
      (l := u) (x := s) (hfd s) (hg s)
  have hD : Continuous (fun t : ℝ => fderiv ℝ u (Real.cos t • x + Real.sin t • v)
      (-Real.sin t • x + Real.cos t • v)) :=
    (hu.continuous_fderiv_apply one_ne_zero).comp (hgc.prodMk hgc')
  have h0 : Real.cos 0 • x + Real.sin 0 • v = x := by simp
  have hsub : (∫ s in (0:ℝ)..r,
      fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v))
      = u (Real.cos r • x + Real.sin r • v) - u x := by
    have hint : IntervalIntegrable (fun t : ℝ =>
        fderiv ℝ u (Real.cos t • x + Real.sin t • v) (-Real.sin t • x + Real.cos t • v))
        MeasureTheory.volume 0 r := hD.intervalIntegrable 0 r
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun (s : ℝ) _ => hcomp s) hint
    rw [h, h0]
  calc |u (Real.cos r • x + Real.sin r • v) - u x|
      = |∫ s in (0:ℝ)..r,
          fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| := by
        rw [hsub]
    _ ≤ ∫ s in (0:ℝ)..r,
          |fderiv ℝ u (Real.cos s • x + Real.sin s • v) (-Real.sin s • x + Real.cos s • v)| :=
        intervalIntegral.abs_integral_le_integral_abs hr


-- ===================== polar frame definitions =====================
noncomputable def c2pe1 (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
noncomputable def c2pe2 (φ : ℝ) : Fin 3 → ℝ := ![-Real.sin φ, Real.cos φ, 0]
noncomputable def c2pv (θ φ a : ℝ) : Fin 3 → ℝ := Real.cos a • c2pe1 θ φ + Real.sin a • c2pe2 φ
noncomputable def c2pGam (θ φ s a : ℝ) : Fin 3 → ℝ :=
  Real.cos s • SphereLib.Slepian.toSphere θ φ + Real.sin s • c2pv θ φ a
noncomputable def c2pGamD (θ φ s a : ℝ) : Fin 3 → ℝ :=
  -Real.sin s • SphereLib.Slepian.toSphere θ φ + Real.cos s • c2pv θ φ a
noncomputable def c2pK0 (u : (Fin 3 → ℝ) → ℝ) (θ φ a s : ℝ) : ℝ :=
  |fderiv ℝ u (c2pGam θ φ s a) (c2pGamD θ φ s a)|
noncomputable def c2pG (g : ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) (x z : Fin 3 → ℝ) : ℝ :=
  g (Real.arccos (x ⬝ᵥ z)) * |u x - u z|
noncomputable def c2pS : Set (Fin 3 → ℝ) := {z : Fin 3 → ℝ | z ⬝ᵥ z = 1}
noncomputable def c2pGm (g : ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) → ℝ :=
  c2pS.indicator (c2pG g u x)
noncomputable def c2pJT (u : (Fin 3 → ℝ) → ℝ) (θ φ a d : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..Real.pi, (if s < d then c2pK0 u θ φ a s else 0)

theorem c2pe1_dot_self (θ φ : ℝ) : c2pe1 θ φ ⬝ᵥ c2pe1 θ φ = 1 := c2p_dot_e1_e1 θ φ
theorem c2pe2_dot_self (φ : ℝ) : c2pe2 φ ⬝ᵥ c2pe2 φ = 1 := c2p_dot_e2_e2 0 φ
theorem c2pe1_dot_e2 (θ φ : ℝ) : c2pe1 θ φ ⬝ᵥ c2pe2 φ = 0 := c2p_dot_e1_e2 θ φ
theorem c2px_dot_e1 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ ⬝ᵥ c2pe1 θ φ = 0 :=
  c2p_dot_x_e1 θ φ
theorem c2px_dot_e2 (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ ⬝ᵥ c2pe2 φ = 0 :=
  c2p_dot_x_e2 θ φ
theorem c2px_dot_self (θ φ : ℝ) :
    SphereLib.Slepian.toSphere θ φ ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 1 :=
  toSphere_norm θ φ

theorem dP_add_left (u v w : Fin 3 → ℝ) : (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_add, dotProduct_comm u w,
    dotProduct_comm v w]

theorem dP_smul_left (r : ℝ) (u v : Fin 3 → ℝ) : (r • u) ⬝ᵥ v = r * (u ⬝ᵥ v) := by
  rw [dotProduct_comm, dotProduct_smul, dotProduct_comm, smul_eq_mul]

theorem c2pe2_dot_e1 (θ φ : ℝ) : c2pe2 φ ⬝ᵥ c2pe1 θ φ = 0 := by
  rw [dotProduct_comm]; exact c2pe1_dot_e2 θ φ

theorem c2pv_dot_self (θ φ a : ℝ) : c2pv θ φ a ⬝ᵥ c2pv θ φ a = 1 := by
  unfold c2pv
  simp only [dP_add_left, dP_smul_left, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [c2pe1_dot_self, c2pe2_dot_self, c2pe1_dot_e2, c2pe2_dot_e1]
  ring_nf
  linear_combination Real.cos_sq_add_sin_sq a

theorem c2pv_dot_x (θ φ a : ℝ) : SphereLib.Slepian.toSphere θ φ ⬝ᵥ c2pv θ φ a = 0 := by
  unfold c2pv
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [c2px_dot_e1, c2px_dot_e2, mul_zero, mul_zero, add_zero]

theorem c2pv_dot_x' (θ φ a : ℝ) : c2pv θ φ a ⬝ᵥ SphereLib.Slepian.toSphere θ φ = 0 := by
  rw [dotProduct_comm]; exact c2pv_dot_x θ φ a

theorem c2pGam_dot_self (θ φ s a : ℝ) : c2pGam θ φ s a ⬝ᵥ c2pGam θ φ s a = 1 := by
  unfold c2pGam
  simp only [dP_add_left, dP_smul_left, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [c2px_dot_self, c2pv_dot_self, c2pv_dot_x, c2pv_dot_x']
  ring_nf
  linear_combination Real.cos_sq_add_sin_sq s

theorem c2pGamD_dot_self (θ φ s a : ℝ) : c2pGamD θ φ s a ⬝ᵥ c2pGamD θ φ s a = 1 := by
  unfold c2pGamD
  simp only [dP_add_left, dP_smul_left, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [c2px_dot_self, c2pv_dot_self, c2pv_dot_x, c2pv_dot_x']
  ring_nf
  linear_combination Real.cos_sq_add_sin_sq s

theorem c2pK_eq (u : (Fin 3 → ℝ) → ℝ) (s : ℝ) :
    c2pK u s = ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ a in (0:ℝ)..(2 * Real.pi), c2pK0 u θ φ a s * Real.sin θ := rfl



-- ===================== bounds on the sphere =====================
theorem c2pS_mem_box {z : Fin 3 → ℝ} (hz : z ∈ c2pS) : ∀ i : Fin 3, |z i| ≤ 1 := by
  have hzz : z ⬝ᵥ z = 1 := hz
  intro i
  have hle : z i * z i ≤ z ⬝ᵥ z := by
    show z i * z i ≤ ∑ j : Fin 3, z j * z j
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
  have h2 : z i ^ 2 ≤ 1 := by
    rw [sq, ← hzz]
    exact hle
  exact (sq_le_one_iff_abs_le_one (z i)).mp h2

theorem c2pS_mem_pi {z : Fin 3 → ℝ} (hz : z ∈ c2pS) :
    z ∈ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1) := by
  rw [Set.mem_pi]
  intro i _
  rw [Set.mem_Icc]
  exact ⟨(abs_le.mp (c2pS_mem_box hz i)).1, (abs_le.mp (c2pS_mem_box hz i)).2⟩

theorem box_compact : IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem u_bounded_on_S (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) :
    ∃ C, ∀ z : Fin 3 → ℝ, z ∈ c2pS → |u z| ≤ C := by
  have hco : ContinuousOn u (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) :=
    hu.continuous.continuousOn
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn box_compact hco
  refine ⟨C, fun z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hC z (c2pS_mem_pi hz)

theorem fderiv_bounded_on_S (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) :
    ∃ L, ∀ z v : Fin 3 → ℝ, z ∈ c2pS → v ∈ c2pS → |fderiv ℝ u z v| ≤ L := by
  have hco : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => fderiv ℝ u p.1 p.2) :=
    hu.continuous_fderiv_apply one_ne_zero
  have hcmp : IsCompact
      ((Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1)) ×ˢ
        (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1))) :=
    box_compact.prod box_compact
  obtain ⟨L, hL⟩ := IsCompact.exists_bound_of_continuousOn hcmp hco.continuousOn
  refine ⟨L, fun z v hz hv => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hL (z, v) ⟨c2pS_mem_pi hz, c2pS_mem_pi hv⟩

theorem c2pK0_bounded (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) :
    ∃ L, ∀ θ φ a s : ℝ, |c2pK0 u θ φ a s| ≤ L := by
  obtain ⟨L, hL⟩ := fderiv_bounded_on_S u hu
  refine ⟨L, fun θ φ a s => ?_⟩
  unfold c2pK0
  rw [abs_abs]
  exact hL (c2pGam θ φ s a) (c2pGamD θ φ s a)
    (c2pGam_dot_self θ φ s a) (c2pGamD_dot_self θ φ s a)

theorem c2pGam_mem_S (θ φ s a : ℝ) : c2pGam θ φ s a ∈ c2pS :=
  c2pGam_dot_self θ φ s a

theorem toSphere_mem_S (θ φ : ℝ) : SphereLib.Slepian.toSphere θ φ ∈ c2pS :=
  toSphere_norm θ φ

-- ===================== the truncated inner integral =====================
theorem trunc_int_eq (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) Real.pi, |f x| ≤ M) (d : ℝ) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    (∫ s in (0:ℝ)..Real.pi, (if s < d then f s else 0)) = ∫ s in (0:ℝ)..d, f s := by
  set T : ℝ → ℝ := (fun s => if s < d then f s else 0) with hT
  have hTm : Measurable T := by
    rw [hT]
    exact Measurable.piecewise measurableSet_Iio hf measurable_const
  have hTb : ∀ x ∈ Set.Icc (0:ℝ) Real.pi, |T x| ≤ max M 0 := by
    intro x hx
    show |(if x < d then f x else 0)| ≤ max M 0
    by_cases hx' : x < d
    · rw [if_pos hx']
      exact le_trans (hb x hx) (le_max_left M 0)
    · rw [if_neg hx']
      simp
  have hTi1 : IntervalIntegrable T MeasureTheory.volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd0]
    refine SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.integrableOn_bdd measurableSet_Ioc
      hTm.aestronglyMeasurable (by simpa using MeasureTheory.measure_Ioc_lt_top 0 d)
      (fun x hx => hTb x ⟨le_of_lt hx.1, le_trans hx.2 hdπ⟩)
  have hTi2 : IntervalIntegrable T MeasureTheory.volume d Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdπ]
    refine SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.integrableOn_bdd measurableSet_Ioc
      hTm.aestronglyMeasurable (by simpa using MeasureTheory.measure_Ioc_lt_top d Real.pi)
      (fun x hx => hTb x ⟨le_of_lt (lt_of_le_of_lt hd0 hx.1), hx.2⟩)
  have hTi3 : IntervalIntegrable f MeasureTheory.volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd0]
    refine SphereLib.Internal.Interval.ExponentialTraceExpansion.IntervalOperatorTraceExpansion.integrableOn_bdd measurableSet_Ioc
      hf.aestronglyMeasurable (by simpa using MeasureTheory.measure_Ioc_lt_top 0 d)
      (fun x hx => hb x ⟨le_of_lt hx.1, le_trans hx.2 hdπ⟩)
  have hsplit : (∫ s in (0:ℝ)..Real.pi, T s) = (∫ s in (0:ℝ)..d, T s) + (∫ s in d..Real.pi, T s) :=
    (intervalIntegral.integral_add_adjacent_intervals hTi1 hTi2).symm
  have hmid : (∫ s in (0:ℝ)..d, T s) = ∫ s in (0:ℝ)..d, f s := by
    apply intervalIntegral.integral_congr_ae
    rw [MeasureTheory.ae_iff]
    have hsub : {s : ℝ | ¬(s ∈ Set.uIoc 0 d → (if s < d then f s else 0) = f s)} ⊆
        ({d} : Set ℝ) := by
      intro s hs
      simp only [Set.mem_ofPred, not_imp] at hs
      have hle : s ∈ Set.Icc 0 d := by
        rw [← Set.uIcc_of_le hd0]
        exact Set.uIoc_subset_uIcc hs.1
      by_contra hne
      have hlt : s < d := lt_of_le_of_ne (Set.mem_Icc.mp hle).2 hne
      simp [hlt] at hs
    refine MeasureTheory.measure_mono_null hsub ?_
    simp [Real.volume_singleton]
  have hlast : (∫ s in d..Real.pi, T s) = 0 := by
    have hz : (∫ s in d..Real.pi, T s) = ∫ s in d..Real.pi, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun s hs => by
        have hsd : d ≤ s := by
          rcases Set.mem_uIcc.mp hs with h | h
          · exact h.1
          · exact le_trans hdπ h.1
        simp [hT, not_lt.mpr hsd])
    rw [hz]
    exact intervalIntegral.integral_zero
  rw [hsplit, hmid, hlast, add_zero]

theorem c2pGam_continuous (θ φ a : ℝ) : Continuous (fun s : ℝ => c2pGam θ φ s a) := by
  unfold c2pGam
  exact (Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)

theorem c2pGamD_continuous (θ φ a : ℝ) : Continuous (fun s : ℝ => c2pGamD θ φ s a) := by
  unfold c2pGamD
  exact (Real.continuous_sin.neg.smul continuous_const).add
    (Real.continuous_cos.smul continuous_const)

theorem c2pK0_continuous (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (θ φ a : ℝ) :
    Continuous (fun s : ℝ => c2pK0 u θ φ a s) := by
  unfold c2pK0
  exact ((hu.continuous_fderiv_apply one_ne_zero).comp
    ((c2pGam_continuous θ φ a).prodMk (c2pGamD_continuous θ φ a))).abs

theorem c2pJT_eq (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (θ φ a d : ℝ)
    (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    c2pJT u θ φ a d = ∫ s in (0:ℝ)..d, c2pK0 u θ φ a s := by
  obtain ⟨L, hL⟩ := c2pK0_bounded u hu
  exact trunc_int_eq (fun s => c2pK0 u θ φ a s) (c2pK0_continuous u hu θ φ a).measurable
    (max L 0) (fun x _ => le_trans (hL θ φ a x) (le_max_left L 0)) d hd0 hdπ



-- ===================== the kernel c2pG =====================
theorem c2pG_toSphere (g : ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) (θ φ θ' φ' : ℝ) :
    c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
      = g (SphereLib.Slepian.sphereDist θ φ θ' φ')
          * |u (SphereLib.Slepian.toSphere θ φ) - u (SphereLib.Slepian.toSphere θ' φ')| := by
  unfold c2pG
  rw [← sphereDist_eq_arccos_dot]

theorem c2pGm_eq (g : ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) (x z : Fin 3 → ℝ) (hz : z ∈ c2pS) :
    c2pGm g u x z = c2pG g u x z :=
  Set.indicator_of_mem hz _

theorem c2pS_measurable : MeasurableSet c2pS := by
  unfold c2pS
  exact IsClosed.measurableSet
    (isClosed_eq (by fun_prop : Continuous (fun z : Fin 3 → ℝ => z ⬝ᵥ z)) continuous_const)

theorem c2pG_measurable (g : ℝ → ℝ) (hg : Measurable g) (u : (Fin 3 → ℝ) → ℝ)
    (hu : ContDiff ℝ 1 u) (x : Fin 3 → ℝ) : Measurable (c2pG g u x) := by
  unfold c2pG
  have h1 : Measurable (fun z : Fin 3 → ℝ => g (Real.arccos (x ⬝ᵥ z))) :=
    hg.comp (Real.continuous_arccos.comp
      (by fun_prop : Continuous (fun z : Fin 3 → ℝ => x ⬝ᵥ z))).measurable
  have h2 : Measurable (fun z : Fin 3 → ℝ => |u x - u z|) :=
    ((continuous_const.sub hu.continuous).abs).measurable
  exact h1.mul h2

theorem c2pGm_measurable (g : ℝ → ℝ) (hg : Measurable g) (u : (Fin 3 → ℝ) → ℝ)
    (hu : ContDiff ℝ 1 u) (x : Fin 3 → ℝ) : Measurable (c2pGm g u x) := by
  unfold c2pGm
  exact (c2pG_measurable g hg u hu x).indicator c2pS_measurable

theorem c2pGm_bound (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hgB : ∃ M, ∀ t, g t ≤ M)
    (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (x : Fin 3 → ℝ) (hx : x ∈ c2pS) :
    ∃ B, ∀ z : Fin 3 → ℝ, |c2pGm g u x z| ≤ B := by
  obtain ⟨M, hM⟩ := hgB
  obtain ⟨C, hC⟩ := u_bounded_on_S u hu
  refine ⟨M * (2 * C), fun z => ?_⟩
  by_cases hz : z ∈ c2pS
  · rw [c2pGm_eq g u x z hz]
    unfold c2pG
    rw [abs_mul, abs_of_nonneg (hg0 _), abs_abs]
    have hz1 : |u x - u z| ≤ |u x| + |u z| := abs_sub _ _
    refine le_trans (mul_le_mul_of_nonneg_left hz1 (hg0 _)) ?_
    have hgx : |u x| ≤ C := hC x hx
    have hgz : |u z| ≤ C := hC z hz
    have hMM : M * (|u x| + |u z|) ≤ M * (2 * C) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      exact le_trans (hg0 0) (hM 0)
    exact le_trans (by
      have : g (Real.arccos (x ⬝ᵥ z)) * (|u x| + |u z|) ≤ M * (|u x| + |u z|) :=
        mul_le_mul_of_nonneg_right (hM _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      exact this) hMM
  · show |c2pS.indicator (c2pG g u x) z| ≤ M * (2 * C)
    rw [Set.indicator_of_notMem hz]
    have hM0 : 0 ≤ M := le_trans (hg0 0) (hM 0)
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC x hx)
    simp only [abs_zero]
    exact mul_nonneg hM0 (mul_nonneg (by norm_num) hC0)

theorem polar_swap (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (hgB : ∃ M, ∀ t, g t ≤ M) (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (θ φ : ℝ) :
    (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ') =
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d := by
  set x : Fin 3 → ℝ := SphereLib.Slepian.toSphere θ φ
  have hmeas : Measurable (c2pGm g u x) := c2pGm_measurable g hg u hu x
  have hbd : ∃ B, ∀ z : Fin 3 → ℝ, |c2pGm g u x z| ≤ B :=
    c2pGm_bound g hg0 hgB u hu x (toSphere_mem_S θ φ)
  have hmod :
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          c2pGm g u x (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ') =
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pGm g u x (c2pGam θ φ d a) * Real.sin d :=
    SphereLib.Internal.Crossing.PolarCoordinateIntegral.whole θ φ (c2pGm g u x) hmeas hbd
  have hlhs :
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          c2pGm g u x (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ') =
      (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          c2pG g u x (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ') := by
    apply intervalIntegral.integral_congr
    intro θ' _
    apply intervalIntegral.integral_congr
    intro φ' _
    show c2pGm g u x (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ'
        = c2pG g u x (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ'
    rw [c2pGm_eq g u x (SphereLib.Slepian.toSphere θ' φ') (toSphere_mem_S θ' φ')]
  have hrhs :
      (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pGm g u x (c2pGam θ φ d a) * Real.sin d) =
      (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pG g u x (c2pGam θ φ d a) * Real.sin d) := by
    apply intervalIntegral.integral_congr
    intro d _
    apply intervalIntegral.integral_congr
    intro a _
    show c2pGm g u x (c2pGam θ φ d a) * Real.sin d
        = c2pG g u x (c2pGam θ φ d a) * Real.sin d
    rw [c2pGm_eq g u x (c2pGam θ φ d a) (c2pGam_mem_S θ φ d a)]
  rw [← hlhs, hmod, hrhs]

theorem c2pG_le (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (u : (Fin 3 → ℝ) → ℝ)
    (hu : ContDiff ℝ 1 u) (θ φ d a : ℝ) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) :
    c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
      ≤ g d * (∫ s in (0:ℝ)..d, c2pK0 u θ φ a s) := by
  have harc : Real.arccos (SphereLib.Slepian.toSphere θ φ ⬝ᵥ c2pGam θ φ d a) = d :=
    c2p_polar_arccos θ φ d a hd0 hdπ
  have hftc : |u (c2pGam θ φ d a) - u (SphereLib.Slepian.toSphere θ φ)|
      ≤ ∫ s in (0:ℝ)..d, c2pK0 u θ φ a s :=
    c2p_ftc u hu (SphereLib.Slepian.toSphere θ φ) (c2pv θ φ a) d hd0
  unfold c2pG
  rw [harc, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left hftc (hg0 d)



-- ===================== generic measure helpers =====================
theorem ii_bdd (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b :=
  SphereLib.Internal.Crossing.CapStripIntegralBound.cf_bdd hf
    (fun x => by rw [Real.norm_eq_abs]; exact hM x) a b

theorem abs_ii_le (f : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |f x| ≤ M) (a b : ℝ) (hab : a ≤ b) :
    |∫ x in a..b, f x| ≤ M * (b - a) := by
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := b) (C := M)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hM x)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem paramMeas {α : Type} [MeasurableSpace α] (G : α → ℝ → ℝ) (a b : ℝ)
    (h : Measurable (Function.uncurry G)) : Measurable (fun z => ∫ t in a..b, G z t) :=
  SphereLib.Internal.CapLaw.ZonalRadialization.ParameterMeasurability.main α G a b h

-- measurability of the sections of a 4-variable function of product shape
theorem mF4_sec {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) (θ φ d : ℝ) :
    Measurable (fun a : ℝ => F4 ((θ, φ), (d, a))) :=
  hMF.comp (by fun_prop)

theorem mF4_pair {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) (θ φ : ℝ) :
    Measurable (Function.uncurry (fun (d a : ℝ) => F4 ((θ, φ), (d, a)))) := by
  have : (Function.uncurry (fun (d a : ℝ) => F4 ((θ, φ), (d, a))))
      = F4 ∘ (fun w : ℝ × ℝ => ((θ, φ), (w.1, w.2))) := by
    funext w; rfl
  rw [this]
  exact hMF.comp (by fun_prop)

theorem mF4_pair2 {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) (θ : ℝ) :
    Measurable (Function.uncurry
      (fun (φ : ℝ) (d : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))) := by
  have h : Measurable (fun w : ℝ × ℝ =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, w.1), (w.2, a))) :=
    paramMeas (fun (p : ℝ × ℝ) (a : ℝ) => F4 ((θ, p.1), (p.2, a))) 0 (2 * Real.pi)
      (hMF.comp (by fun_prop))
  have : (Function.uncurry
      (fun (φ : ℝ) (d : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))))
      = (fun w : ℝ × ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, w.1), (w.2, a))) := by
    funext w; rfl
  rw [this]
  exact h

theorem mF4_pair3 {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) :
    Measurable (Function.uncurry (fun (p : ℝ × ℝ) (d : ℝ) =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((p.1, p.2), (d, a)))) := by
  have h : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1.1, w.1.2), (w.2, a))) :=
    paramMeas (fun (q : (ℝ × ℝ) × ℝ) (a : ℝ) => F4 ((q.1.1, q.1.2), (q.2, a))) 0 (2 * Real.pi)
      (hMF.comp (by fun_prop))
  have : (Function.uncurry (fun (p : ℝ × ℝ) (d : ℝ) =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((p.1, p.2), (d, a))))
      = (fun w : (ℝ × ℝ) × ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1.1, w.1.2), (w.2, a))) := by
    funext w; rfl
  rw [this]
  exact h

theorem mF4_pair4 {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) :
    Measurable (Function.uncurry (fun (θ : ℝ) (φ : ℝ) =>
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))) := by
  have h : Measurable (fun w : ℝ × ℝ =>
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1, w.2), (d, a))) :=
    paramMeas (fun (p : ℝ × ℝ) (d : ℝ) =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((p.1, p.2), (d, a))) 0 Real.pi
      (mF4_pair3 hMF)
  have : (Function.uncurry (fun (θ : ℝ) (φ : ℝ) =>
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))))
      = (fun w : ℝ × ℝ =>
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1, w.2), (d, a))) := by
    funext w; rfl
  rw [this]
  exact h

-- ===================== 4-fold monotonicity =====================
theorem mono4 {F H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F) (hMH : Measurable H)
    (MF MH : ℝ) (hBF : ∀ w, |F w| ≤ MF) (hBH : ∀ w, |H w| ≤ MH)
    (hpt : ∀ θ φ d a : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      d ∈ Set.Icc (0:ℝ) Real.pi → a ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      F ((θ, φ), (d, a)) ≤ H ((θ, φ), (d, a))) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) ≤
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have iiF : ∀ θ φ d, IntervalIntegrable (fun a => F ((θ, φ), (d, a)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    fun θ φ d => ii_bdd _ (mF4_sec hMF θ φ d) MF (fun x => hBF _) _ _
  have iiH : ∀ θ φ d, IntervalIntegrable (fun a => H ((θ, φ), (d, a)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    fun θ φ d => ii_bdd _ (mF4_sec hMH θ φ d) MH (fun x => hBH _) _ _
  have s1 : ∀ θ φ d, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      d ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) ≤
        ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a)) := by
    intro θ φ d hθ hφ hd
    exact intervalIntegral.integral_mono_on (hab := h2pi) (iiF θ φ d) (iiH θ φ d)
      (fun a ha => hpt θ φ d a hθ hφ hd ha)
  have bndF1 : ∀ θ φ d, |∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))| ≤ MF * (2 * Real.pi) :=
    fun θ φ d => by simpa using abs_ii_le _ MF (fun x => hBF _) 0 (2 * Real.pi) h2pi
  have bndH1 : ∀ θ φ d, |∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))| ≤ MH * (2 * Real.pi) :=
    fun θ φ d => by simpa using abs_ii_le _ MH (fun x => hBH _) 0 (2 * Real.pi) h2pi
  have mF1 : ∀ θ φ, Measurable (fun d => ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) :=
    fun θ φ => paramMeas (fun (d a : ℝ) => F ((θ, φ), (d, a))) 0 (2 * Real.pi) (mF4_pair hMF θ φ)
  have mH1 : ∀ θ φ, Measurable (fun d => ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) :=
    fun θ φ => paramMeas (fun (d a : ℝ) => H ((θ, φ), (d, a))) 0 (2 * Real.pi) (mF4_pair hMH θ φ)
  have iiF2 : ∀ θ φ, IntervalIntegrable
      (fun d => ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) MeasureTheory.volume 0 Real.pi :=
    fun θ φ => ii_bdd _ (mF1 θ φ) (MF * (2 * Real.pi)) (fun x => bndF1 θ φ x) _ _
  have iiH2 : ∀ θ φ, IntervalIntegrable
      (fun d => ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) MeasureTheory.volume 0 Real.pi :=
    fun θ φ => ii_bdd _ (mH1 θ φ) (MH * (2 * Real.pi)) (fun x => bndH1 θ φ x) _ _
  have s2 : ∀ θ φ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) ≤
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a)) := by
    intro θ φ hθ hφ
    exact intervalIntegral.integral_mono_on (hab := hpi) (iiF2 θ φ) (iiH2 θ φ)
      (fun d hd => s1 θ φ d hθ hφ hd)
  have bndF2 : ∀ θ φ, |∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))|
      ≤ (MF * (2 * Real.pi)) * Real.pi :=
    fun θ φ => by simpa using abs_ii_le _ (MF * (2 * Real.pi)) (fun x => bndF1 θ φ x) 0 Real.pi hpi
  have bndH2 : ∀ θ φ, |∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))|
      ≤ (MH * (2 * Real.pi)) * Real.pi :=
    fun θ φ => by simpa using abs_ii_le _ (MH * (2 * Real.pi)) (fun x => bndH1 θ φ x) 0 Real.pi hpi
  have mF2 : ∀ θ, Measurable (fun φ => ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) := by
    intro θ
    have h := paramMeas (fun (φ : ℝ) (d : ℝ) =>
        ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) 0 Real.pi (mF4_pair2 hMF θ)
    exact h
  have mH2 : ∀ θ, Measurable (fun φ => ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) := by
    intro θ
    exact paramMeas (fun (φ : ℝ) (d : ℝ) =>
        ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) 0 Real.pi (mF4_pair2 hMH θ)
  have iiF3 : ∀ θ, IntervalIntegrable (fun φ => ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun θ => ii_bdd _ (mF2 θ) ((MF * (2 * Real.pi)) * Real.pi) (fun x => bndF2 θ x) _ _
  have iiH3 : ∀ θ, IntervalIntegrable (fun φ => ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun θ => ii_bdd _ (mH2 θ) ((MH * (2 * Real.pi)) * Real.pi) (fun x => bndH2 θ x) _ _
  have s3 : ∀ θ, θ ∈ Set.Icc (0:ℝ) Real.pi →
      (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
        F ((θ, φ), (d, a))) ≤
        ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          H ((θ, φ), (d, a)) := by
    intro θ hθ
    exact intervalIntegral.integral_mono_on (hab := h2pi) (iiF3 θ) (iiH3 θ)
      (fun φ hφ => s2 θ φ hθ hφ)
  have bndF3 : ∀ θ, |∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))| ≤ ((MF * (2 * Real.pi)) * Real.pi) * (2 * Real.pi) :=
    fun θ => by simpa using abs_ii_le _ ((MF * (2 * Real.pi)) * Real.pi) (fun x => bndF2 θ x) 0 (2 * Real.pi) h2pi
  have bndH3 : ∀ θ, |∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))| ≤ ((MH * (2 * Real.pi)) * Real.pi) * (2 * Real.pi) :=
    fun θ => by simpa using abs_ii_le _ ((MH * (2 * Real.pi)) * Real.pi) (fun x => bndH2 θ x) 0 (2 * Real.pi) h2pi
  have mF3 : Measurable (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) :=
    paramMeas (fun (θ : ℝ) (φ : ℝ) =>
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) 0 (2 * Real.pi)
      (mF4_pair4 hMF)
  have mH3 : Measurable (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
      ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) :=
    paramMeas (fun (θ : ℝ) (φ : ℝ) =>
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a))) 0 (2 * Real.pi)
      (mF4_pair4 hMH)
  have iiF4 : IntervalIntegrable (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a)))
      MeasureTheory.volume 0 Real.pi :=
    ii_bdd _ mF3 (((MF * (2 * Real.pi)) * Real.pi) * (2 * Real.pi))
      (fun x => bndF3 x) _ _
  have iiH4 : IntervalIntegrable (fun θ => ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), H ((θ, φ), (d, a)))
      MeasureTheory.volume 0 Real.pi :=
    ii_bdd _ mH3 (((MH * (2 * Real.pi)) * Real.pi) * (2 * Real.pi))
      (fun x => bndH3 x) _ _
  exact intervalIntegral.integral_mono_on (hab := hpi) iiF4 iiH4
    (fun θ hθ => s3 θ hθ)



-- ===================== joint measurability of the polar data =====================
theorem c2pGam_uncurry_cont :
    Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGam w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hts : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.toSphere w.1.1 w.1.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 * Real.cos w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 * Real.sin w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.1)
      fun_prop
  have he1 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pe1 w.1.1 w.1.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.1 * Real.cos w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.1 * Real.sin w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => -Real.sin w.1.1)
      fun_prop
  have he2 : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pe2 w.1.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => -Real.sin w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ))
      fun_prop
  have hv : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pv w.1.1 w.1.2 w.2.2) := by
    unfold c2pv
    exact ((Real.continuous_cos.comp (by fun_prop)).smul he1).add
      ((Real.continuous_sin.comp (by fun_prop)).smul he2)
  unfold c2pGam
  exact ((Real.continuous_cos.comp (by fun_prop)).smul hts).add
    ((Real.continuous_sin.comp (by fun_prop)).smul hv)

theorem c2pGamD_uncurry_cont :
    Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGamD w.1.1 w.1.2 w.2.1 w.2.2) := by
  have hts : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      SphereLib.Slepian.toSphere w.1.1 w.1.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 * Real.cos w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1 * Real.sin w.1.2)
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos w.1.1)
      fun_prop
  have hv : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pv w.1.1 w.1.2 w.2.2) := by
    unfold c2pv c2pe1 c2pe2
    apply continuous_pi
    intro i
    fin_cases i
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.cos w.2.2 * (Real.cos w.1.1 * Real.cos w.1.2) + Real.sin w.2.2 * (-Real.sin w.1.2))
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.cos w.2.2 * (Real.cos w.1.1 * Real.sin w.1.2) + Real.sin w.2.2 * (Real.cos w.1.2))
      fun_prop
    · show Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.cos w.2.2 * (-Real.sin w.1.1) + Real.sin w.2.2 * (0:ℝ))
      fun_prop
  unfold c2pGamD
  exact ((Real.continuous_sin.neg.comp (by fun_prop)).smul hts).add
    ((Real.continuous_cos.comp (by fun_prop)).smul hv)

theorem c2pK0_uncurry_meas (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) :
    Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => c2pK0 u z.1.1.1 z.1.1.2 z.1.2.2 z.2) := by
  have h1 : Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      c2pGam z.1.1.1 z.1.1.2 z.2 z.1.2.2) := by
    show Measurable ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGam w.1.1 w.1.2 w.2.1 w.2.2) ∘
      (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => ((z.1.1.1, z.1.1.2), (z.2, z.1.2.2))))
    exact c2pGam_uncurry_cont.measurable.comp (by fun_prop)
  have h2 : Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      c2pGamD z.1.1.1 z.1.1.2 z.2 z.1.2.2) := by
    show Measurable ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGamD w.1.1 w.1.2 w.2.1 w.2.2) ∘
      (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => ((z.1.1.1, z.1.1.2), (z.2, z.1.2.2))))
    exact c2pGamD_uncurry_cont.measurable.comp (by fun_prop)
  have h8 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => |fderiv ℝ u p.1 p.2|) :=
    ((hu.continuous_fderiv_apply one_ne_zero).abs).measurable
  show Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
    |fderiv ℝ u (c2pGam z.1.1.1 z.1.1.2 z.2 z.1.2.2) (c2pGamD z.1.1.1 z.1.1.2 z.2 z.1.2.2)|)
  show Measurable ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => |fderiv ℝ u p.1 p.2|) ∘
    (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      (c2pGam z.1.1.1 z.1.1.2 z.2 z.1.2.2, c2pGamD z.1.1.1 z.1.1.2 z.2 z.1.2.2)))
  exact h8.comp (h1.prodMk h2)

theorem c2pJT_uncurry_meas (u : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) :
    Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pJT u w.1.1 w.1.2 w.2.2 w.2.1) := by
  have hT : Measurable (Function.uncurry
      (fun (w : (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ) =>
        if s < w.2.1 then c2pK0 u w.1.1 w.1.2 w.2.2 s else 0)) := by
    have hset : MeasurableSet {z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ | z.2 < z.1.2.1} :=
      measurableSet_lt measurable_snd (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have h1 : Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        c2pK0 u z.1.1.1 z.1.1.2 z.1.2.2 z.2) := c2pK0_uncurry_meas u hu
    have h2 : Measurable (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
        if z.2 < z.1.2.1 then c2pK0 u z.1.1.1 z.1.1.2 z.1.2.2 z.2 else 0) := by
      show Measurable
        ({z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ | z.2 < z.1.2.1}.piecewise
          (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => c2pK0 u z.1.1.1 z.1.1.2 z.1.2.2 z.2)
          (fun _ : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (0:ℝ)))
      exact Measurable.piecewise hset h1 measurable_const
    have : (Function.uncurry
        (fun (w : (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ) =>
          if s < w.2.1 then c2pK0 u w.1.1 w.1.2 w.2.2 s else 0))
        = (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
            if z.2 < z.1.2.1 then c2pK0 u z.1.1.1 z.1.1.2 z.1.2.2 z.2 else 0) := by
      funext z; rfl
    rw [this]
    exact h2
  have h := paramMeas
    (fun (w : (ℝ × ℝ) × (ℝ × ℝ)) (s : ℝ) =>
      if s < w.2.1 then c2pK0 u w.1.1 w.1.2 w.2.2 s else 0) 0 Real.pi hT
  have : (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ s in (0:ℝ)..Real.pi, (if s < w.2.1 then c2pK0 u w.1.1 w.1.2 w.2.2 s else 0))
      = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pJT u w.1.1 w.1.2 w.2.2 w.2.1) := by
    funext w
    rfl
  rw [← this]
  exact h



-- ===================== Fubini swaps =====================
theorem mF4_pair5 {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) :
    Measurable (Function.uncurry (fun (θ d : ℝ) =>
      ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))) := by
  have h : Measurable (fun w : ℝ × ℝ =>
      ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1, φ), (w.2, a))) :=
    paramMeas (fun (p : ℝ × ℝ) (φ : ℝ) =>
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((p.1, φ), (p.2, a))) 0 (2 * Real.pi)
      (paramMeas (fun (q : (ℝ × ℝ) × ℝ) (a : ℝ) => F4 ((q.1.1, q.2), (q.1.2, a))) 0 (2 * Real.pi)
        (by
          show Measurable (F4 ∘ (fun y : ((ℝ × ℝ) × ℝ) × ℝ => ((y.1.1.1, y.1.2), (y.1.1.2, y.2))))
          exact hMF.comp (by fun_prop)))
  have : (Function.uncurry (fun (θ d : ℝ) =>
      ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))))
      = (fun w : ℝ × ℝ =>
        ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((w.1, φ), (w.2, a))) := by
    funext w; rfl
  rw [this]
  exact h

theorem swap_d_front {F4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMF : Measurable F4) (M : ℝ)
    (hBF : ∀ w, |F4 w| ≤ M) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) =
      (∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have s1 : ∀ θ : ℝ, (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ d in (0:ℝ)..Real.pi,
        ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) =
      (∫ d in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) := by
    intro θ
    have hm : Measurable (Function.uncurry
        (fun (φ d : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))) :=
      mF4_pair2 hMF θ
    have hb : ∀ φ ∈ Set.Icc (0:ℝ) (2 * Real.pi), ∀ d ∈ Set.Icc (0:ℝ) Real.pi,
        |∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))| ≤ M * (2 * Real.pi) := by
      intro φ _ d _
      simpa using abs_ii_le (fun x : ℝ => F4 ((θ, φ), (d, x))) M
        (fun x => hBF _) 0 (2 * Real.pi) h2pi
    exact SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main
      (fun (φ d : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))
      0 (2 * Real.pi) 0 Real.pi (M * (2 * Real.pi)) h2pi hpi hm hb
  have e1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ d in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact s1 θ
  have hm2 : Measurable (Function.uncurry (fun (θ d : ℝ) =>
      ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a)))) :=
    mF4_pair5 hMF
  have hb2 : ∀ θ ∈ Set.Icc (0:ℝ) Real.pi, ∀ d ∈ Set.Icc (0:ℝ) Real.pi,
      |∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))|
        ≤ (M * (2 * Real.pi)) * (2 * Real.pi) := by
    intro θ _ d _
    have hin : ∀ x : ℝ, |∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, x), (d, a))| ≤ M * (2 * Real.pi) := by
      intro x
      simpa using abs_ii_le (fun y : ℝ => F4 ((θ, x), (d, y))) M (fun y => hBF _) 0 (2 * Real.pi) h2pi
    simpa using abs_ii_le
      (fun x : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, x), (d, a))) (M * (2 * Real.pi))
      hin 0 (2 * Real.pi) h2pi
  have s2 : (∫ θ in (0:ℝ)..Real.pi, ∫ d in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) =
      (∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), F4 ((θ, φ), (d, a))) :=
    SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main
      (fun (θ d : ℝ) => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F4 ((θ, φ), (d, a)))
      0 Real.pi 0 Real.pi ((M * (2 * Real.pi)) * (2 * Real.pi)) hpi hpi hm2 hb2
  rw [e1, s2]

theorem swap_s_out {H4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hMH : Measurable H4) (M : ℝ)
    (hBH : ∀ w, |H4 w| ≤ M) (d0 : ℝ) (hd0 : 0 ≤ d0) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      ∫ s in (0:ℝ)..d0, H4 ((θ, φ), (a, s))) =
      (∫ s in (0:ℝ)..d0, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have sA : ∀ θ φ : ℝ, (∫ a in (0:ℝ)..(2 * Real.pi), ∫ s in (0:ℝ)..d0, H4 ((θ, φ), (a, s))) =
      (∫ s in (0:ℝ)..d0, ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) := by
    intro θ φ
    have hm : Measurable (Function.uncurry (fun (a s : ℝ) => H4 ((θ, φ), (a, s)))) := by
      show Measurable (H4 ∘ (fun w : ℝ × ℝ => ((θ, φ), (w.1, w.2))))
      exact hMH.comp (by fun_prop)
    exact SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main
      (fun (a s : ℝ) => H4 ((θ, φ), (a, s))) 0 (2 * Real.pi) 0 d0 M h2pi hd0 hm
      (fun x _ y _ => hBH _)
  have eA : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      ∫ s in (0:ℝ)..d0, H4 ((θ, φ), (a, s))) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ s in (0:ℝ)..d0,
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    exact sA θ φ
  have sB : ∀ θ : ℝ, (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ s in (0:ℝ)..d0,
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) =
      (∫ s in (0:ℝ)..d0, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) := by
    intro θ
    have hm : Measurable (Function.uncurry
        (fun (φ s : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s)))) := by
      have h : Measurable (fun w : ℝ × ℝ =>
          ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, w.1), (a, w.2))) :=
        paramMeas (fun (p : ℝ × ℝ) (a : ℝ) => H4 ((θ, p.1), (a, p.2))) 0 (2 * Real.pi)
          (by
            show Measurable (H4 ∘ (fun z : (ℝ × ℝ) × ℝ => ((θ, z.1.1), (z.2, z.1.2))))
            exact hMH.comp (by fun_prop))
      have : (Function.uncurry
          (fun (φ s : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))))
          = (fun w : ℝ × ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, w.1), (a, w.2))) := by
        funext w; rfl
      rw [this]
      exact h
    have hb : ∀ φ ∈ Set.Icc (0:ℝ) (2 * Real.pi), ∀ s ∈ Set.Icc (0:ℝ) d0,
        |∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))| ≤ M * (2 * Real.pi) := by
      intro φ _ s _
      simpa using abs_ii_le (fun x : ℝ => H4 ((θ, φ), (x, s))) M
        (fun x => hBH _) 0 (2 * Real.pi) h2pi
    exact SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main
      (fun (φ s : ℝ) => ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s)))
      0 (2 * Real.pi) 0 d0 (M * (2 * Real.pi)) h2pi hd0 hm hb
  have eB : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ s in (0:ℝ)..d0,
      ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ s in (0:ℝ)..d0, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact sB θ
  have hm3 : Measurable (Function.uncurry (fun (θ s : ℝ) =>
      ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s)))) := by
    have h : Measurable (fun w : ℝ × ℝ =>
        ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((w.1, φ), (a, w.2))) :=
      paramMeas (fun (p : ℝ × ℝ) (φ : ℝ) =>
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((p.1, φ), (a, p.2))) 0 (2 * Real.pi)
        (paramMeas (fun (q : (ℝ × ℝ) × ℝ) (a : ℝ) => H4 ((q.1.1, q.2), (a, q.1.2))) 0 (2 * Real.pi)
          (by
            show Measurable (H4 ∘ (fun y : ((ℝ × ℝ) × ℝ) × ℝ => ((y.1.1.1, y.1.2), (y.2, y.1.1.2))))
            exact hMH.comp (by fun_prop)))
    have : (Function.uncurry (fun (θ s : ℝ) =>
        ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))))
        = (fun w : ℝ × ℝ =>
          ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((w.1, φ), (a, w.2))) := by
      funext w; rfl
    rw [this]
    exact h
  have hb3 : ∀ θ ∈ Set.Icc (0:ℝ) Real.pi, ∀ s ∈ Set.Icc (0:ℝ) d0,
      |∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))|
        ≤ (M * (2 * Real.pi)) * (2 * Real.pi) := by
    intro θ _ s _
    have hin : ∀ x : ℝ, |∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, x), (a, s))| ≤ M * (2 * Real.pi) := by
      intro x
      simpa using abs_ii_le (fun y : ℝ => H4 ((θ, x), (y, s))) M (fun y => hBH _) 0 (2 * Real.pi) h2pi
    simpa using abs_ii_le
      (fun x : ℝ => ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, x), (a, s))) (M * (2 * Real.pi))
      hin 0 (2 * Real.pi) h2pi
  have sC : (∫ θ in (0:ℝ)..Real.pi, ∫ s in (0:ℝ)..d0, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) =
      (∫ s in (0:ℝ)..d0, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), H4 ((θ, φ), (a, s))) :=
    SphereLib.Internal.CapLaw.ZonalRadialization.BoxIntegralInterchange.main
      (fun (θ s : ℝ) => ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        H4 ((θ, φ), (a, s)))
      0 Real.pi 0 d0 ((M * (2 * Real.pi)) * (2 * Real.pi)) hpi hd0 hm3 hb3
  rw [eA, eB, sC]



-- ===================== bounds for c2pG on the sphere =====================
theorem c2pG_sphere_bound (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (Mg : ℝ) (hMg : ∀ t, g t ≤ Mg)
    (u : (Fin 3 → ℝ) → ℝ) (_hu : ContDiff ℝ 1 u) (C : ℝ) (hC : ∀ z, z ∈ c2pS → |u z| ≤ C)
    (x z : Fin 3 → ℝ) (hx : x ∈ c2pS) (hz : z ∈ c2pS) :
    |c2pG g u x z| ≤ Mg * (2 * C) := by
  unfold c2pG
  rw [abs_mul, abs_of_nonneg (hg0 _), abs_abs]
  have h1 : |u x - u z| ≤ |u x| + |u z| := abs_sub _ _
  have h2 : |u x| ≤ C := hC x hx
  have h3 : |u z| ≤ C := hC z hz
  refine le_trans (mul_le_mul_of_nonneg_left h1 (hg0 _)) ?_
  have h5 : Mg * (|u x| + |u z|) ≤ Mg * (2 * C) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_trans (hg0 0) (hMg 0))
  exact le_trans (mul_le_mul_of_nonneg_right (hMg _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))) h5

-- ===================== assembly =====================
theorem main (u : (Fin 3 → ℝ) → ℝ) (g : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hgB : ∃ M, ∀ t, g t ≤ M) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2Pair
        (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g ≤
      ∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s) := by
  obtain ⟨Mg, hMg⟩ := hgB
  have hMg0 : 0 ≤ Mg := le_trans (hg0 0) (hMg 0)
  obtain ⟨C, hC⟩ := u_bounded_on_S u hu
  obtain ⟨L, hL⟩ := c2pK0_bounded u hu
  have hC0 : 0 ≤ C :=
    le_trans (abs_nonneg _) (hC (SphereLib.Slepian.toSphere 0 0) (toSphere_mem_S 0 0))
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0 0 0 0)
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  -- step 1: rewrite the c2Pair integrand
  have h1 : c2Pair (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
            * Real.sin θ) * Real.sin θ') := by
    unfold c2Pair
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ' _
    apply intervalIntegral.integral_congr
    intro φ' _
    show g (SphereLib.Slepian.sphereDist θ φ θ' φ') *
        |u (SphereLib.Slepian.toSphere θ φ) - u (SphereLib.Slepian.toSphere θ' φ')|
        * Real.sin θ * Real.sin θ'
      = (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ) * Real.sin θ'
    rw [c2pG_toSphere]
  -- step 2: factor sin θ
  have h2 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
            * Real.sin θ) * Real.sin θ') =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin θ *
        (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
            * Real.sin θ')) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    have a1 : (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ) * Real.sin θ') =
        (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * (c2pG g u (SphereLib.Slepian.toSphere θ φ)
            (SphereLib.Slepian.toSphere θ' φ') * Real.sin θ')) := by
      apply intervalIntegral.integral_congr
      intro θ' _
      apply intervalIntegral.integral_congr
      intro φ' _
      ring
    show (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ) * Real.sin θ') =
      Real.sin θ * (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ')
    rw [a1]
    simp only [intervalIntegral.integral_const_mul]
  -- step 3: polar coordinates
  have h3 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin θ *
        (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
          c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
            * Real.sin θ')) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin θ *
        (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    show Real.sin θ * (∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
        c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
          * Real.sin θ') =
      Real.sin θ * (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d)
    rw [polar_swap g hg hg0 ⟨Mg, hMg⟩ u hu θ φ]
  -- step 4: push the constant inside
  have h4 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin θ *
        (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d)) =
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * (c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
            * Real.sin d)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [intervalIntegral.integral_const_mul]
  -- the two integrands as functions of the product box
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    Real.sin w.1.1 * (c2pG g u (SphereLib.Slepian.toSphere w.1.1 w.1.2)
      (c2pGam w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.2.1)) with hFd
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    Real.sin w.1.1 * (g w.2.1 * c2pJT u w.1.1 w.1.2 w.2.2 w.2.1 * Real.sin w.2.1)) with hGd
  have hFbeta : ∀ θ φ d a : ℝ, F ((θ, φ), (d, a)) =
      Real.sin θ * (c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
        * Real.sin d) := fun θ φ d a => by simp only [hFd]
  have hGbeta : ∀ θ φ d a : ℝ, G ((θ, φ), (d, a)) =
      Real.sin θ * (g d * c2pJT u θ φ a d * Real.sin d) := fun θ φ d a => by simp only [hGd]
  -- measurability of F and G
  have hGp : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c2pG g u p.1 p.2) := by
    unfold c2pG
    have a1 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => g (Real.arccos (p.1 ⬝ᵥ p.2))) := by
      show Measurable (g ∘ (Real.arccos ∘ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.2)))
      exact hg.comp (Real.continuous_arccos.measurable.comp (by fun_prop))
    have a2 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => |u p.1 - u p.2|) :=
      ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)).abs.measurable
    exact a1.mul a2
  have hpair : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (SphereLib.Slepian.toSphere w.1.1 w.1.2, c2pGam w.1.1 w.1.2 w.2.1 w.2.2)) := by
    have t1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => SphereLib.Slepian.toSphere w.1.1 w.1.2) := by
      show Measurable ((fun p : ℝ × ℝ => SphereLib.Slepian.toSphere p.1 p.2)
        ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (w.1.1, w.1.2)))
      exact (SphereLib.Internal.Crossing.RotationInvariantCellCondition.rc_toSphere_meas).comp (by fun_prop)
    have t2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGam w.1.1 w.1.2 w.2.1 w.2.2) :=
      c2pGam_uncurry_cont.measurable
    exact t1.prodMk t2
  have hFm : Measurable F := by
    have hc : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        c2pG g u (SphereLib.Slepian.toSphere w.1.1 w.1.2) (c2pGam w.1.1 w.1.2 w.2.1 w.2.2)) := by
      show Measurable ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => c2pG g u p.1 p.2)
        ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          (SphereLib.Slepian.toSphere w.1.1 w.1.2, c2pGam w.1.1 w.1.2 w.2.1 w.2.2)))
      exact hGp.comp hpair
    have hs1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
    have hs2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
    have : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.sin w.1.1 * (c2pG g u (SphereLib.Slepian.toSphere w.1.1 w.1.2)
          (c2pGam w.1.1 w.1.2 w.2.1 w.2.2) * Real.sin w.2.1)) :=
      hs1.mul (hc.mul hs2)
    rw [hFd]
    exact this
  have hGm : Measurable G := by
    have b1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => g w.2.1) := by
      have pm : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1) := by fun_prop
      show Measurable (g ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1))
      exact hg.comp pm
    have b2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pJT u w.1.1 w.1.2 w.2.2 w.2.1) :=
      c2pJT_uncurry_meas u hu
    have b0 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1) := by fun_prop
    have b3 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.2.1) := by fun_prop
    have : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.sin w.1.1 * (g w.2.1 * c2pJT u w.1.1 w.1.2 w.2.2 w.2.1 * Real.sin w.2.1)) :=
      b0.mul ((b1.mul b2).mul b3)
    rw [hGd]
    exact this
  -- bounds
  have hFb : ∀ w, |F w| ≤ Mg * (2 * C) := by
    intro w
    rw [hFd]
    simp only [abs_mul]
    have hb : |c2pG g u (SphereLib.Slepian.toSphere w.1.1 w.1.2)
        (c2pGam w.1.1 w.1.2 w.2.1 w.2.2)| ≤ Mg * (2 * C) :=
      c2pG_sphere_bound g hg0 Mg hMg u hu C hC (SphereLib.Slepian.toSphere w.1.1 w.1.2)
        (c2pGam w.1.1 w.1.2 w.2.1 w.2.2) (toSphere_mem_S w.1.1 w.1.2)
        (c2pGam_mem_S w.1.1 w.1.2 w.2.1 w.2.2)
    have s1 : |Real.sin w.1.1| ≤ 1 := Real.abs_sin_le_one _
    have s2 : |Real.sin w.2.1| ≤ 1 := Real.abs_sin_le_one _
    calc |Real.sin w.1.1| * (|c2pG g u (SphereLib.Slepian.toSphere w.1.1 w.1.2)
          (c2pGam w.1.1 w.1.2 w.2.1 w.2.2)| * |Real.sin w.2.1|)
        ≤ 1 * ((Mg * (2 * C)) * 1) := by
          apply mul_le_mul s1
            (mul_le_mul hb s2 (abs_nonneg _) (mul_nonneg hMg0 (mul_nonneg (by norm_num) hC0)))
            (by positivity) (by positivity)
      _ = Mg * (2 * C) := by ring
  have hJTb : ∀ θ φ a d : ℝ, |c2pJT u θ φ a d| ≤ L * Real.pi := by
    intro θ φ a d
    have hdef : |c2pJT u θ φ a d| = |∫ s in (0:ℝ)..Real.pi,
        (if s < d then c2pK0 u θ φ a s else 0)| := rfl
    rw [hdef]
    have hbd : ∀ x : ℝ, |(if x < d then c2pK0 u θ φ a x else 0)| ≤ L := by
      intro x
      by_cases hx : x < d
      · rw [if_pos hx]
        exact hL θ φ a x
      · rw [if_neg hx, abs_zero]
        exact le_trans (abs_nonneg _) (hL θ φ a 0)
    simpa using abs_ii_le _ L hbd 0 Real.pi hpi
  have hGb : ∀ w, |G w| ≤ Mg * (Real.pi * L) := by
    intro w
    rw [hGd]
    simp only [abs_mul]
    have j1 : |c2pJT u w.1.1 w.1.2 w.2.2 w.2.1| ≤ L * Real.pi :=
      hJTb w.1.1 w.1.2 w.2.2 w.2.1
    have g1 : |g w.2.1| ≤ Mg := by
      rw [abs_of_nonneg (hg0 _)]
      exact hMg _
    have s1 : |Real.sin w.1.1| ≤ 1 := Real.abs_sin_le_one _
    have s2 : |Real.sin w.2.1| ≤ 1 := Real.abs_sin_le_one _
    have e1 : |g w.2.1| * |c2pJT u w.1.1 w.1.2 w.2.2 w.2.1| ≤ Mg * (L * Real.pi) :=
      mul_le_mul g1 j1 (abs_nonneg _) hMg0
    calc |Real.sin w.1.1| * (|g w.2.1| * |c2pJT u w.1.1 w.1.2 w.2.2 w.2.1|
          * |Real.sin w.2.1|)
        ≤ 1 * ((Mg * (L * Real.pi)) * 1) := by
          apply mul_le_mul s1
            (mul_le_mul e1 s2 (abs_nonneg _)
              (mul_nonneg hMg0 (mul_nonneg hL0 (le_of_lt Real.pi_pos))))
            (by positivity) (by positivity)
      _ = Mg * (Real.pi * L) := by ring
  -- pointwise comparison
  have hpt : ∀ θ φ d a : ℝ, θ ∈ Set.Icc (0:ℝ) Real.pi → φ ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      d ∈ Set.Icc (0:ℝ) Real.pi → a ∈ Set.Icc (0:ℝ) (2 * Real.pi) →
      F ((θ, φ), (d, a)) ≤ G ((θ, φ), (d, a)) := by
    intro θ φ d a hθ _ hd _
    rw [hFbeta, hGbeta]
    have hle : c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
        ≤ g d * c2pJT u θ φ a d := by
      have h0 := c2pG_le g hg0 u hu θ φ d a hd.1 hd.2
      rw [c2pJT_eq u hu θ φ a d hd.1 hd.2]
      exact h0
    have hsθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hsd : 0 ≤ Real.sin d := Real.sin_nonneg_of_mem_Icc hd
    have step1 : c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d
        ≤ (g d * c2pJT u θ φ a d) * Real.sin d :=
      mul_le_mul_of_nonneg_right hle hsd
    exact mul_le_mul_of_nonneg_left step1 hsθ
  -- monotone step
  have h5 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) ≤
      (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) :=
    mono4 hFm hGm (Mg * (2 * C)) (Mg * (Real.pi * L)) hFb hGb hpt
  -- Fubini: move d to the front
  have h6 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) =
      (∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) :=
    swap_d_front hGm (Mg * (Real.pi * L)) hGb
  -- pull out g d * sin d
  have h7 : (∫ d in (0:ℝ)..Real.pi, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) =
      (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pJT u θ φ a d * Real.sin θ)) := by
    apply intervalIntegral.integral_congr
    intro d _
    have a1 : (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) =
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ a in (0:ℝ)..(2 * Real.pi),
            (g d * Real.sin d) * (c2pJT u θ φ a d * Real.sin θ)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      apply intervalIntegral.integral_congr
      intro φ _
      apply intervalIntegral.integral_congr
      intro a _
      show G ((θ, φ), (d, a)) = (g d * Real.sin d) * (c2pJT u θ φ a d * Real.sin θ)
      rw [hGbeta]
      ring
    show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) =
      (g d * Real.sin d) * (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        ∫ a in (0:ℝ)..(2 * Real.pi), c2pJT u θ φ a d * Real.sin θ)
    rw [a1]
    simp only [intervalIntegral.integral_const_mul]
  -- expand c2pJT
  have h8 : (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          c2pJT u θ φ a d * Real.sin θ)) =
      (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          (∫ s in (0:ℝ)..d, c2pK0 u θ φ a s) * Real.sin θ)) := by
    apply intervalIntegral.integral_congr
    intro d hd
    have hd0 : 0 ≤ d := by
      rcases Set.mem_uIcc.mp hd with h | h
      · exact h.1
      · exact le_trans (le_of_lt Real.pi_pos) h.1
    have hdpi : d ≤ Real.pi := by
      rcases Set.mem_uIcc.mp hd with h | h
      · exact h.2
      · exact le_trans h.2 (le_of_lt Real.pi_pos)
    apply congrArg
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro a _
    show c2pJT u θ φ a d * Real.sin θ =
      (∫ s in (0:ℝ)..d, c2pK0 u θ φ a s) * Real.sin θ
    rw [c2pJT_eq u hu θ φ a d hd0 hdpi]
  have h8b : (0 : ℝ) ≤ Real.pi := hpi
  -- put the sin θ factor inside the s-integral
  have h9 : (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          (∫ s in (0:ℝ)..d, c2pK0 u θ φ a s) * Real.sin θ)) =
      (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          ∫ s in (0:ℝ)..d, c2pK0 u θ φ a s * Real.sin θ)) := by
    apply intervalIntegral.integral_congr
    intro d _
    apply congrArg
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro a _
    show (∫ s in (0:ℝ)..d, c2pK0 u θ φ a s) * Real.sin θ =
      ∫ s in (0:ℝ)..d, c2pK0 u θ φ a s * Real.sin θ
    exact (intervalIntegral.integral_mul_const (Real.sin θ) (fun s => c2pK0 u θ φ a s)).symm
  -- Fubini: move s to the front
  have h10 : (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
          ∫ s in (0:ℝ)..d, c2pK0 u θ φ a s * Real.sin θ)) =
      (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ s in (0:ℝ)..d, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ a in (0:ℝ)..(2 * Real.pi), c2pK0 u θ φ a s * Real.sin θ)) := by
    apply intervalIntegral.integral_congr
    intro d hd
    have hd0 : 0 ≤ d := by
      rcases Set.mem_uIcc.mp hd with h | h
      · exact h.1
      · exact le_trans (le_of_lt Real.pi_pos) h.1
    apply congrArg
    refine swap_s_out (H4 := (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      c2pK0 u w.1.1 w.1.2 w.2.1 w.2.2 * Real.sin w.1.1)) ?_ (L * 1) ?_ d hd0
    · have q1 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          c2pGam w.1.1 w.1.2 w.2.2 w.2.1) := by
        show Measurable ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGam w.1.1 w.1.2 w.2.1 w.2.2)
          ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((w.1.1, w.1.2), (w.2.2, w.2.1))))
        exact c2pGam_uncurry_cont.measurable.comp (by fun_prop)
      have q2 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          c2pGamD w.1.1 w.1.2 w.2.2 w.2.1) := by
        show Measurable ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2pGamD w.1.1 w.1.2 w.2.1 w.2.2)
          ∘ (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((w.1.1, w.1.2), (w.2.2, w.2.1))))
        exact c2pGamD_uncurry_cont.measurable.comp (by fun_prop)
      have q8 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => |fderiv ℝ u p.1 p.2|) :=
        ((hu.continuous_fderiv_apply one_ne_zero).abs).measurable
      have q0 : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          c2pK0 u w.1.1 w.1.2 w.2.1 w.2.2) := by
        show Measurable ((fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => |fderiv ℝ u p.1 p.2|) ∘
          (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            (c2pGam w.1.1 w.1.2 w.2.2 w.2.1, c2pGamD w.1.1 w.1.2 w.2.2 w.2.1)))
        exact q8.comp (q1.prodMk q2)
      exact q0.mul (by fun_prop : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => Real.sin w.1.1))
    · intro w
      simp only [abs_mul]
      have k1 : |c2pK0 u w.1.1 w.1.2 w.2.1 w.2.2| ≤ L := hL _ _ _ _
      have s1 : |Real.sin w.1.1| ≤ 1 := Real.abs_sin_le_one _
      calc |c2pK0 u w.1.1 w.1.2 w.2.1 w.2.2| * |Real.sin w.1.1| ≤ L * 1 :=
          mul_le_mul k1 s1 (abs_nonneg _)
            (le_trans (abs_nonneg (c2pK0 u w.1.1 w.1.2 w.2.1 0)) (hL w.1.1 w.1.2 w.2.1 0))
        _ = L * 1 := rfl
  -- identify c2pK
  have h11 : (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
        (∫ s in (0:ℝ)..d, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ a in (0:ℝ)..(2 * Real.pi), c2pK0 u θ φ a s * Real.sin θ)) =
      (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) * (∫ s in (0:ℝ)..d, c2pK u s)) := by
    apply intervalIntegral.integral_congr
    intro d _
    apply congrArg
    apply intervalIntegral.integral_congr
    intro s _
    show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        c2pK0 u θ φ a s * Real.sin θ) = c2pK u s
    exact (c2pK_eq u s).symm
  -- conclusion
  calc c2Pair (fun p => u (SphereLib.Slepian.toSphere p.1 p.2)) g
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ θ' in (0:ℝ)..Real.pi, ∫ φ' in (0:ℝ)..(2 * Real.pi),
            (c2pG g u (SphereLib.Slepian.toSphere θ φ) (SphereLib.Slepian.toSphere θ' φ')
              * Real.sin θ) * Real.sin θ') := h1
    _ = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), Real.sin θ *
          (∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
            c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a) * Real.sin d)) := by
          rw [h2, h3]
    _ = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi),
            Real.sin θ * (c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
              * Real.sin d)) := h4
    _ = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), F ((θ, φ), (d, a))) := by
          apply intervalIntegral.integral_congr
          intro θ _
          apply intervalIntegral.integral_congr
          intro φ _
          apply intervalIntegral.integral_congr
          intro d _
          apply intervalIntegral.integral_congr
          intro a _
          show Real.sin θ * (c2pG g u (SphereLib.Slepian.toSphere θ φ) (c2pGam θ φ d a)
              * Real.sin d) = F ((θ, φ), (d, a))
          exact (hFbeta θ φ d a).symm
    _ ≤ (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          ∫ d in (0:ℝ)..Real.pi, ∫ a in (0:ℝ)..(2 * Real.pi), G ((θ, φ), (d, a))) := h5
    _ = (∫ d in (0:ℝ)..Real.pi, (g d * Real.sin d) *
          (∫ s in (0:ℝ)..d, c2pK u s)) := by
          rw [h6, h7, h8, h9, h10, h11]
    _ = (∫ r in (0:ℝ)..Real.pi, g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s)) := by
          apply intervalIntegral.integral_congr
          intro r _
          show (g r * Real.sin r) * (∫ s in (0:ℝ)..r, c2pK u s)
            = g r * Real.sin r * (∫ s in (0:ℝ)..r, c2pK u s)
          ring


end SphereLib.Internal.Region.C2DomainCrossingBound.PolarPairIntegralFormula
