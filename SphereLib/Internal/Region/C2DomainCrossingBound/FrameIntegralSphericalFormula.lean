import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2f_assemble of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralSphericalFormula

/- C2CROSS2_c2f_assemble: the double-fibration identity from the two invariances of
   the Euler-angle integral `c2fI`.

   With F(R) = H(R e3, R e1) and G(R) = H(R e1, R e2) (columns read off the frame
   matrix `c2fR`), the two sides of the item are `c2fI F` and `c2fI G`, and
   G = F o (· Q0) for the cyclic permutation Q0 (Q0 e1 = e2, Q0 e2 = e3, Q0 e3 = e1,
   det Q0 = 1).  The chain
     c2fI G = c2fI (G o transpose) = c2fI (R |-> F (R^T Q0))
            = c2fI (R |-> K (Q0^T R)) = c2fI K = c2fI F,   K = F o transpose,
   uses only transpose invariance (hypothesis 1) and left SO(3) invariance
   (hypothesis 2) of `c2fI`. -/

def Q0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then (1:ℝ) else 0

theorem Q0_10 : Q0 1 0 = 1 := by simp [Q0]
theorem Q0_21 : Q0 2 1 = 1 := by simp [Q0]
theorem Q0_02 : Q0 0 2 = 1 := by simp [Q0]
theorem Q0_00 : Q0 0 0 = 0 := by simp [Q0]
theorem Q0_01 : Q0 0 1 = 0 := by simp [Q0]
theorem Q0_11 : Q0 1 1 = 0 := by simp [Q0]
theorem Q0_12 : Q0 1 2 = 0 := by simp [Q0]
theorem Q0_20 : Q0 2 0 = 0 := by simp [Q0]
theorem Q0_22 : Q0 2 2 = 0 := by simp [Q0]

theorem Q0_col2 (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (R * Q0) i 2 = R i 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Q0_02, Q0_12, Q0_22]
  ring

theorem Q0_col0 (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (R * Q0) i 0 = R i 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Q0_00, Q0_10, Q0_20]
  ring

theorem Q0_orth : Q0.transpose * Q0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
  all_goals norm_num [Q0]

theorem Q0_det : Q0.det = 1 := by
  simp only [Matrix.det_fin_three, Q0_00, Q0_01, Q0_02, Q0_10, Q0_11, Q0_12, Q0_20, Q0_21, Q0_22]
  norm_num

theorem Q0_mem : Q0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact Q0_orth
  · exact Q0_det

theorem Q0T_mem : Q0.transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact Q0_orth
  · rw [Matrix.det_transpose]
    exact Q0_det

/-! the three matrix functions -/

def FA (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
  fun R => H (fun i => R i 2) (fun i => R i 0)

def GB (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
  fun R => H (fun i => R i 0) (fun i => R i 1)

def FK (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
  fun R => FA H R.transpose

theorem FA_continuous (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hH : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2)) :
    Continuous (FA H) := by
  have h2 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ => fun i => R i 2) :=
    continuous_pi fun i => continuous_apply_apply i 2
  have h0 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ => fun i => R i 0) :=
    continuous_pi fun i => continuous_apply_apply i 0
  exact hH.comp (h2.prodMk h0)

theorem GB_continuous (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hH : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2)) :
    Continuous (GB H) := by
  have h0 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ => fun i => R i 0) :=
    continuous_pi fun i => continuous_apply_apply i 0
  have h1 : Continuous (fun R : Matrix (Fin 3) (Fin 3) ℝ => fun i => R i 1) :=
    continuous_pi fun i => continuous_apply_apply i 1
  exact hH.comp (h0.prodMk h1)

theorem FK_continuous (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hH : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2)) :
    Continuous (FK H) :=
  (FA_continuous H hH).comp continuous_id.matrix_transpose

/-! the frame columns of `c2fR` -/

theorem c2fR_col0 (θ φ a : ℝ) :
    (fun i : Fin 3 => (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) i 0)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ a := by
  funext i
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR, Matrix.of_apply]

theorem c2fR_col1 (θ φ a : ℝ) :
    (fun i : Fin 3 => (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) i 1)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ (a + Real.pi / 2) := by
  funext i
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR, Matrix.of_apply]

theorem c2fR_col2 (θ φ a : ℝ) :
    (fun i : Fin 3 => (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) i 2)
      = SphereLib.Slepian.toSphere θ φ := by
  funext i
  simp [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR, Matrix.of_apply]

theorem c2pW_add_half_pi (θ φ t : ℝ) :
    SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ (t + Real.pi / 2)
      = -Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
        + Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ := by
  simp only [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-! pointwise identifications of the integrands -/

theorem FA_frame (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (θ φ a : ℝ) :
    FA H (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a)
      = H (SphereLib.Slepian.toSphere θ φ)
          (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ a) := by
  simp only [FA, c2fR_col0, c2fR_col2]

theorem GB_frame (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (θ φ t : ℝ) :
    GB H (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ t)
      = H (Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
            + Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
          (-Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
            + Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ) := by
  simp only [GB, c2fR_col0]
  rw [c2fR_col1]
  rw [c2pW_add_half_pi]
  simp only [SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW]

/-! triple-integral congruence -/

theorem integral_congr3 (f g : ℝ → ℝ → ℝ → ℝ) (h : ∀ θ φ a, f θ φ a = g θ φ a) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi), f θ φ a)
      = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        g θ φ a) := by
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  refine intervalIntegral.integral_congr (fun φ _ => ?_)
  exact intervalIntegral.integral_congr (fun a _ => h θ φ a)

/-! the two sides of the item are `c2fI` of `FA` and `GB` -/

theorem lhs_is (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      H (SphereLib.Slepian.toSphere θ φ)
        (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ a) * Real.sin θ)
    = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (FA H) := by
  show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      H (SphereLib.Slepian.toSphere θ φ)
        (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ a) * Real.sin θ)
    = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      FA H (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ)
  exact integral_congr3 _ _ (fun θ φ a => by rw [FA_frame])

theorem rhs_is (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
      H (Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        (-Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        * Real.sin θ)
    = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (GB H) := by
  show (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
      H (Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        (-Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        * Real.sin θ)
    = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      GB H (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fR θ φ a) * Real.sin θ)
  exact integral_congr3 _ _ (fun θ φ t => by rw [GB_frame])

/-! `GB` is `FA` composed with right multiplication by `Q0` -/

theorem GB_eq (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    GB H = fun R => FA H (R * Q0) := by
  funext R
  simp only [GB, FA, Q0_col0, Q0_col2]

theorem FK_def (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    FK H = fun R => FA H R.transpose :=
  rfl

theorem comp_transpose_eq (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    (fun R : Matrix (Fin 3) (Fin 3) ℝ => GB H R.transpose)
      = (fun R => FA H (R.transpose * Q0)) :=
  funext fun R => congrFun (GB_eq H) R.transpose

theorem transpose_comp_eq (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) :
    (fun R : Matrix (Fin 3) (Fin 3) ℝ => FK H (Q0.transpose * R))
      = (fun R => FA H (R.transpose * Q0)) := by
  funext R
  show FA H ((Q0.transpose * R).transpose) = FA H (R.transpose * Q0)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem main :
    (∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F →
      SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (fun R => F R.transpose)
        = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI F) →
    (∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ), Continuous F →
      ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (fun R => F (Q * R))
          = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI F) →
    ∀ (H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => H p.1 p.2) →
    (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      H (SphereLib.Slepian.toSphere θ φ) (SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pW θ φ a)
        * Real.sin θ)
    = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), ∫ t in (0:ℝ)..(2 * Real.pi),
      H (Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        (-Real.sin t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE1 θ φ
          + Real.cos t • SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2pE2 θ φ)
        * Real.sin θ) := by
  intro hinv hright H hH
  rw [lhs_is, rhs_is]
  have hFA : Continuous (FA H) := FA_continuous H hH
  have hGB : Continuous (GB H) := GB_continuous H hH
  have hFK : Continuous (FK H) := FK_continuous H hH
  have step1 : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (FA H)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (FK H) := by
    rw [FK_def]
    exact (hinv (FA H) hFA).symm
  have step2 : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (FK H)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
          (fun R => FK H (Q0.transpose * R)) :=
    (hright (FK H) hFK Q0.transpose Q0T_mem).symm
  have step3 : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
        (fun R => FK H (Q0.transpose * R))
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
          (fun R => FA H (R.transpose * Q0)) := by
    rw [transpose_comp_eq]
  have step4 : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
        (fun R => FA H (R.transpose * Q0))
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
          (fun R => GB H R.transpose) := by
    rw [comp_transpose_eq]
  have step5 : SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI
        (fun R => GB H R.transpose)
      = SphereLib.Internal.Region.C2DomainCrossingBound.Defs.c2fI (GB H) :=
    hinv (GB H) hGB
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))


end SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralSphericalFormula
