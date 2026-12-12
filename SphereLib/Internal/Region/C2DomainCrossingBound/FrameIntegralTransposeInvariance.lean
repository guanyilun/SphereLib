import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.C2DomainCrossingBound.Defs
open Matrix
open SphereLib.Internal.Region.C2DomainCrossingBound.Defs

/-! leaf C2CROSS2_c2f_inv of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralTransposeInvariance

-- C2CROSS2_c2f_inv: c2fI (fun R => F R.transpose) = c2fI F
lemma c2fR_apply (θ φ a : ℝ) (i j : Fin 3) :
    c2fR θ φ a i j =
      (![c2pW θ φ a, c2pW θ φ (a + Real.pi / 2), SphereLib.Slepian.toSphere θ φ] j) i := by
  rfl

lemma c2fR_transpose (θ φ a : ℝ) :
    (c2fR θ φ a).transpose = c2fR θ (Real.pi - a) (Real.pi - φ) := by
  ext i j
  simp only [Matrix.transpose_apply]
  rw [c2fR_apply, c2fR_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', c2pW, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, c2pE1, c2pE2, SphereLib.Slepian.toSphere,
      Real.cos_add, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring

lemma c2fR_per2 (θ φ a : ℝ) : c2fR θ (φ + 2 * Real.pi) a = c2fR θ φ a := by
  ext i j
  simp only [c2fR_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero', Matrix.cons_val_succ', c2pW, c2pE1, c2pE2,
      SphereLib.Slepian.toSphere, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_add_two_pi, Real.sin_add_two_pi] <;> ring

lemma c2fR_per3 (θ φ a : ℝ) : c2fR θ φ (a + 2 * Real.pi) = c2fR θ φ a := by
  ext i j
  simp only [c2fR_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero', Matrix.cons_val_succ', c2pW, c2pE1, c2pE2,
      SphereLib.Slepian.toSphere, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_add_two_pi, Real.sin_add_two_pi] <;> ring

lemma c2fR_cont (θ : ℝ) : Continuous (fun p : ℝ × ℝ => c2fR θ p.1 p.2) := by
  refine continuous_matrix ?_
  intro i j
  simp only [c2fR_apply]
  fin_cases j <;> fin_cases i <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', c2pW, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, c2pE1, c2pE2, SphereLib.Slepian.toSphere] <;> fun_prop

lemma sub_left_periodic (f : ℝ → ℝ) (hper : Function.Periodic f (2 * Real.pi)) :
    (∫ x in (0:ℝ)..(2 * Real.pi), f (Real.pi - x)) = (∫ x in (0:ℝ)..(2 * Real.pi), f x) := by
  have h1 : (∫ x in (0:ℝ)..(2 * Real.pi), f (Real.pi - x))
      = (∫ x in (Real.pi - 2 * Real.pi)..(Real.pi - 0), f x) :=
    intervalIntegral.integral_comp_sub_left f Real.pi
  have h2 : Real.pi - 0 = Real.pi - 2 * Real.pi + 2 * Real.pi := by ring
  rw [h1, h2]
  refine (hper.intervalIntegral_add_eq (Real.pi - 2 * Real.pi) 0).trans ?_
  rw [zero_add]

lemma torus_reflect (k : ℝ → ℝ → ℝ)
    (hk1 : ∀ u v : ℝ, k (u + 2 * Real.pi) v = k u v)
    (hk2 : ∀ u v : ℝ, k u (v + 2 * Real.pi) = k u v)
    (hc : Continuous (Function.uncurry k)) :
    (∫ x in (0:ℝ)..(2 * Real.pi), ∫ y in (0:ℝ)..(2 * Real.pi),
        k (Real.pi - y) (Real.pi - x))
      = (∫ x in (0:ℝ)..(2 * Real.pi), ∫ y in (0:ℝ)..(2 * Real.pi), k x y) := by
  have hint : MeasureTheory.IntegrableOn
      (Function.uncurry (fun x y : ℝ => k (Real.pi - y) (Real.pi - x)))
      (Set.uIoc (0:ℝ) (2 * Real.pi) ×ˢ Set.uIoc (0:ℝ) (2 * Real.pi)) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ => k (Real.pi - p.2) (Real.pi - p.1)) :=
      hc.comp ((continuous_const.sub continuous_snd).prodMk
        (continuous_const.sub continuous_fst))
    have hcomp : IsCompact (Set.uIcc (0:ℝ) (2 * Real.pi) ×ˢ Set.uIcc (0:ℝ) (2 * Real.pi)) :=
      IsCompact.prod isCompact_uIcc isCompact_uIcc
    have hInt : MeasureTheory.IntegrableOn
        (fun p : ℝ × ℝ => k (Real.pi - p.2) (Real.pi - p.1))
        (Set.uIcc (0:ℝ) (2 * Real.pi) ×ˢ Set.uIcc (0:ℝ) (2 * Real.pi)) :=
      hcont2.continuousOn.integrableOn_compact hcomp
    exact hInt.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hsw : (∫ x in (0:ℝ)..(2 * Real.pi), ∫ y in (0:ℝ)..(2 * Real.pi),
        k (Real.pi - y) (Real.pi - x))
      = (∫ y in (0:ℝ)..(2 * Real.pi), ∫ x in (0:ℝ)..(2 * Real.pi),
        k (Real.pi - y) (Real.pi - x)) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun x y : ℝ => k (Real.pi - y) (Real.pi - x)) hint
  rw [hsw]
  have hinner : ∀ y : ℝ, (∫ x in (0:ℝ)..(2 * Real.pi), k (Real.pi - y) (Real.pi - x))
      = (∫ w in (0:ℝ)..(2 * Real.pi), k (Real.pi - y) w) := by
    intro y
    exact sub_left_periodic (fun w => k (Real.pi - y) w) (fun w => hk2 (Real.pi - y) w)
  simp only [hinner]
  have hperG : Function.Periodic (fun s => ∫ w in (0:ℝ)..(2 * Real.pi), k s w)
      (2 * Real.pi) := by
    intro s
    show (∫ w in (0:ℝ)..(2 * Real.pi), k (s + 2 * Real.pi) w)
      = (∫ w in (0:ℝ)..(2 * Real.pi), k s w)
    simp only [hk1]
  have houter : (∫ y in (0:ℝ)..(2 * Real.pi), ∫ w in (0:ℝ)..(2 * Real.pi),
        k (Real.pi - y) w)
      = (∫ y in (0:ℝ)..(2 * Real.pi), ∫ w in (0:ℝ)..(2 * Real.pi), k y w) :=
    sub_left_periodic (fun s => ∫ w in (0:ℝ)..(2 * Real.pi), k s w) hperG
  rw [houter]

lemma core (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hF : Continuous F) (θ : ℝ) :
    (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F (c2fR θ (Real.pi - a) (Real.pi - φ)) * Real.sin θ)
      = (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F (c2fR θ φ a) * Real.sin θ) := by
  have hk1 : ∀ u v : ℝ, F (c2fR θ (u + 2 * Real.pi) v) * Real.sin θ
      = F (c2fR θ u v) * Real.sin θ := by
    intro u v
    rw [c2fR_per2]
  have hk2 : ∀ u v : ℝ, F (c2fR θ u (v + 2 * Real.pi)) * Real.sin θ
      = F (c2fR θ u v) * Real.sin θ := by
    intro u v
    rw [c2fR_per3]
  have hc : Continuous (Function.uncurry (fun u v => F (c2fR θ u v) * Real.sin θ)) :=
    (hF.comp (c2fR_cont θ)).mul continuous_const
  exact torus_reflect (fun u v => F (c2fR θ u v) * Real.sin θ) hk1 hk2 hc

lemma c2fI_eq (G : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    c2fI G = (∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      ∫ a in (0:ℝ)..(2 * Real.pi), G (c2fR θ φ a) * Real.sin θ) := rfl

theorem main (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (hF : Continuous F) :
    c2fI (fun R => F R.transpose) = c2fI F := by
  have hcore : ∀ θ : ℝ,
      (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F (c2fR θ (Real.pi - a) (Real.pi - φ)) * Real.sin θ)
      = (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
        F (c2fR θ φ a) * Real.sin θ) := fun θ => core F hF θ
  simp only [c2fI_eq]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  show (∫ φ in (0:ℝ)..(2 * Real.pi), ∫ a in (0:ℝ)..(2 * Real.pi),
      F ((c2fR θ φ a).transpose) * Real.sin θ) = _
  simp only [c2fR_transpose]
  exact hcore θ


end SphereLib.Internal.Region.C2DomainCrossingBound.FrameIntegralTransposeInvariance
