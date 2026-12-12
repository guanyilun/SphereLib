import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapBlocks
import SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer

/-! leaf SPHEREOP_whole of blueprint SPHEREOP -/

namespace SphereLib.Internal.CapMoments.SphereOperatorFourierFormula

theorem sphSigmaFinExt {α : Type} {β : α → ℕ} {x y : Σ a : α, Fin (β a)}
    (h1 : x.1 = y.1) (h2 : (x.2 : ℕ) = (y.2 : ℕ)) : x = y :=
  Sigma.ext h1 ((Fin.heq_ext_iff (congrArg β h1)).mpr h2)

def sphOrd (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) : ℕ :=
  match k with
  | Sum.inl m => m.val
  | Sum.inr m => m.val + 1

def sphFwd (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    Σ k : Fin (L + 1) ⊕ Fin L, Fin (L + 1 - sphOrd L k) :=
  match a with
  | ⟨l, j⟩ =>
    if h : j.val ≤ l.val then
      ⟨Sum.inl ⟨l.val - j.val, by { have h1 : l.val < L + 1 := l.isLt
                                    have h2 : j.val < 2 * l.val + 1 := j.isLt
                                    show l.val - j.val < L + 1
                                    omega }⟩,
        ⟨j.val, by { have h1 : l.val < L + 1 := l.isLt
                     have h2 : j.val < 2 * l.val + 1 := j.isLt
                     show j.val < L + 1 - (l.val - j.val)
                     omega }⟩⟩
    else
      ⟨Sum.inr ⟨j.val - l.val - 1, by { have h1 : l.val < L + 1 := l.isLt
                                        have h2 : j.val < 2 * l.val + 1 := j.isLt
                                        show j.val - l.val - 1 < L
                                        omega }⟩,
        ⟨2 * l.val - j.val, by { have h1 : l.val < L + 1 := l.isLt
                                 have h2 : j.val < 2 * l.val + 1 := j.isLt
                                 show 2 * l.val - j.val < L + 1 - (j.val - l.val - 1 + 1)
                                 omega }⟩⟩

def sphBwd (L : ℕ) (b : Σ k : Fin (L + 1) ⊕ Fin L, Fin (L + 1 - sphOrd L k)) :
    Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1) :=
  match b with
  | ⟨Sum.inl m, i⟩ =>
    ⟨⟨m.val + i.val, by { have hi : i.val < L + 1 - m.val := i.isLt
                          show m.val + i.val < L + 1
                          omega }⟩,
      ⟨i.val, by { have hi : i.val < L + 1 - m.val := i.isLt
                   show i.val < 2 * (m.val + i.val) + 1
                   omega }⟩⟩
  | ⟨Sum.inr m, i⟩ =>
    ⟨⟨m.val + 1 + i.val, by { have hi : i.val < L + 1 - (m.val + 1) := i.isLt
                              show m.val + 1 + i.val < L + 1
                              omega }⟩,
      ⟨i.val + 2 * (m.val + 1), by { have hi : i.val < L + 1 - (m.val + 1) := i.isLt
                                     show i.val + 2 * (m.val + 1) < 2 * (m.val + 1 + i.val) + 1
                                     omega }⟩⟩

theorem sphBwd_fwd (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    sphBwd L (sphFwd L a) = a := by
  rcases a with ⟨⟨lv, lh⟩, ⟨jv, jh⟩⟩
  have hclean : jv < 2 * lv + 1 := jh
  simp only [sphFwd]
  split_ifs with h
  · simp only [sphBwd]
    refine sphSigmaFinExt ?_ ?_
    · refine Fin.val_injective ?_
      show lv - jv + jv = lv
      omega
    · show jv = jv
      rfl
  · simp only [sphBwd]
    refine sphSigmaFinExt ?_ ?_
    · refine Fin.val_injective ?_
      show (jv - lv - 1) + 1 + (2 * lv - jv) = lv
      omega
    · show (2 * lv - jv) + 2 * (jv - lv - 1 + 1) = jv
      omega

theorem sphFwd_bwd (L : ℕ) (b : Σ k : Fin (L + 1) ⊕ Fin L, Fin (L + 1 - sphOrd L k)) :
    sphFwd L (sphBwd L b) = b := by
  rcases b with ⟨k, i⟩
  rcases k with ⟨mv, mh⟩ | ⟨mv, mh⟩
  · rcases i with ⟨iv, ih⟩
    have hi : iv < L + 1 - mv := ih
    simp only [sphBwd]
    simp only [sphFwd]
    split_ifs with hc
    · refine sphSigmaFinExt ?_ ?_
      · refine congrArg Sum.inl ?_
        refine Fin.val_injective ?_
        show mv + iv - iv = mv
        omega
      · show iv = iv
        rfl
    · exact absurd (Nat.le_add_left iv mv) hc
  · rcases i with ⟨iv, ih⟩
    have hi : iv < L + 1 - (mv + 1) := ih
    simp only [sphBwd]
    simp only [sphFwd]
    split_ifs with hc
    · have hclean : iv + 2 * (mv + 1) ≤ mv + 1 + iv := hc
      exact absurd hclean (by omega)
    · refine sphSigmaFinExt ?_ ?_
      · refine congrArg Sum.inr ?_
        refine Fin.val_injective ?_
        show iv + 2 * (mv + 1) - (mv + 1 + iv) - 1 = mv
        omega
      · show 2 * (mv + 1 + iv) - (iv + 2 * (mv + 1)) = iv
        omega

def sphE (L : ℕ) :
    (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ≃
      (Σ k : Fin (L + 1) ⊕ Fin L, Fin (L + 1 - sphOrd L k)) :=
  { toFun := sphFwd L
    invFun := sphBwd L
    left_inv := fun a => sphBwd_fwd L a
    right_inv := fun b => sphFwd_bwd L b }

noncomputable def sphY (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ φ : ℝ) : ℂ :=
  let l : ℕ := a.1
  let m : ℤ := (a.2 : ℤ) - (l : ℤ)
  (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)

noncomputable def sphG (L : ℕ) (R : ℝ) :
    Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
  fun a b => ∫ θ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)

def sphM (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) : ℤ :=
  (a.2 : ℤ) - (a.1 : ℤ)

noncomputable def sphP (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (x : ℝ) : ℝ :=
  SphereLib.Slepian.assocLegendreN a.1.val (sphM L a).natAbs x

theorem sph_fourier (k : ℤ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hc : Complex.I * (k : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · exact Complex.I_ne_zero
      · exact_mod_cast hk
    rw [integral_exp_mul_complex hc]
    have he : Complex.exp ((Complex.I * (k : ℂ)) * (2 * Real.pi : ℂ)) = 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I k
    have harg : Complex.I * (k : ℂ) * ↑(2 * Real.pi) =
        (Complex.I * (k : ℂ)) * (2 * Real.pi : ℂ) := by
      push_cast
      ring
    rw [harg]
    rw [he]
    simp [hk]

theorem sph_cos_subst (f : ℝ → ℝ) (R : ℝ) (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..R, f (Real.cos θ) * Real.sin θ) = ∫ x in Real.cos R..1, f x := by
  have hcos : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt Real.cos (-Real.sin x) x := fun x _ =>
    Real.hasDerivAt_cos x
  have hsin : ContinuousOn (fun x : ℝ => -Real.sin x) (Set.uIcc (0 : ℝ) R) :=
    (continuous_neg.comp Real.continuous_sin).continuousOn
  have h := intervalIntegral.integral_comp_mul_deriv (f := Real.cos)
    (f' := fun x => -Real.sin x) (g := f) (a := 0) (b := R) hcos hsin hf
  simp only [Function.comp_apply] at h
  have h1 : (∫ x in (0 : ℝ)..R, f (Real.cos x) * (-Real.sin x)) =
      -(∫ x in (0 : ℝ)..R, f (Real.cos x) * Real.sin x) := by
    have key : (fun x : ℝ => f (Real.cos x) * (-Real.sin x)) =
        (fun x : ℝ => -(f (Real.cos x) * Real.sin x)) := by
      funext x
      ring
    rw [key, intervalIntegral.integral_neg]
  have h2 : (∫ x in Real.cos 0..Real.cos R, f x) = -(∫ x in Real.cos R..1, f x) := by
    rw [Real.cos_zero]
    exact intervalIntegral.integral_symm (Real.cos R) 1
  rw [h1, h2] at h
  exact neg_inj.mp h

theorem sph_prod_core (P Q s : ℝ) (ma mb : ℤ) (φ : ℝ) :
    (((P : ℂ) * Complex.exp (Complex.I * (ma : ℂ) * (φ : ℂ)) /
        (Real.sqrt (2 * Real.pi) : ℂ)) *
      star ((Q : ℂ) * Complex.exp (Complex.I * (mb : ℂ) * (φ : ℂ)) /
        (Real.sqrt (2 * Real.pi) : ℂ))) * (s : ℂ) =
    ((P * Q * s : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ma - mb : ℤ) : ℂ) * (φ : ℂ)) / (2 * Real.pi : ℂ) := by
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt Real.two_pi_pos)]
    push_cast
    rfl
  have hc : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast hpos.ne'
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt Real.two_pi_pos)
  have harg1 : starRingEnd ℂ (Complex.I * (mb : ℂ) * (φ : ℂ)) =
      Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ) := by
    simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hconj : star ((Q : ℂ) * Complex.exp (Complex.I * (mb : ℂ) * (φ : ℂ)) /
      (Real.sqrt (2 * Real.pi) : ℂ)) =
        (Q : ℂ) * Complex.exp (Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ)) /
          (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [star_div₀, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.exp_conj, harg1]
    rw [mul_comm (Complex.exp (Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ))) (Q : ℂ)]
  have harg2 : Complex.I * (ma : ℂ) * (φ : ℂ) + Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ) =
      Complex.I * ((ma - mb : ℤ) : ℂ) * (φ : ℂ) := by
    push_cast
    ring
  have hexp : Complex.exp (Complex.I * (ma : ℂ) * (φ : ℂ)) *
      Complex.exp (Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((ma - mb : ℤ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add, harg2]
  rw [hconj]
  have hrearr : (((P : ℂ) * Complex.exp (Complex.I * (ma : ℂ) * (φ : ℂ)) /
        (Real.sqrt (2 * Real.pi) : ℂ)) *
      ((Q : ℂ) * Complex.exp (Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ)) /
        (Real.sqrt (2 * Real.pi) : ℂ))) * (s : ℂ) =
      ((P * Q * s : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ma : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * ((-mb : ℤ) : ℂ) * (φ : ℂ))) / (2 * Real.pi : ℂ) := by
    field_simp
    rw [pow_two, hsq]
    push_cast
    ring
  rw [hrearr, hexp]

theorem sph_inner (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)) =
      if sphM L a = sphM L b then
        (((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ))
      else 0 := by
  have key : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sphM L a - sphM L b : ℤ) : ℂ) * (φ : ℂ)) /
          (2 * Real.pi : ℂ) := by
    apply intervalIntegral.integral_congr
    intro φ _
    exact sph_prod_core (sphP L a (Real.cos θ)) (sphP L b (Real.cos θ)) (Real.sin θ)
      (sphM L a) (sphM L b) φ
  rw [key]
  have hmul : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((sphM L a - sphM L b : ℤ) : ℂ) * (φ : ℂ)) /
        (2 * Real.pi : ℂ)) =
      ((((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) /
        (2 * Real.pi : ℂ)) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((sphM L a - sphM L b : ℤ) : ℂ) * (φ : ℂ))) := by
    have hform : (fun φ : ℝ =>
        (((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sphM L a - sphM L b : ℤ) : ℂ) * (φ : ℂ)) /
          (2 * Real.pi : ℂ)) =
        (fun φ : ℝ =>
          ((((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) /
            (2 * Real.pi : ℂ)) *
            Complex.exp (Complex.I * ((sphM L a - sphM L b : ℤ) : ℂ) * (φ : ℂ))) := by
      funext φ
      ring
    rw [hform, intervalIntegral.integral_const_mul]
  rw [hmul, sph_fourier]
  by_cases h : sphM L a = sphM L b
  · rw [if_pos h]
    have hk : sphM L a - sphM L b = 0 := by omega
    rw [hk]
    simp only [if_pos rfl]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt Real.two_pi_pos)
    exact div_mul_cancel₀ _ hpi
  · rw [if_neg h]
    have hk : sphM L a - sphM L b ≠ 0 := by omega
    simp only [if_neg hk]
    ring

theorem sph_m_bound (L : ℕ) (a : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    (sphM L a).natAbs ≤ a.1.val := by
  simp only [sphM]
  have h1 : a.2.val < 2 * a.1.val + 1 := a.2.isLt
  have h2 : a.1.val < L + 1 := a.1.isLt
  omega

theorem sph_inj (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
    (h1 : a.1.val = b.1.val) (h2 : sphM L a = sphM L b) : a = b := by
  rcases a with ⟨la, ja⟩
  rcases b with ⟨lb, jb⟩
  have h1' : (la : ℕ) = lb := h1
  have hla : la = lb := (Fin.val_eq_val la lb).mp h1'
  subst hla
  simp only [sphM] at h2
  have hj : (ja : ℤ) = (jb : ℤ) := by omega
  have hj' : ja = jb := by
    apply Fin.val_injective
    exact_mod_cast hj
  subst hj'
  rfl

theorem sph_entry (L : ℕ) (R : ℝ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) :
    sphG L R a b =
      if sphM L a = sphM L b then
        ((∫ x in Real.cos R..1, sphP L a x * sphP L b x : ℝ) : ℂ)
      else 0 := by
  simp only [sphG]
  by_cases h : sphM L a = sphM L b
  · rw [if_pos h]
    have h2 : (∫ θ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)) =
        ∫ θ in (0 : ℝ)..R,
          (((sphP L a (Real.cos θ) * sphP L b (Real.cos θ) * Real.sin θ : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      beta_reduce
      rw [sph_inner L a b θ, if_pos h]
    rw [h2, intervalIntegral.integral_ofReal]
    congr 1
    exact sph_cos_subst (fun x => sphP L a x * sphP L b x) R
      ((SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.h0_assoc_continuous _ _).mul
        (SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.h0_assoc_continuous _ _))
  · rw [if_neg h]
    have h2 : (∫ θ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)) = 0 := by
      have h3 : (∫ θ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          sphY L a θ φ * star (sphY L b θ φ) * (Real.sin θ : ℂ)) =
          ∫ θ in (0 : ℝ)..R, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        beta_reduce
        rw [sph_inner L a b θ, if_neg h]
      rw [h3]
      exact intervalIntegral.integral_zero
    rw [h2]

theorem sph_integral_pi (L : ℕ) (a b : Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1))
    (h : sphM L a = sphM L b) :
    (∫ x in Real.cos Real.pi..1, sphP L a x * sphP L b x) = if a.1.val = b.1.val then 1 else 0 := by
  rw [Real.cos_pi]
  have hb : (sphM L b).natAbs = (sphM L a).natAbs := by rw [h]
  have key : (fun x : ℝ => sphP L a x * sphP L b x) =
      (fun x : ℝ => SphereLib.Slepian.assocLegendreN a.1.val (sphM L a).natAbs x *
        SphereLib.Slepian.assocLegendreN b.1.val (sphM L a).natAbs x) := by
    funext x
    simp only [sphP]
    rw [hb]
  rw [key]
  have ha : (sphM L a).natAbs ≤ a.1.val := sph_m_bound L a
  have hbb : (sphM L a).natAbs ≤ b.1.val := by
    rw [← hb]
    exact sph_m_bound L b
  exact SphereLib.Internal.Foundations.LegendreOrthogonalityTransfer.h0_assoc_full a.1.val b.1.val (sphM L a).natAbs ha hbb

theorem sph_one (L : ℕ) : sphG L Real.pi = 1 := by
  ext a b
  rw [sph_entry L Real.pi a b, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl]
    have h := sph_integral_pi L a a rfl
    rw [h]
    simp
  · rw [if_neg hab]
    by_cases hm : sphM L a = sphM L b
    · rw [if_pos hm]
      have h := sph_integral_pi L a b hm
      have hne : a.1.val ≠ b.1.val := by
        intro he
        exact hab (sph_inj L a b he hm)
      rw [if_neg hne] at h
      rw [h]
      simp
    · rw [if_neg hm]

def sphBlkIdx (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) : ℕ :=
  match k with
  | Sum.inl m => 2 * m.val
  | Sum.inr m => 2 * m.val + 1

theorem sphBlkIdx_inj (L : ℕ) : Function.Injective (sphBlkIdx L) := by
  intro x y h
  rcases x with ⟨mv, mh⟩ | ⟨mv, mh⟩ <;> rcases y with ⟨nv, nh⟩ | ⟨nv, nh⟩
  · simp only [sphBlkIdx] at h
    have h1 : ((⟨mv, mh⟩ : Fin (L + 1)) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin (L + 1)) : ℕ) = nv := rfl
    exact congrArg Sum.inl ((Fin.val_eq_val _ _).mp (by omega))
  · exfalso
    simp only [sphBlkIdx] at h
    omega
  · exfalso
    simp only [sphBlkIdx] at h
    omega
  · simp only [sphBlkIdx] at h
    have h1 : ((⟨mv, mh⟩ : Fin L) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin L) : ℕ) = nv := rfl
    exact congrArg Sum.inr ((Fin.val_eq_val _ _).mp (by omega))

def sphFibEquiv (L : ℕ) (γ : Fin (L + 1) ⊕ Fin L → Type) (k : Fin (L + 1) ⊕ Fin L) :
    {x : Σ i : Fin (L + 1) ⊕ Fin L, γ i // sphBlkIdx L x.1 = sphBlkIdx L k} ≃ γ k where
  toFun := fun x => (sphBlkIdx_inj L x.2) ▸ x.1.2
  invFun := fun i => ⟨⟨k, i⟩, rfl⟩
  left_inv := fun x => by
    rcases x with ⟨⟨ki, xi⟩, hx⟩
    have h : ki = k := sphBlkIdx_inj L hx
    subst h
    rfl
  right_inv := fun i => rfl

theorem sph_toSquareBlock_det {S : Type} [CommRing S] (L : ℕ) (γ : Fin (L + 1) ⊕ Fin L → Type)
    [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)]
    (M : ∀ k, Matrix (γ k) (γ k) S) (k : Fin (L + 1) ⊕ Fin L) :
    (Matrix.toSquareBlock (Matrix.blockDiagonal' M)
      (fun x : Σ i : Fin (L + 1) ⊕ Fin L, γ i => sphBlkIdx L x.1) (sphBlkIdx L k)).det =
      (M k).det := by
  classical
  have h := Matrix.det_submatrix_equiv_self ((sphFibEquiv L γ k).symm)
    (Matrix.toSquareBlock (Matrix.blockDiagonal' M)
      (fun x : Σ i : Fin (L + 1) ⊕ Fin L, γ i => sphBlkIdx L x.1) (sphBlkIdx L k))
  rw [← h]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply]
  show (Matrix.blockDiagonal' M)
      (((sphFibEquiv L γ k).symm) i : Σ i : Fin (L + 1) ⊕ Fin L, γ i)
      (((sphFibEquiv L γ k).symm) j : Σ i : Fin (L + 1) ⊕ Fin L, γ i) = M k i j
  have hi : (((sphFibEquiv L γ k).symm) i : Σ i : Fin (L + 1) ⊕ Fin L, γ i) = ⟨k, i⟩ := rfl
  have hj : (((sphFibEquiv L γ k).symm) j : Σ i : Fin (L + 1) ⊕ Fin L, γ i) = ⟨k, j⟩ := rfl
  rw [hi, hj]
  exact Matrix.blockDiagonal'_apply_eq M k i j

theorem sph_det_blockDiagonal' {S : Type} [CommRing S] (L : ℕ) (γ : Fin (L + 1) ⊕ Fin L → Type)
    [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)]
    (M : ∀ k, Matrix (γ k) (γ k) S) (hne : ∀ k, Nonempty (γ k)) :
    (Matrix.blockDiagonal' M).det = ∏ k, (M k).det := by
  classical
  have htri : Matrix.BlockTriangular (Matrix.blockDiagonal' M)
      (fun x : Σ i : Fin (L + 1) ⊕ Fin L, γ i => sphBlkIdx L x.1) := by
    rintro ⟨ki, xi⟩ ⟨kj, xj⟩ hij
    apply Matrix.blockDiagonal'_apply_ne M xi xj
    intro hk
    have hlt : sphBlkIdx L kj < sphBlkIdx L ki := hij
    rw [hk] at hlt
    exact absurd hlt (lt_irrefl _)
  rw [htri.det]
  have himg : Finset.univ.image (fun x : Σ i : Fin (L + 1) ⊕ Fin L, γ i => sphBlkIdx L x.1) =
      Finset.univ.image (sphBlkIdx L) := by
    apply Finset.Subset.antisymm
    · intro a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨x, hx⟩ := ha
      exact ⟨x.1, hx⟩
    · intro a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨k, hk⟩ := ha
      obtain ⟨xi⟩ := hne k
      exact ⟨⟨k, xi⟩, hk⟩
  rw [himg]
  have hinj : Set.InjOn (sphBlkIdx L) (Finset.univ : Finset (Fin (L + 1) ⊕ Fin L)) :=
    fun x _ y _ hxy => sphBlkIdx_inj L hxy
  rw [Finset.prod_image hinj]
  refine Finset.prod_congr rfl ?_
  intro k _
  exact sph_toSquareBlock_det L γ M k

def sphSign (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) : ℤ :=
  match k with
  | Sum.inl m => -(m : ℤ)
  | Sum.inr m => ((m : ℤ) + 1)

theorem sphOrd_le (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) : sphOrd L k ≤ L := by
  rcases k with ⟨m, mh⟩ | ⟨m, mh⟩
  · simp only [sphOrd]
    omega
  · simp only [sphOrd]
    omega

theorem sphBwd_ord (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) (i : Fin (L + 1 - sphOrd L k)) :
    (sphBwd L ⟨k, i⟩).1.val = sphOrd L k + i.val := by
  rcases k with ⟨m, mh⟩ | ⟨m, mh⟩
  · simp only [sphBwd, sphOrd]
  · simp only [sphBwd, sphOrd]

theorem sphBwd_sign (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) (i : Fin (L + 1 - sphOrd L k)) :
    sphM L (sphBwd L ⟨k, i⟩) = sphSign L k := by
  rcases k with ⟨m, mh⟩ | ⟨m, mh⟩
  · simp only [sphBwd, sphM, sphOrd, sphSign]
    push_cast
    ring
  · simp only [sphBwd, sphM, sphOrd, sphSign]
    push_cast
    ring

theorem sphBwd_natAbs (L : ℕ) (k : Fin (L + 1) ⊕ Fin L) (i : Fin (L + 1 - sphOrd L k)) :
    (sphM L (sphBwd L ⟨k, i⟩)).natAbs = sphOrd L k := by
  rw [sphBwd_sign]
  rcases k with ⟨m, mh⟩ | ⟨m, mh⟩
  · simp only [sphSign, sphOrd]
    have h1 : ((⟨m, mh⟩ : Fin (L + 1)) : ℕ) = m := rfl
    omega
  · simp only [sphSign, sphOrd]
    have h1 : ((⟨m, mh⟩ : Fin L) : ℕ) = m := rfl
    omega

theorem sphSign_inj (L : ℕ) : Function.Injective (sphSign L) := by
  intro x y h
  rcases x with ⟨mv, mh⟩ | ⟨mv, mh⟩ <;> rcases y with ⟨nv, nh⟩ | ⟨nv, nh⟩
  · simp only [sphSign] at h
    have h1 : ((⟨mv, mh⟩ : Fin (L + 1)) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin (L + 1)) : ℕ) = nv := rfl
    exact congrArg Sum.inl ((Fin.val_eq_val _ _).mp (by omega))
  · exfalso
    simp only [sphSign] at h
    have h1 : ((⟨mv, mh⟩ : Fin (L + 1)) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin L) : ℕ) = nv := rfl
    omega
  · exfalso
    simp only [sphSign] at h
    have h1 : ((⟨mv, mh⟩ : Fin L) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin (L + 1)) : ℕ) = nv := rfl
    omega
  · simp only [sphSign] at h
    have h1 : ((⟨mv, mh⟩ : Fin L) : ℕ) = mv := rfl
    have h2 : ((⟨nv, nh⟩ : Fin L) : ℕ) = nv := rfl
    exact congrArg Sum.inr ((Fin.val_eq_val _ _).mp (by omega))

theorem sph_block_entry_eq (L : ℕ) (R : ℝ) (k : Fin (L + 1) ⊕ Fin L)
    (i j : Fin (L + 1 - sphOrd L k)) :
    sphG L R (sphBwd L ⟨k, i⟩) (sphBwd L ⟨k, j⟩) =
      (SphereLib.Slepian.capBlock R L (sphOrd L k) i j : ℂ) := by
  rw [sph_entry]
  have h1 : sphM L (sphBwd L ⟨k, i⟩) = sphM L (sphBwd L ⟨k, j⟩) := by
    rw [sphBwd_sign, sphBwd_sign]
  rw [if_pos h1]
  have h2 : (fun x : ℝ => sphP L (sphBwd L ⟨k, i⟩) x * sphP L (sphBwd L ⟨k, j⟩) x) =
      (fun x : ℝ => SphereLib.Slepian.assocLegendreN (sphOrd L k + i.val) (sphOrd L k) x *
        SphereLib.Slepian.assocLegendreN (sphOrd L k + j.val) (sphOrd L k) x) := by
    funext x
    simp only [sphP]
    rw [sphBwd_ord, sphBwd_natAbs, sphBwd_ord, sphBwd_natAbs]
  rw [h2]
  simp only [SphereLib.Slepian.capBlock]

theorem sph_block_entry_ne (L : ℕ) (R : ℝ) (k k' : Fin (L + 1) ⊕ Fin L)
    (i : Fin (L + 1 - sphOrd L k)) (j : Fin (L + 1 - sphOrd L k')) (h : k ≠ k') :
    sphG L R (sphBwd L ⟨k, i⟩) (sphBwd L ⟨k', j⟩) = 0 := by
  rw [sph_entry]
  have hne : sphM L (sphBwd L ⟨k, i⟩) ≠ sphM L (sphBwd L ⟨k', j⟩) := by
    rw [sphBwd_sign, sphBwd_sign]
    intro he
    exact h (sphSign_inj L he)
  rw [if_neg hne]

theorem sphG_eq_block (L : ℕ) (R : ℝ) (k k' : Fin (L + 1) ⊕ Fin L)
    (i : Fin (L + 1 - sphOrd L k)) (j : Fin (L + 1 - sphOrd L k')) :
    sphG L R (sphBwd L ⟨k, i⟩) (sphBwd L ⟨k', j⟩) =
      (Matrix.blockDiagonal'
        (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q)))
        ⟨k, i⟩ ⟨k', j⟩ := by
  by_cases hk : k = k'
  · subst hk
    rw [Matrix.blockDiagonal'_apply_eq]
    exact sph_block_entry_eq L R k i j
  · rw [Matrix.blockDiagonal'_apply_ne
      (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q)) i j hk]
    exact sph_block_entry_ne L R k k' i j hk

theorem sph_block_form (L : ℕ) (R : ℝ) :
    sphG L R =
      (Matrix.blockDiagonal'
        (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q))).submatrix
        (sphE L) (sphE L) := by
  ext a b
  simp only [Matrix.submatrix_apply]
  have ha : sphBwd L (sphE L a) = a := by
    have h1 : sphBwd L (sphE L a) = (sphE L).symm (sphE L a) := rfl
    rw [h1]
    exact Equiv.symm_apply_apply (sphE L) a
  have hb : sphBwd L (sphE L b) = b := by
    have h1 : sphBwd L (sphE L b) = (sphE L).symm (sphE L b) := rfl
    rw [h1]
    exact Equiv.symm_apply_apply (sphE L) b
  have hgl : sphG L R a b = sphG L R (sphBwd L (sphE L a)) (sphBwd L (sphE L b)) := by
    rw [ha, hb]
  have hgr : (Matrix.blockDiagonal'
      (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q)))
      (sphE L a) (sphE L b) =
      (Matrix.blockDiagonal'
        (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q)))
        ⟨(sphE L a).1, (sphE L a).2⟩ ⟨(sphE L b).1, (sphE L b).2⟩ := by
    simp only [Sigma.eta]
  rw [hgl, hgr]
  exact sphG_eq_block L R (sphE L a).1 (sphE L b).1 (sphE L a).2 (sphE L b).2

theorem sph_charmatrix_submatrix {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℂ) (e : m ≃ n) :
    Matrix.charmatrix (A.submatrix e e) = (Matrix.charmatrix A).submatrix e e := by
  refine Matrix.ext_iff.mp (fun i j => ?_)
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.charmatrix_apply_eq, Matrix.submatrix_apply]
  · have hne : e i ≠ e j := fun h => hij (e.injective h)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hne,
      Matrix.submatrix_apply]

theorem sph_charmatrix_block (L : ℕ) (B : ∀ k : Fin (L + 1) ⊕ Fin L,
    Matrix (Fin (L + 1 - sphOrd L k)) (Fin (L + 1 - sphOrd L k)) ℂ) :
    Matrix.charmatrix (Matrix.blockDiagonal' B) =
      Matrix.blockDiagonal' (fun k => Matrix.charmatrix (B k)) := by
  have hmap : ((Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix (Matrix.blockDiagonal' B)) =
      Matrix.blockDiagonal' (fun k => (Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix (B k)) := by
    simpa only [RingHom.mapMatrix_apply] using
      Matrix.blockDiagonal'_map B (Polynomial.C : ℂ →+* Polynomial ℂ) (map_zero _)
  have hscalar : Matrix.scalar _ (Polynomial.X : Polynomial ℂ) =
      Matrix.blockDiagonal' (fun k : Fin (L + 1) ⊕ Fin L =>
        Matrix.scalar (Fin (L + 1 - sphOrd L k)) (Polynomial.X : Polynomial ℂ)) :=
    (Matrix.blockDiagonal'_diagonal (fun k (_ : Fin (L + 1 - sphOrd L k)) => (Polynomial.X : Polynomial ℂ))).symm
  simp only [Matrix.charmatrix, hmap, hscalar]
  rw [← Matrix.blockDiagonal'_sub]
  rfl

theorem sph_charpoly (L : ℕ) (R : ℝ) :
    (sphG L R).charpoly =
      ∏ k : Fin (L + 1) ⊕ Fin L,
        (SphereLib.Slepian.capBlock R L (sphOrd L k)).charpoly := by
  rw [sph_block_form]
  have hne : ∀ k : Fin (L + 1) ⊕ Fin L, Nonempty (Fin (L + 1 - sphOrd L k)) := by
    intro k
    exact ⟨⟨0, by have := sphOrd_le L k; omega⟩⟩
  have hcm1 := sph_charmatrix_submatrix
    (Matrix.blockDiagonal' (fun q : Fin (L + 1) ⊕ Fin L =>
      SphereLib.Slepian.capBlock R L (sphOrd L q))) (sphE L)
  have hcm2 := sph_charmatrix_block L
    (fun q : Fin (L + 1) ⊕ Fin L => SphereLib.Slepian.capBlock R L (sphOrd L q))
  have hdet := sph_det_blockDiagonal' L (fun q : Fin (L + 1) ⊕ Fin L => Fin (L + 1 - sphOrd L q))
    (fun q : Fin (L + 1) ⊕ Fin L =>
      Matrix.charmatrix (SphereLib.Slepian.capBlock R L (sphOrd L q))) hne
  simp only [Matrix.charpoly, hcm1, Matrix.det_submatrix_equiv_self, hcm2, hdet]

theorem sph_isHermitian (L : ℕ) (R : ℝ) : (sphG L R).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply]
  rw [sph_entry L R a b, sph_entry L R b a]
  by_cases h : sphM L a = sphM L b
  · rw [if_pos h, if_pos h.symm]
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · have h' : sphM L b ≠ sphM L a := fun he => h he.symm
    rw [if_neg h, if_neg h']
    simp

theorem sph_card_filter_eigenvalues {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (hA.eigenvalues i))).card =
      Multiset.card ((A.charpoly.roots.map RCLike.re).filter p) := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.filter_map,
    Multiset.card_map]
  simp only [Function.comp_apply, RCLike.ofReal_re]
  rfl

theorem sph_multiset_card_filter_sum (S : Multiset (Multiset ℂ)) (p : ℝ → Prop)
    [DecidablePred p] :
    Multiset.card (Multiset.filter p (Multiset.map RCLike.re (Multiset.sum S))) =
      Multiset.sum
        (S.map (fun m => Multiset.card (Multiset.filter p (Multiset.map RCLike.re m)))) := by
  induction S using Multiset.induction with
  | empty => simp
  | cons m S ih =>
    simp only [Multiset.sum_cons, Multiset.map_add, Multiset.map_cons, Multiset.filter_add,
      Multiset.card_add, ih]

theorem sph_sum_Icc1 (L : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.Icc 1 L, f m) = ∑ m ∈ Finset.range L, f (m + 1) := by
  refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range]
    simp only [Finset.mem_Icc] at ha
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro a ha
    congr 1
    simp only [Finset.mem_Icc] at ha
    omega

theorem sph_sum_fin_succ (L : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin L, f (i.val + 1)) = ∑ m ∈ Finset.Icc 1 L, f m := by
  exact (Fin.sum_univ_eq_sum_range (fun m : ℕ => f (m + 1)) L).trans (sph_sum_Icc1 L f).symm

theorem sph_plunge_sum (Θ ε : ℝ) (L : ℕ) :
    (∑ k : Fin (L + 1) ⊕ Fin L, SphereLib.Slepian.blockPlunge Θ L (sphOrd L k) ε) =
      SphereLib.Slepian.plungeCount Θ L ε := by
  simp only [SphereLib.Slepian.plungeCount]
  have hsplit : (∑ k : Fin (L + 1) ⊕ Fin L, SphereLib.Slepian.blockPlunge Θ L (sphOrd L k) ε) =
      (∑ m : Fin (L + 1), SphereLib.Slepian.blockPlunge Θ L m ε) +
        (∑ m : Fin L, SphereLib.Slepian.blockPlunge Θ L (m.val + 1) ε) := by
    rw [Fintype.sum_sum_type]
    congr 1
  rw [hsplit]
  have h1 : (∑ m : Fin (L + 1), SphereLib.Slepian.blockPlunge Θ L m ε) =
      SphereLib.Slepian.blockPlunge Θ L 0 ε +
        ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockPlunge Θ L m ε := by
    rw [Fin.sum_univ_succ]
    congr 1
    exact sph_sum_fin_succ L (fun m => SphereLib.Slepian.blockPlunge Θ L m ε)
  have h2 : (∑ m : Fin L, SphereLib.Slepian.blockPlunge Θ L (m.val + 1) ε) =
      ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockPlunge Θ L m ε :=
    sph_sum_fin_succ L (fun m => SphereLib.Slepian.blockPlunge Θ L m ε)
  rw [h1, h2]
  omega

theorem sph_count (Θ ε : ℝ) (L : ℕ) (h : (sphG L Θ).IsHermitian) :
    (Finset.univ.filter (fun i => ε < h.eigenvalues i ∧ h.eigenvalues i < 1 - ε)).card =
      SphereLib.Slepian.plungeCount Θ L ε := by
  rw [sph_card_filter_eigenvalues (sphG L Θ) h (fun t : ℝ => ε < t ∧ t < 1 - ε)]
  rw [sph_charpoly L Θ]
  have hmonic : ∀ k : Fin (L + 1) ⊕ Fin L,
      ((SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly).Monic := by
    intro k
    exact Matrix.charpoly_monic _
  have hprod : (∏ k : Fin (L + 1) ⊕ Fin L,
      (SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => (hmonic k).ne_zero)
  rw [Polynomial.roots_prod _ _ hprod]
  show Multiset.card (Multiset.filter (fun t : ℝ => ε < t ∧ t < 1 - ε) (Multiset.map RCLike.re
      (Multiset.sum (Finset.univ.val.map
        (fun k => (SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly.roots))))) = _
  rw [sph_multiset_card_filter_sum]
  have hmap : ((Finset.univ.val.map
        (fun k => (SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly.roots)).map
        (fun m => Multiset.card (Multiset.filter (fun t : ℝ => ε < t ∧ t < 1 - ε)
          (Multiset.map RCLike.re m)))) =
      Finset.univ.val.map
        (fun k => Multiset.card (Multiset.filter (fun t : ℝ => ε < t ∧ t < 1 - ε)
          (Multiset.map RCLike.re
            ((SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly.roots)))) := by
    rw [Multiset.map_map]
    congr 1
  rw [hmap]
  have hterm : (fun k : Fin (L + 1) ⊕ Fin L =>
      Multiset.card (Multiset.filter (fun t : ℝ => ε < t ∧ t < 1 - ε)
        (Multiset.map RCLike.re ((SphereLib.Slepian.capBlock Θ L (sphOrd L k)).charpoly.roots)))) =
      (fun k => SphereLib.Slepian.blockPlunge Θ L (sphOrd L k) ε) := by
    funext k
    have hk := sph_card_filter_eigenvalues (SphereLib.Slepian.capBlock Θ L (sphOrd L k))
      (SphereLib.Slepian.capBlock_isHermitian Θ L (sphOrd L k)) (fun t : ℝ => ε < t ∧ t < 1 - ε)
    simp only [SphereLib.Slepian.blockPlunge]
    exact hk.symm
  rw [hterm]
  show (∑ k : Fin (L + 1) ⊕ Fin L, SphereLib.Slepian.blockPlunge Θ L (sphOrd L k) ε) = _
  exact sph_plunge_sum Θ ε L

theorem main : ∀ (Θ ε : ℝ) (L : ℕ),
  let Y : (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) → ℝ → ℝ → ℂ := fun a θ φ =>
    let l : ℕ := a.1
    let m : ℤ := (a.2 : ℤ) - (l : ℤ)
    (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let G : ℝ → Matrix (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) (Σ l : Fin (L + 1), Fin (2 * (l : ℕ) + 1)) ℂ :=
    fun R a b => ∫ θ in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Y a θ φ * star (Y b θ φ) * (Real.sin θ : ℂ)
  (G Real.pi = 1) ∧
  ∃ h : (G Θ).IsHermitian,
    (Finset.univ.filter (fun i => ε < h.eigenvalues i ∧ h.eigenvalues i < 1 - ε)).card =
      SphereLib.Slepian.plungeCount Θ L ε := by
  intro Θ ε L
  show (sphG L Real.pi = 1) ∧
    ∃ h : (sphG L Θ).IsHermitian,
      (Finset.univ.filter (fun i => ε < h.eigenvalues i ∧ h.eigenvalues i < 1 - ε)).card =
        SphereLib.Slepian.plungeCount Θ L ε
  refine ⟨sph_one L, ?_⟩
  exact ⟨sph_isHermitian L Θ, sph_count Θ ε L (sph_isHermitian L Θ)⟩


end SphereLib.Internal.CapMoments.SphereOperatorFourierFormula
