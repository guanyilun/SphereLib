import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.MULTHS_whole
import SphereLib.Internal.Service.lean_service.TRACEFORM_whole
import SphereLib.Internal.Service.lean_service.ROTCAP_whole
import SphereLib.Internal.Service.lean_service.SPHROT_whole
open Matrix

/-! leaf ROTINV_whole of blueprint ROTINV -/

namespace SphereLib.Internal.Service.lean_service.ROTINV_whole

noncomputable def KZ (L : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
    (SphereLib.Slepian.legendrePoly l).eval t

lemma ker_w (L : ℕ) (f : ℕ → ℝ) (θ φ θ' φ' : ℝ)
    (h1 : 0 ≤ θ) (h2 : θ ≤ Real.pi) (h3 : 0 ≤ θ') (h4 : θ' ≤ Real.pi) :
    (∑ a : SphereLib.Slepian.HarmonicIndex L, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f a * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L a θ φ * star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L a θ' φ')))
      = ((KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (θ, φ) (θ', φ'))) : ℂ) := by
  have h := SphereLib.Internal.Service.lean_service.MULTHS_whole.wadd L f θ φ θ' φ' h1 h2 h3 h4
  rw [SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd_eq]
  exact h

lemma mem_box {p : ℝ × ℝ} (hp : p ∈ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) :
    0 ≤ p.1 ∧ p.1 ≤ Real.pi ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * Real.pi := by
  have hp' : p ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := hp
  have a := (Set.mem_prod.mp hp').1
  have b := (Set.mem_prod.mp hp').2
  exact ⟨(Set.mem_Ioo.mp a).1.le, (Set.mem_Ioo.mp a).2.le,
    (Set.mem_Ioo.mp b).1.le, (Set.mem_Ioo.mp b).2.le⟩

/-- Pointwise weighted-kernel factorisation over a cycle. -/
lemma pw_kernel (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (x y : Fin n → ℝ × ℝ)
    (hx : ∀ i : Fin n, x i ∈ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) (hy : ∀ i : Fin n, y i ∈ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) :
    (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
      ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
        (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) (x i).1 (x i).2) *
          (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
            SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2))
      = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
            SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 *
            KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
            KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) := by
  have hsplitA : ∀ (a b : SphereLib.Slepian.HarmonicIndex L) (p : ℝ × ℝ),
      SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A a b p.1 p.2
        = ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A p.1 p.2 * Real.sin p.1 : ℝ) : ℂ) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L a p.1 p.2 * star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L b p.1 p.2)) :=
    fun a b p => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA_split L A a b p.1 p.2
  have hsplitB : ∀ (a b : SphereLib.Slepian.HarmonicIndex L) (p : ℝ × ℝ),
      SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B a b p.1 p.2
        = ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B p.1 p.2 * Real.sin p.1 : ℝ) : ℂ) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L a p.1 p.2 * star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L b p.1 p.2)) :=
    fun a b p => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA_split L B a b p.1 p.2
  have hre : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L),
      (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) (x i).1 (x i).2) *
        (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
          SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2)
        = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
          (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
          ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
                  (y ((finRotate n).symm i)).2))) *
            (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))) := by
    intro u v
    simp only [hsplitA, hsplitB]
    have rA : ∀ i : Fin n,
        SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
            (((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))
          = ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ) *
            (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
              star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)) := by
      intro i
      ring
    have rB : ∀ i : Fin n,
        SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
            (((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 : ℝ) : ℂ) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2)))
          = ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 : ℝ) : ℂ) *
            (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
              star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2)) := by
      intro i
      ring
    rw [Finset.prod_congr rfl (fun i _ => rA i), Finset.prod_congr rfl (fun i _ => rB i)]
    have sA : (∏ i : Fin n, ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ) *
          (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))
        = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
          (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)) := by
      rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
    have sB : (∏ i : Fin n, ((SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 : ℝ) : ℂ) *
          (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2)))
        = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
          (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2)) := by
      rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
    rw [sA, sB]
    have hconj : (∏ i : Fin n, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2))
        = ∏ i : Fin n, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
            (y ((finRotate n).symm i)).2) := by
      have h := Equiv.prod_comp (finRotate n).symm
        (fun j : Fin n => star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n j)) (y j).1 (y j).2))
      simp only [Equiv.apply_symm_apply] at h
      exact h.symm
    have sUA : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
          star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2))
        = (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2) *
          (∏ i : Fin n, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)) := by
      rw [Finset.prod_mul_distrib]
    have sVB : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
          star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2))
        = (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2) *
          (∏ i : Fin n, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u (finRotate n i)) (y i).1 (y i).2)) := by
      rw [Finset.prod_mul_distrib]
    rw [sUA, sVB, hconj]
    have rearr : ((((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
          (((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2)) *
            ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2))))) *
          ((((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
          (((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2)) *
            ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
              (y ((finRotate n).symm i)).2)))))
        = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
          (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
          (((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2)) *
            ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
              (y ((finRotate n).symm i)).2)))) *
          (((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2)) *
            ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))) := by
      ac_rfl
    rw [rearr]
    have mU : ((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2)) *
          ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
            (y ((finRotate n).symm i)).2)))
        = ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
              star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
                (y ((finRotate n).symm i)).2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      ring
    have mV : ((∏ i, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2)) *
          ((∏ i, star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))
        = ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
              star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      ring
    rw [mU, mV]
    ac_rfl
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hre u v))]
  have hfac : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
          (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
            (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
                (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
                  star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
                    (y ((finRotate n).symm i)).2))) *
              (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
                (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
                  star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))))
      = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
        (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
        ((∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
                  (y ((finRotate n).symm i)).2))) *
          (∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
              (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
                star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac]
  have hsu : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
          (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (x i).1 (x i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (u i) (y ((finRotate n).symm i)).1
              (y ((finRotate n).symm i)).2)))
      = ∏ i : Fin n, ((KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i)))) : ℂ) := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (c : SphereLib.Slepian.HarmonicIndex L) =>
      SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f c * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L c (x i).1 (x i).2 *
        star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L c (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2)))).symm
    rw [h]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact ker_w L f (x i).1 (x i).2 (y ((finRotate n).symm i)).1
      (y ((finRotate n).symm i)).2 (mem_box (hx i)).1 (mem_box (hx i)).2.1
      (mem_box (hy ((finRotate n).symm i))).1 (mem_box (hy ((finRotate n).symm i))).2.1
  have hsv : (∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
          (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (y i).1 (y i).2 *
            star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L (v i) (x i).1 (x i).2)))
      = ∏ i : Fin n, ((KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℂ) := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (c : SphereLib.Slepian.HarmonicIndex L) =>
      SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f c * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L c (y i).1 (y i).2 *
        star (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfY L c (x i).1 (x i).2)))).symm
    rw [h]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact ker_w L f (y i).1 (y i).2 (x i).1 (x i).2 (mem_box (hy i)).1 (mem_box (hy i)).2.1
      (mem_box (hx i)).1 (mem_box (hx i)).2.1
  rw [hsu, hsv]
  have key : (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
          SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 *
          KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
          KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ)
      = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
        (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
        (((∏ i : Fin n, KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i)))) : ℝ) : ℂ) *
        (((∏ i : Fin n, KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  rw [key]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod]
  ac_rfl


lemma entry_eq (L : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (a b : SphereLib.Slepian.HarmonicIndex L) :
    (Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A * Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B) a b
      = ∑ c : SphereLib.Slepian.HarmonicIndex L,
          SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f a * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A a c * SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f c * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B c b := by
  have h : Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A * Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B
      = (Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A) * (Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B) :=
    mul_assoc _ _ _
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  ring

lemma walk_two (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (hn : 1 ≤ n) :
    ((Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A * Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B) ^ n).trace
      = ∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i) * SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
            SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i)) := by
  rw [SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_cyclic _ n hn]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.prod_congr rfl (fun i _ => entry_eq L f A B (u i) (u (finRotate n i)))]
  exact (Fintype.prod_sum (fun (i : Fin n) (c : SphereLib.Slepian.HarmonicIndex L) =>
    SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) c * SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f c * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B c (u (finRotate n i))))

lemma mul2_int {m : ℕ} (c : ℂ) (F G : (Fin m → ℝ × ℝ) → ℂ) :
    c * (∫ x : Fin m → ℝ × ℝ, F x) * (∫ y : Fin m → ℝ × ℝ, G y)
      = ∫ x : Fin m → ℝ × ℝ, ∫ y : Fin m → ℝ × ℝ, c * F x * G y := by
  have h1 : (∫ x : Fin m → ℝ × ℝ, ∫ y : Fin m → ℝ × ℝ, c * F x * G y)
      = ∫ x : Fin m → ℝ × ℝ, (c * F x) * ∫ y : Fin m → ℝ × ℝ, G y := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall
      (fun x : Fin m → ℝ × ℝ => MeasureTheory.integral_const_mul (c * F x) G)
  rw [h1]
  have h2 : (∫ x : Fin m → ℝ × ℝ, (c * F x) * ∫ y : Fin m → ℝ × ℝ, G y)
      = (∫ x : Fin m → ℝ × ℝ, c * F x) * ∫ y : Fin m → ℝ × ℝ, G y :=
    MeasureTheory.integral_mul_const (∫ y : Fin m → ℝ × ℝ, G y) (fun x : Fin m → ℝ × ℝ => c * F x)
  rw [h2]
  have h3 : (∫ x : Fin m → ℝ × ℝ, c * F x) = c * ∫ x : Fin m → ℝ × ℝ, F x :=
    MeasureTheory.integral_const_mul c F
  rw [h3]




noncomputable def Pp (L n : ℕ) (f : ℕ → ℝ) (A : Set (ℝ × ℝ))
    (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) : (Fin n → ℝ × ℝ) → ℂ :=
  fun x => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
    (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) (x i))

noncomputable def Qq (L n : ℕ) (f : ℕ → ℝ) (B : Set (ℝ × ℝ))
    (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) : (Fin n → ℝ × ℝ) → ℂ :=
  fun y => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
    (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) (y i))

lemma pintegrable (L n : ℕ) (f : ℕ → ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) :
    MeasureTheory.Integrable (Pp L n f A u v) := by
  show MeasureTheory.Integrable
      (fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
        (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) (x i)))
      MeasureTheory.volume
  have h : MeasureTheory.Integrable
      (fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
        (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) (x i)))
      (MeasureTheory.Measure.pi fun _ : Fin n =>
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))) :=
    MeasureTheory.Integrable.fintype_prod (fun i =>
      (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tf_indicator_integrable L A hA
        (u i) (v i)).const_mul (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i)))
  exact h

lemma qintegrable (L n : ℕ) (f : ℕ → ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) :
    MeasureTheory.Integrable (Qq L n f B u v) := by
  show MeasureTheory.Integrable
      (fun y : Fin n → ℝ × ℝ => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
        (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) (y i)))
      MeasureTheory.volume
  have h : MeasureTheory.Integrable
      (fun y : Fin n → ℝ × ℝ => ∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
        (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) (y i)))
      (MeasureTheory.Measure.pi fun _ : Fin n =>
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))) :=
    MeasureTheory.Integrable.fintype_prod (fun i =>
      (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tf_indicator_integrable L B hB
        (v i) (u (finRotate n i))).const_mul (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i)))
  exact h

lemma prod_entry_int (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) :
    (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i) * SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i)))
      = ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y := by
  have hconv : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i) * SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i)))
      = ∏ i : Fin n, (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i)) *
        (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i))) :=
    Finset.prod_congr rfl (fun i _ => by ring)
  rw [hconv]
  have hsplit : (∏ i : Fin n, (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i)) *
        (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i))))
      = (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i)) *
        (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i))) :=
    Finset.prod_mul_distrib
  rw [hsplit]
  have hAint : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i))
      = ∫ x : Fin n → ℝ × ℝ, Pp L n f A u v x := by
    have h1 : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A (u i) (v i))
        = ∏ i : Fin n, ∫ p : ℝ × ℝ, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) p) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tf_entry_integral L A hA (u i) (v i)]
      exact (MeasureTheory.integral_const_mul (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i))
        (fun p : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) p)).symm
    rw [h1]
    have h2 := (MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (i : Fin n) (p : ℝ × ℝ) => SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) *
      (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) p)))
    rw [← h2]
    rfl
  have hBint : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i)))
      = ∫ y : Fin n → ℝ × ℝ, Qq L n f B u v y := by
    have h1 : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B (v i) (u (finRotate n i)))
        = ∏ i : Fin n, ∫ p : ℝ × ℝ, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
            (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) p) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tf_entry_integral L B hB (v i) (u (finRotate n i))]
      exact (MeasureTheory.integral_const_mul (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i))
        (fun p : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) p)).symm
    rw [h1]
    have h2 := (MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (i : Fin n) (p : ℝ × ℝ) => SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
      (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) p)))
    rw [← h2]
    rfl
  rw [hAint, hBint]
  have hm := mul2_int (1 : ℂ) (Pp L n f A u v) (Qq L n f B u v)
  have h1 : (∫ x : Fin n → ℝ × ℝ, Pp L n f A u v x) * (∫ y : Fin n → ℝ × ℝ, Qq L n f B u v y)
      = 1 * (∫ x : Fin n → ℝ × ℝ, Pp L n f A u v x) * (∫ y : Fin n → ℝ × ℝ, Qq L n f B u v y) := by
    ring
  rw [h1, hm]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only [one_mul]




lemma zero_side_x (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (x y : Fin n → ℝ × ℝ) {j : Fin n} (hj : x j ∉ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) :
    (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
      ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
        Pp L n f A u v x * Qq L n f B u v y) = 0 ∧
    (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 *
          Real.sin (x i).1 * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
          Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
          KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) = 0 := by
  have hp : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L),
      Pp L n f A u v x = 0 := by
    intro u v
    unfold Pp
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Set.indicator_of_notMem hj
      (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u j) (v j) q.1 q.2)]
    ring
  have hs : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
          Pp L n f A u v x * Qq L n f B u v y) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    rw [hp u v]
    ring
  have hr : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
        Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
        KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Set.indicator_of_notMem hj (fun _ => (1:ℝ))]
    ring
  exact ⟨hs, by rw [hr]; simp⟩

lemma zero_side_y (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (x y : Fin n → ℝ × ℝ) {j : Fin n} (hj : y j ∉ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) :
    (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
      ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
        Pp L n f A u v x * Qq L n f B u v y) = 0 ∧
    (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 *
          Real.sin (x i).1 * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
          Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
          KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) = 0 := by
  have hq : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L),
      Qq L n f B u v y = 0 := by
    intro u v
    unfold Qq
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Set.indicator_of_notMem hj
      (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v j) (u (finRotate n j)) q.1 q.2)]
    ring
  have hs : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
          Pp L n f A u v x * Qq L n f B u v y) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    rw [hq u v]
    ring
  have hr : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
        SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
        Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
        KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Set.indicator_of_notMem hj (fun _ => (1:ℝ))]
    ring
  exact ⟨hs, by rw [hr]; simp⟩

lemma pt_kernel (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (x y : Fin n → ℝ × ℝ) :
    (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
      ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
        Pp L n f A u v x * Qq L n f B u v y)
      = (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 *
            Real.sin (x i).1 * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
            Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
            KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) := by
  by_cases hxy : (∀ i : Fin n, x i ∈ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) ∧ (∀ i : Fin n, y i ∈ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)
  · obtain ⟨hx, hy⟩ := hxy
    have hdrop : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L),
        Pp L n f A u v x * Qq L n f B u v y
          = (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) (x i).1 (x i).2) *
            (∏ i : Fin n, SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) *
              SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2) := by
      intro u v
      unfold Pp Qq
      have ha : ∀ i : Fin n,
          SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2) (x i))
            = SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (u i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) (x i).1 (x i).2 := by
        intro i
        rw [Set.indicator_of_mem (hx i) (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L A (u i) (v i) q.1 q.2)]
      have hb : ∀ i : Fin n,
          SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2) (y i))
            = SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f (v i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2 := by
        intro i
        rw [Set.indicator_of_mem (hy i)
          (fun q : ℝ × ℝ => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfA L B (v i) (u (finRotate n i)) q.1 q.2)]
      rw [Finset.prod_congr rfl (fun i _ => ha i), Finset.prod_congr rfl (fun i _ => hb i)]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hdrop u v))]
    rw [pw_kernel L n f A B x y hx hy]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Set.indicator_of_mem (hx i) (fun _ => (1:ℝ)),
      Set.indicator_of_mem (hy i) (fun _ => (1:ℝ))]
    ring
  · have hxy' : (∃ i : Fin n, x i ∉ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) ∨ (∃ i : Fin n, y i ∉ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) := by
      rw [not_and_or, not_forall, not_forall] at hxy
      exact hxy
    rcases hxy' with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨hs, hr⟩ := zero_side_x L n f A B x y hj
      rw [hs, hr]
    · obtain ⟨hs, hr⟩ := zero_side_y L n f A B x y hj
      rw [hs, hr]


lemma trace_formula (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hn : 1 ≤ n) :
    ((Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L A * Matrix.diagonal (SphereLib.Internal.Service.lean_service.MULTHS_whole.cvec L f) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfG L B) ^ n).trace
      = (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
          (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 *
              Real.sin (x i).1 * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
              Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
              KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ)) := by
  rw [walk_two L n f A B hn]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl
    (fun v _ => prod_entry_int L n f A B hA hB u v))]
  have hW : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L) (x : Fin n → ℝ × ℝ),
      MeasureTheory.Integrable
        (fun y : Fin n → ℝ × ℝ => Pp L n f A u v x * Qq L n f B u v y) := by
    intro u v x
    exact (qintegrable L n f B hB u v).const_mul (Pp L n f A u v x)
  have hG : ∀ (u v : Fin n → SphereLib.Slepian.HarmonicIndex L),
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y) := by
    intro u v
    have h1 : (fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
        = fun x : Fin n → ℝ × ℝ => Pp L n f A u v x * ∫ y : Fin n → ℝ × ℝ, Qq L n f B u v y := by
      funext x
      exact MeasureTheory.integral_const_mul (Pp L n f A u v x) (Qq L n f B u v)
    rw [h1]
    exact (pintegrable L n f A hA u v).mul_const _
  have swap : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
        ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
      = ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
          (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
              Pp L n f A u v x * Qq L n f B u v y) := by
    have s1 : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
        = ∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∫ x : Fin n → ℝ × ℝ,
              ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
                ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      exact (MeasureTheory.integral_finsetSum Finset.univ (fun v _ => hG u v)).symm
    rw [s1]
    have s2 : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∫ x : Fin n → ℝ × ℝ,
            ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
              ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
        = ∫ x : Fin n → ℝ × ℝ,
            ∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
              ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
                ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y :=
      (MeasureTheory.integral_finsetSum Finset.univ (fun u _ =>
        MeasureTheory.integrable_finsetSum Finset.univ (fun v _ => hG u v))).symm
    rw [s2]
    have t1 : ∀ x : Fin n → ℝ × ℝ,
        (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
          = (∫ y : Fin n → ℝ × ℝ,
              ∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
                ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
                  Pp L n f A u v x * Qq L n f B u v y) := by
      intro x
      have t2 : (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
            ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
              ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
          = ∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
              ∫ y : Fin n → ℝ × ℝ,
                ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
                  Pp L n f A u v x * Qq L n f B u v y := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        exact (MeasureTheory.integral_finsetSum Finset.univ (fun v _ => hW u v x)).symm
      rw [t2]
      exact (MeasureTheory.integral_finsetSum Finset.univ (fun u _ =>
        MeasureTheory.integrable_finsetSum Finset.univ (fun v _ => hW u v x))).symm
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall t1)
  rw [swap]
  have hcast : (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
        (∑ u : Fin n → SphereLib.Slepian.HarmonicIndex L,
          ∑ v : Fin n → SphereLib.Slepian.HarmonicIndex L,
            Pp L n f A u v x * Qq L n f B u v y))
      = ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
          (((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 *
              Real.sin (x i).1 * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 *
              Real.sin (y i).1 * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) *
              KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))) : ℝ) : ℂ) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    exact pt_kernel L n f A B x y
  rw [hcast]


/-! ### Chart/sphere cycle integral and rotation transport -/

def PRE (E : Set (Fin 3 → ℝ)) : Set (ℝ × ℝ) :=
  {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}

def ROTU (U : Matrix (Fin 3) (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {x | U.transpose *ᵥ x ∈ E}

noncomputable def MSK (E : Set (Fin 3 → ℝ)) (w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) : ℝ :=
  E.indicator (fun _ => (1:ℝ)) (WithLp.ofLp w)

noncomputable def KZI (L : ℕ) (f : ℕ → ℝ) (a b : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) : ℝ :=
  KZ L f (inner ℝ a b)

noncomputable def WGT (n : ℕ) (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1

noncomputable def RPT (n : ℕ) (x : Fin n → ℝ × ℝ) : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV :=
  fun i => SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)

noncomputable def RPROD (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (u v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) : ℝ :=
  ∏ i : Fin n, MSK E (u i) * MSK F (v i) *
    KZI L f (u i) (v ((finRotate n).symm i)) * KZI L f (v i) (u i)

noncomputable def CPROD (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
    SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi B (y i).1 (y i).2 * Real.sin (y i).1 *
    KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i))

noncomputable def CYCI (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) : ℝ :=
  ∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)

lemma msk_chart (E : Set (Fin 3 → ℝ)) (p : ℝ × ℝ) :
    MSK E (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint p) = SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi (PRE E) p.1 p.2 := by
  rfl

lemma kzi_chart (L : ℕ) (f : ℕ → ℝ) (p q : ℝ × ℝ) :
    KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint p) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint q) = KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd p q) := by
  show KZ L f (inner ℝ (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint p) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint q)) = KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd p q)
  rw [SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_inner]
  rfl

lemma kzi_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (KZ L f) := by
  unfold KZ
  fun_prop

lemma pre_meas (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) : MeasurableSet (PRE E) := by
  unfold PRE
  exact SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_cont_sphere.measurable hE

lemma rotu_meas (U : Matrix (Fin 3) (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) :
    MeasurableSet (ROTU U E) := by
  unfold ROTU
  exact hE.preimage (by fun_prop)

lemma msk_meas (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) :
    Measurable (fun w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => MSK E w) := by
  have h2 : Measurable (fun w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => WithLp.ofLp w) := by fun_prop
  exact ((measurable_const.indicator hE).comp h2)

lemma kzi_pair (L : ℕ) (f : ℕ → ℝ) : Measurable (fun p : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV × SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => KZ L f (inner ℝ p.1 p.2)) :=
  (kzi_cont L f).measurable.comp (Continuous.inner continuous_fst continuous_snd).measurable

lemma factor_msk_fst (n : ℕ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (i : Fin n) :
    Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => MSK E (w.1 i)) := by
  have h1 : Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => (w.1 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV)) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => MSK E w) := msk_meas E hE
  exact h2.comp h1

lemma factor_msk_snd (n : ℕ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (i : Fin n) :
    Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => MSK E (w.2 i)) := by
  have h1 : Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => (w.2 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV)) :=
    (measurable_pi_apply i).comp measurable_snd
  have h2 : Measurable (fun w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => MSK E w) := msk_meas E hE
  exact h2.comp h1

lemma factor_kzi (L n : ℕ) (f : ℕ → ℝ) (i j : Fin n) :
    Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => KZI L f (w.1 i) (w.2 j)) := by
  have h4 : Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => ((w.1 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV), (w.2 j : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV))) :=
    ((measurable_pi_apply i).comp measurable_fst).prod ((measurable_pi_apply j).comp measurable_snd)
  have key : (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => KZI L f (w.1 i) (w.2 j))
      = (fun p : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV × SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => KZ L f (inner ℝ p.1 p.2))
          ∘ (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => ((w.1 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV), (w.2 j : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV))) := rfl
  rw [key]
  exact (kzi_pair L f).comp h4

lemma factor_kzi' (L n : ℕ) (f : ℕ → ℝ) (i j : Fin n) :
    Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => KZI L f (w.2 i) (w.1 j)) := by
  have h4 : Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => ((w.2 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV), (w.1 j : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV))) :=
    ((measurable_pi_apply i).comp measurable_snd).prod ((measurable_pi_apply j).comp measurable_fst)
  have key : (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => KZI L f (w.2 i) (w.1 j))
      = (fun p : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV × SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => KZ L f (inner ℝ p.1 p.2))
          ∘ (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => ((w.2 i : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV), (w.1 j : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV))) := rfl
  rw [key]
  exact (kzi_pair L f).comp h4

lemma rprod_pair_meas (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => RPROD L n f E F w.1 w.2) := by
  show Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) =>
    ∏ i : Fin n, MSK E (w.1 i) * MSK F (w.2 i) *
      KZI L f (w.1 i) (w.2 ((finRotate n).symm i)) * KZI L f (w.2 i) (w.1 i))
  refine Finset.measurable_prod _ (fun i _ => ?_)
  exact Measurable.mul (Measurable.mul (Measurable.mul
    (factor_msk_fst n E hE i) (factor_msk_snd n F hF i))
      (factor_kzi L n f i ((finRotate n).symm i)))
        (factor_kzi' L n f i i)

lemma rprod_meas_right (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) (u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) :
    Measurable (fun v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => RPROD L n f E F u v) := by
  have hv : Measurable (fun v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => (u, v)) :=
    Measurable.prod measurable_const measurable_id
  have hw : Measurable (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => RPROD L n f E F w.1 w.2) :=
    rprod_pair_meas L n f E F hE hF
  exact hw.comp hv

lemma rcMuPi_sfinite (n : ℕ) : MeasureTheory.SFinite (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n) := by
  letI := SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_mu_finite
  show MeasureTheory.SFinite (MeasureTheory.Measure.pi fun _ : Fin n => SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMu)
  infer_instance

lemma rprod_int_measurable (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Measurable (fun u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := by
  haveI := rcMuPi_sfinite n
  have hs : MeasureTheory.StronglyMeasurable
        (fun w : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) × (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) => RPROD L n f E F w.1 w.2) :=
    (rprod_pair_meas L n f E F hE hF).stronglyMeasurable
  exact hs.integral_prod_right'.measurable

lemma push1 (n : ℕ) (H : (Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) → ℝ) (hH : Measurable H) :
    (∫ x : Fin n → ℝ × ℝ, WGT n x * H (RPT n x))
      = ∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, H u ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n) := by
  have hS : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)) :=
    MeasurableSet.univ_pi (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox_measurable)
  have hRB : MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)) = SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcBasePi n :=
    (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_base_pi_eq n).symm
  have hT : AEMeasurable (RPT n) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n) :=
    (Measurable.of_eval (fun i : Fin n =>
      (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint_cont).measurable.comp (measurable_pi_apply i))).aemeasurable
  have hRM : (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n).map (RPT n) = SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n := SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_point_pi_map n
  have step1 : ∀ x : Fin n → ℝ × ℝ,
      WGT n x * H (RPT n x)
        = (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x)) := by
    intro x
    unfold WGT
    rw [Finset.prod_mul_distrib]
    ring
  have stepA : (∫ x : Fin n → ℝ × ℝ, WGT n x * H (RPT n x))
      = (∫ x : Fin n → ℝ × ℝ,
          (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall step1)
  have key0 : ∀ x : Fin n → ℝ × ℝ,
      (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)).indicator
        (fun x : Fin n → ℝ × ℝ =>
          (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))) x
        = (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x)) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx _]
      have hex : ∃ j : Fin n, x j ∉ SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox := by
        by_contra hcon
        apply hx
        intro i hi
        by_contra hnn
        exact hcon ⟨i, hnn⟩
      obtain ⟨j, hj⟩ := hex
      have hz : SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x j) = 0 :=
        Set.indicator_of_notMem hj (fun _ => (1:ℝ))
      have hprod : (∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [hprod]
      ring
  have stepB : (∫ x : Fin n → ℝ × ℝ,
        (∏ i : Fin n, Real.sin (x i).1) *
          ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x)))
      = (∫ x : Fin n → ℝ × ℝ,
          (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)).indicator
            (fun x : Fin n → ℝ × ℝ =>
              (∏ i : Fin n, Real.sin (x i).1) *
                ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))) x) :=
    (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall key0)).symm
  have stepB' : (∫ x : Fin n → ℝ × ℝ,
        (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)).indicator
          (fun x : Fin n → ℝ × ℝ =>
            (∏ i : Fin n, Real.sin (x i).1) *
              ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))) x)
      = (∫ x : Fin n → ℝ × ℝ,
          (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))
            ∂(MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)))) := by
    rw [MeasureTheory.integral_indicator hS]
  have hdrop : ∀ x : Fin n → ℝ × ℝ,
      x ∈ Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox) →
        (∏ i : Fin n, Real.sin (x i).1) *
          ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))
        = (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x) := by
    intro x hx
    have hi : ∀ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) = (1:ℝ) := by
      intro i
      exact Set.indicator_of_mem (hx i (Set.mem_univ i)) (fun _ => (1:ℝ))
    rw [Finset.prod_eq_one (fun i _ => hi i)]
    ring
  have stepC1 : (∫ x : Fin n → ℝ × ℝ,
        (∏ i : Fin n, Real.sin (x i).1) *
          ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))
          ∂(MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox))))
      = (∫ x : Fin n → ℝ × ℝ,
          (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x)
            ∂(MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)))) :=
    MeasureTheory.integral_congr_ae
      ((MeasureTheory.ae_restrict_mem hS).mono (fun x hx => hdrop x hx))
  have stepC2 : (∫ x : Fin n → ℝ × ℝ,
        (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x)
          ∂(MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox))))
      = (∫ x : Fin n → ℝ × ℝ,
          (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcBasePi n)) := by
    rw [hRB]
  have stepC := stepC1.trans stepC2
  have stepD : (∫ x : Fin n → ℝ × ℝ, (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcBasePi n))
      = (∫ x : Fin n → ℝ × ℝ, H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n)) :=
    (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_ang_pi_int n (fun x : Fin n → ℝ × ℝ => H (RPT n x))).symm
  have stepE : (∫ x : Fin n → ℝ × ℝ, H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n))
      = (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, H u ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := by
    have h1 : (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, H u ∂((SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n).map (RPT n)))
        = (∫ x : Fin n → ℝ × ℝ, H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n)) :=
      MeasureTheory.integral_map hT hH.aestronglyMeasurable
    rw [← h1, hRM]
  calc
    (∫ x : Fin n → ℝ × ℝ, WGT n x * H (RPT n x))
        = (∫ x : Fin n → ℝ × ℝ,
            (∏ i : Fin n, Real.sin (x i).1) *
              ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))) := stepA
    _ = (∫ x : Fin n → ℝ × ℝ,
          (∏ i : Fin n, Real.sin (x i).1) *
            ((∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i)) * H (RPT n x))
            ∂(MeasureTheory.volume.restrict (Set.pi Set.univ (fun _ : Fin n => SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox)))) :=
      stepB.trans stepB'
    _ = (∫ x : Fin n → ℝ × ℝ, (∏ i : Fin n, Real.sin (x i).1) * H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcBasePi n)) := stepC
    _ = (∫ x : Fin n → ℝ × ℝ, H (RPT n x) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcAngPi n)) := stepD
    _ = (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, H u ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := stepE

lemma cprod_factor (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (x y : Fin n → ℝ × ℝ) (i : Fin n) :
    (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi (PRE E) (x i).1 (x i).2 * Real.sin (x i).1 *
      SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfChi (PRE F) (y i).1 (y i).2 * Real.sin (y i).1 *
      KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (x i) (y ((finRotate n).symm i))) * KZ L f (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfCd (y i) (x i)))
    = (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
        * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1)
        * (MSK E (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) * MSK F (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) *
            KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y ((finRotate n).symm i))) * KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i))) := by
  rw [← msk_chart E (x i), ← msk_chart F (y i),
      ← kzi_chart L f (x i) (y ((finRotate n).symm i)), ← kzi_chart L f (y i) (x i)]
  ring

lemma cprod_split (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (x y : Fin n → ℝ × ℝ) :
    CPROD L n f (PRE E) (PRE F) x y
      = WGT n x * WGT n y * RPROD L n f E F (RPT n x) (RPT n y) := by
  unfold CPROD
  rw [Finset.prod_congr rfl (fun i _ => cprod_factor L n f E F x y i)]
  have ha : (∏ i : Fin n,
        (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
          * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1)
          * (MSK E (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) * MSK F (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) *
            KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y ((finRotate n).symm i))) * KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i))))
      = (∏ i : Fin n, (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
          * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1))
        * (∏ i : Fin n, MSK E (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) * MSK F (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) *
            KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y ((finRotate n).symm i))) * KZI L f (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (y i)) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcPoint (x i))) :=
    Finset.prod_mul_distrib
  rw [ha]
  have hb : (∏ i : Fin n, (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
          * (SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1))
      = (∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
        * (∏ i : Fin n, SphereLib.Internal.Service.lean_service.TRACEFORM_whole.tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1) :=
    Finset.prod_mul_distrib
  rw [hb]
  unfold WGT
  rfl

lemma ich_eq (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)
      = CYCI L n f E F := by
  have hinner : ∀ x : Fin n → ℝ × ℝ,
      (∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)
        = WGT n x * ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F (RPT n x) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n) := by
    intro x
    have hs1 : (∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)
        = (∫ y : Fin n → ℝ × ℝ, WGT n x * WGT n y * RPROD L n f E F (RPT n x) (RPT n y)) :=
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall (fun y : Fin n → ℝ × ℝ => cprod_split L n f E F x y))
    have har : ∀ y : Fin n → ℝ × ℝ,
        WGT n x * WGT n y * RPROD L n f E F (RPT n x) (RPT n y)
          = WGT n y * (WGT n x * RPROD L n f E F (RPT n x) (RPT n y)) := fun y => by ring
    have hs2 : (∫ y : Fin n → ℝ × ℝ, WGT n x * WGT n y * RPROD L n f E F (RPT n x) (RPT n y))
        = (∫ y : Fin n → ℝ × ℝ,
            WGT n y * (WGT n x * RPROD L n f E F (RPT n x) (RPT n y))) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall har)
    have hs3 : (∫ y : Fin n → ℝ × ℝ,
          WGT n y * (WGT n x * RPROD L n f E F (RPT n x) (RPT n y)))
        = (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, WGT n x * RPROD L n f E F (RPT n x) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) :=
      push1 n (fun v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => WGT n x * RPROD L n f E F (RPT n x) v)
        (Measurable.mul measurable_const (rprod_meas_right L n f E F hE hF (RPT n x)))
    rw [hs1, hs2, hs3]
    exact MeasureTheory.integral_const_mul (WGT n x)
      (fun v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => RPROD L n f E F (RPT n x) v)
  have hH : Measurable (fun u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) :=
    rprod_int_measurable L n f E F hE hF
  have houter : (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)
      = (∫ x : Fin n → ℝ × ℝ,
          WGT n x * (fun u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) (RPT n x)) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
  rw [houter]
  rw [push1 n (fun u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E F u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) hH]
  exact rfl

noncomputable def RU (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV ≃ₗᵢ[ℝ] SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV :=
  (SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_iso U hV).choose

lemma ru_spec (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) (x : Fin 3 → ℝ) :
    WithLp.ofLp (RU U hV (WithLp.toLp 2 x)) = U *ᵥ x :=
  (SphereLib.Internal.Service.lean_service.SPHROT_whole.sphrot_iso U hV).choose_spec x

lemma msk_rot (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (E : Set (Fin 3 → ℝ)) (w : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) :
    MSK (ROTU U E) (RU U hV w) = MSK E w := by
  have h1 : WithLp.ofLp (RU U hV w) = U *ᵥ WithLp.ofLp w := by
    have h := ru_spec U hV (WithLp.ofLp w)
    have hto : WithLp.toLp 2 (WithLp.ofLp w) = w := rfl
    rw [hto] at h
    exact h
  have h2 : WithLp.ofLp (RU U hV w) ∈ ROTU U E ↔ WithLp.ofLp w ∈ E := by
    rw [h1]
    show U.transpose *ᵥ (U *ᵥ WithLp.ofLp w) ∈ E ↔ WithLp.ofLp w ∈ E
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  unfold MSK ROTU
  by_cases hc : WithLp.ofLp (RU U hV w) ∈ {x | U.transpose *ᵥ x ∈ E}
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (h2.mp hc)]
  · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt h2.mpr hc)]

lemma kzi_rot (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (L : ℕ) (f : ℕ → ℝ) (a b : SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) :
    KZI L f (RU U hV a) (RU U hV b) = KZI L f a b := by
  unfold KZI
  rw [(RU U hV).inner_map_map a b]

noncomputable def RPT2 (n : ℕ) (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (w : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV) : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV := fun i => RU U hV (w i)

lemma trans_cyc (L n : ℕ) (f : ℕ → ℝ) (E₁ E₂ : Set (Fin 3 → ℝ))
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    CYCI L n f (ROTU U E₁) (ROTU U E₂) = CYCI L n f E₁ E₂ := by
  have hV : U.transpose * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
  have hpt : ∀ (p q : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV),
      RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) (RPT2 n U hV q)
        = RPROD L n f E₁ E₂ p q := by
    intro p q
    unfold RPROD RPT2
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [msk_rot U hV E₁ (p i), msk_rot U hV E₂ (q i),
        kzi_rot U hV L f (p i) (q ((finRotate n).symm i)), kzi_rot U hV L f (q i) (p i)]
  have hT : AEMeasurable (RPT2 n U hV) (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n) :=
    (Measurable.of_eval (fun i : Fin n =>
      (RU U hV).continuous.measurable.comp (measurable_pi_apply i))).aemeasurable
  have hRM : (SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n).map (RPT2 n U hV) = SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n := SphereLib.Internal.Service.lean_service.ROTCAP_whole.rc_mu_pi_map n (RU U hV)
  have hinner : ∀ p : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
      (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
        = (∫ w : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
            RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) (RPT2 n U hV w) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := by
    intro p
    have hm : Measurable
        (fun v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV => RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v) :=
      rprod_meas_right L n f (ROTU U E₁) (ROTU U E₂)
        (rotu_meas U E₁ hE₁) (rotu_meas U E₂ hE₂) (RPT2 n U hV p)
    have key : (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
        = (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
            RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v
              ∂((SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n).map (RPT2 n U hV))) := by
      rw [hRM]
    rw [key]
    exact MeasureTheory.integral_map hT hm.aestronglyMeasurable
  have houter : (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
        (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
      = (∫ p : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
        (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
          ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := by
    have hPhi : Measurable
        (fun u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV =>
          ∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) :=
      rprod_int_measurable L n f (ROTU U E₁) (ROTU U E₂)
        (rotu_meas U E₁ hE₁) (rotu_meas U E₂ hE₂)
    have key : (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
        = (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
            ∂((SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n).map (RPT2 n U hV))) := by
      rw [hRM]
    rw [key]
    exact MeasureTheory.integral_map hT hPhi.aestronglyMeasurable
  calc
    CYCI L n f (ROTU U E₁) (ROTU U E₂)
        = (∫ u : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
            (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := rfl
    _ = (∫ p : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          (∫ v : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) v ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
            ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) := houter
    _ = (∫ p : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          (∫ w : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
            RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) (RPT2 n U hV w) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n))
            ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = (∫ p : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV,
          (∫ w : Fin n → SphereLib.Internal.Service.lean_service.ROTCAP_whole.RcV, RPROD L n f E₁ E₂ p w ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) ∂(SphereLib.Internal.Service.lean_service.ROTCAP_whole.rcMuPi n)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p =>
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun w => hpt p w))))
    _ = CYCI L n f E₁ E₂ := rfl

lemma ofReal_int {X : Type} [MeasureTheory.MeasureSpace X] (g : X → ℝ) :
    (∫ x : X, ((g x : ℝ) : ℂ)) = (((∫ x : X, g x) : ℝ) : ℂ) := by
  have hanti : AntilipschitzWith 1 Complex.ofRealCLM := by
    intro x y
    have key : edist (Complex.ofRealCLM x) (Complex.ofRealCLM y) = edist x y := by
      rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
      exact Complex.isometry_ofReal.edist_eq x y
    rw [key]
    simp
  have h : (∫ x : X, Complex.ofRealCLM (g x)) = Complex.ofRealCLM (∫ x : X, g x) :=
    Complex.ofRealCLM.integral_comp_comm' hanti g
  simpa [Complex.ofRealCLM_apply] using h

lemma cast_ich (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) :
    (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
        ((CPROD L n f (PRE E) (PRE F) x y : ℝ) : ℂ))
      = (((∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) : ℝ) : ℂ) := by
  have h1 : ∀ x : Fin n → ℝ × ℝ,
      (∫ y : Fin n → ℝ × ℝ, ((CPROD L n f (PRE E) (PRE F) x y : ℝ) : ℂ))
        = (((∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) : ℝ) : ℂ) :=
    fun x : Fin n → ℝ × ℝ => ofReal_int (fun y : Fin n → ℝ × ℝ => CPROD L n f (PRE E) (PRE F) x y)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)]
  exact ofReal_int (fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)


theorem main :
    ∀ (E₁ E₂ : Set (Fin 3 → ℝ)) (U : Matrix (Fin 3) (Fin 3) ℝ) (L n : ℕ) (f : ℕ → ℝ),
      MeasurableSet E₁ → MeasurableSet E₂ → U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      let pre : Set (Fin 3 → ℝ) → Set (ℝ × ℝ) := fun E => {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}
      let rot : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun E => {x | U.transpose *ᵥ x ∈ E}
      let F := SphereLib.Slepian.degreeMultiplier L f
      let R := SphereLib.Slepian.regionGram
      ((F * R (pre (rot E₁)) L * F * R (pre (rot E₂)) L) ^ n).trace
        = ((F * R (pre E₁) L * F * R (pre E₂) L) ^ n).trace := by
  intro E₁ E₂ U L n f hE₁ hE₂ hU
  show ((SphereLib.Slepian.degreeMultiplier L f
        * SphereLib.Slepian.regionGram (PRE (ROTU U E₁)) L
        * SphereLib.Slepian.degreeMultiplier L f
        * SphereLib.Slepian.regionGram (PRE (ROTU U E₂)) L) ^ n).trace
      = ((SphereLib.Slepian.degreeMultiplier L f
        * SphereLib.Slepian.regionGram (PRE E₁) L
        * SphereLib.Slepian.degreeMultiplier L f
        * SphereLib.Slepian.regionGram (PRE E₂) L) ^ n).trace
  have hA : MeasurableSet (PRE (ROTU U E₁)) := pre_meas (ROTU U E₁) (rotu_meas U E₁ hE₁)
  have hB : MeasurableSet (PRE (ROTU U E₂)) := pre_meas (ROTU U E₂) (rotu_meas U E₂ hE₂)
  have hC : MeasurableSet (PRE E₁) := pre_meas E₁ hE₁
  have hD : MeasurableSet (PRE E₂) := pre_meas E₂ hE₂
  by_cases hn : n = 0
  · subst hn
    rw [pow_zero, pow_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hL : ((SphereLib.Slepian.degreeMultiplier L f
          * SphereLib.Slepian.regionGram (PRE (ROTU U E₁)) L
          * SphereLib.Slepian.degreeMultiplier L f
          * SphereLib.Slepian.regionGram (PRE (ROTU U E₂)) L) ^ n).trace
        = (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
            ((CPROD L n f (PRE (ROTU U E₁)) (PRE (ROTU U E₂)) x y : ℝ) : ℂ)) :=
      trace_formula L n f (PRE (ROTU U E₁)) (PRE (ROTU U E₂)) hA hB hn1
    have hR : ((SphereLib.Slepian.degreeMultiplier L f
          * SphereLib.Slepian.regionGram (PRE E₁) L
          * SphereLib.Slepian.degreeMultiplier L f
          * SphereLib.Slepian.regionGram (PRE E₂) L) ^ n).trace
        = (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ,
            ((CPROD L n f (PRE E₁) (PRE E₂) x y : ℝ) : ℂ)) :=
      trace_formula L n f (PRE E₁) (PRE E₂) hC hD hn1
    rw [hL, hR]
    rw [cast_ich L n f (ROTU U E₁) (ROTU U E₂), cast_ich L n f E₁ E₂]
    congr 1
    exact (ich_eq L n f (ROTU U E₁) (ROTU U E₂)
        (rotu_meas U E₁ hE₁) (rotu_meas U E₂ hE₂)).trans
      ((trans_cyc L n f E₁ E₂ U hU hE₁ hE₂).trans
        (ich_eq L n f E₁ E₂ hE₁ hE₂).symm)


end SphereLib.Internal.Service.lean_service.ROTINV_whole
