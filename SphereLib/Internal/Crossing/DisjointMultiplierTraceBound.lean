import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionShells
import SphereLib.Slepian.GeneralVariance
import SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity
import SphereLib.Internal.CapMoments.PatchGramHermitian
open Matrix

/-! leaf SCALARSIGN_whole of blueprint SCALARSIGN -/

namespace SphereLib.Internal.Crossing.DisjointMultiplierTraceBound

-- SCALARSIGN_whole: scalar sign identity
-- tr(Df G_{Ωᶜ} Dg G_Ω) = -‖√Df G_Ω √Dg‖_HS² for disjointly supported degree multipliers.

lemma sc_trace_star {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    (B * B.conjTranspose).trace = ((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (B * B.conjTranspose).trace = ∑ a, ∑ b, B a b * star (B a b) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h1]
  have h2 : ∀ x : ℂ, x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, Complex.ofReal_sum]

lemma sc_star_dmul (L : ℕ) (u : ℕ → ℝ) :
    (SphereLib.Slepian.degreeMultiplier L u)ᴴ = SphereLib.Slepian.degreeMultiplier L u := by
  have h : Matrix.IsHermitian
      (Matrix.diagonal fun a : SphereLib.Slepian.HarmonicIndex L => ((u (a.1 : ℕ) : ℝ) : ℂ)) := by
    refine Matrix.isHermitian_diagonal_iff.mpr ?_
    intro i
    show star (((u (i.1 : ℕ) : ℝ) : ℂ)) = _
    simp only [Complex.star_def, Complex.conj_ofReal]
  exact h.eq

lemma sc_dmul (L : ℕ) (u v : ℕ → ℝ) :
    SphereLib.Slepian.degreeMultiplier L u * SphereLib.Slepian.degreeMultiplier L v
      = SphereLib.Slepian.degreeMultiplier L (fun l => u l * v l) := by
  rw [SphereLib.Slepian.degreeMultiplier, SphereLib.Slepian.degreeMultiplier,
    SphereLib.Slepian.degreeMultiplier, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [Complex.ofReal_mul]

lemma sc_sqrt_sq (L : ℕ) (u : ℕ → ℝ) (hu : ∀ l, 0 ≤ u l) :
    SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (u l)) *
        SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (u l))
      = SphereLib.Slepian.degreeMultiplier L u := by
  rw [sc_dmul]
  congr 1
  funext l
  exact Real.mul_self_sqrt (hu l)

lemma sc_dmul_zero (L : ℕ) (u v : ℕ → ℝ) (huv : ∀ l, u l * v l = 0) :
    SphereLib.Slepian.degreeMultiplier L u * SphereLib.Slepian.degreeMultiplier L v = 0 := by
  rw [sc_dmul L u v]
  have h : (fun l => u l * v l) = fun _ => (0 : ℝ) := funext fun l => huv l
  rw [h, SphereLib.Slepian.degreeMultiplier]
  simp

lemma sc_gram_add (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω) :
    SphereLib.Slepian.regionGram Ω L + SphereLib.Slepian.regionGram Ωᶜ L = 1 := by
  have h := SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity.pgG_union L Ω Ωᶜ hΩ hΩ.compl
    disjoint_compl_right
  rw [Set.union_compl_self, SphereLib.Internal.CapMoments.SeparatedRegionMomentAdditivity.pgG_univ] at h
  exact h.symm

lemma sc_gram_herm (Ω : Set (ℝ × ℝ)) (L : ℕ) :
    (SphereLib.Slepian.regionGram Ω L).conjTranspose = SphereLib.Slepian.regionGram Ω L :=
  SphereLib.Internal.CapMoments.PatchGramHermitian.patchherm_gram_isHermitian
    (SphereLib.Slepian.sphericalHarmonic) (fun θ φ => Ω.indicator (fun _ => (1 : ℝ)) (θ, φ))

lemma sc_core {n : Type} [Fintype n] [DecidableEq n]
    (X Y S T G Gc B : Matrix n n ℂ)
    (hG : G.conjTranspose = G) (hGc : Gc = 1 - G)
    (hSS : S * S = X) (hTT : T * T = Y) (hXY : X * Y = 0)
    (hSh : S.conjTranspose = S) (hTh : T.conjTranspose = T)
    (hB : B = S * G * T) :
    (X * Gc * Y * G).trace = -((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) := by
  have hm : X * Gc * Y * G = X * Y * G - X * G * Y * G := by
    rw [hGc, mul_sub, mul_one, sub_mul, sub_mul]
  have htr : (X * Gc * Y * G).trace = (X * Y * G).trace - (X * G * Y * G).trace := by
    rw [hm, Matrix.trace_sub]
  have hz : (X * Y * G).trace = 0 := by
    rw [hXY, zero_mul, Matrix.trace_zero]
  have q3 : B.conjTranspose = T * G * S := by
    rw [hB]
    simp only [Matrix.conjTranspose_mul, hTh, hG, hSh, ← Matrix.mul_assoc]
  have p3 : (X * G * Y * G).trace = (B * B.conjTranspose).trace := by
    rw [← hSS, ← hTT, q3, hB]
    have e1 : S * S * G * (T * T) * G = S * (S * G * T * T * G) := by
      simp only [← Matrix.mul_assoc]
    have e2 : S * G * T * (T * G * S) = S * G * T * T * G * S := by
      simp only [← Matrix.mul_assoc]
    rw [e1, e2]
    exact Matrix.trace_mul_comm S (S * G * T * T * G)
  have p4 : (B * B.conjTranspose).trace = ((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) := sc_trace_star B
  rw [htr, hz, p3, p4]
  ring

theorem main (Ω : Set (ℝ × ℝ)) (L : ℕ) (f g : ℕ → ℝ)
    (hΩ : MeasurableSet Ω) (hf : ∀ l, 0 ≤ f l) (hg : ∀ l, 0 ≤ g l) (hfg : ∀ l, f l * g l = 0) :
    let B : Matrix (SphereLib.Slepian.HarmonicIndex L) (SphereLib.Slepian.HarmonicIndex L) ℂ :=
      SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (f l)) * SphereLib.Slepian.regionGram Ω L *
        SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (g l))
    (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L g * SphereLib.Slepian.regionGram Ω L).trace =
      -((∑ a, ∑ b, ‖B a b‖ ^ 2 : ℝ) : ℂ) := by
  show (SphereLib.Slepian.degreeMultiplier L f * SphereLib.Slepian.regionGram Ωᶜ L *
        SphereLib.Slepian.degreeMultiplier L g * SphereLib.Slepian.regionGram Ω L).trace =
      -((∑ a, ∑ b,
        ‖(SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (f l)) *
          SphereLib.Slepian.regionGram Ω L *
          SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (g l))) a b‖ ^ 2 : ℝ) : ℂ)
  have hGc : SphereLib.Slepian.regionGram Ωᶜ L = 1 - SphereLib.Slepian.regionGram Ω L :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sc_gram_add Ω L hΩ))
  refine sc_core
    (X := SphereLib.Slepian.degreeMultiplier L f)
    (Y := SphereLib.Slepian.degreeMultiplier L g)
    (S := SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (f l)))
    (T := SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (g l)))
    (G := SphereLib.Slepian.regionGram Ω L)
    (Gc := SphereLib.Slepian.regionGram Ωᶜ L)
    (B := SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (f l)) *
      SphereLib.Slepian.regionGram Ω L *
      SphereLib.Slepian.degreeMultiplier L (fun l => Real.sqrt (g l)))
    ?_ hGc ?_ ?_ ?_ ?_ ?_ rfl
  · exact sc_gram_herm Ω L
  · exact sc_sqrt_sq L f hf
  · exact sc_sqrt_sq L g hg
  · exact sc_dmul_zero L f g hfg
  · exact sc_star_dmul L (fun l => Real.sqrt (f l))
  · exact sc_star_dmul L (fun l => Real.sqrt (g l))


end SphereLib.Internal.Crossing.DisjointMultiplierTraceBound
