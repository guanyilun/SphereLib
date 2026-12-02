import Mathlib
import SphereLib.Legendre.Basic
import SphereLib.Slepian.Threshold
import SphereLib.Slepian.VarianceCount
import SphereLib.Wigner.ThreeJ
import SphereLib.Legendre.Recurrence
import SphereLib.Wigner.SpecialValues
import SphereLib.Wigner.Flip
import SphereLib.Legendre.Orthogonality
import SphereLib.Legendre.Norm
import SphereLib.Spectral.ThresholdShift
import SphereLib.Slepian.CapBlocks
import SphereLib.Slepian.CapPlungeHypotheses
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs

/-! The proof of `BulkVariance.WkbEnergy.Gronwall`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Gronwall

theorem weForwardAux (E : ℝ → ℝ) (a b C ε : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hE : ∀ x ∈ Set.Icc a b, 0 ≤ E x)
    (hD : ∀ x ∈ Set.Icc a b,
      DifferentiableAt ℝ E x ∧ |deriv E x| ≤ C * (E x + ε)) :
    ∀ x ∈ Set.Icc a b, E x ≤ (E a + ε) * Real.exp (C * (x - a)) := by
  let G : ℝ → ℝ := fun x => E x + ε
  have hbase : ∀ x ∈ Set.Icc a b, HasDerivAt G (deriv E x) x := by
    intro x hx
    have hd := (hD x hx).1.hasDerivAt
    simpa [G] using hd.add_const ε
  have hdiff : DifferentiableOn ℝ G (Set.Icc a b) := by
    intro x hx
    exact (hbase x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn G (Set.Icc a b) := hdiff.continuousOn
  have hwithin : ∀ x ∈ Set.Ico a b, HasDerivWithinAt G (deriv G x) (Set.Ici x) x := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hb := hbase x hx'
    have heq : deriv G x = deriv E x := hb.deriv
    rw [heq]
    exact hb.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ‖deriv G x‖ ≤ C * ‖G x‖ := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hb := hbase x hx'
    have hGnonneg : 0 ≤ G x := by
      dsimp [G]
      linarith [hE x hx', hε]
    have hGnorm : ‖G x‖ = E x + ε := by
      calc
        ‖G x‖ = |G x| := Real.norm_eq_abs (G x)
        _ = G x := abs_of_nonneg hGnonneg
        _ = E x + ε := rfl
    calc
      ‖deriv G x‖ = |deriv E x| := by rw [hb.deriv, Real.norm_eq_abs]
      _ ≤ C * (E x + ε) := (hD x hx').2
      _ = C * ‖G x‖ := by rw [hGnorm]
  have hGa : ‖G a‖ = E a + ε := by
    have hGa_nonneg : 0 ≤ G a := by
      dsimp [G]
      exact add_nonneg (hE a ⟨le_rfl, hab⟩) hε
    calc
      ‖G a‖ = |G a| := Real.norm_eq_abs (G a)
      _ = G a := abs_of_nonneg hGa_nonneg
      _ = E a + ε := rfl
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := G) (δ := E a + ε) (K := C) (ε := 0) (a := a) (b := b)
    hcont hwithin (le_of_eq hGa) (by
      intro x hx
      simpa using hbound x hx)
  intro x hx
  have hGnonneg : 0 ≤ G x := by
    dsimp [G]
    linarith [hE x hx, hε]
  have hGnorm : ‖G x‖ = E x + ε := by
    calc
      ‖G x‖ = |G x| := Real.norm_eq_abs (G x)
      _ = G x := abs_of_nonneg hGnonneg
      _ = E x + ε := rfl
  calc
    E x ≤ G x := by dsimp [G]; linarith [hε]
    _ = ‖G x‖ := hGnorm.symm
    _ ≤ gronwallBound (E a + ε) C 0 (x - a) := hgr x hx
    _ = (E a + ε) * Real.exp (C * (x - a)) := by rw [gronwallBound_ε0]

theorem main : SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weGronwall := by
  intro E a b t₀ C ε hat hb hC hε hE hD t ht
  by_cases ht₀ : t₀ ≤ t
  · have hForward := weForwardAux E t₀ b C ε hb hε
      (fun x hx => hE x ⟨le_trans hat hx.1, hx.2⟩)
      (fun x hx => hD x ⟨le_trans hat hx.1, hx.2⟩)
    have ht' : t ∈ Set.Icc t₀ b := ⟨ht₀, ht.2⟩
    have habs : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr ht₀)
    simpa [habs] using hForward t ht'
  · have htt₀ : t ≤ t₀ := le_of_not_ge ht₀
    let R : ℝ → ℝ := E ∘ (-id)
    have hRnonneg : ∀ s ∈ Set.Icc (-t₀) (-a), 0 ≤ R s := by
      intro s hs
      change 0 ≤ E ((-id) s)
      apply hE ((-id) s)
      constructor
      · have hval : (-id) s = -s := by rfl
        rw [hval]
        linarith [hs.2]
      · have hval : (-id) s = -s := by rfl
        rw [hval]
        linarith [hs.1, hb]
    have hRD : ∀ s ∈ Set.Icc (-t₀) (-a),
        DifferentiableAt ℝ R s ∧ |deriv R s| ≤ C * (R s + ε) := by
      intro s hs
      let x := -s
      have hx : x ∈ Set.Icc a b := by
        constructor
        · dsimp [x]
          linarith [hs.2]
        · dsimp [x]
          linarith [hs.1, hb]
      have hd := hD x hx
      have hEx : HasDerivAt E (deriv E x) x := hd.1.hasDerivAt
      have hneg : HasDerivAt (-id) (-1) s := (hasDerivAt_id s).neg
      have hcomp := hEx.comp s hneg
      have hRbase : HasDerivAt R (-(deriv E x)) s := by
        convert hcomp using 1
        · funext y
          rfl
        · ring
      refine ⟨hRbase.differentiableAt, ?_⟩
      rw [hRbase.deriv]
      simpa [R, x, abs_neg] using hd.2
    have hBackward := weForwardAux R (-t₀) (-a) C ε (by nlinarith [hat]) hε hRnonneg hRD
    have hts : -t ∈ Set.Icc (-t₀) (-a) := by
      constructor <;> linarith [ht.1, htt₀, hat]
    have habs : |t - t₀| = t₀ - t := by
      calc
        |t - t₀| = -(t - t₀) := abs_of_nonpos (sub_nonpos.mpr htt₀)
        _ = t₀ - t := by ring
    have harg : (-t) - (-t₀) = t₀ - t := by ring
    simpa [R, habs, harg] using hBackward (-t) hts


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Gronwall
