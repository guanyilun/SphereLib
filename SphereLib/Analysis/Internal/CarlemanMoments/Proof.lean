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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder
import SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity

/-! The proof of `CarlemanMoments`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.Proof

-- CARL_whole: cyclic kernel product on a box vs. the linear sech-power term.
-- Proof: for n >= 2 this is SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.main (box integral vs.
-- the linear term with the cyclic-product integral over the difference variables),
-- combined with SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.main, which identifies that
-- cyclic-product integral with (1 / 2pi) * int sech(pi xi)^n.  For n = 1 the cyclic
-- product is the constant 1 / (2 pi), the box has volume ell, and the two terms agree
-- exactly, so the error is 0.

noncomputable def carlK : ℝ → ℝ := fun t => 1 / (2 * Real.pi * Real.cosh (t / 2))

theorem carlK_nonneg (t : ℝ) : 0 ≤ carlK t := by
  show 0 ≤ 1 / (2 * Real.pi * Real.cosh (t / 2))
  positivity

-- vertex list: z padded with 0 at the last coordinate (same vertex as `CarlemanMoments.BoundaryRemainder`/`CarlemanMoments.FourierIdentity`/`CarlemanMoments.AffineSlices`)
noncomputable def carlV (n : ℕ) (z : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0

-- cyclic kernel product
noncomputable def carlCyc (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, carlK (x i - x (finRotate n i))

noncomputable def carlF (n : ℕ) (z : Fin (n - 1) → ℝ) : ℝ := carlCyc n (carlV n z)

theorem carlCyc_one (x : Fin 1 → ℝ) : carlCyc 1 x = carlK 0 := by
  have hr : finRotate 1 = Equiv.refl (Fin 1) := finRotate_one
  show (∏ i : Fin 1, carlK (x i - x (finRotate 1 i))) = carlK 0
  rw [hr, Fin.prod_univ_one]
  simp

theorem carlK_zero : carlK 0 = 1 / (2 * Real.pi) := by
  show (1 / (2 * Real.pi * Real.cosh (0 / 2)) : ℝ) = _
  rw [zero_div, Real.cosh_zero, mul_one]

-- constant identity: int_z F z = (1/2pi) * int sech(pi xi)^n  (this is `CarlemanMoments.FourierIdentity`)
theorem carl_const (n : ℕ) (hn : 1 ≤ n) :
    (∫ z : Fin (n - 1) → ℝ, carlF n z)
      = (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n :=
  SphereLib.Analysis.Internal.CarlemanMoments.FourierIdentity.main n hn

-- the case n = 1: the box integral is exactly ell * carlK 0 and so is the linear term
theorem carl_main_one : ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin 1, (1:ℝ) / (2 * Real.pi * Real.cosh ((x i - x (finRotate 1 i)) / 2)))
    - ℓ * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ 1)| ≤ C := by
  refine ⟨0, ?_⟩
  intro ell hell
  have hconst := carl_const 1 (by norm_num)
  have hL : (∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ell),
      ∏ i : Fin 1, (1:ℝ) / (2 * Real.pi * Real.cosh ((x i - x (finRotate 1 i)) / 2)))
      = ell * carlK 0 := by
    have heq : (∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ell),
        ∏ i : Fin 1, (1:ℝ) / (2 * Real.pi * Real.cosh ((x i - x (finRotate 1 i)) / 2)))
        = ∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ell), carlK 0 :=
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall (fun x => carlCyc_one x))
    rw [heq]
    have hvol : MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ell))
        = ENNReal.ofReal ell := by
      rw [MeasureTheory.volume_pi_pi]
      have h1 : (∏ i : Fin 1, MeasureTheory.volume (Set.Icc (0 : ℝ) ell))
          = MeasureTheory.volume (Set.Icc (0 : ℝ) ell) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp
      rw [h1, Real.volume_Icc, sub_zero]
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, hvol,
      ENNReal.toReal_ofReal hell, smul_eq_mul]
  have hR : (∫ z : Fin 0 → ℝ, carlF 1 z) = carlK 0 := by
    have hvol0 : (MeasureTheory.volume :
        MeasureTheory.Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [MeasureTheory.Measure.real_def, MeasureTheory.volume_pi]
      change ENNReal.toReal (MeasureTheory.Measure.pi
        (fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) Set.univ) = 1
      rw [MeasureTheory.Measure.pi_univ]
      simp
    rw [MeasureTheory.integral_unique (μ := MeasureTheory.volume), hvol0, one_smul]
    exact carlCyc_one _
  have hgoal : (∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) ell),
      ∏ i : Fin 1, (1:ℝ) / (2 * Real.pi * Real.cosh ((x i - x (finRotate 1 i)) / 2)))
      - ell * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ 1) = 0 := by
    rw [hL, ← hconst, hR]
    ring
  rw [hgoal, abs_zero]

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ ℓ : ℝ, 0 ≤ ℓ →
  |(∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
      ∏ i : Fin n, 1 / (2 * Real.pi * Real.cosh ((x i - x (finRotate n i)) / 2)))
    - ℓ * (1 / (2 * Real.pi) * ∫ ξ : ℝ, (1 / Real.cosh (Real.pi * ξ)) ^ n)| ≤ C := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    exact carl_main_one
  · have hk2 : 2 ≤ k + 1 := by omega
    obtain ⟨C, hC⟩ := SphereLib.Analysis.Internal.CarlemanMoments.BoundaryRemainder.main (k + 1) hk2
    refine ⟨C, ?_⟩
    intro ell hell
    rw [← carl_const (k + 1) (by omega : 1 ≤ k + 1)]
    exact hC ell hell


end SphereLib.Analysis.Internal.CarlemanMoments.Proof
