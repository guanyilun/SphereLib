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
import SphereLib.Analysis.MomentsToCount
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Slepian.PlungeLaw
import SphereLib.Slepian.SphereOperator
import SphereLib.Slepian.GeneralVariance
import SphereLib.Slepian.Zones
import SphereLib.Slepian.SpinBlocks
import SphereLib.Slepian.Internal.SpectrumInUnit
import SphereLib.Slepian.Internal.SpectrumInUnit.Defs
import SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad

/-! Machine-found proof (Lean service goal ZH0_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.Spectrum.Proof

theorem main : ∀ Θ₁ Θ₂ : ℝ, 0 ≤ Θ₁ → Θ₁ ≤ Θ₂ → Θ₂ ≤ Real.pi → ∀ (L m : ℕ) (i : Fin (L + 1 - m)),
  0 ≤ (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i ∧
    (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i ≤ 1 := by
  intro Θ₁ Θ₂ hΘ₁ hΘ₁₂ hΘ₂ L m i
  let ι := Fin (L + 1 - m)
  let f : ι → ℝ → ℝ := fun j => SphereLib.Slepian.assocLegendreN (m + j.val) m
  have hf (j : ι) : Continuous (f j) :=
    SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous _ _
  have hα : -1 ≤ Real.cos Θ₂ := Real.neg_one_le_cos Θ₂
  have hβ : Real.cos Θ₁ ≤ 1 := Real.cos_le_one Θ₁
  have hαβ : Real.cos Θ₂ ≤ Real.cos Θ₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hΘ₁ hΘ₂ hΘ₁₂
  have hG : SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f (-1) 1 =
      (1 : Matrix ι ι ℂ) := by
    ext j k
    change ((∫ x in (-1 : ℝ)..1, f j x * f k x : ℝ) : ℂ) = _
    rw [SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_full _ _ _ (by omega) (by omega),
      Matrix.one_apply]
    have h : m + j.val = m + k.val ↔ j = k :=
      ⟨fun hjk => Fin.ext (Nat.add_left_cancel hjk), fun hjk => by rw [hjk]⟩
    rw [if_congr h rfl rfl]
    split_ifs <;> simp
  let hA := SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m
  let c : ι → ℂ := ⇑(hA.eigenvectorBasis i)
  let g : ℝ → ℝ := fun x => ‖∑ j, c j * (f j x : ℂ)‖ ^ 2
  have hnorm : (∫ x in (-1 : ℝ)..1, g x) = 1 := by
    rw [← SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad.main f hf (-1) 1 c, hG,
      Matrix.one_mulVec]
    rw [dotProduct_comm]
    change RCLike.re (dotProduct (hA.eigenvectorBasis i).ofLp
      (star (hA.eigenvectorBasis i).ofLp)) = 1
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    change RCLike.re (inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)) = 1
    rw [inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hcont : Continuous g := by
    dsimp [g]
    fun_prop
  have hleft : 0 ≤ ∫ x in (-1 : ℝ)..Real.cos Θ₂, g x :=
    intervalIntegral.integral_nonneg hα (fun x _ => sq_nonneg _)
  have hright : 0 ≤ ∫ x in Real.cos Θ₁..1, g x :=
    intervalIntegral.integral_nonneg hβ (fun x _ => sq_nonneg _)
  have hsplitA : (∫ x in (-1 : ℝ)..Real.cos Θ₂, g x) +
      (∫ x in Real.cos Θ₂..Real.cos Θ₁, g x) = ∫ x in (-1 : ℝ)..Real.cos Θ₁, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1 : ℝ) (Real.cos Θ₂))
      (hcont.intervalIntegrable (Real.cos Θ₂) (Real.cos Θ₁))
  have hsplitB : (∫ x in (-1 : ℝ)..Real.cos Θ₁, g x) +
      (∫ x in Real.cos Θ₁..1, g x) = ∫ x in (-1 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1 : ℝ) (Real.cos Θ₁))
      (hcont.intervalIntegrable (Real.cos Θ₁) (1 : ℝ))
  have hsplit : (∫ x in (-1 : ℝ)..Real.cos Θ₂, g x) +
      (∫ x in Real.cos Θ₂..Real.cos Θ₁, g x) +
      (∫ x in Real.cos Θ₁..1, g x) = ∫ x in (-1 : ℝ)..1, g x := by
    linarith
  have hentry : SphereLib.Slepian.zoneBlock Θ₁ Θ₂ L m =
      SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f (Real.cos Θ₂) (Real.cos Θ₁) := by
    ext j k
    simp only [SphereLib.Slepian.zoneBlock, Matrix.sub_apply,
      SphereLib.Slepian.capBlock, SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram]
    rw [← Complex.ofReal_sub]
    congr 1
    have hF : Continuous (fun x : ℝ => f j x * f k x) := (hf j).mul (hf k)
    have hs : (∫ x in Real.cos Θ₂..Real.cos Θ₁, f j x * f k x) +
        (∫ x in Real.cos Θ₁..(1 : ℝ), f j x * f k x) =
        ∫ x in Real.cos Θ₂..(1 : ℝ), f j x * f k x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (Real.cos Θ₂) (Real.cos Θ₁))
        (hF.intervalIntegrable (Real.cos Θ₁) (1 : ℝ))
    linarith
  have hvec (v : ι → ℂ) : (SphereLib.Slepian.zoneBlock Θ₁ Θ₂ L m).mulVec v =
      (SphereLib.Slepian.Internal.SpectrumInUnit.Defs.h0Gram f (Real.cos Θ₂)
        (Real.cos Θ₁)).mulVec v := by
    rw [hentry]
  have heig : hA.eigenvalues i =
      ∫ x in Real.cos Θ₂..Real.cos Θ₁, g x := by
    rw [hA.eigenvalues_eq, hvec]
    exact SphereLib.Slepian.Internal.SpectrumInUnit.GramQuad.main f hf
      (Real.cos Θ₂) (Real.cos Θ₁) c
  change 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1
  rw [heig]
  refine ⟨intervalIntegral.integral_nonneg hαβ (fun _ _ => sq_nonneg _), ?_⟩
  linarith [hnorm, hsplit, hleft, hright]


end SphereLib.Slepian.Internal.Zones.Spectrum.Proof
