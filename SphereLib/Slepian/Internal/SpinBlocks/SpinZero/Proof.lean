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
import SphereLib.Slepian.ZonePlungeLaw

/-! Machine-found proof (Lean service goal SPIN0_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.SpinBlocks.SpinZero.Proof

theorem spin0_scale (l : ℕ) :
    Real.sqrt ((2 * (l : ℝ) + 1) / 2) * Real.sqrt (2 / (2 * (l : ℝ) + 1)) = 1 := by
  have hpos : (0 : ℝ) < (2 * (l : ℝ) + 1) / 2 := by positivity
  have hinv : (2 : ℝ) / (2 * (l : ℝ) + 1) = ((2 * (l : ℝ) + 1) / 2)⁻¹ := by field_simp
  rw [hinv, ← Real.sqrt_mul (le_of_lt hpos), mul_inv_cancel₀ (ne_of_gt hpos), Real.sqrt_one]

theorem spin0_scale_pair (l : ℕ) (x : ℝ) :
    Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
      (Real.sqrt (2 / (2 * (l : ℝ) + 1)) * x) = x := by
  rw [← mul_assoc, spin0_scale, one_mul]

theorem spin0_sign (m : ℤ) : ((-1 : ℝ) ^ m.natAbs) * ((-1 : ℝ) ^ m.natAbs) = 1 := by
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem spin0_smallD_nonneg (m : ℤ) (hm : 0 ≤ m) (l : ℕ) (hml : m.natAbs ≤ l)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Wigner.smallD l m 0 θ =
      (((-1 : ℝ) ^ m.natAbs) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) := by
  have h := SphereLib.Wigner.smallD_eq_assocLegendre l m.natAbs θ hml hθ hθ'
  have hmeq : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg hm
  rw [hmeq] at h
  exact h

theorem spin0_smallD_nonpos (m : ℤ) (hm : m ≤ 0) (l : ℕ) (hml : m.natAbs ≤ l)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Wigner.smallD l m 0 θ =
      ((1 : ℝ) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) := by
  have hneg : -((m.natAbs : ℕ) : ℤ) = m :=
    (Int.eq_neg_natAbs_of_nonpos hm).symm
  have h1 := SphereLib.Wigner.smallD_neg l ((m.natAbs : ℕ) : ℤ) (0 : ℤ) θ
  rw [neg_zero, Int.sub_zero, Int.natAbs_natCast] at h1
  have h2 : SphereLib.Wigner.smallD l ((m.natAbs : ℕ) : ℤ) 0 θ =
      (((-1 : ℝ) ^ m.natAbs) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) :=
    SphereLib.Wigner.smallD_eq_assocLegendre l m.natAbs θ hml hθ hθ'
  rw [h2] at h1
  rw [hneg] at h1
  have h3 : ((-1 : ℝ) ^ m.natAbs) *
      ((((-1 : ℝ) ^ m.natAbs) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) =
      (((1 : ℝ) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) := by
    have key : ((-1 : ℝ) ^ m.natAbs) *
        ((((-1 : ℝ) ^ m.natAbs) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
          SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) =
        ((((-1 : ℝ) ^ m.natAbs) * ((-1 : ℝ) ^ m.natAbs)) *
          Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
          SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) := by ring
    rw [key, spin0_sign, one_mul]
  rw [← h3]
  exact h1

theorem spin0_fun_nonneg (m : ℤ) (hm : 0 ≤ m) (l : ℕ) (hml : m.natAbs ≤ l)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Slepian.spinFun 0 m l θ =
      ((-1 : ℝ) ^ m.natAbs) * SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) := by
  simp only [SphereLib.Slepian.spinFun, Nat.cast_zero, neg_zero]
  rw [spin0_smallD_nonneg m hm l hml θ hθ hθ']
  have rearr : Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
      ((((-1 : ℝ) ^ m.natAbs) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) =
      ((-1 : ℝ) ^ m.natAbs) *
        (Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
          (Real.sqrt (2 / (2 * (l : ℝ) + 1)) *
            SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ))) := by ring
  rw [rearr, spin0_scale_pair]

theorem spin0_fun_nonpos (m : ℤ) (hm : m ≤ 0) (l : ℕ) (hml : m.natAbs ≤ l)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Slepian.spinFun 0 m l θ =
      (1 : ℝ) * SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) := by
  simp only [SphereLib.Slepian.spinFun, Nat.cast_zero, neg_zero]
  rw [spin0_smallD_nonpos m hm l hml θ hθ hθ']
  have rearr : Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
      (((1 : ℝ) * Real.sqrt (2 / (2 * (l : ℝ) + 1))) *
        SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) =
      (1 : ℝ) *
        (Real.sqrt ((2 * (l : ℝ) + 1) / 2) *
          (Real.sqrt (2 / (2 * (l : ℝ) + 1)) *
            SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ))) := by ring
  rw [rearr, spin0_scale_pair]

theorem spin0_prod (m : ℤ) (l k : ℕ) (hml : m.natAbs ≤ l) (hmk : m.natAbs ≤ k)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) :
    SphereLib.Slepian.spinFun 0 m l θ * SphereLib.Slepian.spinFun 0 m k θ =
      SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) *
      SphereLib.Slepian.assocLegendreN k m.natAbs (Real.cos θ) := by
  by_cases hm : 0 ≤ m
  · rw [spin0_fun_nonneg m hm l hml θ hθ hθ', spin0_fun_nonneg m hm k hmk θ hθ hθ']
    have key : ((-1 : ℝ) ^ m.natAbs) * SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) *
        (((-1 : ℝ) ^ m.natAbs) * SphereLib.Slepian.assocLegendreN k m.natAbs (Real.cos θ)) =
        (((-1 : ℝ) ^ m.natAbs) * ((-1 : ℝ) ^ m.natAbs)) *
          (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) *
            SphereLib.Slepian.assocLegendreN k m.natAbs (Real.cos θ)) := by ring
    rw [key, spin0_sign, one_mul]
  · have hm' : m ≤ 0 := by omega
    rw [spin0_fun_nonpos m hm' l hml θ hθ hθ', spin0_fun_nonpos m hm' k hmk θ hθ hθ']
    have key : ((1 : ℝ) * SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ)) *
        ((1 : ℝ) * SphereLib.Slepian.assocLegendreN k m.natAbs (Real.cos θ)) =
        ((1 : ℝ) * (1 : ℝ)) *
          (SphereLib.Slepian.assocLegendreN l m.natAbs (Real.cos θ) *
            SphereLib.Slepian.assocLegendreN k m.natAbs (Real.cos θ)) := by ring
    rw [key, one_mul, one_mul]

theorem spin0_filter_count {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (ε : ℝ) :
    (Finset.univ.filter (fun i : n => ε < hA.eigenvalues i ∧ hA.eigenvalues i < 1 - ε)).card =
      Multiset.card ((A.charpoly.roots.map RCLike.re).filter (fun t : ℝ => ε < t ∧ t < 1 - ε)) :=
  SphereLib.Slepian.Internal.SphereOperator.Proof.sph_card_filter_eigenvalues A hA
    (fun t : ℝ => ε < t ∧ t < 1 - ε)

theorem main (Θ : ℝ) (L : ℕ) (m : ℤ) (ε : ℝ) (hΘ0 : 0 ≤ Θ) (hΘpi : Θ ≤ Real.pi) :
    SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε = SphereLib.Slepian.blockPlunge Θ L m.natAbs ε := by
  have hstart : SphereLib.Slepian.spinStart 0 m = m.natAbs := by
    simp [SphereLib.Slepian.spinStart]
  have hle : m.natAbs ≤ SphereLib.Slepian.spinStart 0 m := by rw [hstart]
  have hk : L + 1 - SphereLib.Slepian.spinStart 0 m = L + 1 - m.natAbs := by rw [hstart]
  have hentry : SphereLib.Slepian.spinBlock 0 Θ L m =
      (SphereLib.Slepian.capBlock Θ L m.natAbs).submatrix (finCongr hk) (finCongr hk) := by
    refine Matrix.ext (fun i j => ?_)
    simp only [Matrix.submatrix_apply, SphereLib.Slepian.spinBlock, SphereLib.Slepian.capBlock]
    rw [Complex.ofReal_inj]
    have hiv : ((finCongr hk) i : ℕ) = (i : ℕ) := finCongr_apply_coe hk i
    have hjv : ((finCongr hk) j : ℕ) = (j : ℕ) := finCongr_apply_coe hk j
    have hieq : m.natAbs + ((finCongr hk) i : ℕ) =
        SphereLib.Slepian.spinStart 0 m + (i : ℕ) := by
      rw [hiv]
      exact congrArg (fun t : ℕ => t + (i : ℕ)) hstart.symm
    have hjeq : m.natAbs + ((finCongr hk) j : ℕ) =
        SphereLib.Slepian.spinStart 0 m + (j : ℕ) := by
      rw [hjv]
      exact congrArg (fun t : ℕ => t + (j : ℕ)) hstart.symm
    rw [hieq, hjeq]
    have hprod : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
        SphereLib.Slepian.spinFun 0 m (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) θ *
          SphereLib.Slepian.spinFun 0 m (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) θ =
        SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) m.natAbs
            (Real.cos θ) *
          SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) m.natAbs
            (Real.cos θ) := by
      intro θ hθ hθ'
      exact spin0_prod m (SphereLib.Slepian.spinStart 0 m + (i : ℕ))
        (SphereLib.Slepian.spinStart 0 m + (j : ℕ))
        (by omega) (by omega) θ hθ hθ'
    have hcongr : (∫ θ in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun 0 m (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) θ *
            SphereLib.Slepian.spinFun 0 m (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) θ *
            Real.sin θ) =
        ∫ θ in (0 : ℝ)..Θ,
          SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) m.natAbs
              (Real.cos θ) *
            SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) m.natAbs
              (Real.cos θ) *
            Real.sin θ := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      have hθb : (0 : ℝ) ≤ θ ∧ θ ≤ Θ := by
        have hmem : θ ∈ Set.uIcc (0 : ℝ) Θ := hθ
        rw [Set.uIcc_of_le hΘ0] at hmem
        exact Set.mem_Icc.mp hmem
      rw [hprod θ hθb.1 (le_trans hθb.2 hΘpi)]
    have hsub : (∫ θ in (0 : ℝ)..Θ,
          SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) m.natAbs
              (Real.cos θ) *
            SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) m.natAbs
              (Real.cos θ) *
            Real.sin θ) =
        ∫ x in Real.cos Θ..1,
          SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) m.natAbs x *
            SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) m.natAbs
              x :=
      SphereLib.Slepian.Internal.SphereOperator.Proof.sph_cos_subst
        (fun x => SphereLib.Slepian.assocLegendreN
            (SphereLib.Slepian.spinStart 0 m + (i : ℕ)) m.natAbs x *
          SphereLib.Slepian.assocLegendreN (SphereLib.Slepian.spinStart 0 m + (j : ℕ)) m.natAbs x)
        Θ
        (Continuous.mul (SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous _ _)
          (SphereLib.Slepian.Internal.SpectrumInUnit.h0_assoc_continuous _ _))
    rw [hcongr, hsub]
  have hchar : (SphereLib.Slepian.spinBlock 0 Θ L m).charpoly =
      (SphereLib.Slepian.capBlock Θ L m.natAbs).charpoly := by
    rw [hentry]
    have hcm := SphereLib.Slepian.Internal.SphereOperator.Proof.sph_charmatrix_submatrix
      (SphereLib.Slepian.capBlock Θ L m.natAbs) (finCongr hk)
    simp only [Matrix.charpoly, hcm, Matrix.det_submatrix_equiv_self]
  have hcount_spin : SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε =
      Multiset.card (((SphereLib.Slepian.spinBlock 0 Θ L m).charpoly.roots.map RCLike.re).filter
        (fun t : ℝ => ε < t ∧ t < 1 - ε)) := by
    have h : SphereLib.Slepian.spinBlockPlunge 0 Θ L m ε =
        (Finset.univ.filter (fun i =>
          ε < (SphereLib.Slepian.spinBlock_isHermitian 0 Θ L m).eigenvalues i ∧
          (SphereLib.Slepian.spinBlock_isHermitian 0 Θ L m).eigenvalues i < 1 - ε)).card := rfl
    rw [h]
    exact spin0_filter_count (SphereLib.Slepian.spinBlock 0 Θ L m)
      (SphereLib.Slepian.spinBlock_isHermitian 0 Θ L m) ε
  have hcount_cap : SphereLib.Slepian.blockPlunge Θ L m.natAbs ε =
      Multiset.card (((SphereLib.Slepian.capBlock Θ L m.natAbs).charpoly.roots.map
        RCLike.re).filter (fun t : ℝ => ε < t ∧ t < 1 - ε)) := by
    have h : SphereLib.Slepian.blockPlunge Θ L m.natAbs ε =
        (Finset.univ.filter (fun i =>
          ε < (SphereLib.Slepian.capBlock_isHermitian Θ L m.natAbs).eigenvalues i ∧
          (SphereLib.Slepian.capBlock_isHermitian Θ L m.natAbs).eigenvalues i < 1 - ε)).card := rfl
    rw [h]
    exact spin0_filter_count (SphereLib.Slepian.capBlock Θ L m.natAbs)
      (SphereLib.Slepian.capBlock_isHermitian Θ L m.natAbs) ε
  rw [hcount_spin, hcount_cap, hchar]


end SphereLib.Slepian.Internal.SpinBlocks.SpinZero.Proof
