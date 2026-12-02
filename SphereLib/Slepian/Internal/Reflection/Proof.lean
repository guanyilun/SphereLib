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
import SphereLib.Slepian.Internal.BulkVariance.EquatorValues
import SphereLib.Slepian.Internal.CapFormBound.Proof
import SphereLib.Slepian.Internal.TotalVariance.Orthonormal
import SphereLib.Slepian.Internal.Reflection.Spectrum

/-! The proof of `Reflection`. -/

namespace SphereLib.Slepian.Internal.Reflection.Proof

theorem assoc_product_parity (L m : ℕ) (i j : Fin (L + 1 - m)) (x : ℝ) :
    SphereLib.Slepian.assocLegendreN (m + i.val) m (-x) *
        SphereLib.Slepian.assocLegendreN (m + j.val) m (-x) =
      (-1 : ℝ) ^ (i.val + j.val) *
        (SphereLib.Slepian.assocLegendreN (m + i.val) m x *
          SphereLib.Slepian.assocLegendreN (m + j.val) m x) := by
  have hi : m ≤ m + i.val := Nat.le_add_right m i.val
  have hj : m ≤ m + j.val := Nat.le_add_right m j.val
  rw [SphereLib.Slepian.Internal.BulkVariance.EquatorValues.ev_parity (m + i.val) m x hi,
    SphereLib.Slepian.Internal.BulkVariance.EquatorValues.ev_parity (m + j.val) m x hj]
  have hsubi : m + i.val - m = i.val := Nat.add_sub_cancel_left m i.val
  have hsubj : m + j.val - m = j.val := Nat.add_sub_cancel_left m j.val
  rw [hsubi, hsubj, pow_add]
  ring

theorem capBlock_reflect_entry (Θ : ℝ) (L m : ℕ) (i j : Fin (L + 1 - m)) :
    SphereLib.Slepian.capBlock (Real.pi - Θ) L m i j =
      (((-1 : ℝ) ^ (i.val + j.val) : ℝ) : ℂ) *
        (1 - SphereLib.Slepian.capBlock Θ L m) i j := by
  let f : ℝ → ℝ := fun x =>
    SphereLib.Slepian.assocLegendreN (m + i.val) m x *
      SphereLib.Slepian.assocLegendreN (m + j.val) m x
  let c : ℝ := Real.cos Θ
  have hfi : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN (m + i.val) m x) :=
    SphereLib.Slepian.Internal.CapFormBound.Proof.capform_assoc_cont L m i
  have hfj : Continuous (fun x : ℝ => SphereLib.Slepian.assocLegendreN (m + j.val) m x) :=
    SphereLib.Slepian.Internal.CapFormBound.Proof.capform_assoc_cont L m j
  have hf : Continuous f := by
    exact hfi.mul hfj
  have hfullRaw : (∫ x in (-1 : ℝ)..1, f x) =
      (if m + i.val = m + j.val then 1 else 0) := by
    simpa [f] using
      (SphereLib.Slepian.Internal.TotalVariance.Orthonormal.main (m + i.val) (m + j.val) m
        (Nat.le_add_right m i.val) (Nat.le_add_right m j.val))
  have hij : m + i.val = m + j.val ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (Nat.add_left_cancel h)
    · intro h
      simp [h]
  have hfull : (∫ x in (-1 : ℝ)..1, f x) = (if i = j then 1 else 0) := by
    rw [hfullRaw, if_congr hij rfl rfl]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable (-1) c) (hf.intervalIntegrable c 1)
  rw [hfull] at hsplit
  have hcompl : (∫ x in (-1 : ℝ)..c, f x) =
      (if i = j then 1 else 0) - ∫ x in c..1, f x := by
    linarith
  have hpar (x : ℝ) : f (-x) = (-1 : ℝ) ^ (i.val + j.val) * f x := by
    simpa [f] using assoc_product_parity L m i j x
  have hchange : (∫ x in (-c : ℝ)..1, f x) =
      (-1 : ℝ) ^ (i.val + j.val) * (∫ x in (-1 : ℝ)..c, f x) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (-1 : ℝ)) (b := c)
    have hchange0 : (∫ x in (-c : ℝ)..1, f x) = (∫ x in (-1 : ℝ)..c, f (-x)) := by
      simpa only [neg_neg] using hcomp.symm
    rw [hchange0, intervalIntegral.integral_congr (fun x _ => hpar x),
      intervalIntegral.integral_const_mul]
  have hmatrix : (1 - SphereLib.Slepian.capBlock Θ L m) i j =
      ((∫ x in (-1 : ℝ)..c, f x : ℝ) : ℂ) := by
    rw [Matrix.sub_apply, Matrix.one_apply, SphereLib.Slepian.capBlock]
    change (if i = j then (1 : ℂ) else 0) -
        ((∫ x in c..1, f x : ℝ) : ℂ) =
      ((∫ x in (-1 : ℝ)..c, f x : ℝ) : ℂ)
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hcompl
    have hdelta : (if i = j then (1 : ℂ) else 0) =
        ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      by_cases hij' : i = j <;> simp [hij']
    rw [hdelta, ← Complex.ofReal_sub]
    exact hcast.symm
  change ((∫ x in Real.cos (Real.pi - Θ)..1, f x : ℝ) : ℂ) =
    (((-1 : ℝ) ^ (i.val + j.val) : ℝ) : ℂ) *
      (1 - SphereLib.Slepian.capBlock Θ L m) i j
  rw [Real.cos_pi_sub, hchange, hmatrix, ← Complex.ofReal_mul]

theorem capBlock_reflect_matrix (Θ : ℝ) (L m : ℕ) :
    SphereLib.Slepian.capBlock (Real.pi - Θ) L m =
      (Matrix.diagonal (fun i : Fin (L + 1 - m) => (-1 : ℂ) ^ i.val) *
        (1 - SphereLib.Slepian.capBlock Θ L m)) *
        Matrix.diagonal (fun i : Fin (L + 1 - m) => (-1 : ℂ) ^ i.val) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, capBlock_reflect_entry]
  have hsign : (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val =
      (((-1 : ℝ) ^ (i.val + j.val) : ℝ) : ℂ) := by
    norm_cast
    rw [← pow_add]
  calc
    (((-1 : ℝ) ^ (i.val + j.val) : ℝ) : ℂ) *
        (1 - SphereLib.Slepian.capBlock Θ L m) i j =
      ((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val) *
        (1 - SphereLib.Slepian.capBlock Θ L m) i j := by rw [hsign]
    _ = (-1 : ℂ) ^ i.val * (1 - SphereLib.Slepian.capBlock Θ L m) i j *
        (-1 : ℂ) ^ j.val := by ring

def rbsign (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal (fun i : Fin k => (-1 : ℂ) ^ i.val)

theorem rb_reflect_matrix (Θ : ℝ) (L m : ℕ) :
    SphereLib.Slepian.capBlock (Real.pi - Θ) L m
      = (rbsign (L + 1 - m) * (1 - SphereLib.Slepian.capBlock Θ L m)) * rbsign (L + 1 - m) :=
  capBlock_reflect_matrix Θ L m

theorem rb_sign_sq (k : ℕ) : rbsign k * rbsign k = 1 := by
  have h1 : rbsign k * rbsign k
      = Matrix.diagonal (fun i : Fin k => ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val)) := by
    simp [rbsign, Matrix.diagonal_mul_diagonal]
  have h2 : (fun i : Fin k => ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val)) = fun i => (1 : ℂ) := by
    funext i
    calc ((-1 : ℂ) ^ i.val) * ((-1 : ℂ) ^ i.val) = ((-1 : ℂ) ^ i.val) ^ 2 := (pow_two _).symm
      _ = (-1 : ℂ) ^ (2 * i.val) := by rw [← pow_mul, mul_comm]
      _ = ((-1 : ℂ) ^ 2) ^ i.val := by rw [pow_mul]
      _ = (1 : ℂ) := by rw [neg_one_sq, one_pow]
  rw [h1, h2, Matrix.diagonal_one]

theorem rb_star_sign (k : ℕ) : star (rbsign k) = rbsign k := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [rbsign]
  · simp [rbsign, h, Ne.symm h]

theorem main : ∀ (Θ : ℝ) (L m : ℕ) (ε : ℝ),
  SphereLib.Slepian.blockPlunge (Real.pi - Θ) L m ε = SphereLib.Slepian.blockPlunge Θ L m ε := by
  intro Θ L m ε
  have hrefl : SphereLib.Slepian.capBlock (Real.pi - Θ) L m
      = rbsign (L + 1 - m) * (1 - SphereLib.Slepian.capBlock Θ L m)
          * star (rbsign (L + 1 - m)) := by
    rw [rb_reflect_matrix Θ L m, rb_star_sign]
  have hU1 : rbsign (L + 1 - m) * star (rbsign (L + 1 - m)) = 1 := by
    rw [rb_star_sign]
    exact rb_sign_sq (L + 1 - m)
  have hU2 : star (rbsign (L + 1 - m)) * rbsign (L + 1 - m) = 1 := by
    rw [rb_star_sign]
    exact rb_sign_sq (L + 1 - m)
  have h184 := SphereLib.Slepian.Internal.Reflection.Spectrum.main (Fin (L + 1 - m))
    (SphereLib.Slepian.capBlock Θ L m) (SphereLib.Slepian.capBlock (Real.pi - Θ) L m)
    (rbsign (L + 1 - m))
    (SphereLib.Slepian.capBlock_isHermitian Θ L m)
    (SphereLib.Slepian.capBlock_isHermitian (Real.pi - Θ) L m)
    hrefl hU1 hU2 ε
  exact h184.2.symm


end SphereLib.Slepian.Internal.Reflection.Proof
