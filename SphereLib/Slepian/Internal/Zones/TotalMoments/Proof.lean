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
import SphereLib.Slepian.Internal.Zones.Spectrum.Proof
import SphereLib.Analysis.Internal.ComplementMoments.Proof
import SphereLib.Slepian.Internal.GeneralVariance.Proof
import SphereLib.Slepian.Internal.Zones.Coupling.Proof
import SphereLib.Slepian.Internal.Zones.Reflection.Proof
import SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof

/-! Machine-found proof (Lean service goal ZTOTMOM_whole); see PROVENANCE.md. -/

namespace SphereLib.Slepian.Internal.Zones.TotalMoments.Proof


lemma zt_trace_id {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (k : ℕ) :
    ((A - A * A) ^ k).trace.re
      = ∑ i : Fin N, (hA.eigenvalues i * (1 - hA.eigenvalues i)) ^ k := by
  have h := congrArg Complex.re
    (SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_sub_pow (Fin N) A hA k)
  simp only [Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma zt_sym_trace (Θ : ℝ) (L m n : ℕ) :
    ((SphereLib.Slepian.capBlock Θ L m -
        SphereLib.Slepian.capBlock Θ L m * SphereLib.Slepian.capBlock Θ L m) ^ n).trace.re
      = SphereLib.Slepian.symMoment Θ L m n :=
  zt_trace_id (SphereLib.Slepian.capBlock Θ L m)
    (SphereLib.Slepian.capBlock_isHermitian Θ L m) n

lemma zt_cap_psd (Θ : ℝ) (L m : ℕ) :
    @Matrix.PosSemidef (Fin (L + 1 - m)) ℂ Complex.instRing Complex.partialOrder
      Complex.instStarRing (SphereLib.Slepian.capBlock Θ L m) := by
  refine Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
    (SphereLib.Slepian.capBlock_isHermitian Θ L m) |>.mpr ?_
  intro i
  exact (SphereLib.Slepian.spectrumInUnit Θ L m i).1

lemma zt_zone_psd (Θ₁ Θ₂ : ℝ) (h : 0 ≤ Θ₁) (h' : Θ₁ ≤ Θ₂)
    (h'' : Θ₂ ≤ Real.pi) (L m : ℕ) :
    @Matrix.PosSemidef (Fin (L + 1 - m)) ℂ Complex.instRing Complex.partialOrder
      Complex.instStarRing (SphereLib.Slepian.zoneBlock Θ₁ Θ₂ L m) := by
  refine Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
    (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m) |>.mpr ?_
  intro i
  exact (SphereLib.Slepian.Internal.Zones.Spectrum.Proof.main Θ₁ Θ₂ h h' h'' L m i).1

lemma zt_rb_conj (k : ℕ) :
    (SphereLib.Slepian.Internal.Reflection.Proof.rbsign k).conjTranspose =
      SphereLib.Slepian.Internal.Reflection.Proof.rbsign k :=
  SphereLib.Slepian.Internal.Reflection.Proof.rb_star_sign k

lemma zt_compl_psd (Θ : ℝ) (L m : ℕ) :
    @Matrix.PosSemidef (Fin (L + 1 - m)) ℂ Complex.instRing Complex.partialOrder
      Complex.instStarRing
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) := by
  have hs : (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
      (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) = 1 :=
    SphereLib.Slepian.Internal.Reflection.Proof.rb_sign_sq (L + 1 - m)
  have hreflect := SphereLib.Slepian.Internal.Reflection.Proof.rb_reflect_matrix Θ L m
  have hcalc : (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
      ((SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
        ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) *
        (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))) *
      (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))
      = (1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m := by
    have step1 : (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
        ((SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
          ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) *
          (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))) *
        (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))
        = ((SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
            (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))) *
          (((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m) *
            ((SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)) *
              (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m)))) := by
      noncomm_ring
    rw [step1, hs, one_mul, mul_one]
  have key : (1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ L m
      = SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m) *
          SphereLib.Slepian.capBlock (Real.pi - Θ) L m *
          SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m) := by
    conv_rhs => rw [hreflect]
    exact hcalc.symm
  have h := @Matrix.PosSemidef.conjTranspose_mul_mul_same
    (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ
    Complex.instRing Complex.partialOrder Complex.instStarRing
    (Fin.fintype (L + 1 - m)) (Finite.of_fintype (Fin (L + 1 - m)))
    (SphereLib.Slepian.capBlock (Real.pi - Θ) L m) (zt_cap_psd (Real.pi - Θ) L m)
    (SphereLib.Slepian.Internal.Reflection.Proof.rbsign (L + 1 - m))
  rw [zt_rb_conj] at h
  rw [← key] at h
  exact h

-- per-block estimate from ZMATRIX
lemma zt_perblock (Θ₁ Θ₂ : ℝ) (h₁ : 0 < Θ₁) (h₁₂ : Θ₁ < Θ₂) (h₂ : Θ₂ < Real.pi)
    (n : ℕ) (hn : 1 ≤ n) (L m : ℕ) :
    |(∑ i : Fin (L + 1 - m), ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n)
      - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n| ≤
    (4 : ℝ) ^ n * ((SphereLib.Slepian.capBlock Θ₁ L m *
        (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re +
      Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
        (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re) *
        (Real.sqrt (SphereLib.Slepian.blockVariance Θ₁ L m) +
         Real.sqrt (SphereLib.Slepian.blockVariance Θ₂ L m))) := by
  have hz : (1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) -
      SphereLib.Slepian.capBlock Θ₁ L m -
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m)
      = SphereLib.Slepian.zoneBlock Θ₁ Θ₂ L m := by
    simp only [SphereLib.Slepian.zoneBlock]
    noncomm_ring
  have hRid : ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m) -
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m) *
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m)
      = SphereLib.Slepian.capBlock Θ₂ L m - SphereLib.Slepian.capBlock Θ₂ L m *
        SphereLib.Slepian.capBlock Θ₂ L m := by
    noncomm_ring
  have hQ : @Matrix.PosSemidef (Fin (L + 1 - m)) ℂ Complex.instRing Complex.partialOrder
      Complex.instStarRing
      ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₁ L m -
        ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m)) := by
    rw [hz]
    exact zt_zone_psd Θ₁ Θ₂ (le_of_lt h₁) (le_of_lt h₁₂) (le_of_lt h₂) L m
  have hZ := SphereLib.Analysis.Internal.ComplementMoments.Proof.main (L + 1 - m)
    (SphereLib.Slepian.capBlock Θ₁ L m)
    ((1 : Matrix (Fin (L + 1 - m)) (Fin (L + 1 - m)) ℂ) - SphereLib.Slepian.capBlock Θ₂ L m)
    (zt_cap_psd Θ₁ L m) (zt_compl_psd Θ₂ L m) hQ n hn
  rw [hz] at hZ
  rw [hRid] at hZ
  rw [zt_trace_id (SphereLib.Slepian.zoneBlock Θ₁ Θ₂ L m)
      (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m) n] at hZ
  rw [zt_sym_trace Θ₁ L m n] at hZ
  rw [zt_sym_trace Θ₂ L m n] at hZ
  exact hZ

lemma zt_weight (L : ℕ) (f : ℕ → ℝ) :
    f 0 + 2 * ∑ m ∈ Finset.Icc 1 L, f m
      = ∑ m ∈ Finset.Icc 0 L, (if m = 0 then (1:ℝ) else 2) * f m := by
  have hsplit : Finset.Icc (0:ℕ) L = insert 0 (Finset.Icc 1 L) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (show (0:ℕ) ∉ Finset.Icc 1 L by simp)]
  have h0 : (if (0:ℕ) = 0 then (1:ℝ) else 2) * f 0 = f 0 := by
    rw [if_pos rfl, one_mul]
  have h2 : (∑ m ∈ Finset.Icc 1 L, (if m = 0 then (1:ℝ) else 2) * f m)
      = 2 * ∑ m ∈ Finset.Icc 1 L, f m := by
    have hterm : ∀ m ∈ Finset.Icc 1 L, (if m = 0 then (1:ℝ) else 2) * f m = 2 * f m := by
      intro m hm
      have hm0 : m ≠ 0 := by
        have := Finset.mem_Icc.1 hm
        omega
      rw [if_neg hm0]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [h0, h2]

lemma zt_sqrt_split {w : ℝ} (hw : 0 ≤ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (w * a) * Real.sqrt (w * b) = w * Real.sqrt (a * b) := by
  have e1 : w * a * (w * b) = w ^ 2 * (a * b) := by ring
  calc Real.sqrt (w * a) * Real.sqrt (w * b)
      = Real.sqrt (w * a * (w * b)) := (Real.sqrt_mul (mul_nonneg hw ha) (w * b)).symm
    _ = Real.sqrt (w ^ 2 * (a * b)) := by rw [e1]
    _ = Real.sqrt (w ^ 2) * Real.sqrt (a * b) := Real.sqrt_mul (sq_nonneg w) (a * b)
    _ = w * Real.sqrt (a * b) := by rw [Real.sqrt_sq hw]

lemma zt_cs (L : ℕ) (a b : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m) :
    Real.sqrt (a 0 * b 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (a m * b m)
      ≤ Real.sqrt (a 0 + 2 * ∑ m ∈ Finset.Icc 1 L, a m) *
        Real.sqrt (b 0 + 2 * ∑ m ∈ Finset.Icc 1 L, b m) := by
  have hcs := @Real.sum_sqrt_mul_sqrt_le ℕ
    (fun m => (if m = 0 then (1:ℝ) else 2) * a m) (fun m => (if m = 0 then (1:ℝ) else 2) * b m)
    (Finset.Icc 0 L)
    (fun m => mul_nonneg (by split_ifs <;> norm_num) (ha m))
    (fun m => mul_nonneg (by split_ifs <;> norm_num) (hb m))
  have hlhs : (∑ m ∈ Finset.Icc 0 L,
      Real.sqrt ((if m = 0 then (1:ℝ) else 2) * a m) *
        Real.sqrt ((if m = 0 then (1:ℝ) else 2) * b m))
      = Real.sqrt (a 0 * b 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (a m * b m) := by
    have hsplit : Finset.Icc (0:ℕ) L = insert 0 (Finset.Icc 1 L) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (show (0:ℕ) ∉ Finset.Icc 1 L by simp)]
    have h0 : Real.sqrt ((if (0:ℕ) = 0 then (1:ℝ) else 2) * a 0) *
        Real.sqrt ((if (0:ℕ) = 0 then (1:ℝ) else 2) * b 0) = Real.sqrt (a 0 * b 0) := by
      rw [if_pos rfl, one_mul, one_mul]
      exact (Real.sqrt_mul (ha 0) (b 0)).symm
    rw [h0]
    have hterm : ∀ m ∈ Finset.Icc 1 L,
        Real.sqrt ((if m = 0 then (1:ℝ) else 2) * a m) *
          Real.sqrt ((if m = 0 then (1:ℝ) else 2) * b m)
        = 2 * Real.sqrt (a m * b m) := by
      intro m hm
      have hm0 : m ≠ 0 := by
        have := Finset.mem_Icc.1 hm
        omega
      rw [if_neg hm0, zt_sqrt_split (by norm_num) (ha m) (hb m)]
    have hterm' : (∑ m ∈ Finset.Icc 1 L,
        Real.sqrt ((if m = 0 then (1:ℝ) else 2) * a m) *
          Real.sqrt ((if m = 0 then (1:ℝ) else 2) * b m))
        = ∑ m ∈ Finset.Icc 1 L, 2 * Real.sqrt (a m * b m) :=
      Finset.sum_congr rfl hterm
    rw [hterm', ← Finset.mul_sum]
  have hrhs : Real.sqrt (∑ m ∈ Finset.Icc 0 L, (if m = 0 then (1:ℝ) else 2) * a m) *
      Real.sqrt (∑ m ∈ Finset.Icc 0 L, (if m = 0 then (1:ℝ) else 2) * b m)
      = Real.sqrt (a 0 + 2 * ∑ m ∈ Finset.Icc 1 L, a m) *
        Real.sqrt (b 0 + 2 * ∑ m ∈ Finset.Icc 1 L, b m) := by
    rw [← zt_weight L a, ← zt_weight L b]
  rw [hlhs, hrhs] at hcs
  exact hcs

lemma zt_sum_bound (L : ℕ) (c : ℝ) (hc : 0 ≤ c) (e t u v : ℕ → ℝ)
    (he : ∀ m, |e m| ≤ c * (t m + Real.sqrt (t m * u m) + Real.sqrt (t m * v m)))
    (ht : ∀ m, 0 ≤ t m) (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) :
    |e 0 + 2 * ∑ m ∈ Finset.Icc 1 L, e m|
      ≤ c * ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m)
        + Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (u 0 + 2 * ∑ m ∈ Finset.Icc 1 L, u m))
        + Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (v 0 + 2 * ∑ m ∈ Finset.Icc 1 L, v m))) := by
  have h1 : |e 0 + 2 * ∑ m ∈ Finset.Icc 1 L, e m| ≤ |e 0| + 2 * ∑ m ∈ Finset.Icc 1 L, |e m| := by
    have h1a : |e 0 + 2 * ∑ m ∈ Finset.Icc 1 L, e m| ≤ |e 0| + |2 * ∑ m ∈ Finset.Icc 1 L, e m| :=
      abs_add_le (e 0) _
    have h1b : |(2:ℝ) * ∑ m ∈ Finset.Icc 1 L, e m| = 2 * |∑ m ∈ Finset.Icc 1 L, e m| := by
      rw [abs_mul, abs_two]
    have h1c : |∑ m ∈ Finset.Icc 1 L, e m| ≤ ∑ m ∈ Finset.Icc 1 L, |e m| :=
      Finset.abs_sum_le_sum_abs _ _
    have h1d : (2:ℝ) * |∑ m ∈ Finset.Icc 1 L, e m| ≤ 2 * ∑ m ∈ Finset.Icc 1 L, |e m| :=
      mul_le_mul_of_nonneg_left h1c (by norm_num)
    rw [h1b] at h1a
    exact h1a.trans (add_le_add le_rfl h1d)
  have h2 : |e 0| + 2 * ∑ m ∈ Finset.Icc 1 L, |e m|
      ≤ (c * (t 0 + Real.sqrt (t 0 * u 0) + Real.sqrt (t 0 * v 0)))
        + 2 * ∑ m ∈ Finset.Icc 1 L, (c * (t m + Real.sqrt (t m * u m) + Real.sqrt (t m * v m))) :=
    add_le_add (he 0) (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m _ => he m) (by norm_num))
  have h3 : (c * (t 0 + Real.sqrt (t 0 * u 0) + Real.sqrt (t 0 * v 0)))
      + 2 * ∑ m ∈ Finset.Icc 1 L, (c * (t m + Real.sqrt (t m * u m) + Real.sqrt (t m * v m)))
      = c * ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m)
        + (Real.sqrt (t 0 * u 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * u m))
        + (Real.sqrt (t 0 * v 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * v m))) := by
    have ha : (∑ m ∈ Finset.Icc 1 L, (c * (t m + Real.sqrt (t m * u m) + Real.sqrt (t m * v m))))
        = c * ((∑ m ∈ Finset.Icc 1 L, t m) + (∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * u m))
          + (∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * v m))) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [ha]
    ring
  have hcsu : Real.sqrt (t 0 * u 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * u m)
      ≤ Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (u 0 + 2 * ∑ m ∈ Finset.Icc 1 L, u m)) := by
    have := zt_cs L t u ht hu
    rw [Real.sqrt_mul
      (add_nonneg (ht 0) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ht m)))
      (u 0 + 2 * ∑ m ∈ Finset.Icc 1 L, u m)]
    exact this
  have hcsv : Real.sqrt (t 0 * v 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * v m)
      ≤ Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (v 0 + 2 * ∑ m ∈ Finset.Icc 1 L, v m)) := by
    have := zt_cs L t v ht hv
    rw [Real.sqrt_mul
      (add_nonneg (ht 0) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ht m)))
      (v 0 + 2 * ∑ m ∈ Finset.Icc 1 L, v m)]
    exact this
  have h4 : c * ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m)
      + (Real.sqrt (t 0 * u 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * u m))
      + (Real.sqrt (t 0 * v 0) + 2 * ∑ m ∈ Finset.Icc 1 L, Real.sqrt (t m * v m)))
      ≤ c * ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m)
        + Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (u 0 + 2 * ∑ m ∈ Finset.Icc 1 L, u m))
        + Real.sqrt ((t 0 + 2 * ∑ m ∈ Finset.Icc 1 L, t m) * (v 0 + 2 * ∑ m ∈ Finset.Icc 1 L, v m))) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hcsu) hcsv) hc
  exact (h1.trans (h2.trans (h3.trans_le h4)))

-- T L = O(L) implies T L / (L log L) → 0
lemma zt_T_tendsto (g : ℝ) (hg : 0 < g) (T : ℕ → ℝ) (hT : ∀ L, 0 ≤ T L)
    (hTb : ∀ L, T L ≤ (2 * (L:ℝ) + 1) / g ^ 2) :
    Filter.Tendsto (fun L : ℕ => T L / ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds 0) := by
  refine SphereLib.Slepian.Internal.GeneralVariance.Proof.my_err_tendsto
    (24 * Real.pi ^ 2 / g ^ 2) T ?_
  intro L
  have h1 : T L ≤ (2 * (L:ℝ) + 1) / g ^ 2 := hTb L
  rw [abs_of_nonneg (hT L)]
  have h2 : (2 * (L:ℝ) + 1) / g ^ 2 ≤ 3 * ((L:ℝ) + 1) / g ^ 2 := by
    have h2a : (2 * (L:ℝ) + 1) ≤ 3 * ((L:ℝ) + 1) := by
      have : (0:ℝ) ≤ L := Nat.cast_nonneg L
      linarith
    exact div_le_div_of_nonneg_right h2a (sq_nonneg g)
  have h3 : |24 * Real.pi ^ 2 / g ^ 2| * (((L:ℝ) + 1) / (8 * Real.pi ^ 2))
      = 3 * ((L:ℝ) + 1) / g ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (sq_nonneg g))]
    field_simp [hg.ne']
    ring
  rw [h3]
  exact le_trans h1 h2

-- sqrt(T * V) / (L log L) → 0 when T L / (L log L) → 0
lemma zt_cross_tendsto (T V : ℕ → ℝ) (hT : ∀ L, 0 ≤ T L) (hV : ∀ L, 0 ≤ V L)
    (hT0 : Filter.Tendsto (fun L : ℕ => T L / ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds 0))
    (s : ℝ) (hVs : Filter.Tendsto (fun L : ℕ => V L / ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds s)) :
    Filter.Tendsto (fun L : ℕ => Real.sqrt (T L * V L) / ((L:ℝ) * Real.log (L:ℝ)))
      Filter.atTop (nhds 0) := by
  have hsplit : ∀ L : ℕ, Real.sqrt (T L * V L) / ((L:ℝ) * Real.log (L:ℝ))
      = Real.sqrt ((T L / ((L:ℝ) * Real.log (L:ℝ))) * (V L / ((L:ℝ) * Real.log (L:ℝ)))) := by
    intro L
    set d : ℝ := (L:ℝ) * Real.log (L:ℝ) with hd
    by_cases hd0 : d = 0
    · rw [hd0]; simp
    · have h1 : (T L / d) * (V L / d) = (T L * V L) / d ^ 2 := by
        rw [div_mul_div_comm, sq]
      have h2 : Real.sqrt (T L * V L) / d = Real.sqrt ((T L * V L) / d ^ 2) := by
        rw [Real.sqrt_div (mul_nonneg (hT L) (hV L)) (d ^ 2), Real.sqrt_sq (le_of_lt (lt_of_le_of_ne
          (SphereLib.Slepian.Internal.GeneralVariance.Proof.my_den_nonneg L) (Ne.symm hd0)))]
      rw [h2, ← h1]
  have hprod : Filter.Tendsto
      (fun L : ℕ => (T L / ((L:ℝ) * Real.log (L:ℝ))) * (V L / ((L:ℝ) * Real.log (L:ℝ))))
      Filter.atTop (nhds (0 * s)) := hT0.mul hVs
  rw [zero_mul] at hprod
  have hfin : Filter.Tendsto
      (fun L : ℕ => Real.sqrt ((T L / ((L:ℝ) * Real.log (L:ℝ))) * (V L / ((L:ℝ) * Real.log (L:ℝ)))))
      Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hprod
    rwa [Real.sqrt_zero] at this
  exact Filter.Tendsto.congr (fun L => (hsplit L).symm) hfin

lemma zt_main (Θ₁ Θ₂ : ℝ) (h₁ : 0 < Θ₁) (h₁₂ : Θ₁ < Θ₂) (h₂ : Θ₂ < Real.pi) (n : ℕ) (hn : 1 ≤ n)
    (zm : ℕ → ℕ → ℝ)
    (hzm : ∀ L m, zm L m = ∑ i : Fin (L + 1 - m),
      ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n) :
    Filter.Tendsto (fun L : ℕ => (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m) / ((L:ℝ) * Real.log (L:ℝ)))
      Filter.atTop (nhds (2 * (Real.sin Θ₁ + Real.sin Θ₂) * SphereLib.Slepian.symMomentConstant n)) := by
  -- gap g = cos Θ₁ - cos Θ₂ > 0
  set g : ℝ := Real.cos Θ₁ - Real.cos Θ₂ with hgdef
  have hg : 0 < g := by
    dsimp [g]
    have hstrict : StrictAntiOn Real.cos (Set.Icc (0:ℝ) Real.pi) := Real.strictAntiOn_cos
    have hlt := hstrict
      (show Θ₁ ∈ Set.Icc (0:ℝ) Real.pi from ⟨le_of_lt h₁, le_of_lt (lt_trans h₁₂ h₂)⟩)
      (show Θ₂ ∈ Set.Icc (0:ℝ) Real.pi from ⟨le_of_lt (lt_trans h₁ h₁₂), le_of_lt h₂⟩) h₁₂
    linarith
  -- nonneg ingredients
  have hW : ∀ L m : ℕ, 0 ≤ (SphereLib.Slepian.capBlock Θ₁ L m *
      (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re := by
    intro L m
    exact SphereLib.Analysis.Internal.ComplementMoments.Proof.zm_trace_mul_nonneg
      (zt_cap_psd Θ₁ L m) (zt_compl_psd Θ₂ L m)
  have hv1 : ∀ L m : ℕ, 0 ≤ SphereLib.Slepian.blockVariance Θ₁ L m := by
    intro L m
    exact SphereLib.Slepian.CapPlungeLaw.cap_block_variance_nonneg
      (SphereLib.Slepian.spectrumInUnit Θ₁) L m
  have hv2 : ∀ L m : ℕ, 0 ≤ SphereLib.Slepian.blockVariance Θ₂ L m := by
    intro L m
    exact SphereLib.Slepian.CapPlungeLaw.cap_block_variance_nonneg
      (SphereLib.Slepian.spectrumInUnit Θ₂) L m
  -- per-block estimate
  have hper : ∀ L m : ℕ,
      |zm L m - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n|
        ≤ (4:ℝ) ^ n * ((SphereLib.Slepian.capBlock Θ₁ L m *
            (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re
          + Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
              (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re *
            SphereLib.Slepian.blockVariance Θ₁ L m)
          + Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
              (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re *
            SphereLib.Slepian.blockVariance Θ₂ L m)) := by
    intro L m
    have hper0 := zt_perblock Θ₁ Θ₂ h₁ h₁₂ h₂ n hn L m
    rw [← hzm L m] at hper0
    have hstep : Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
            (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re) *
        (Real.sqrt (SphereLib.Slepian.blockVariance Θ₁ L m) +
          Real.sqrt (SphereLib.Slepian.blockVariance Θ₂ L m))
        = Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
              (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re *
            SphereLib.Slepian.blockVariance Θ₁ L m)
          + Real.sqrt ((SphereLib.Slepian.capBlock Θ₁ L m *
              (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re *
            SphereLib.Slepian.blockVariance Θ₂ L m) := by
      rw [mul_add, ← Real.sqrt_mul (hW L m) (SphereLib.Slepian.blockVariance Θ₁ L m),
        ← Real.sqrt_mul (hW L m) (SphereLib.Slepian.blockVariance Θ₂ L m)]
    rw [hstep] at hper0
    rw [← add_assoc] at hper0
    exact hper0
  -- ZFAR: t_m ≤ 1/g^2
  have hfar : ∀ L m : ℕ, (SphereLib.Slepian.capBlock Θ₁ L m *
      (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re ≤ 1 / g ^ 2 := by
    intro L m
    simpa [hgdef] using SphereLib.Slepian.Internal.Zones.Coupling.Proof.main Θ₁ Θ₂ h₁ h₁₂ h₂ L m
  -- T L := t 0 + 2 ∑ t ≤ (2L+1)/g^2
  have hTb : ∀ L : ℕ,
      ((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
        + 2 * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)
        ≤ (2 * (L:ℝ) + 1) / g ^ 2 := by
    intro L
    have hsum2 : (2:ℝ) * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
        (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)
        ≤ 2 * ((L:ℝ) * (1 / g ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc (∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
            (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
          ≤ ∑ m ∈ Finset.Icc 1 L, (1 / g ^ 2) :=
            Finset.sum_le_sum fun m _ => hfar L m
        _ = (L:ℝ) * (1 / g ^ 2) := by
          rw [Finset.sum_const, SphereLib.Slepian.CapPlungeLaw.card_Icc_one L, nsmul_eq_mul]
    have h := add_le_add (hfar L 0) hsum2
    have hre : (1:ℝ) / g ^ 2 + 2 * ((L:ℝ) * (1 / g ^ 2)) = (2 * (L:ℝ) + 1) / g ^ 2 := by
      have hre0 : (1:ℝ) / g ^ 2 + 2 * ((L:ℝ) * (1 / g ^ 2)) = (2 * (L:ℝ) + 1) * (1 / g ^ 2) := by
        ring
      rw [hre0, mul_one_div]
    rw [hre] at h
    exact h
  -- T nonneg
  have hTnn : ∀ L : ℕ, 0 ≤ ((SphereLib.Slepian.capBlock Θ₁ L 0 *
      (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
      + 2 * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
        (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re) := by
    intro L
    exact add_nonneg (hW L 0) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun m _ => hW L m))
  -- limits
  have hT0 : Filter.Tendsto (fun L : ℕ =>
      (((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
        + 2 * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)) / ((L:ℝ) * Real.log (L:ℝ)))
      Filter.atTop (nhds 0) :=
    zt_T_tendsto g hg _ hTnn hTb
  have hV1 : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ₁ L /
      ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds (Real.sin Θ₁ / Real.pi ^ 2)) :=
    (SphereLib.Slepian.Internal.Zones.Reflection.Proof.main Θ₁ h₁ (lt_trans h₁₂ h₂)).2.2.1
  have hV2 : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ₂ L /
      ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds (Real.sin Θ₂ / Real.pi ^ 2)) :=
    (SphereLib.Slepian.Internal.Zones.Reflection.Proof.main Θ₂ (lt_trans h₁ h₁₂) h₂).2.2.1
  have hV1nn : ∀ L : ℕ, 0 ≤ SphereLib.Slepian.totalVariance Θ₁ L := by
    intro L
    exact add_nonneg (hv1 L 0) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun m _ => hv1 L m))
  have hV2nn : ∀ L : ℕ, 0 ≤ SphereLib.Slepian.totalVariance Θ₂ L := by
    intro L
    exact add_nonneg (hv2 L 0) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun m _ => hv2 L m))
  have hcross1 : Filter.Tendsto (fun L : ℕ => Real.sqrt
      ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
        + 2 * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)) *
      SphereLib.Slepian.totalVariance Θ₁ L) / ((L:ℝ) * Real.log (L:ℝ)))
      Filter.atTop (nhds 0) :=
    zt_cross_tendsto _ _ hTnn hV1nn hT0 _ hV1
  have hcross2 : Filter.Tendsto (fun L : ℕ => Real.sqrt
      ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
        + 2 * ∑ m ∈ Finset.Icc 1 L, ((SphereLib.Slepian.capBlock Θ₁ L m *
          (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)) *
      SphereLib.Slepian.totalVariance Θ₂ L) / ((L:ℝ) * Real.log (L:ℝ)))
      Filter.atTop (nhds 0) :=
    zt_cross_tendsto _ _ hTnn hV2nn hT0 _ hV2
  -- weighted sum bound
  have hsum : ∀ L : ℕ,
      |(zm L 0 - SphereLib.Slepian.symMoment Θ₁ L 0 n - SphereLib.Slepian.symMoment Θ₂ L 0 n)
        + 2 * ∑ m ∈ Finset.Icc 1 L,
          (zm L m - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n)|
      ≤ (4:ℝ) ^ n *
        ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
          + 2 * ∑ m ∈ Finset.Icc 1 L,
            ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
          + Real.sqrt ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
              + 2 * ∑ m ∈ Finset.Icc 1 L,
                ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
              * SphereLib.Slepian.totalVariance Θ₁ L)
          + Real.sqrt ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
              + 2 * ∑ m ∈ Finset.Icc 1 L,
                ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
              * SphereLib.Slepian.totalVariance Θ₂ L)) := by
    intro L
    exact zt_sum_bound L ((4:ℝ) ^ n) (by positivity)
      (fun m => zm L m - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n)
      (fun m => (SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re)
      (fun m => SphereLib.Slepian.blockVariance Θ₁ L m)
      (fun m => SphereLib.Slepian.blockVariance Θ₂ L m)
      (fun m => hper L m)
      (fun m => hW L m) (fun m => hv1 L m) (fun m => hv2 L m)
  -- delta identity
  have hdelta : ∀ L : ℕ,
      (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
        - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₁ L m n)
        - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₂ L m n)
      = (zm L 0 - SphereLib.Slepian.symMoment Θ₁ L 0 n - SphereLib.Slepian.symMoment Θ₂ L 0 n)
        + 2 * ∑ m ∈ Finset.Icc 1 L,
          (zm L m - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n) := by
    intro L
    have hsum3 : (∑ m ∈ Finset.Icc 1 L,
        (zm L m - SphereLib.Slepian.symMoment Θ₁ L m n - SphereLib.Slepian.symMoment Θ₂ L m n))
        = (∑ m ∈ Finset.Icc 1 L, zm L m)
          - (∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ₁ L m n)
          - (∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.symMoment Θ₂ L m n) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [hsum3]
    ring
  -- divided bound
  have hdiv : ∀ L : ℕ,
      |((zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
          - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
              SphereLib.Slepian.symMoment Θ₁ L m n)
          - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
              SphereLib.Slepian.symMoment Θ₂ L m n))
        / ((L:ℝ) * Real.log (L:ℝ))|
      ≤ (4:ℝ) ^ n * ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
          + 2 * ∑ m ∈ Finset.Icc 1 L,
            ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
          / ((L:ℝ) * Real.log (L:ℝ)))
        + (4:ℝ) ^ n * (Real.sqrt ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
            + 2 * ∑ m ∈ Finset.Icc 1 L,
              ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
            * SphereLib.Slepian.totalVariance Θ₁ L) / ((L:ℝ) * Real.log (L:ℝ)))
        + (4:ℝ) ^ n * (Real.sqrt ((((SphereLib.Slepian.capBlock Θ₁ L 0 * (1 - SphereLib.Slepian.capBlock Θ₂ L 0)).trace.re)
            + 2 * ∑ m ∈ Finset.Icc 1 L,
              ((SphereLib.Slepian.capBlock Θ₁ L m * (1 - SphereLib.Slepian.capBlock Θ₂ L m)).trace.re))
            * SphereLib.Slepian.totalVariance Θ₂ L) / ((L:ℝ) * Real.log (L:ℝ))) := by
    intro L
    have hd : 0 ≤ (L:ℝ) * Real.log (L:ℝ) :=
      SphereLib.Slepian.Internal.GeneralVariance.Proof.my_den_nonneg L
    have habs : |((zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
        - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₁ L m n)
        - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₂ L m n))
        / ((L:ℝ) * Real.log (L:ℝ))|
        = |(zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
            - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
                SphereLib.Slepian.symMoment Θ₁ L m n)
            - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
                SphereLib.Slepian.symMoment Θ₂ L m n)|
          / ((L:ℝ) * Real.log (L:ℝ)) := by
      rw [abs_div, abs_of_nonneg hd]
    rw [habs]
    have hle := hsum L
    rw [← hdelta L] at hle
    have hdivle := div_le_div_of_nonneg_right hle hd
    rw [mul_div_assoc, add_div, add_div, mul_add, mul_add] at hdivle
    exact hdivle
  -- delta tends to zero
  have hDelta : Filter.Tendsto (fun L : ℕ =>
      ((zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
        - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₁ L m n)
        - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₂ L m n))
        / ((L:ℝ) * Real.log (L:ℝ))) Filter.atTop (nhds 0) := by
    refine SphereLib.Slepian.Internal.GeneralVariance.Proof.my_squeeze _ _ (fun L => hdiv L) ?_
    have h1 := hT0.const_mul ((4:ℝ) ^ n)
    have h2 := hcross1.const_mul ((4:ℝ) ^ n)
    have h3 := hcross2.const_mul ((4:ℝ) ^ n)
    have hsumt := (h1.add h2).add h3
    have hz : ((4:ℝ) ^ n * 0 + (4:ℝ) ^ n * 0 + (4:ℝ) ^ n * 0) = 0 := by ring
    rw [hz] at hsumt
    exact hsumt
  -- final assembly
  have hS1 := SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof.main Θ₁ h₁ (lt_trans h₁₂ h₂) n hn
  have hS2 := SphereLib.Slepian.Internal.Zones.CapTotalMoments.Proof.main Θ₂ (lt_trans h₁ h₁₂) h₂ n hn
  have hsumT := hS1.add (hS2.add hDelta)
  have hF : ∀ L : ℕ,
      (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m) / ((L:ℝ) * Real.log (L:ℝ))
        = (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
            SphereLib.Slepian.symMoment Θ₁ L m n) / ((L:ℝ) * Real.log (L:ℝ))
          + ((SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
              SphereLib.Slepian.symMoment Θ₂ L m n) / ((L:ℝ) * Real.log (L:ℝ))
            + (((zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m)
              - (SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
                  SphereLib.Slepian.symMoment Θ₁ L m n)
              - (SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
                  SphereLib.Slepian.symMoment Θ₂ L m n)) / ((L:ℝ) * Real.log (L:ℝ)))) := by
    intro L
    set S1 : ℝ := SphereLib.Slepian.symMoment Θ₁ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
        SphereLib.Slepian.symMoment Θ₁ L m n with hS1d
    set S2 : ℝ := SphereLib.Slepian.symMoment Θ₂ L 0 n + 2 * ∑ m ∈ Finset.Icc 1 L,
        SphereLib.Slepian.symMoment Θ₂ L m n with hS2d
    set Zs : ℝ := zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m with hZsd
    set d : ℝ := (L:ℝ) * Real.log (L:ℝ) with hdd
    have hnum : Zs = S1 + (S2 + (Zs - S1 - S2)) := by ring
    have ha := add_div S1 (S2 + (Zs - S1 - S2)) d
    have hb := add_div S2 (Zs - S1 - S2) d
    conv_lhs => rw [hnum]
    rw [ha, hb]
  refine Filter.Tendsto.congr (fun L => (hF L).symm) ?_
  have hpt : (2 * Real.sin Θ₁ * SphereLib.Slepian.symMomentConstant n)
      + ((2 * Real.sin Θ₂ * SphereLib.Slepian.symMomentConstant n) + 0)
      = 2 * (Real.sin Θ₁ + Real.sin Θ₂) * SphereLib.Slepian.symMomentConstant n := by
    ring
  rw [← hpt]
  exact hsumT

theorem main : ∀ Θ₁ Θ₂ : ℝ, 0 < Θ₁ → Θ₁ < Θ₂ → Θ₂ < Real.pi → ∀ n : ℕ, 1 ≤ n →
  let zm : ℕ → ℕ → ℝ := fun L m =>
    ∑ i, ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
      (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n
  Filter.Tendsto (fun L : ℕ => (zm L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, zm L m) / (L * Real.log L))
    Filter.atTop (nhds (2 * (Real.sin Θ₁ + Real.sin Θ₂) * SphereLib.Slepian.symMomentConstant n)) := by
  intro Θ₁ Θ₂ h₁ h₁₂ h₂ n hn zm
  have hzm : ∀ L m, zm L m = ∑ i : Fin (L + 1 - m),
      ((SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.zoneBlock_isHermitian Θ₁ Θ₂ L m).eigenvalues i)) ^ n := by
    intro L m
    rfl
  exact zt_main Θ₁ Θ₂ h₁ h₁₂ h₂ n hn zm hzm


end SphereLib.Slepian.Internal.Zones.TotalMoments.Proof
