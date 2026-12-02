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
import SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs
import SphereLib.Slepian.Internal.BulkVariance.KernelCore

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs
open SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs

/-! The proof of `BulkVariance.KernelShell.Numerator`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.KernelShell.Numerator

theorem ks_adj_cross_bound {a x y u z v w E M : ℝ}
    (ha : |a| ≤ 1) (hv : |v| ≤ M) (hw : |w| ≤ M)
    (hx : |x - u| ≤ E) (hy : |y - z| ≤ E)
    (hM : 0 ≤ M) (hE : 0 ≤ E) :
    |a * (x * v - w * y) - a * (u * v - w * z)| ≤ 2 * E * M := by
  have hiden : a * (x * v - w * y) - a * (u * v - w * z) =
      a * ((x - u) * v - w * (y - z)) := by ring
  rw [hiden, abs_mul]
  have hterm₁ : |x - u| * |v| ≤ E * M :=
    mul_le_mul hx hv (abs_nonneg _) hE
  have hterm₂ : |w| * |y - z| ≤ M * E :=
    mul_le_mul hw hy (abs_nonneg _) hM
  have hi : |(x - u) * v - w * (y - z)| ≤ E * M + M * E := by
    calc
      |(x - u) * v - w * (y - z)| ≤ |(x - u) * v| + |w * (y - z)| := abs_sub _ _
      _ = |x - u| * |v| + |w| * |y - z| := by rw [abs_mul, abs_mul]
      _ ≤ E * M + M * E := add_le_add hterm₁ hterm₂
  have hprod : |a| * |(x - u) * v - w * (y - z)| ≤
      1 * (E * M + M * E) :=
    mul_le_mul ha hi (abs_nonneg _) (by norm_num)
  nlinarith [abs_nonneg a, abs_nonneg ((x - u) * v - w * (y - z))]

theorem ks_amp_bound (B q : ℝ) (hB : 0 < B) (hq : 1 / B ≤ q) :
    0 ≤ Real.sqrt (2 / Real.pi) / Real.sqrt q ∧
    Real.sqrt (2 / Real.pi) / Real.sqrt q ≤ B + 1 := by
  let A : ℝ := Real.sqrt (2 / Real.pi) / Real.sqrt q
  have hqpos : 0 < q := lt_of_lt_of_le (one_div_pos.mpr hB) hq
  have hInv : 1 / q ≤ B := by
    have hh := one_div_le_one_div_of_le (one_div_pos.mpr hB) hq
    have hinv : 1 / (1 / B) = B := by field_simp
    rw [hinv] at hh
    exact hh
  have hc : 0 ≤ 2 / Real.pi ∧ 2 / Real.pi ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_iff₀ Real.pi_pos).2
      have hp : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      linarith
  have hAsq : A ^ 2 = (2 / Real.pi) / q := by
    dsimp [A]
    rw [div_pow, Real.sq_sqrt hc.1, Real.sq_sqrt (le_of_lt hqpos)]
  have hAsqle : A ^ 2 ≤ B := by
    rw [hAsq]
    calc
      (2 / Real.pi) / q = (2 / Real.pi) * (1 / q) := by ring
      _ ≤ 1 * (1 / q) := mul_le_mul_of_nonneg_right hc.2 (by positivity)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ = B := by ring
  have hAnon : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · exact hAnon
  · nlinarith [sq_nonneg (Real.sqrt (2 / Real.pi) / Real.sqrt q - (B + 1))]

theorem ks_scaled_trig_bound {a A B X : ℝ} (ha : |a| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A * B ≤ X)
    {E T : ℝ} (htrig : |T| ≤ E) :
    |a * A * B * T| ≤ X * E := by
  have hX : 0 ≤ X := le_trans (mul_nonneg hA hB) hAB
  have hcoeff : |a * A * B| ≤ X := by
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
    calc
      |a| * A * B = |a| * (A * B) := by ring
      _ ≤ 1 * (A * B) := mul_le_mul_of_nonneg_right ha (mul_nonneg hA hB)
      _ ≤ X := by simpa using hAB
  rw [abs_mul]
  exact mul_le_mul hcoeff htrig (abs_nonneg _) hX

theorem ks_coeff_identity {q s r st sg : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hid : r * sg = q * st) :
    (r / 2) * (Real.sqrt (2 / Real.pi) / Real.sqrt q) *
        (Real.sqrt (2 / Real.pi) / Real.sqrt s) * sg =
      st / Real.pi * Real.sqrt (q / s) := by
  have hc : 0 ≤ 2 / Real.pi := by positivity
  have hpiC : Real.pi * (Real.sqrt (2 / Real.pi)) ^ 2 = 2 := by
    rw [Real.sq_sqrt hc]
    field_simp [Real.pi_ne_zero]
  have hqroot : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (le_of_lt hq)
  have hqrootpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsrootpos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hprod : (Real.sqrt (2 / Real.pi) / Real.sqrt q) *
        (Real.sqrt (2 / Real.pi) / Real.sqrt s) =
      (2 / Real.pi) / (Real.sqrt q * Real.sqrt s) := by
    field_simp [ne_of_gt hqrootpos, ne_of_gt hsrootpos]
    nlinarith [hpiC]
  have hrootdiv : Real.sqrt (q / s) = Real.sqrt q / Real.sqrt s :=
    Real.sqrt_div (le_of_lt hq) s
  have hqdiv : q / Real.sqrt q = Real.sqrt q := by
    field_simp [ne_of_gt hqrootpos]
    nlinarith [hqroot]
  calc
    (r / 2) * (Real.sqrt (2 / Real.pi) / Real.sqrt q) *
        (Real.sqrt (2 / Real.pi) / Real.sqrt s) * sg =
        (r / 2) * ((Real.sqrt (2 / Real.pi) / Real.sqrt q) *
          (Real.sqrt (2 / Real.pi) / Real.sqrt s)) * sg := by ring
    _ = (r / 2) * ((2 / Real.pi) / (Real.sqrt q * Real.sqrt s)) * sg := by rw [hprod]
    _ = (r * sg) / (Real.pi * Real.sqrt q * Real.sqrt s) := by
          field_simp [Real.pi_ne_zero, ne_of_gt hqrootpos, ne_of_gt hsrootpos]
    _ = (q * st) / (Real.pi * Real.sqrt q * Real.sqrt s) := by rw [hid]
    _ = st / Real.pi * (Real.sqrt q / Real.sqrt s) := by
          rw [← hqdiv]
          field_simp [Real.pi_ne_zero, ne_of_gt hqrootpos, ne_of_gt hsrootpos]
          linear_combination st * hqroot
    _ = st / Real.pi * Real.sqrt (q / s) := by rw [← hrootdiv]

theorem ks_abs_chain5 {x y z u v w A B C D E : ℝ}
    (hxy : |x - y| ≤ A) (hyz : |y - z| ≤ B) (hzu : |z - u| ≤ C)
    (huv : |u - v| ≤ D) (hvw : |v - w| ≤ E) :
    |x - w| ≤ A + B + C + D + E := by
  calc
    |x - w| = |(x - y) + (y - z) + (z - u) + (u - v) + (v - w)| := by
      congr 1
      ring
    _ ≤ A + B + C + D + E := by
      nlinarith [abs_add_le ((x - y) + (y - z) + (z - u) + (u - v)) (v - w),
        abs_add_le ((x - y) + (y - z) + (z - u)) (u - v),
        abs_add_le ((x - y) + (y - z)) (z - u), abs_add_le (x - y) (y - z)]

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.CollarRegularity.Defs.crRatio →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksWkbNumerator →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksAdjacent →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksTrig →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksGapLipschitz →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksSinGap →
    SphereLib.Slepian.Internal.BulkVariance.KernelShell.Defs.ksNumBound := by
  intro hratio hwkb hAdjacent hTrig hLip hSin
  intro Θ δ d hΘ hΘpi hδ hδ1 hgood hreg hw hgap
  rcases hreg with ⟨Br, hBr, hreg⟩
  rcases hw with ⟨Bw, hBw, hw⟩
  rcases hgap with ⟨Bg, hBg, hgap⟩
  let M : ℝ := Br + 1
  let BAdj : ℝ := Br + Bg + 1
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hMnonneg : 0 ≤ M := le_of_lt hMpos
  have hBAdjpos : 0 < BAdj := by dsimp [BAdj]; linarith
  have hBrBAdj : Br ≤ BAdj := by dsimp [BAdj]; linarith
  have hBgBAdj : Bg ≤ BAdj := by dsimp [BAdj]; linarith
  have hInvBAdj : 1 / BAdj ≤ 1 / Br :=
    one_div_le_one_div_of_le hBr hBrBAdj
  rcases hAdjacent BAdj hBAdjpos with ⟨Ca, hCapos, hCa⟩
  rcases hLip Θ δ d hΘ hΘpi hδ hδ1 hgood with ⟨Cl, hClpos, hCl⟩
  let C : ℝ := 1 + 12 * Bw ^ 2 + 2 * Ca * M + Bg * M ^ 2 + M ^ 2 * Cl
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro L m hbulk t ht s hs
    let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L
    have hkpos : 0 < k := by dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]; positivity
    have hkhalf : 1 / 2 ≤ k := by
      dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
      nlinarith [show 0 ≤ (L : ℝ) from Nat.cast_nonneg L]
    have hkplus : SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) = k + 1 := by
      dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
      push_cast
      ring
    have hLnonneg : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have hsinΘ : 0 < Real.sin Θ :=
      Real.sin_pos_of_pos_of_lt_pi hΘ (by linarith [Real.pi_pos])
    have hδfac : 0 ≤ 1 - δ := by linarith
    have hfac : (1 - δ) * Real.sin Θ ≤ 1 := by
      calc
        (1 - δ) * Real.sin Θ ≤ 1 * Real.sin Θ :=
          mul_le_mul_of_nonneg_right (by linarith) hsinΘ.le
        _ ≤ 1 := by simpa using Real.sin_le_one Θ
    have hmlreal : (m : ℝ) ≤ (L : ℝ) := by
      calc
        (m : ℝ) ≤ (1 - δ) * Real.sin Θ * (L : ℝ) := hbulk
        _ ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right hfac hLnonneg
        _ = (L : ℝ) := by ring
    have hml : m ≤ L := by exact_mod_cast hmlreal
    have haAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m| ≤ 1 :=
      SphereLib.Slepian.Internal.BulkVariance.KernelCore.t3a_abs_le_one L m hml
    have htJ : t ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d
      constructor
      · exact ht.1
      · linarith [ht.2, hΘpi, hgood.1]
    have hsJ : s ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      change Θ - d ≤ s ∧ s ≤ Real.pi / 2 + d
      constructor
      · linarith [hs.1, hgood.1]
      · linarith [hs.2, hΘpi]
    let qT : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m t
    let qS : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m s
    let q1T : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m t
    let q1S : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m s
    let α : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m t
    let β : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m s
    let α1 : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m t
    let β1 : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m s
    let γT : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t
    let γS : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m s
    let a : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m
    let r0 : ℝ := Real.sqrt (1 - ((m : ℝ) / k) ^ 2)
    let At : ℝ := Real.sqrt (2 / Real.pi) / Real.sqrt qT
    let As : ℝ := Real.sqrt (2 / Real.pi) / Real.sqrt qS
    let v0T : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3v L m t
    let v0S : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3v L m s
    let v1T : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3v (L + 1) m t
    let v1S : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3v (L + 1) m s
    let xT : ℝ := At * Real.cos (α + γT)
    let xS : ℝ := As * Real.cos (β + γS)
    let bracket : ℝ := Real.cos (α + γT) * Real.cos β - Real.cos α * Real.cos (β + γS)
    let deltaPhase : ℝ := β - α
    let trigErr : ℝ := bracket - Real.sin γT * Real.sin deltaPhase
    let num : ℝ := a * (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t *
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)
    let modelNum : ℝ := a * (v1T * v0S - v0T * v1S)
    let adjNum : ℝ := a * (xT * v0S - v0T * xS)
    let trigNum : ℝ := a * (At * As * bracket)
    let sinNum : ℝ := a * (At * As * Real.sin γT * Real.sin deltaPhase)
    let D : ℝ := Real.sin t / Real.pi * Real.sqrt (qT / qS)
    let target : ℝ := D * Real.sin deltaPhase
    have hreg0 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m) SphereLib.Slepian.Internal.BulkVariance.Defs.t3r
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) Br := hreg L m L hbulk (Or.inl rfl)
    have hreg1 : SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m) SphereLib.Slepian.Internal.BulkVariance.Defs.t3r
        (SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d) Br := hreg L m (L + 1) hbulk (Or.inr rfl)
    have hqTlo : 1 / Br ≤ qT := by
      simpa [qT, SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg] using (hreg0 t htJ).2.1
    have hqSlo : 1 / Br ≤ qS := by
      simpa [qS, SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg] using (hreg0 s hsJ).2.1
    have hq1Tlo : 1 / Br ≤ q1T := by
      simpa [q1T, SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg] using (hreg1 t htJ).2.1
    have hq1Slo : 1 / Br ≤ q1S := by
      simpa [q1S, SphereLib.Slepian.Internal.BulkVariance.Defs.t3reg] using (hreg1 s hsJ).2.1
    have hqTloAdj : 1 / BAdj ≤ qT := hInvBAdj.trans hqTlo
    have hqSloAdj : 1 / BAdj ≤ qS := hInvBAdj.trans hqSlo
    have hq1TloAdj : 1 / BAdj ≤ q1T := hInvBAdj.trans hq1Tlo
    have hq1SloAdj : 1 / BAdj ≤ q1S := hInvBAdj.trans hq1Slo
    rcases ks_amp_bound Br qT hBr hqTlo with ⟨hAt0, hAtLe0⟩
    rcases ks_amp_bound Br qS hBr hqSlo with ⟨hAs0, hAsLe0⟩
    have hAtLe : At ≤ M := by simpa [At, M] using hAtLe0
    have hAsLe : As ≤ M := by simpa [As, M] using hAsLe0
    have hAtAs : At * As ≤ M ^ 2 := by
      calc
        At * As ≤ At * M := mul_le_mul_of_nonneg_left hAsLe hAt0
        _ ≤ M * M := mul_le_mul_of_nonneg_right hAtLe hMnonneg
        _ = M ^ 2 := by ring
    have hv0T : |v0T| ≤ M := by
      change |At * Real.cos α| ≤ M
      rw [abs_mul, abs_of_nonneg hAt0]
      calc
        At * |Real.cos α| ≤ At * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) hAt0
        _ ≤ M := by simpa using hAtLe
    have hv0S : |v0S| ≤ M := by
      change |As * Real.cos β| ≤ M
      rw [abs_mul, abs_of_nonneg hAs0]
      calc
        As * |Real.cos β| ≤ As * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) hAs0
        _ ≤ M := by simpa using hAsLe
    have hgall : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gapBulk Θ δ d Bg := hgap
    have hgL : SphereLib.Slepian.Internal.BulkVariance.Defs.t3gapBulk Θ δ d Bg := hgall
    have hgapL :
        |a - r0 / 2| ≤ Bg / k ∧
        (∀ x ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d,
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3q (L + 1) m x - SphereLib.Slepian.Internal.BulkVariance.Defs.t3q L m x| ≤ Bg / k ∧
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase (L + 1) m x - SphereLib.Slepian.Internal.BulkVariance.Defs.t3phase L m x -
            SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m x| ≤ Bg / k) := by
      simpa [SphereLib.Slepian.Internal.BulkVariance.Defs.t3gapBulk, a, r0, k] using (hgall L m hbulk)
    have hgapA : |a - r0 / 2| ≤ Bg / k := hgapL.1
    have hgapT := hgapL.2 t htJ
    have hgapS := hgapL.2 s hsJ
    have hBgdiv : Bg / k ≤ BAdj / k :=
      div_le_div_of_nonneg_right hBgBAdj hkpos.le
    have hqDiffT : |q1T - qT| ≤ BAdj / k := by
      calc
        |q1T - qT| ≤ Bg / k := by simpa [q1T, qT] using hgapT.1
        _ ≤ BAdj / k := hBgdiv
    have hqDiffS : |q1S - qS| ≤ BAdj / k := by
      calc
        |q1S - qS| ≤ Bg / k := by simpa [q1S, qS] using hgapS.1
        _ ≤ BAdj / k := hBgdiv
    have hphaseT : |α1 - α - γT| ≤ BAdj / k := by
      calc
        |α1 - α - γT| ≤ Bg / k := by simpa [α1, α, γT] using hgapT.2
        _ ≤ BAdj / k := hBgdiv
    have hphaseS : |β1 - β - γS| ≤ BAdj / k := by
      calc
        |β1 - β - γS| ≤ Bg / k := by simpa [β1, β, γS] using hgapS.2
        _ ≤ BAdj / k := hBgdiv
    have hAdjRawT := hCa k q1T qT α1 α γT hkhalf hqTloAdj hq1TloAdj hqDiffT hphaseT
    have hAdjRawS := hCa k q1S qS β1 β γS hkhalf hqSloAdj hq1SloAdj hqDiffS hphaseS
    have hAdjT : |v1T - xT| ≤ Ca / k := by
      simpa [v1T, xT, At, q1T, qT, α1, α, γT, SphereLib.Slepian.Internal.BulkVariance.Defs.t3v] using hAdjRawT
    have hAdjS : |v1S - xS| ≤ Ca / k := by
      simpa [v1S, xS, As, q1S, qS, β1, β, γS, SphereLib.Slepian.Internal.BulkVariance.Defs.t3v] using hAdjRawS
    have hAdjEpos : 0 ≤ Ca / k := div_nonneg hCapos.le hkpos.le
    have hAdjErr : |modelNum - adjNum| ≤ 2 * Ca * M / k := by
      calc
        |modelNum - adjNum| ≤ 2 * (Ca / k) * M := by
          simpa [modelNum, adjNum] using
            (ks_adj_cross_bound haAbs hv0S hv0T hAdjT hAdjS hMnonneg hAdjEpos)
        _ = 2 * Ca * M / k := by ring
    have hwkb0t := hw L m L hbulk (Or.inl rfl) t htJ
    have hwkb0s := hw L m L hbulk (Or.inl rfl) s hsJ
    have hwkb1t := hw L m (L + 1) hbulk (Or.inr rfl) t htJ
    have hwkb1s := hw L m (L + 1) hbulk (Or.inr rfl) s hsJ
    have hinvshift : 1 / (k + 1) ≤ 1 / k :=
      one_div_le_one_div_of_le hkpos (by linarith)
    have hshift : Bw / (k + 1) ≤ Bw / k := by
      calc
        Bw / (k + 1) = Bw * (1 / (k + 1)) := by ring
        _ ≤ Bw * (1 / k) := mul_le_mul_of_nonneg_left hinvshift hBw.le
        _ = Bw / k := by ring
    have hu0t : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t - v0T| ≤ Bw / k := by
      simpa [v0T, k] using hwkb0t.1
    have hu0s : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s - v0S| ≤ Bw / k := by
      simpa [v0S, k] using hwkb0s.1
    have hu1t : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t - v1T| ≤ Bw / k := by
      calc
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t - v1T| ≤ Bw / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) := by
          simpa [v1T] using hwkb1t.1
        _ = Bw / (k + 1) := by rw [hkplus]
        _ ≤ Bw / k := hshift
    have hu1s : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s - v1S| ≤ Bw / k := by
      calc
        |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s - v1S| ≤ Bw / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k (L + 1) := by
          simpa [v1S] using hwkb1s.1
        _ = Bw / (k + 1) := by rw [hkplus]
        _ ≤ Bw / k := hshift
    have hu0tAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t| ≤ Bw := by simpa using hwkb0t.2.1
    have hu0sAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s| ≤ Bw := by simpa using hwkb0s.2.1
    have hu1tAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t| ≤ Bw := by simpa using hwkb1t.2.1
    have hu1sAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s| ≤ Bw := by simpa using hwkb1s.2.1
    have hNumErr : |num - modelNum| ≤ 12 * Bw ^ 2 / k := by
      simpa [num, modelNum, a, v0T, v0S, v1T, v1S] using
        hwkb Bw k (SphereLib.Slepian.Internal.BulkVariance.Defs.t3a L m)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m t)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m s)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u L m t)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u (L + 1) m s)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v (L + 1) m t)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v L m s)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v L m t)
          (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v (L + 1) m s)
          hBw hkhalf haAbs hu1tAbs hu0sAbs hu0tAbs hu1sAbs hu1t hu0s hu0t hu1s
    have hAdjModelEq : adjNum = trigNum := by
      dsimp [adjNum, trigNum, xT, xS, v0T, v0S, At, As, α, β, γT, γS,
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3v]
      ring
    have hdt : 0 ≤ s - t := by linarith [ht.2, hs.1]
    have hLipGap := hCl L m hbulk t htJ s hsJ
    have hGapDist : |γT - γS| ≤ Cl * (s - t) := by
      calc
        |γT - γS| = |γS - γT| := by
          calc
            |γT - γS| = |-(γS - γT)| := by congr 1 <;> ring
            _ = |γS - γT| := abs_neg _
        _ ≤ Cl * |s - t| := by simpa [γT, γS] using hLipGap
        _ = Cl * (s - t) := by rw [abs_of_nonneg hdt]
    have hTrigRaw := hTrig α β γT γS
    have hTrigBound : |trigErr| ≤ Cl * (s - t) := by
      calc
        |trigErr| ≤ |γT - γS| := by simpa [trigErr, bracket, deltaPhase] using hTrigRaw
        _ ≤ Cl * (s - t) := hGapDist
    have hTrigScaled : |a * At * As * trigErr| ≤ M ^ 2 * (Cl * (s - t)) :=
      ks_scaled_trig_bound haAbs hAt0 hAs0 hAtAs hTrigBound
    have hTrigErr : |trigNum - (a * (At * As * Real.sin γT * Real.sin deltaPhase))| ≤
        M ^ 2 * Cl * (s - t) := by
      calc
        |trigNum - (a * (At * As * Real.sin γT * Real.sin deltaPhase))| =
            |a * At * As * trigErr| := by
              congr 1
              dsimp [trigNum, trigErr, bracket, deltaPhase]
              ring
        _ ≤ M ^ 2 * (Cl * (s - t)) := hTrigScaled
        _ = M ^ 2 * Cl * (s - t) := by ring
    have hsinΘfactor : 0 < 1 - δ / 2 := by linarith
    have hratioT := hratio Θ δ d L m L t hΘ hΘpi hδ hδ1 hgood hbulk (Or.inl rfl) htJ
    have hsinT : 0 < Real.sin t := by
      have hprodpos : 0 < (1 - δ / 2) * Real.sin Θ := mul_pos hsinΘfactor hsinΘ
      linarith [hratioT.1]
    have hrho : (1 - δ) / (1 - δ / 2) < 1 := by
      apply (div_lt_iff₀ hsinΘfactor).2
      linarith
    have hfrac : ((m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) / Real.sin t < 1 :=
      lt_of_le_of_lt hratioT.2.2.2 hrho
    have hmlsin : (m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L < Real.sin t := by
      simpa using (div_lt_iff₀ hsinT).1 hfrac
    have hSinId := hSin L m t hsinT hmlsin
    have hCoeffExact : (r0 / 2) * At * As * Real.sin γT = D := by
      simpa [r0, k, At, As, qT, qS, γT, D] using
        (ks_coeff_identity (q := qT) (s := qS)
          (r := Real.sqrt (1 - ((m : ℝ) / SphereLib.Slepian.Internal.BulkVariance.Defs.t3k L) ^ 2))
          (st := Real.sin t) (sg := Real.sin (SphereLib.Slepian.Internal.BulkVariance.Defs.t3gap L m t))
          (lt_of_lt_of_le (one_div_pos.mpr hBr) hqTlo)
          (lt_of_lt_of_le (one_div_pos.mpr hBr) hqSlo)
          (by simpa [qT, γT] using hSinId))
    have hBgdivNonneg : 0 ≤ Bg / k := div_nonneg hBg.le hkpos.le
    have hAprodNonneg : 0 ≤ At * As := mul_nonneg hAt0 hAs0
    have hPair : |a - r0 / 2| * (At * As) ≤ (Bg / k) * M ^ 2 :=
      mul_le_mul hgapA hAtAs hAprodNonneg hBgdivNonneg
    have hPairNonneg : 0 ≤ (Bg / k) * M ^ 2 := mul_nonneg hBgdivNonneg (sq_nonneg M)
    have hsinAbs : |Real.sin γT| ≤ 1 := Real.abs_sin_le_one γT
    have hCoeffEq : a * At * As * Real.sin γT - D =
        (a - r0 / 2) * At * As * Real.sin γT := by rw [← hCoeffExact]; ring
    have hCoeffErr : |a * At * As * Real.sin γT - D| ≤ Bg * M ^ 2 / k := by
      rw [hCoeffEq, abs_mul, abs_mul, abs_mul, abs_of_nonneg hAt0, abs_of_nonneg hAs0]
      calc
        |a - r0 / 2| * At * As * |Real.sin γT| =
            (|a - r0 / 2| * (At * As)) * |Real.sin γT| := by ring
        _ ≤ ((Bg / k) * M ^ 2) * 1 :=
          mul_le_mul hPair hsinAbs (abs_nonneg _) hPairNonneg
        _ = Bg * M ^ 2 / k := by ring
    have hSinNumEq : sinNum - target =
        (a * At * As * Real.sin γT - D) * Real.sin deltaPhase := by
      dsimp [sinNum, target]
      ring
    have hCoeffRhsNonneg : 0 ≤ Bg * M ^ 2 / k := by positivity
    have hSinErr : |sinNum - target| ≤ Bg * M ^ 2 / k := by
      rw [hSinNumEq, abs_mul]
      calc
        |a * At * As * Real.sin γT - D| * |Real.sin deltaPhase| ≤
            (Bg * M ^ 2 / k) * 1 :=
          mul_le_mul hCoeffErr (Real.abs_sin_le_one deltaPhase) (abs_nonneg _) hCoeffRhsNonneg
        _ = Bg * M ^ 2 / k := by ring
    have hzero : |adjNum - trigNum| ≤ 0 := by rw [hAdjModelEq]; simp
    have htotal := ks_abs_chain5 hNumErr hAdjErr hzero hTrigErr hSinErr
    have hK : 12 * Bw ^ 2 + 2 * Ca * M + Bg * M ^ 2 ≤ C := by
      have hrest : 0 ≤ 1 + M ^ 2 * Cl := by positivity
      dsimp [C]
      linarith
    have hD : M ^ 2 * Cl ≤ C := by
      have hrest : 0 ≤ 1 + 12 * Bw ^ 2 + 2 * Ca * M + Bg * M ^ 2 := by positivity
      dsimp [C]
      linarith
    have hkinv0 : 0 ≤ 1 / k := by positivity
    calc
      |num - target| ≤
          (12 * Bw ^ 2 / k) + (2 * Ca * M / k) + 0 +
            (M ^ 2 * Cl * (s - t)) + (Bg * M ^ 2 / k) := by
              simpa [add_assoc, add_left_comm, add_comm] using htotal
      _ = (12 * Bw ^ 2 + 2 * Ca * M + Bg * M ^ 2) * (1 / k) +
            (M ^ 2 * Cl) * (s - t) := by ring
      _ ≤ C * (1 / k) + C * (s - t) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hK hkinv0)
              (mul_le_mul_of_nonneg_right hD hdt)
      _ = C * (1 / k + (s - t)) := by ring


end SphereLib.Slepian.Internal.BulkVariance.KernelShell.Numerator
