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

/-! The proof of `BulkVariance.WkbEnergy.Assemble`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Assemble

lemma we_diff_deriv_aux {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  exact (hf.derivWithin (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt (by norm_num)

theorem main :
    SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weDomain →
    SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weEnergyDeriv →
    SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weGronwall →
    SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Defs.weInitial →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3angularODE →
    ∀ Θ δ d : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 → 0 < δ → δ < 1 →
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3good Θ δ d →
    (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3regBulk Θ δ d B) →
    (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3init Θ δ B) →
    (∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3residual Θ δ d B) →
    ∃ B > 0, SphereLib.Slepian.Internal.BulkVariance.Defs.t3wkb Θ δ d B := by
  intro hDomain hEnergyDeriv hGronwall hInitial hODE
  intro Θ δ d hΘ hΘpi hδ hδ1 hgood hregExists hinitExists hresExists
  rcases hregExists with ⟨Breg, hBreg, hreg⟩
  rcases hinitExists with ⟨Binit, hBinit, hinit⟩
  rcases hresExists with ⟨Bres, hBres, hres⟩
  let K : ℝ := Breg + Bres + 1
  have hKpos : 0 < K := by dsimp [K]; linarith
  have hKgeReg : Breg ≤ K := by dsimp [K]; linarith
  have hKgeRes : Bres ≤ K := by dsimp [K]; linarith
  obtain ⟨C, hC, hED⟩ := hEnergyDeriv K hKpos
  let K0 : ℝ := Breg + Binit + 1
  have hK0pos : 0 < K0 := by dsimp [K0]; linarith
  have hK0geReg : Breg ≤ K0 := by dsimp [K0]; linarith
  let F : ℝ := (2 * K0 ^ 2 + 2 * K0 ^ 4 + 1) * Real.exp (C * Real.pi)
  have hFpos : 0 < F := by
    dsimp [F]
    positivity
  have hFnonneg : 0 ≤ F := le_of_lt hFpos
  let Bout : ℝ := Bres + 2 * Real.sqrt F + 2 * K * Real.sqrt F + 1
  have hBout : 0 < Bout := by dsimp [Bout]; positivity
  rcases hgood with ⟨hd, hΘd, hpid, hsin⟩
  let a : ℝ := Θ - d
  let b : ℝ := Real.pi / 2 + d
  have ha : a ≤ Real.pi / 2 := by dsimp [a]; linarith [hΘpi]
  have hb : Real.pi / 2 ≤ b := by dsimp [b]; linarith
  have hJ : SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d = Set.Icc a b := by
    simp [a, b, SphereLib.Slepian.Internal.BulkVariance.Defs.t3J]
  have ht0J : Real.pi / 2 ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
    rw [hJ]
    exact ⟨ha, hb⟩
  refine ⟨Bout, hBout, ?_⟩
  intro L m l hbulk hl t ht
  have hdomain := hDomain Θ δ d L m l hΘ hΘpi hδ hδ1
    ⟨hd, hΘd, hpid, hsin⟩ hbulk hl
  have hml : m ≤ l := hdomain.1
  have htDomain := hdomain.2 ht
  have huAt := hODE l m hml t htDomain
  have hregAt := hreg L m l hbulk hl t ht
  have hresAt := hres L m l hbulk hl t ht
  rcases huAt with ⟨hucd_t, huode_t⟩
  rcases hregAt with ⟨hqcd_t, hqlo_t, hqhi_t, hqderiv_t, hqsecond_t, hr_t⟩
  rcases hresAt with ⟨hvcd_t, hv_t, hvderiv_t, hvres_t⟩
  let k : ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3k l
  let q : ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m
  let r : ℝ → ℝ := SphereLib.Slepian.Internal.BulkVariance.Defs.t3r
  let w : ℝ → ℝ := fun s => SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s -
    SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m s
  let E : ℝ → ℝ := fun s => w s ^ 2 + (deriv w s / (k * q s)) ^ 2
  have hk : 1 / 2 ≤ k := by
    dsimp [k, SphereLib.Slepian.Internal.BulkVariance.Defs.t3k]
    calc
      1 / 2 = 0 + 1 / 2 := by ring
      _ ≤ (l : ℝ) + 1 / 2 := add_le_add (Nat.cast_nonneg l) le_rfl
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hk
  have hwcd_t : ContDiffAt ℝ 2 w t := by
    dsimp [w]
    exact hucd_t.sub hvcd_t
  have hqC1_t : ContDiffAt ℝ 1 q t := by
    dsimp [q]
    exact hqcd_t.of_le (by norm_num)
  have hODEres_t :
      |deriv (deriv w) t + (k ^ 2 * q t ^ 2 + r t) * w t| ≤ K := by
    have hEqDeriv : deriv (deriv w) t =
        deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) t -
          deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t := by
      have hev : deriv w =ᶠ[nhds t]
          (fun s => deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) s -
            deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) s) := by
        filter_upwards [hucd_t.eventually (by norm_num), hvcd_t.eventually (by norm_num)]
          with s hus hvs
        have hus' : DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) s :=
          hus.differentiableAt (by norm_num)
        have hvs' : DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) s :=
          hvs.differentiableAt (by norm_num)
        dsimp [w]
        exact deriv_sub hus' hvs'
      calc
        deriv (deriv w) t = deriv (fun s =>
            deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) s -
              deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) s) t := by
          exact hev.deriv.self_of_nhds
        _ = deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) t -
            deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t := by
          exact deriv_sub (we_diff_deriv_aux hucd_t)
            (we_diff_deriv_aux hvcd_t)
    let A : ℝ := k ^ 2 * q t ^ 2 + r t
    have huode :
        deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) t +
          A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t = 0 := by
      simpa [A, k, q, r] using huode_t
    have huSecond : deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) t =
        -A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t := by linarith
    have hODEw : deriv (deriv w) t + A * w t =
        -(deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t +
          A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t) := by
      rw [hEqDeriv, huSecond]
      dsimp [w]
      ring
    have hvres :
        |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) t +
          A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ Bres := by
      simpa [A, k, q, r] using hvres_t
    rw [hODEw, abs_neg]
    exact le_trans hvres (by dsimp [K]; linarith)
  have ht0bounds : Real.pi / 2 ∈ Set.Icc a b := by rw [← hJ]; exact ht0J
  have hODE0 := hODE l m hml (Real.pi / 2) (by
    have hdom := hDomain Θ δ d L m l hΘ hΘpi hδ hδ1
      ⟨hd, hΘd, hpid, hsin⟩ hbulk hl
    exact hdom.2 ht0J)
  have hreg0 := hreg L m l hbulk hl (Real.pi / 2) ht0J
  have hres0 := hres L m l hbulk hl (Real.pi / 2) ht0J
  rcases hODE0 with ⟨hucd_0, _⟩
  rcases hreg0 with ⟨hqcd_0, hqlo_0, hqhi_0, hqderiv_0, hqsecond_0, hr_0⟩
  rcases hres0 with ⟨hvcd_0, hv_0, hvderiv_0, hvres_0⟩
  have hfirst0 : deriv w (Real.pi / 2) =
      deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) (Real.pi / 2) -
        deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) (Real.pi / 2) := by
    dsimp [w]
    exact deriv_sub (hucd_0.differentiableAt (by norm_num))
      (hvcd_0.differentiableAt (by norm_num))
  have hinitDataB : |w (Real.pi / 2)| +
        |deriv w (Real.pi / 2)| / k ≤ Binit / k := by
    rw [hfirst0]
    simpa [w, k] using hinit L m l hbulk hl
  have hinitData : |w (Real.pi / 2)| +
        |deriv w (Real.pi / 2)| / k ≤ K0 / k :=
    le_trans hinitDataB (div_le_div_of_nonneg_right (by dsimp [K0]; linarith) hkpos.le)
  have hK0inv : 1 / K0 ≤ 1 / Breg := by
    rw [div_le_div_iff₀ hK0pos hBreg]
    simpa using hK0geReg
  have hq0K : 1 / K0 ≤ q (Real.pi / 2) := by
    have hq0lo : 1 / Breg ≤ q (Real.pi / 2) := by simpa [q] using hqlo_0
    exact le_trans hK0inv hq0lo
  have hE0 : E (Real.pi / 2) ≤ (2 * K0 ^ 2 + 2 * K0 ^ 4) / k ^ 2 := by
    have h0 := hInitial K0 k (q (Real.pi / 2)) (w (Real.pi / 2))
      (deriv w (Real.pi / 2)) hK0pos hk hq0K hinitData
    simpa [E] using h0
  have hEnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ E s := by
    intro s hs
    dsimp [E]
    positivity
  have hDiffBound : ∀ s ∈ Set.Icc a b,
      DifferentiableAt ℝ E s ∧ |deriv E s| ≤ C * (E s + 1 / k ^ 2) := by
    intro s hs
    have hsJ : s ∈ SphereLib.Slepian.Internal.BulkVariance.Defs.t3J Θ d := by
      rw [hJ]
      exact hs
    have hdomS := hDomain Θ δ d L m l hΘ hΘpi hδ hδ1
      ⟨hd, hΘd, hpid, hsin⟩ hbulk hl
    have hODEs := hODE l m hml s (hdomS.2 hsJ)
    have hregs := hreg L m l hbulk hl s hsJ
    have hress := hres L m l hbulk hl s hsJ
    rcases hODEs with ⟨hucd_s, huode_s⟩
    rcases hregs with ⟨hqcd_s, hqlo_s, hqhi_s, hqderiv_s, hqsecond_s, hr_s⟩
    rcases hress with ⟨hvcd_s, hv_s, hvderiv_s, hvres_s⟩
    have hwcd_s : ContDiffAt ℝ 2 w s := by
      dsimp [w]
      exact hucd_s.sub hvcd_s
    have hqC1_s : ContDiffAt ℝ 1 q s := by
      dsimp [q]
      exact hqcd_s.of_le (by norm_num)
    have hqpos_s : 0 < q s := by
      change 0 < SphereLib.Slepian.Internal.BulkVariance.Defs.t3q l m s
      have hpos : 0 < 1 / Breg := div_pos Real.zero_lt_one hBreg
      exact lt_of_lt_of_le hpos hqlo_s
    have hwDiff_s : DifferentiableAt ℝ w s := hwcd_s.differentiableAt (by norm_num)
    have hderivwDiff_s : DifferentiableAt ℝ (deriv w) s :=
      we_diff_deriv_aux hwcd_s
    have hqDiff_s : DifferentiableAt ℝ q s := hqC1_s.differentiableAt (by norm_num)
    have hdenDiff_s : DifferentiableAt ℝ (fun x => k * q x) s := by fun_prop
    have hdenne_s : k * q s ≠ 0 := ne_of_gt (mul_pos hkpos hqpos_s)
    have hquotDiff_s : DifferentiableAt ℝ (fun x => deriv w x / (k * q x)) s :=
      hderivwDiff_s.div hdenDiff_s hdenne_s
    have hEdiff_s : DifferentiableAt ℝ E s := by
      dsimp [E]
      exact (hwDiff_s.pow 2).add (hquotDiff_s.pow 2)
    have hKinv : 1 / K ≤ 1 / Breg := by
      rw [div_le_div_iff₀ hKpos hBreg]
      simpa using hKgeReg
    have hqloK_s : 1 / K ≤ q s := le_trans hKinv hqlo_s
    have hqhiK_s : q s ≤ K := le_trans hqhi_s (by dsimp [K]; linarith)
    have hqderivK_s : |deriv q s| ≤ K :=
      le_trans hqderiv_s (by dsimp [K]; linarith)
    have hrK_s : |r s| ≤ K := by
      have hrr : |r s| ≤ Breg := by simpa [r] using hr_s
      exact le_trans hrr (by dsimp [K]; linarith)
    have hODEres_s :
        |deriv (deriv w) s + (k ^ 2 * q s ^ 2 + r s) * w s| ≤ K := by
      have hEqDeriv : deriv (deriv w) s =
          deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) s -
            deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) s := by
        have hev : deriv w =ᶠ[nhds s]
            (fun x => deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) x -
              deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) x) := by
          filter_upwards [hucd_s.eventually (by norm_num), hvcd_s.eventually (by norm_num)]
            with x hux hvx
          have hux' : DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) x :=
            hux.differentiableAt (by norm_num)
          have hvx' : DifferentiableAt ℝ (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) x :=
            hvx.differentiableAt (by norm_num)
          dsimp [w]
          exact deriv_sub hux' hvx'
        calc
          deriv (deriv w) s = deriv (fun x =>
              deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) x -
                deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) x) s := by
            exact hev.deriv.self_of_nhds
          _ = deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) s -
              deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) s := by
            exact deriv_sub (we_diff_deriv_aux hucd_s)
              (we_diff_deriv_aux hvcd_s)
      let A : ℝ := k ^ 2 * q s ^ 2 + r s
      have huode :
          deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) s +
            A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s = 0 := by
        simpa [A, k, q, r] using huode_s
      have huSecond : deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m)) s =
          -A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m s := by linarith
      have hODEw : deriv (deriv w) s + A * w s =
          -(deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) s +
            A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m s) := by
        rw [hEqDeriv, huSecond]
        dsimp [w]
        ring
      have hvres :
          |deriv (deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m)) s +
            A * SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m s| ≤ Bres := by
        simpa [A, k, q, r] using hvres_s
      rw [hODEw, abs_neg]
      exact le_trans hvres (by dsimp [K]; linarith)
    have hqhiK : q s ≤ K := hqhiK_s
    have hqderivK : |deriv q s| ≤ K := hqderivK_s
    have hrK : |r s| ≤ K := hrK_s
    have henergy := hED k q r w s hk hwcd_s hqC1_s hqloK_s hqhiK
      hqderivK hrK hODEres_s
    refine ⟨hEdiff_s, ?_⟩
    simpa [E] using henergy
  have hGrResult := hGronwall E a b (Real.pi / 2) C (1 / k ^ 2)
    ha hb hC.le (by positivity) hEnonneg hDiffBound
  have htIcc : t ∈ Set.Icc a b := by rw [← hJ]; exact ht
  have hEt := hGrResult t htIcc
  have htinside : 0 < t ∧ t < Real.pi := by
    change Θ - d ≤ t ∧ t ≤ Real.pi / 2 + d at ht
    exact ⟨lt_of_lt_of_le hΘd ht.1, lt_of_le_of_lt ht.2 hpid⟩
  have hdist : |t - Real.pi / 2| ≤ Real.pi := by
    rw [abs_le]
    constructor
    · linarith [htinside.1, Real.pi_pos]
    · linarith [htinside.2, Real.pi_pos]
  have hcoef : E (Real.pi / 2) + 1 / k ^ 2 ≤
      (2 * K0 ^ 2 + 2 * K0 ^ 4 + 1) / k ^ 2 := by
    calc
      E (Real.pi / 2) + 1 / k ^ 2 ≤
          (2 * K0 ^ 2 + 2 * K0 ^ 4) / k ^ 2 + 1 / k ^ 2 :=
        add_le_add_left hE0 _
      _ = (2 * K0 ^ 2 + 2 * K0 ^ 4 + 1) / k ^ 2 := by ring
  have hexp : Real.exp (C * |t - Real.pi / 2|) ≤ Real.exp (C * Real.pi) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hC.le)
  have hExpNonneg : 0 ≤ Real.exp (C * |t - Real.pi / 2|) := le_of_lt (Real.exp_pos _)
  have hnumNonneg : 0 ≤ 2 * K0 ^ 2 + 2 * K0 ^ 4 + 1 := by
    have hterm1 : 0 ≤ 2 * K0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg K0)
    have hterm2 : 0 ≤ 2 * K0 ^ 4 := by
      have hpow : K0 ^ 4 = (K0 ^ 2) ^ 2 := by ring
      rw [hpow]
      exact mul_nonneg (by norm_num) (sq_nonneg (K0 ^ 2))
    exact add_nonneg (add_nonneg hterm1 hterm2) (by norm_num)
  have hcoefNonneg : 0 ≤ (2 * K0 ^ 2 + 2 * K0 ^ 4 + 1) / k ^ 2 :=
    div_nonneg hnumNonneg (sq_nonneg k)
  have hEbound : E t ≤ F / k ^ 2 := by
    calc
      E t ≤ (E (Real.pi / 2) + 1 / k ^ 2) * Real.exp (C * |t - Real.pi / 2|) := hEt
      _ ≤ ((2 * K0 ^ 2 + 2 * K0 ^ 4 + 1) / k ^ 2) * Real.exp (C * Real.pi) :=
        mul_le_mul hcoef hexp hExpNonneg hcoefNonneg
      _ = F / k ^ 2 := by dsimp [F]; ring
  have hEbound' : w t ^ 2 + (deriv w t / (k * q t)) ^ 2 ≤ F / k ^ 2 := by
    simpa [E] using hEbound
  have hwRatioSq : (deriv w t / (k * q t)) ^ 2 ≤ F / k ^ 2 := by
    linarith [hEbound', sq_nonneg (w t)]
  have hwSq : w t ^ 2 ≤ F / k ^ 2 := by
    linarith [hEbound', sq_nonneg (deriv w t / (k * q t))]
  have hwabs : |w t| ≤ Real.sqrt F / k := by
    apply (sq_le_sq₀ (abs_nonneg (w t))
      (div_nonneg (Real.sqrt_nonneg F) hkpos.le)).1
    simpa [sq_abs, div_pow, Real.sq_sqrt hFnonneg] using hwSq
  have hratioAbs : |deriv w t / (k * q t)| ≤ Real.sqrt F / k := by
    apply (sq_le_sq₀ (abs_nonneg (deriv w t / (k * q t)))
      (div_nonneg (Real.sqrt_nonneg F) hkpos.le)).1
    simpa [sq_abs, div_pow, Real.sq_sqrt hFnonneg] using hwRatioSq
  have hqpos : 0 < q t := by
    have hpos : 0 < 1 / Breg := div_pos Real.zero_lt_one hBreg
    simpa [q] using lt_of_lt_of_le hpos hqlo_t
  have hqhiK : q t ≤ K := le_trans hqhi_t (by dsimp [K]; linarith)
  have hderivFactor : deriv w t =
      (deriv w t / (k * q t)) * (k * q t) := by
    field_simp [ne_of_gt (mul_pos hkpos hqpos)]
  have hdenAbs : |k * q t| ≤ k * K := by
    rw [abs_of_pos (mul_pos hkpos hqpos)]
    exact mul_le_mul_of_nonneg_left hqhiK hkpos.le
  have hwderivabs : |deriv w t| ≤ K * Real.sqrt F := by
    calc
      |deriv w t| = |(deriv w t / (k * q t)) * (k * q t)| := congrArg abs hderivFactor
      _ = |deriv w t / (k * q t)| * |k * q t| := abs_mul _ _
      _ ≤ (Real.sqrt F / k) * (k * K) :=
        mul_le_mul hratioAbs hdenAbs (abs_nonneg _) (by positivity)
      _ = K * Real.sqrt F := by field_simp [ne_of_gt hkpos] <;> ring
  have htwo : 1 ≤ 2 * k := by
    calc
      1 = 2 * (1 / 2) := by norm_num
      _ ≤ 2 * k := mul_le_mul_of_nonneg_left hk (by norm_num)
  have hkinv : 1 / k ≤ 2 := (div_le_iff₀ hkpos).2 htwo
  have hsqrtdiv : Real.sqrt F / k ≤ 2 * Real.sqrt F := by
    calc
      Real.sqrt F / k = Real.sqrt F * (1 / k) := by ring
      _ ≤ Real.sqrt F * 2 :=
        mul_le_mul_of_nonneg_left hkinv (Real.sqrt_nonneg F)
      _ = 2 * Real.sqrt F := by ring
  have hfirstt : deriv w t =
      deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t -
        deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t := by
    dsimp [w]
    exact deriv_sub (hucd_t.differentiableAt (by norm_num))
      (hvcd_t.differentiableAt (by norm_num))
  have huAbs : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t| ≤
      Bres + 2 * Real.sqrt F := by
    have huEq : SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t = w t +
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t := by dsimp [w]; ring
    calc
      |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t| ≤ |w t| +
          |SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| := by
        rw [huEq]
        exact abs_add_le _ _
      _ ≤ Real.sqrt F / k + Bres := add_le_add hwabs hv_t
      _ ≤ 2 * Real.sqrt F + Bres := add_le_add hsqrtdiv le_rfl
      _ = Bres + 2 * Real.sqrt F := by ring
  have huderivAbs : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t| ≤
      (Bres + 2 * K * Real.sqrt F) * k := by
    have huDerivEq : deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t =
        deriv w t + deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t := by
      rw [hfirstt]
      ring
    have hKsqrt_nonneg : 0 ≤ K * Real.sqrt F := mul_nonneg (le_of_lt hKpos) (Real.sqrt_nonneg F)
    have hScale : K * Real.sqrt F ≤ (2 * K * Real.sqrt F) * k := by
      have hh : 1 ≤ 2 * k := htwo
      calc
        K * Real.sqrt F = (K * Real.sqrt F) * 1 := by ring
        _ ≤ (K * Real.sqrt F) * (2 * k) :=
          mul_le_mul_of_nonneg_left hh hKsqrt_nonneg
        _ = (2 * K * Real.sqrt F) * k := by ring
    calc
      |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t| ≤
          |deriv w t| + |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m) t| := by
        rw [huDerivEq]
        exact abs_add_le _ _
      _ ≤ K * Real.sqrt F + Bres * k := add_le_add hwderivabs hvderiv_t
      _ ≤ (2 * K * Real.sqrt F) * k + Bres * k := add_le_add hScale (by rfl)
      _ = (Bres + 2 * K * Real.sqrt F) * k := by ring
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have honeNonneg : (0 : ℝ) ≤ 1 := by norm_num
  have htermKroot : 0 ≤ 2 * K * Real.sqrt F :=
    mul_nonneg (mul_nonneg htwoNonneg (le_of_lt hKpos)) (Real.sqrt_nonneg F)
  have hremU : 0 ≤ 2 * K * Real.sqrt F + 1 := add_nonneg htermKroot honeNonneg
  have hrootTerm : 0 ≤ 2 * Real.sqrt F := mul_nonneg htwoNonneg (Real.sqrt_nonneg F)
  have hremD : 0 ≤ 2 * Real.sqrt F + 1 := add_nonneg hrootTerm honeNonneg
  have hBoutU : Bres + 2 * Real.sqrt F ≤ Bout := by
    dsimp [Bout]
    calc
      Bres + 2 * Real.sqrt F ≤ (Bres + 2 * Real.sqrt F) + (2 * K * Real.sqrt F + 1) :=
        le_add_of_nonneg_right hremU
      _ = Bres + 2 * Real.sqrt F + 2 * K * Real.sqrt F + 1 := by ring
  have hBoutD : Bres + 2 * K * Real.sqrt F ≤ Bout := by
    dsimp [Bout]
    calc
      Bres + 2 * K * Real.sqrt F ≤ (Bres + 2 * K * Real.sqrt F) + (2 * Real.sqrt F + 1) :=
        le_add_of_nonneg_right hremD
      _ = Bres + 2 * Real.sqrt F + 2 * K * Real.sqrt F + 1 := by ring
  have hBoutW : Real.sqrt F ≤ Bout := by
    have hroot : Real.sqrt F ≤ 2 * Real.sqrt F := by
      calc
        Real.sqrt F = Real.sqrt F * 1 := by ring
        _ ≤ Real.sqrt F * 2 :=
          mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg F)
        _ = 2 * Real.sqrt F := by ring
    exact le_trans hroot (le_trans (le_add_of_nonneg_left hBres.le) hBoutU)
  have hwFinal : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t -
      SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t| ≤ Bout / k := by
    have hwEq : SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t -
        SphereLib.Slepian.Internal.BulkVariance.Defs.t3v l m t = w t := rfl
    rw [hwEq]
    calc
      |w t| ≤ Real.sqrt F / k := hwabs
      _ ≤ Bout / k := div_le_div_of_nonneg_right hBoutW hkpos.le
  have huFinal : |SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m t| ≤ Bout :=
    le_trans huAbs hBoutU
  have huderivFinal : |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t| ≤
      Bout * k := by
    calc
      |deriv (SphereLib.Slepian.Internal.BulkVariance.Defs.t3u l m) t| ≤
          (Bres + 2 * K * Real.sqrt F) * k := huderivAbs
      _ ≤ Bout * k := mul_le_mul_of_nonneg_right hBoutD hkpos.le
  exact ⟨by simpa [k] using hwFinal, huFinal, by simpa [k] using huderivFinal⟩


end SphereLib.Slepian.Internal.BulkVariance.WkbEnergy.Assemble
