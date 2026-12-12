import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLaw
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.Spectral.CapBlockSpectralLaw
import SphereLib.Internal.CapLaw.CapSymmetricMomentLaw
import SphereLib.Internal.CapLaw.CapComparison
import SphereLib.Internal.CapLaw.ModelMomentLaw

/-! leaf SPECLAW_whole of blueprint SPECLAW -/

namespace SphereLib.Internal.Spectral.CapSpectralFunctionLaw.CapSpectralFunctionConclusion

noncomputable def specSigma (Θ : ℝ) (L m i : ℕ) : ℝ :=
  if h : i < L + 1 - m then
    (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
      (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
  else 0

noncomputable def specBlockSum (Θ : ℝ) (g : ℝ → ℝ) (L m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (L + 1 - m), specSigma Θ L m i * g (specSigma Θ L m i)

theorem specBlockSum_eq_fin (Θ : ℝ) (g : ℝ → ℝ) (L m : ℕ) :
    specBlockSum Θ g L m =
      ∑ i : Fin (L + 1 - m),
        (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
          (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i) *
          g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
            (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) := by
  unfold specBlockSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp [specSigma]

theorem specBlockSum_abs_le (Θ : ℝ) (L m : ℕ) (g : ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), |g t| ≤ M) :
    |specBlockSum Θ g L m| ≤ M * SphereLib.Slepian.blockVariance Θ L m := by
  let n : ℕ := L + 1 - m
  let σ : ℕ → ℝ := specSigma Θ L m
  have hspec := SphereLib.Slepian.spectrumInUnit Θ
  have hσnonneg : ∀ i : Fin n, 0 ≤ σ i.val := by
    intro i
    have hidx : i.val < L + 1 - m := by simpa [n] using i.isLt
    dsimp [σ, specSigma]
    rw [if_pos hidx]
    exact mul_nonneg (hspec L m i).1 (sub_nonneg.mpr (hspec L m i).2)
  have hσle : ∀ i : Fin n, σ i.val ≤ 1 / 4 := by
    intro i
    have h := hspec L m i
    have hidx : i.val < L + 1 - m := by simpa [n] using i.isLt
    dsimp [σ, specSigma]
    rw [if_pos hidx]
    nlinarith [sq_nonneg ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i - 1 / 2)]
  have hVar : SphereLib.Slepian.blockVariance Θ L m = ∑ i : Fin n, σ i.val := by
    unfold SphereLib.Slepian.blockVariance
    rw [SphereLib.Slepian.re_trace_sub_mul_self_eq_sum (n := Fin n)
      (A := SphereLib.Slepian.capBlock Θ L m)
      (SphereLib.Slepian.capBlock_isHermitian Θ L m)]
    simp [σ, specSigma, n]
  have hSum : specBlockSum Θ g L m =
      ∑ i : Fin n, σ i.val * g (σ i.val) := by
    dsimp [specBlockSum, σ]
    rw [← Fin.sum_univ_eq_sum_range]
  calc
    |specBlockSum Θ g L m| ≤ ∑ i : Fin n, |σ i.val * g (σ i.val)| := by
      rw [hSum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, M * σ i.val := by
      apply Finset.sum_le_sum
      intro i hi
      have hσ := hσnonneg i
      have hgi := hg (σ i.val) ⟨hσ, hσle i⟩
      rw [abs_mul, abs_of_nonneg hσ]
      calc
        σ i.val * |g (σ i.val)| ≤ σ i.val * M := mul_le_mul_of_nonneg_left hgi hσ
        _ = M * σ i.val := by ring
    _ = M * SphereLib.Slepian.blockVariance Θ L m := by
      rw [← Finset.mul_sum, ← hVar]

theorem main :
    ∀ Θ : ℝ, 0 < Θ → Θ ≤ Real.pi / 2 →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
        let σ : ℕ → ℕ → (ℕ → ℝ) := fun L m i =>
          if h : i < L + 1 - m then
            (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩ *
              (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues ⟨i, h⟩)
          else 0
        let blockSum : ℕ → ℕ → ℝ := fun L m =>
          ∑ i ∈ Finset.range (L + 1 - m), σ L m i * g (σ L m i)
        Filter.Tendsto (fun L : ℕ =>
          (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) /
            (L * Real.log L))
          Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2 *
            ∫ t in (0 : ℝ)..1, g (t * (1 - t)))) := by
  intro Θ hΘ hΘpi g hg
  let σ : ℕ → ℕ → ℕ → ℝ := fun L m i => specSigma Θ L m i
  let blockSum : ℕ → ℕ → ℝ := fun L m => specBlockSum Θ g L m
  have hpi : 0 < Real.pi := Real.pi_pos
  have hΘlt : Θ < Real.pi := by
    calc
      Θ ≤ Real.pi / 2 := hΘpi
      _ < Real.pi := by nlinarith [Real.pi_pos]
  have hsPos : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ hΘlt
  have hsLe : Real.sin Θ ≤ 1 := Real.sin_le_one Θ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hgBound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), |g t| ≤ M := by
    intro t ht
    have h := hC t ht
    simpa only [Real.norm_eq_abs] using h.trans (le_max_left C 0)
  have hBlockBound : ∀ L m : ℕ, |blockSum L m| ≤ M * SphereLib.Slepian.blockVariance Θ L m := by
    intro L m
    dsimp [blockSum, specBlockSum, σ, specSigma]
    exact specBlockSum_abs_le Θ L m g M hM hgBound
  let s : ℝ := Real.sin Θ
  let I : ℝ := ∫ t in (0 : ℝ)..1, g (t * (1 - t))
  let T : ℝ := s / Real.pi ^ 2 * I
  let c : ℝ := 1 / (2 * Real.pi ^ 2) * I
  let f : ℕ → ℕ → ℝ := fun L m => blockSum L m
  have hbulkLaw : ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ (1 - δ) * s * (L : ℝ) →
        |f L m / Real.log (L : ℝ) - c| ≤ η := by
    intro δ hδ η hη
    have hbulk := SphereLib.Internal.Spectral.CapBlockSpectralLaw.whole Θ
      (SphereLib.Internal.CapLaw.CapSymmetricMomentLaw.main Θ
        (SphereLib.Internal.CapLaw.CapComparison.main Θ hΘ hΘpi)
        SphereLib.Internal.CapLaw.ModelMomentLaw.main)
      g hg δ hδ η hη
    filter_upwards [hbulk] with L hL
    intro m hm
    have h := hL m hm
    rw [← specBlockSum_eq_fin Θ g L m] at h
    simpa [f, blockSum, c, I, s] using h
  let D : ℕ → ℝ := fun L => (L : ℝ) * Real.log (L : ℝ)
  let w : ℕ → ℕ → ℝ := fun L m => SphereLib.Slepian.blockVariance Θ L m
  let v : ℝ := 1 / (2 * Real.pi ^ 2)
  have hVarLaw := SphereLib.Slepian.bulkVarianceLaw Θ hΘ hΘpi
  have htotal : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / D L)
      Filter.atTop (nhds (s / Real.pi ^ 2)) := by
    simpa [D, s, SphereLib.Slepian.TotalVarianceLaw] using SphereLib.Slepian.totalVarianceLaw Θ hΘ hΘpi
  refine Metric.tendsto_atTop.2 ?_
  intro r hr
  let K : ℝ := |T| + M * (s / Real.pi ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let γ : ℝ := min (1 / 2) (r / (8 * (K + 1)))
  have hγ : 0 < γ := by
    dsimp [γ]
    apply lt_min
    · norm_num
    · positivity
  have hγhalf : γ ≤ (1 / 2 : ℝ) := le_trans (min_le_left _ _) (by norm_num)
  have hγlt : γ < 1 := by linarith
  have hγle : γ ≤ r / (8 * (K + 1)) := min_le_right _ _
  have hKden : 0 < 8 * (K + 1) := by positivity
  have hKone : K + 1 ≠ 0 := ne_of_gt (by linarith [hK])
  have hKdiv : K / (K + 1) ≤ 1 := by
    apply (div_le_one (by linarith [hK])).2
    linarith
  have hγK : γ * K ≤ r / 8 := by
    calc
      γ * K ≤ (r / (8 * (K + 1))) * K := mul_le_mul_of_nonneg_right hγle hK
      _ = (r / 8) * (K / (K + 1)) := by
        field_simp [hKone]
      _ ≤ (r / 8) * 1 := mul_le_mul_of_nonneg_left hKdiv (by positivity : 0 ≤ r / 8)
      _ = r / 8 := by ring
  have hTpart : |T| ≤ K := by
    dsimp [K]
    have hnonneg : 0 ≤ M * (s / Real.pi ^ 2) := by positivity
    linarith [abs_nonneg T]
  have hMpart : M * (s / Real.pi ^ 2) ≤ K := by
    dsimp [K]
    linarith [abs_nonneg T]
  have hγT : γ * |T| ≤ r / 8 := by
    calc
      γ * |T| ≤ γ * K := mul_le_mul_of_nonneg_left hTpart hγ.le
      _ ≤ r / 8 := hγK
  have hγM : γ * (M * (s / Real.pi ^ 2)) ≤ r / 8 := by
    calc
      γ * (M * (s / Real.pi ^ 2)) ≤ γ * K := mul_le_mul_of_nonneg_left hMpart hγ.le
      _ ≤ r / 8 := hγK
  let a : ℝ := (1 - γ) * s
  have ha : 0 ≤ a := by dsimp [a, s]; positivity
  have haLe : a ≤ 1 := by
    dsimp [a, s]
    have hfactor : 0 ≤ 1 - γ := by linarith
    have hprod : (1 - γ) * Real.sin Θ ≤ Real.sin Θ := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - γ ≤ 1) (le_of_lt hsPos)]
    linarith
  let bp : ℕ → ℝ := fun L => blockSum L 0 +
      2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), blockSum L m
  let edgeF : ℕ → ℝ := fun L =>
      2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, blockSum L m
  let bv : ℕ → ℝ := fun L => SphereLib.Slepian.blockVariance Θ L 0 +
      2 * ∑ m ∈ Finset.Icc 1 (Nat.floor (a * (L : ℝ))), SphereLib.Slepian.blockVariance Θ L m
  let edgeV : ℕ → ℝ := fun L =>
      2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
        SphereLib.Slepian.blockVariance Θ L m
  have hbulkCut : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |f L m / Real.log (L : ℝ) - c| ≤ η := by
    intro η hη
    have h := hbulkLaw γ hγ η hη
    filter_upwards [h] with L hL
    intro m hm
    apply hL m
    simpa [a, s] using hm
  have hbp0 := SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a c ha f hbulkCut
  have hbp : Filter.Tendsto (fun L : ℕ => bp L / D L) Filter.atTop (nhds (2 * a * c)) := by
    simpa [bp, D, f] using hbp0
  let wLawCut : ℕ → ℕ → ℝ := w
  have hwCut : ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
      (m : ℝ) ≤ a * (L : ℝ) → |wLawCut L m / Real.log (L : ℝ) - v| ≤ η := by
    intro η hη
    have h := hVarLaw γ hγ η hη
    filter_upwards [h] with L hL
    intro m hm
    have hm' : (m : ℝ) ≤ (1 - γ) * Real.sin Θ * (L : ℝ) := by
      simpa [a, s] using hm
    have hh := hL m hm'
    simpa [wLawCut, w, v] using hh
  have hsort0 := SphereLib.Slepian.CapPlungeLaw.weighted_bulk_tendsto a v ha wLawCut hwCut
  have hsort : Filter.Tendsto (fun L : ℕ => bv L / D L) Filter.atTop (nhds (2 * a * v)) := by
    simpa [bv, D, w, wLawCut] using hsort0
  let z : ℕ → ℝ := fun L => SphereLib.Slepian.totalVariance Θ L / D L - bv L / D L
  have hZlimit : Filter.Tendsto z Filter.atTop (nhds (γ * s / Real.pi ^ 2)) := by
    have hdiff := htotal.sub hsort
    have hlim : s / Real.pi ^ 2 - 2 * a * v = γ * s / Real.pi ^ 2 := by
      dsimp [a, v]
      ring
    simpa only [z, hlim] using hdiff
  have hML : ∀ L : ℕ, Nat.floor (a * (L : ℝ)) ≤ L := by
    intro L
    have hf : (Nat.floor (a * (L : ℝ)) : ℝ) ≤ a * (L : ℝ) :=
      Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg L))
    have hle : a * (L : ℝ) ≤ (L : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right haLe (Nat.cast_nonneg L)
    exact_mod_cast hf.trans hle
  have hVsplit (L : ℕ) : SphereLib.Slepian.totalVariance Θ L = bv L + edgeV L := by
    rw [SphereLib.Slepian.CapPlungeLaw.variance_split L (Nat.floor (a * (L : ℝ))) (hML L)]
  have hFsplit (L : ℕ) :
      (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) = bp L + edgeF L := by
    rw [SphereLib.Slepian.CapPlungeLaw.sum_Icc_split (hML L) (fun m => blockSum L m)]
    ring
  have hZedge (L : ℕ) : z L = edgeV L / D L := by
    dsimp [z, D]
    rw [hVsplit L]
    dsimp [bv, edgeV]
    ring
  have hEdgeAbs (L : ℕ) : |edgeF L| ≤ M * edgeV L := by
    have hsum : |∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, blockSum L m| ≤
        M * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
          SphereLib.Slepian.blockVariance Θ L m := by
      calc
        |∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, blockSum L m| ≤
            ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, |blockSum L m| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            M * SphereLib.Slepian.blockVariance Θ L m := by
          apply Finset.sum_le_sum
          intro m hm
          exact hBlockBound L m
        _ = M * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            SphereLib.Slepian.blockVariance Θ L m := by rw [Finset.mul_sum]
    dsimp [edgeF, edgeV]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L, blockSum L m| ≤
          2 * (M * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            SphereLib.Slepian.blockVariance Θ L m) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = M * (2 * ∑ m ∈ Finset.Icc (Nat.floor (a * (L : ℝ)) + 1) L,
            SphereLib.Slepian.blockVariance Θ L m) := by ring
  have hDpos {L : ℕ} (hL : 2 ≤ L) : 0 < D L := by
    dsimp [D]
    apply mul_pos
    · exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hZNonneg (L : ℕ) : 0 ≤ edgeV L := by
    dsimp [edgeV]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro m hm
    exact SphereLib.Slepian.CapPlungeLaw.cap_block_variance_nonneg
      (SphereLib.Slepian.spectrumInUnit Θ) L m
  have hTotalSplitNorm {L : ℕ} (hL : 2 ≤ L) :
      (blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / D L =
        bp L / D L + edgeF L / D L := by
    rw [hFsplit L]
    field_simp [ne_of_gt (hDpos hL)] <;> ring
  have hlimitBulk : 2 * a * c = (1 - γ) * T := by
    dsimp [a, c, T, s]
    ring
  have hshiftEq : 2 * a * c - T = -(γ * T) := by
    rw [hlimitBulk]
    ring
  have hShift : |2 * a * c - T| ≤ r / 8 := by
    rw [hshiftEq, abs_neg, abs_mul, abs_of_nonneg hγ.le]
    calc
      γ * |T| ≤ γ * K := mul_le_mul_of_nonneg_left hTpart hγ.le
      _ ≤ r / 8 := hγK
  let ηz : ℝ := r / (8 * (M + 1))
  have hηz : 0 < ηz := by dsimp [ηz]; positivity
  have hMone : M + 1 ≠ 0 := ne_of_gt (by linarith [hM])
  have hMdiv : M / (M + 1) ≤ 1 := by
    apply (div_le_one (by linarith [hM])).2
    linarith
  have hMη : M * ηz ≤ r / 8 := by
    calc
      M * ηz = (r / 8) * (M / (M + 1)) := by
        dsimp [ηz]
        field_simp [hMone] <;> ring
      _ ≤ (r / 8) * 1 := mul_le_mul_of_nonneg_left hMdiv (by positivity : 0 ≤ r / 8)
      _ = r / 8 := by ring
  have hbpEvent := Metric.tendsto_atTop.1 hbp (r / 4) (by positivity)
  have hzEvent := Metric.tendsto_atTop.1 hZlimit ηz hηz
  rcases hbpEvent with ⟨Nb, hNb⟩
  rcases hzEvent with ⟨Nz, hNz⟩
  refine ⟨max Nb (max Nz 2), ?_⟩
  intro L hL
  have hNbL : Nb ≤ L := le_trans (le_max_left _ _) hL
  have hNzL : Nz ≤ L := le_trans (le_max_left Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hL)
  have hL2 : 2 ≤ L := le_trans (le_max_right Nz 2) (le_trans (le_max_right Nb (max Nz 2)) hL)
  have hD := hDpos hL2
  have hBPdist : dist (bp L / D L) (2 * a * c) < r / 4 := hNb L hNbL
  have hBPabs : |bp L / D L - 2 * a * c| < r / 4 := by
    simpa only [Real.dist_eq] using hBPdist
  have hZdist : dist (z L) (γ * s / Real.pi ^ 2) < ηz := hNz L hNzL
  have hZupper : z L < γ * s / Real.pi ^ 2 + ηz := by
    rw [Real.dist_eq] at hZdist
    have hh := abs_lt.mp hZdist
    linarith
  have hEdgeNorm : |edgeF L / D L| ≤ M * z L := by
    rw [abs_div, abs_of_pos hD]
    calc
      |edgeF L| / D L ≤ (M * edgeV L) / D L := div_le_div_of_nonneg_right (hEdgeAbs L) hD.le
      _ = M * (edgeV L / D L) := by ring
      _ = M * z L := by rw [← hZedge L]
  have hEdgeSmall : |edgeF L / D L| ≤ r / 4 := by
    calc
      |edgeF L / D L| ≤ M * z L := hEdgeNorm
      _ ≤ M * (γ * s / Real.pi ^ 2 + ηz) :=
        mul_le_mul_of_nonneg_left (le_of_lt hZupper) hM
      _ = γ * (M * (s / Real.pi ^ 2)) + M * ηz := by ring
      _ ≤ r / 8 + r / 8 := add_le_add hγM hMη
      _ = r / 4 := by ring
  have hTotClose : |(blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / D L - T| < r := by
    rw [hTotalSplitNorm hL2]
    have htriangle :
        |bp L / D L + edgeF L / D L - T| ≤
          |bp L / D L - 2 * a * c| + |edgeF L / D L| + |2 * a * c - T| := by
      calc
        |bp L / D L + edgeF L / D L - T| =
            |(bp L / D L - 2 * a * c) + (edgeF L / D L + (2 * a * c - T))| := by congr 1 <;> ring
        _ ≤ |bp L / D L - 2 * a * c| + |edgeF L / D L + (2 * a * c - T)| := abs_add_le _ _
        _ ≤ |bp L / D L - 2 * a * c| + (|edgeF L / D L| + |2 * a * c - T|) := by
          have hh := abs_add_le (edgeF L / D L) (2 * a * c - T)
          linarith
        _ = |bp L / D L - 2 * a * c| + |edgeF L / D L| + |2 * a * c - T| := by ring
    have hstrict : |bp L / D L - 2 * a * c| + |edgeF L / D L| + |2 * a * c - T| < r := by
      have := hBPabs
      linarith [hEdgeSmall, hShift]
    exact lt_of_le_of_lt htriangle hstrict
  have hdist : dist ((blockSum L 0 + 2 * ∑ m ∈ Finset.Icc 1 L, blockSum L m) / D L) T < r := by
    simpa only [Real.dist_eq] using hTotClose
  simpa [D, s, T, blockSum, specBlockSum, σ, specSigma] using hdist


end SphereLib.Internal.Spectral.CapSpectralFunctionLaw.CapSpectralFunctionConclusion
