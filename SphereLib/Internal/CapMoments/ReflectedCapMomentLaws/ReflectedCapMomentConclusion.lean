import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Internal.CapMoments.ReflectedCapBlockCount
import SphereLib.Internal.CapLaw.CapSymmetricMomentLaw
import SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw
import SphereLib.Internal.CapLaw.CapComparison
import SphereLib.Internal.CapLaw.ModelMomentLaw
import SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity
import SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity.ComplementaryEigenvalueReflection
import SphereLib.Internal.CapLaw.CapComparison.CyclicKernelComparison

/-! leaf ZREFL_whole of blueprint ZREFL -/

namespace SphereLib.Internal.CapMoments.ReflectedCapMomentLaws.ReflectedCapMomentConclusion

theorem zrefl_symMoment (Θ : ℝ) (L m n : ℕ) :
    SphereLib.Slepian.symMoment (Real.pi - Θ) L m n =
      SphereLib.Slepian.symMoment Θ L m n := by
  let A := SphereLib.Slepian.capBlock Θ L m
  let B := SphereLib.Slepian.capBlock (Real.pi - Θ) L m
  let U := SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rbsign (L + 1 - m)
  have hA : A.IsHermitian := by simpa [A] using SphereLib.Slepian.capBlock_isHermitian Θ L m
  have hB : B.IsHermitian := by simpa [B] using SphereLib.Slepian.capBlock_isHermitian (Real.pi - Θ) L m
  have hBU : B = U * (1 - A) * star U := by
    simpa [A, B, U, SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_star_sign] using
      SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_reflect_matrix Θ L m
  have hUU : U * star U = 1 := by
    rw [SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_star_sign]
    exact SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_sign_sq (L + 1 - m)
  have hU'U : star U * U = 1 := by
    rw [SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_star_sign]
    exact SphereLib.Internal.CapMoments.ReflectedCapBlockCount.CapBlockReflectionIdentity.rb_sign_sq (L + 1 - m)
  have hspec := (SphereLib.Internal.CapMoments.ComplementarySpectrumIdentity.ComplementaryEigenvalueReflection.main
    (Fin (L + 1 - m)) A B U hA hB hBU hUU hU'U n).1
  change (∑ i : Fin (L + 1 - m),
      ((SphereLib.Slepian.capBlock_isHermitian (Real.pi - Θ) L m).eigenvalues i *
        (1 - (SphereLib.Slepian.capBlock_isHermitian (Real.pi - Θ) L m).eigenvalues i)) ^ n) =
    (∑ i : Fin (L + 1 - m),
      ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
        (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) ^ n)
  have hsum := congrArg (fun s : Multiset ℝ => s.sum)
    (congrArg (Multiset.map (fun x : ℝ => (x * (1 - x)) ^ n)) hspec)
  have hA' : hA = SphereLib.Slepian.capBlock_isHermitian Θ L m := by
    apply Subsingleton.elim
  have hB' : hB = SphereLib.Slepian.capBlock_isHermitian (Real.pi - Θ) L m := by
    apply Subsingleton.elim
  rw [hA', hB'] at hsum
  simpa [SphereLib.Slepian.symMoment, List.sum_ofFn, mul_comm] using hsum

theorem zrefl_blockVariance (Θ : ℝ) (L m : ℕ) :
    SphereLib.Slepian.blockVariance (Real.pi - Θ) L m =
      SphereLib.Slepian.blockVariance Θ L m := by
  calc
    SphereLib.Slepian.blockVariance (Real.pi - Θ) L m =
        SphereLib.Slepian.symMoment (Real.pi - Θ) L m 1 :=
      (SphereLib.Internal.CapLaw.CapComparison.CyclicKernelComparison.capcmp_sym_one (Real.pi - Θ) L m).symm
    _ = SphereLib.Slepian.symMoment Θ L m 1 := zrefl_symMoment Θ L m 1
    _ = SphereLib.Slepian.blockVariance Θ L m :=
      SphereLib.Internal.CapLaw.CapComparison.CyclicKernelComparison.capcmp_sym_one Θ L m

theorem main : ∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.BulkSymMomentLaw Θ ∧ SphereLib.Slepian.BulkVarianceLaw Θ ∧
    SphereLib.Slepian.TotalVarianceLaw Θ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → SphereLib.Slepian.BulkCountLaw Θ ε := by
  intro Θ hΘ hΘπ
  by_cases hsmall : Θ ≤ Real.pi / 2
  · have hM : SphereLib.Slepian.BulkSymMomentLaw Θ :=
      SphereLib.Internal.CapLaw.CapSymmetricMomentLaw.main Θ
        (SphereLib.Internal.CapLaw.CapComparison.main Θ hΘ hsmall)
        SphereLib.Internal.CapLaw.ModelMomentLaw.main
    exact ⟨hM,
      SphereLib.Slepian.bulkVarianceLaw Θ hΘ hsmall,
      SphereLib.Slepian.totalVarianceLaw Θ hΘ hsmall,
      fun ε hε hε' => SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw.main Θ ε hε hε' hM⟩
  · let Φ := Real.pi - Θ
    have hbig : Real.pi / 2 < Θ := lt_of_not_ge hsmall
    have hΦpos : 0 < Φ := by dsimp [Φ]; linarith [hΘπ]
    have hΦle : Φ ≤ Real.pi / 2 := by dsimp [Φ]; linarith [Real.pi_pos]
    have hsin : Real.sin Φ = Real.sin Θ := by
      dsimp [Φ]
      exact Real.sin_pi_sub Θ
    have hsym : ∀ L m n : ℕ,
        SphereLib.Slepian.symMoment Θ L m n = SphereLib.Slepian.symMoment Φ L m n := by
      intro L m n
      exact (zrefl_symMoment Θ L m n).symm
    have hvar : ∀ L m : ℕ,
        SphereLib.Slepian.blockVariance Θ L m = SphereLib.Slepian.blockVariance Φ L m := by
      intro L m
      exact (zrefl_blockVariance Θ L m).symm
    have hMΦ : SphereLib.Slepian.BulkSymMomentLaw Φ :=
      SphereLib.Internal.CapLaw.CapSymmetricMomentLaw.main Φ
        (SphereLib.Internal.CapLaw.CapComparison.main Φ hΦpos hΦle)
        SphereLib.Internal.CapLaw.ModelMomentLaw.main
    have hMΘ : SphereLib.Slepian.BulkSymMomentLaw Θ := by
      intro n hn δ hδ η hη
      filter_upwards [hMΦ n hn δ hδ η hη] with L hL m hm
      have hbound : (m : ℝ) ≤ (1 - δ) * Real.sin Φ * L := by
        simpa [hsin] using hm
      rw [hsym L m n]
      exact hL m hbound
    have hVΦ : SphereLib.Slepian.BulkVarianceLaw Φ :=
      SphereLib.Slepian.bulkVarianceLaw Φ hΦpos hΦle
    have hVΘ : SphereLib.Slepian.BulkVarianceLaw Θ := by
      intro δ hδ η hη
      filter_upwards [hVΦ δ hδ η hη] with L hL m hm
      have hbound : (m : ℝ) ≤ (1 - δ) * Real.sin Φ * L := by
        simpa [hsin] using hm
      rw [hvar L m]
      exact hL m hbound
    have htotal : ∀ L : ℕ,
        SphereLib.Slepian.totalVariance Θ L = SphereLib.Slepian.totalVariance Φ L := by
      intro L
      change SphereLib.Slepian.blockVariance Θ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockVariance Θ L m =
        SphereLib.Slepian.blockVariance Φ L 0 +
          2 * ∑ m ∈ Finset.Icc 1 L, SphereLib.Slepian.blockVariance Φ L m
      simp_rw [hvar L]
    have hTΦ : SphereLib.Slepian.TotalVarianceLaw Φ :=
      SphereLib.Slepian.totalVarianceLaw Φ hΦpos hΦle
    have hTΘ : SphereLib.Slepian.TotalVarianceLaw Θ := by
      change Filter.Tendsto
        (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / (L * Real.log L))
        Filter.atTop (nhds (Real.sin Θ / Real.pi ^ 2))
      change Filter.Tendsto
        (fun L : ℕ => SphereLib.Slepian.totalVariance Φ L / (L * Real.log L))
        Filter.atTop (nhds (Real.sin Φ / Real.pi ^ 2)) at hTΦ
      have hseq : (fun L : ℕ => SphereLib.Slepian.totalVariance Θ L / (L * Real.log L)) =
          (fun L : ℕ => SphereLib.Slepian.totalVariance Φ L / (L * Real.log L)) := by
        funext L
        rw [htotal L]
      rw [hseq]
      simpa [Φ, Real.sin_pi_sub] using hTΦ
    exact ⟨hMΘ, hVΘ, hTΘ,
      fun ε hε hε' => SphereLib.Internal.CapMoments.SymmetricEigenvalueCountLaw.main Θ ε hε hε' hMΘ⟩


end SphereLib.Internal.CapMoments.ReflectedCapMomentLaws.ReflectedCapMomentConclusion
