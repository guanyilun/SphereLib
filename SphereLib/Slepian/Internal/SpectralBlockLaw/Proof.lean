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
import SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof

/-! The proof of `SpectralBlockLaw`. -/

namespace SphereLib.Slepian.Internal.SpectralBlockLaw.Proof

theorem main :
    ∀ Θ : ℝ, SphereLib.Slepian.BulkSymMomentLaw Θ →
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (1 / 4)) →
        ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ,
          (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
            |(∑ i, ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
                    (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i)) *
                  g ((SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i *
                    (1 - (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i))) /
                  Real.log L -
                1 / (2 * Real.pi ^ 2) *
                  ∫ t in (0 : ℝ)..1, g (t * (1 - t))| ≤ η := by
  intro Θ hM g hg δ hδ η hη
  let n : ℕ → ℕ → ℕ := fun L m => L + 1 - m
  let lam : ∀ L m : ℕ, Fin (n L m) → ℝ :=
    fun L m i => (SphereLib.Slepian.capBlock_isHermitian Θ L m).eigenvalues i
  let P : ℕ → ℕ → Prop := fun L m =>
    (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L
  let s : ℕ → ℝ := fun L => Real.log L
  let c : ℝ := 1 / (2 * Real.pi ^ 2)
  have hspec : SphereLib.Slepian.SpectrumInUnit Θ :=
    SphereLib.Slepian.spectrumInUnit Θ
  have hbound : ∀ L m i, 0 ≤ lam L m i ∧ lam L m i ≤ 1 := by
    intro L m i
    exact hspec L m i
  have hpos : ∀ᶠ L : ℕ in Filter.atTop, 0 < s L := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with L hL
    dsimp [s]
    exact Real.log_pos (by exact_mod_cast hL)
  have hmom : ∀ j : ℕ, ∀ e : ℝ, 0 < e →
      ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, P L m →
        |(∑ i : Fin (n L m), (lam L m i * (1 - lam L m i)) ^ (j + 1)) / s L -
          c * (∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)| ≤ e := by
    intro j e he
    have hLaw := hM (j + 1) (by omega) δ hδ e he
    filter_upwards [hLaw] with L hL
    intro m hm
    simpa [n, lam, P, s, c, SphereLib.Slepian.symMoment,
      SphereLib.Slepian.symMomentConstant] using hL m hm
  let f : ℝ → ℝ := fun x => g (x * (1 - x))
  have hmaps : Set.MapsTo (fun x : ℝ => x * (1 - x)) (Set.Icc (0 : ℝ) 1)
      (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro x hx
    constructor
    · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    · nlinarith [sq_nonneg (x - 1 / 2)]
  have hqcont : ContinuousOn (fun x : ℝ => x * (1 - x)) (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact hg.comp hqcont hmaps
  have hsym : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (1 - t) = f t := by
    intro t ht
    dsimp [f]
    congr 1 <;> ring
  have hconv := SphereLib.Analysis.Internal.SymmetricMomentsToCount.Proof.msym_test
    n lam P s c hbound hpos hmom f hf hsym η hη
  filter_upwards [hconv] with L hL
  intro m hm
  have htarget := hL m hm
  simpa [n, lam, P, s, c, f] using htarget


end SphereLib.Slepian.Internal.SpectralBlockLaw.Proof
