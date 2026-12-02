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

/-! The proof of `CarlemanMoments.TriangularFibre`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.TriangularFibre.Proof

theorem main :
  ∀ (n : ℕ) (hn : 2 ≤ n), ∀ (ell : ℝ), 0 ≤ ell → ∀ (z : Fin (n - 1) → ℝ),
  let vertex : Fin n → ℝ := fun i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
  let span : ℝ :=
    max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
        (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z) -
    min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
        (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)
  let lo : ℝ := - min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
      (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)
  let hi : ℝ := ell - max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
      (by refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)
  ({ t : ℝ | ∀ i : Fin n, t + vertex i ∈ Set.Icc (0 : ℝ) ell } = Set.Icc lo hi ∧
    MeasureTheory.volume { t : ℝ | ∀ i : Fin n, t + vertex i ∈ Set.Icc (0 : ℝ) ell } =
      ENNReal.ofReal (max 0 (ell - span))) := by
  intro n hn ell hell z
  classical
  let S : Finset (Fin (n - 1)) := Finset.univ
  have hS : S.Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [S]
  let u : ℝ := S.sup' hS z
  let d : ℝ := S.inf' hS z
  let vertex : Fin n → ℝ := fun i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else 0
  let lo : ℝ := - min 0 d
  let hi : ℝ := ell - max 0 u
  let span : ℝ := max 0 u - min 0 d
  have hsup : ∀ j : Fin (n - 1), z j ≤ u := by
    intro j
    exact Finset.le_sup' z (Finset.mem_univ j)
  have hinf : ∀ j : Fin (n - 1), d ≤ z j := by
    intro j
    exact Finset.inf'_le z (Finset.mem_univ j)
  have hset : { t : ℝ | ∀ i : Fin n, t + vertex i ∈ Set.Icc (0 : ℝ) ell } = Set.Icc lo hi := by
    ext t
    constructor
    · intro ht
      have hlast : t + vertex ⟨n - 1, by omega⟩ ∈ Set.Icc (0 : ℝ) ell := ht ⟨n - 1, by omega⟩
      have hzero : 0 ≤ t ∧ t ≤ ell := by
        simpa [vertex] using hlast
      have hcoord : ∀ j : Fin (n - 1), -t ≤ z j ∧ z j ≤ ell - t := by
        intro j
        have hval : t + vertex ⟨j.val, by omega⟩ ∈ Set.Icc (0 : ℝ) ell := ht ⟨j.val, by omega⟩
        have hval' : t + z j ∈ Set.Icc (0 : ℝ) ell := by
          simpa [vertex] using hval
        constructor
        · have := hval'.1
          linarith
        · have := hval'.2
          linarith
      have hlow : -t ≤ d := by
        apply Finset.le_inf' hS z
        intro j hj
        exact (hcoord j).1
      have hupp : u ≤ ell - t := by
        apply Finset.sup'_le hS z
        intro j hj
        exact (hcoord j).2
      have hmin : -t ≤ min 0 d := le_min (by linarith [hzero.1]) hlow
      have hmax : max 0 u ≤ ell - t := max_le (by linarith [hzero.2, hell]) hupp
      constructor
      · dsimp [lo]
        linarith
      · dsimp [hi]
        linarith
    · intro ht
      have hbounds : lo ≤ t ∧ t ≤ hi := by simpa only [Set.mem_Icc] using ht
      have hlo0 : 0 ≤ lo := by
        dsimp [lo]
        exact neg_nonneg.mpr (min_le_left 0 d)
      have hhiell : hi ≤ ell := by
        dsimp [hi]
        have : 0 ≤ max 0 u := le_max_left 0 u
        linarith
      intro i
      by_cases hidx : i.val < n - 1
      · let j : Fin (n - 1) := ⟨i.val, hidx⟩
        have hlowj : -z j ≤ lo := by
          dsimp [lo]
          have h : min 0 d ≤ z j := (min_le_iff).2 (Or.inr (hinf j))
          linarith
        have huppj : hi ≤ ell - z j := by
          dsimp [hi]
          have h : z j ≤ max 0 u := (le_max_iff).2 (Or.inr (hsup j))
          linarith
        have hv : vertex i = z j := by
          simp [vertex, j, hidx]
        rw [hv]
        apply Set.mem_Icc.mpr
        constructor
        · linarith [hbounds.1, hlowj]
        · linarith [hbounds.2, huppj]
      · have hiVal : i.val = n - 1 := by omega
        have hv : vertex i = 0 := by simp [vertex, hidx]
        rw [hv]
        apply Set.mem_Icc.mpr
        constructor
        · linarith [hbounds.1, hlo0]
        · linarith [hbounds.2, hhiell]
  change ({ t : ℝ | ∀ i : Fin n, t + vertex i ∈ Set.Icc (0 : ℝ) ell } = Set.Icc lo hi ∧
    MeasureTheory.volume { t : ℝ | ∀ i : Fin n, t + vertex i ∈ Set.Icc (0 : ℝ) ell } =
      ENNReal.ofReal (max 0 (ell - span)))
  constructor
  · exact hset
  · rw [hset, Real.volume_Icc]
    have hdiff : hi - lo = ell - span := by
      dsimp [hi, lo, span]
      ring
    rw [hdiff]
    by_cases hx : 0 ≤ ell - span
    · rw [max_eq_right hx]
    · have hx' : ell - span ≤ 0 := le_of_not_ge hx
      rw [max_eq_left hx']
      simpa using (ENNReal.ofReal_of_nonpos hx')


end SphereLib.Analysis.Internal.CarlemanMoments.TriangularFibre.Proof
