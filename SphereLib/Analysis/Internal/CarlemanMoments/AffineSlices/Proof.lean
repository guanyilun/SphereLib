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
import SphereLib.Analysis.Internal.CarlemanMoments.TriangularFibre.Proof

/-! The proof of `CarlemanMoments.AffineSlices`. -/

namespace SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof


/- Development file for affineSlices_whole (imports allowed here; stripped for the judge submission). -/

def p109Cube (k : ℕ) (ell : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) ell)

theorem p109Cube_mem {k : ℕ} {ell : ℝ} {x : Fin k → ℝ} :
    x ∈ p109Cube k ell ↔ ∀ i : Fin k, x i ∈ Set.Icc (0 : ℝ) ell := by
  simp only [p109Cube, Set.mem_pi, Set.mem_univ, forall_const]

theorem p109Cube_compact (k : ℕ) (ell : ℝ) : IsCompact (p109Cube k ell) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem p109Cube_measurable (k : ℕ) (ell : ℝ) : MeasurableSet (p109Cube k ell) :=
  (p109Cube_compact k ell).measurableSet

def p109Box (k : ℕ) (a b : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun _ : Fin k => Set.Icc a b)

theorem p109Box_mem {k : ℕ} {a b : ℝ} {x : Fin k → ℝ} :
    x ∈ p109Box k a b ↔ ∀ i : Fin k, x i ∈ Set.Icc a b := by
  simp only [p109Box, Set.mem_pi, Set.mem_univ, forall_const]

theorem p109Box_compact (k : ℕ) (a b : ℝ) : IsCompact (p109Box k a b) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

def p109Span (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) : ℝ :=
  max 0 ((Finset.univ : Finset (Fin k)).sup'
      (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : Finset.univ.Nonempty) z) -
    min 0 ((Finset.univ : Finset (Fin k)).inf'
      (⟨⟨0, hk⟩, Finset.mem_univ _⟩ : Finset.univ.Nonempty) z)

def p109G {k : ℕ} (F : (Fin k → ℝ) → ℝ) : (Fin (k + 1) → ℝ) → ℝ :=
  fun x => F (fun i : Fin k => x (Fin.castSucc i) - x (Fin.last k))

def p109G' {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ × (Fin k → ℝ) → ℝ :=
  fun p => F (fun i : Fin k => p.2 i - p.1)

def p109Q (k : ℕ) (ell : ℝ) : Set (ℝ × (Fin k → ℝ)) :=
  Set.prod (Set.Icc (0 : ℝ) ell) (p109Cube k ell)

noncomputable def p109H {k : ℕ} (ell : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ → (Fin k → ℝ) → ℝ :=
  fun t z => (if t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ i : Fin k, z i + t ∈ Set.Icc (0 : ℝ) ell
    then F z else 0)

def p109Vertex {k : ℕ} (z : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  fun i => if h : i.val < k then z ⟨i.val, h⟩ else 0

def p109FiberSet {k : ℕ} (ell : ℝ) (z : Fin k → ℝ) : Set ℝ :=
  {t : ℝ | ∀ i : Fin (k + 1), t + p109Vertex z i ∈ Set.Icc (0 : ℝ) ell}

theorem p109Vertex_lt {k : ℕ} {z : Fin k → ℝ} {i : Fin (k + 1)} (hi : i.val < k) :
    p109Vertex z i = z ⟨i.val, hi⟩ := by
  unfold p109Vertex
  exact dif_pos hi

theorem p109Vertex_last {k : ℕ} {z : Fin k → ℝ} : p109Vertex z (Fin.last k) = 0 := by
  unfold p109Vertex
  have : ¬ (Fin.last k).val < k := by simp [Fin.last]
  exact dif_neg this

theorem p109Vertex_castSucc {k : ℕ} {z : Fin k → ℝ} (j : Fin k) :
    p109Vertex z (Fin.castSucc j) = z j := by
  unfold p109Vertex
  have : (Fin.castSucc j).val < k := by simp [Fin.castSucc]
  rw [dif_pos this]
  rfl

def p109Split (k : ℕ) : (Fin (k + 1) → ℝ) ≃ᵐ (ℝ × (Fin k → ℝ)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)

theorem p109Split_apply (k : ℕ) (x : Fin (k + 1) → ℝ) :
    p109Split k x = (x (Fin.last k), fun j : Fin k => x (Fin.castSucc j)) := by
  simp only [p109Split, MeasurableEquiv.piFinSuccAbove]
  simp [Fin.insertNthEquiv]
  rfl

theorem p109Split_preserving (k : ℕ) :
    MeasureTheory.MeasurePreserving (p109Split k) MeasureTheory.volume MeasureTheory.volume :=
  MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)

theorem p109Int_congr {α : Type} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α}
    {f g : α → ℝ} (h : ∀ x, f x = g x) :
    ∫ x : α, f x ∂μ = ∫ x : α, g x ∂μ :=
  MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all μ h)

theorem p109G_eq (k : ℕ) (F : (Fin k → ℝ) → ℝ) (x : Fin (k + 1) → ℝ) :
    p109G F x = p109G' F (p109Split k x) := by
  rw [p109Split_apply]
  rfl

theorem p109Prod_mem {k : ℕ} {ell : ℝ} {t : ℝ} {y : Fin k → ℝ} :
    (t, y) ∈ p109Q k ell ↔ t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ j : Fin k, y j ∈ Set.Icc (0 : ℝ) ell := by
  change (t ∈ Set.Icc (0 : ℝ) ell ∧ y ∈ p109Cube k ell) ↔
    (t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ j : Fin k, y j ∈ Set.Icc (0 : ℝ) ell)
  rw [p109Cube_mem]

theorem p109Cube_iff_Q (k : ℕ) (ell : ℝ) (x : Fin (k + 1) → ℝ) :
    (x ∈ p109Cube (k + 1) ell) ↔ (p109Split k x ∈ p109Q k ell) := by
  have h2 : (x (Fin.last k), fun j : Fin k => x (Fin.castSucc j)) ∈ p109Q k ell ↔
      x (Fin.last k) ∈ Set.Icc (0 : ℝ) ell ∧
        ∀ j : Fin k, x (Fin.castSucc j) ∈ Set.Icc (0 : ℝ) ell := p109Prod_mem
  rw [p109Split_apply, p109Cube_mem, h2]
  constructor
  · intro h
    exact ⟨h (Fin.last k), fun j => h (Fin.castSucc j)⟩
  · intro h i
    exact Fin.lastCases h.1 (fun j => h.2 j) i

theorem p109S1 (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (x : Fin (k + 1) → ℝ) :
    (p109Cube (k + 1) ell).indicator (p109G F) x =
      (p109Q k ell).indicator (p109G' F) (p109Split k x) := by
  simp only [Set.indicator]
  by_cases hx : x ∈ p109Cube (k + 1) ell
  · have hq : p109Split k x ∈ p109Q k ell := (p109Cube_iff_Q k ell x).mp hx
    rw [if_pos hx, if_pos hq, p109G_eq]
  · have hq : ¬ p109Split k x ∈ p109Q k ell := fun h => hx ((p109Cube_iff_Q k ell x).mpr h)
    rw [if_neg hx, if_neg hq]

theorem p109Q_cont (k : ℕ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    Continuous (p109G' F) := by
  have h1 : Continuous (fun p : ℝ × (Fin k → ℝ) => fun i : Fin k => p.2 i - p.1) := by
    fun_prop
  exact hF.comp h1

theorem p109Q_compact (k : ℕ) (ell : ℝ) : IsCompact (p109Q k ell) :=
  IsCompact.prod isCompact_Icc (p109Cube_compact k ell)

theorem p109Integrable_Q (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    MeasureTheory.Integrable ((p109Q k ell).indicator (p109G' F)) MeasureTheory.volume := by
  have hmeas : MeasurableSet (p109Q k ell) := (p109Q_compact k ell).measurableSet
  rw [MeasureTheory.integrable_indicator_iff hmeas]
  exact (p109Q_cont k F hF).continuousOn.integrableOn_compact (p109Q_compact k ell)

theorem p109Step1 (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    (∫ x in p109Cube (k + 1) ell, p109G F x) =
      ∫ p : ℝ × (Fin k → ℝ), (p109Q k ell).indicator (p109G' F) p := by
  have h1 : (∫ x in p109Cube (k + 1) ell, p109G F x)
      = ∫ x : Fin (k + 1) → ℝ, (p109Cube (k + 1) ell).indicator (p109G F) x :=
    (MeasureTheory.integral_indicator (p109Cube_measurable (k + 1) ell)).symm
  rw [h1]
  have h2 : (fun x : Fin (k + 1) → ℝ => (p109Cube (k + 1) ell).indicator (p109G F) x)
      = (fun x => (p109Q k ell).indicator (p109G' F) (p109Split k x)) :=
    funext (p109S1 k ell F)
  rw [h2]
  exact (p109Split_preserving k).integral_comp' ((p109Q k ell).indicator (p109G' F))

theorem p109Trans (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) (t : ℝ) :
    (∫ y : Fin k → ℝ, (p109Q k ell).indicator (p109G' F) (t, y)) =
      ∫ z : Fin k → ℝ, p109H ell F t z := by
  let v : Fin k → ℝ := fun _ => t
  have hmp : MeasureTheory.MeasurePreserving (fun x : Fin k → ℝ => x + v)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume v
  have hme : MeasurableEmbedding (fun x : Fin k → ℝ => x + v) :=
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding
  have hzv : ∀ (z : Fin k → ℝ) (i : Fin k), (z + v) i = z i + t := by
    intro z i
    simp [v]
  have hkey : ∀ z : Fin k → ℝ,
      (p109Q k ell).indicator (p109G' F) (t, z + v) = p109H ell F t z := by
    intro z
    simp only [Set.indicator, p109G', p109H]
    by_cases hc : t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ i : Fin k, z i + t ∈ Set.Icc (0 : ℝ) ell
    · have hq : (t, z + v) ∈ p109Q k ell := by
        refine Set.mem_prod.mpr ⟨hc.1, p109Cube_mem.mpr ?_⟩
        intro i
        have hi : (z + v) i ∈ Set.Icc (0 : ℝ) ell := by
          rw [hzv]
          exact hc.2 i
        exact hi
      rw [if_pos hq, if_pos hc]
      congr 1
      funext i
      show (z + v) i - t = z i
      rw [hzv]
      ring
    · have hq : ¬ (t, z + v) ∈ p109Q k ell := by
        intro hq
        apply hc
        refine ⟨(Set.mem_prod.mp hq).1, ?_⟩
        intro i
        have hi : (z + v) i ∈ Set.Icc (0 : ℝ) ell := p109Cube_mem.mp (Set.mem_prod.mp hq).2 i
        rw [hzv] at hi
        exact hi
      rw [if_neg hq, if_neg hc]
  have hstep : (∫ y : Fin k → ℝ, (p109Q k ell).indicator (p109G' F) (t, y))
      = ∫ z : Fin k → ℝ, (p109Q k ell).indicator (p109G' F) (t, z + v) := by
    symm
    exact hmp.integral_comp hme (fun y => (p109Q k ell).indicator (p109G' F) (t, y))
  rw [hstep]
  exact p109Int_congr fun z => hkey z

theorem p109Integrable_H (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    MeasureTheory.Integrable (Function.uncurry (p109H ell F)) MeasureTheory.volume := by
  have hcore : Function.uncurry (p109H ell F)
      = Set.indicator
          {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell ∧
            ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}
          (fun p : ℝ × (Fin k → ℝ) => F p.2) := by
    funext p
    simp only [Function.uncurry, p109H, Set.indicator, Set.mem_setOf_eq]
  have hRmeas : MeasurableSet
      {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell ∧
        ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell} := by
    have hA : IsClosed {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell} :=
      isClosed_Icc.preimage continuous_fst
    have hB : IsClosed
        {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell} := by
      have h : {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}
          = ⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell} := by
        ext p
        simp
      rw [h]
      exact isClosed_iInter fun i => by
        have hcont : Continuous (fun p : ℝ × (Fin k → ℝ) => p.2 i + p.1) := by fun_prop
        simpa only [Set.preimage, Function.comp_apply] using (isClosed_Icc.preimage hcont)
    have hAB : IsClosed
        ({p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell} ∩
          {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}) :=
      IsClosed.inter hA hB
    have heq : {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell ∧
          ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}
        = ({p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell} ∩
          {p : ℝ × (Fin k → ℝ) | ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}) := rfl
    rw [heq]
    exact hAB.measurableSet
  have hsub : {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell ∧
        ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell}
      ⊆ Set.prod (Set.Icc (0 : ℝ) ell) (p109Box k (-ell) ell) := by
    intro p hp
    change p.1 ∈ Set.Icc (0 : ℝ) ell ∧
      (∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell) at hp
    have hbox : p.2 ∈ p109Box k (-ell) ell := p109Box_mem.mpr (by
      intro i
      have h1 := hp.2 i
      have ht := hp.1
      simp only [Set.mem_Icc] at h1 ht ⊢
      exact ⟨by linarith, by linarith⟩)
    exact Set.mem_prod.mpr ⟨hp.1, hbox⟩
  have hBcomp : IsCompact (Set.prod (Set.Icc (0 : ℝ) ell) (p109Box k (-ell) ell)) :=
    IsCompact.prod isCompact_Icc (p109Box_compact k (-ell) ell)
  have hIB : MeasureTheory.IntegrableOn (fun p : ℝ × (Fin k → ℝ) => F p.2)
      (Set.prod (Set.Icc (0 : ℝ) ell) (p109Box k (-ell) ell)) :=
    (hF.comp continuous_snd).continuousOn.integrableOn_compact hBcomp
  have hIR : MeasureTheory.IntegrableOn (fun p : ℝ × (Fin k → ℝ) => F p.2)
      {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) ell ∧
        ∀ i : Fin k, p.2 i + p.1 ∈ Set.Icc (0 : ℝ) ell} :=
    hIB.mono_set hsub
  rw [hcore]
  exact hIR.integrable_indicator hRmeas

theorem p109Step2 (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    (∫ p : ℝ × (Fin k → ℝ), (p109Q k ell).indicator (p109G' F) p) =
      ∫ t : ℝ, ∫ z : Fin k → ℝ, p109H ell F t z := by
  have hprod := MeasureTheory.integral_prod
    ((p109Q k ell).indicator (p109G' F)) (p109Integrable_Q k ell F hF)
  rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin k → ℝ), hprod]
  exact p109Int_congr fun t => p109Trans k ell F hF t

theorem p109Swap (k : ℕ) (ell : ℝ) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) :
    (∫ t : ℝ, ∫ z : Fin k → ℝ, p109H ell F t z) =
      ∫ z : Fin k → ℝ, ∫ t : ℝ, p109H ell F t z :=
  MeasureTheory.integral_integral_swap (p109Integrable_H k ell F hF)

theorem p109Fiber_mem (k : ℕ) (ell : ℝ) (z : Fin k → ℝ) (t : ℝ) :
    (t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ i : Fin k, z i + t ∈ Set.Icc (0 : ℝ) ell) ↔
      t ∈ p109FiberSet ell z := by
  simp only [p109FiberSet, Set.mem_setOf_eq]
  constructor
  · intro h i
    by_cases hi : i.val < k
    · rw [p109Vertex_lt hi]
      have h2 := h.2 ⟨i.val, hi⟩
      simp only [Set.mem_Icc] at h2 ⊢
      exact ⟨by linarith, by linarith⟩
    · have hi2 : i = Fin.last k := by
        apply Fin.ext
        have hv : (Fin.last k).val = k := rfl
        simp only [Fin.last] at hv ⊢
        omega
      subst hi2
      rw [p109Vertex_last, add_zero]
      exact h.1
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h (Fin.last k)
      rw [p109Vertex_last, add_zero] at h0
      exact h0
    · intro j
      have hj := h (Fin.castSucc j)
      rw [p109Vertex_castSucc] at hj
      simp only [Set.mem_Icc] at hj ⊢
      exact ⟨by linarith, by linarith⟩

theorem p109Fiber (k : ℕ) (hk : 0 < k) (ell : ℝ) (hell : 0 ≤ ell) (F : (Fin k → ℝ) → ℝ)
    (z : Fin k → ℝ) :
    (∫ t : ℝ, p109H ell F t z) = max 0 (ell - p109Span k hk z) * F z := by
  classical
  have h122 := SphereLib.Analysis.Internal.CarlemanMoments.TriangularFibre.Proof.main (k + 1)
    (by omega : 2 ≤ k + 1) ell hell z
  obtain ⟨hset, hvol⟩ := h122
  have hmem : ∀ t : ℝ, p109H ell F t z = (p109FiberSet ell z).indicator (fun _ => F z) t := by
    intro t
    change (if t ∈ Set.Icc (0 : ℝ) ell ∧ ∀ i : Fin k, z i + t ∈ Set.Icc (0 : ℝ) ell
      then F z else 0) = (if t ∈ p109FiberSet ell z then F z else 0)
    exact if_congr (p109Fiber_mem k ell z t) rfl rfl
  have hmeas : MeasurableSet (p109FiberSet ell z) := by
    have h : p109FiberSet ell z
        = ⋂ i : Fin (k + 1), {t : ℝ | t + p109Vertex z i ∈ Set.Icc (0 : ℝ) ell} := by
      ext t
      simp [p109FiberSet]
    rw [h]
    exact MeasurableSet.iInter fun i =>
      (isClosed_Icc.preimage (by fun_prop)).measurableSet
  have hstep : (∫ t : ℝ, p109H ell F t z) = ∫ t in p109FiberSet ell z, F z := by
    rw [p109Int_congr hmem, MeasureTheory.integral_indicator hmeas]
  rw [hstep, MeasureTheory.setIntegral_const]
  have hvol' : MeasureTheory.volume (p109FiberSet ell z)
      = ENNReal.ofReal (max 0 (ell - p109Span k hk z)) := hvol
  have hnn : 0 ≤ max 0 (ell - p109Span k hk z) := le_max_left _ _
  rw [MeasureTheory.Measure.real_def, hvol', ENNReal.toReal_ofReal hnn, smul_eq_mul]

theorem p109Step3 (k : ℕ) (hk : 0 < k) (ell : ℝ) (hell : 0 ≤ ell) (F : (Fin k → ℝ) → ℝ) :
    (∫ z : Fin k → ℝ, ∫ t : ℝ, p109H ell F t z) =
      ∫ z : Fin k → ℝ, max 0 (ell - p109Span k hk z) * F z :=
  p109Int_congr fun z => p109Fiber k hk ell hell F z

theorem p109Core (k : ℕ) (hk : 0 < k) (ell : ℝ) (hell : 0 ≤ ell) (F : (Fin k → ℝ) → ℝ)
    (hF : Continuous F) :
    (∫ x in Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Icc (0 : ℝ) ell),
      F (fun i : Fin k => x (Fin.castSucc i) - x (Fin.last k))) =
    ∫ z : Fin k → ℝ, max 0 (ell - p109Span k hk z) * F z := by
  have hA : (∫ x in Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Icc (0 : ℝ) ell),
      F (fun i : Fin k => x (Fin.castSucc i) - x (Fin.last k)))
      = ∫ x in p109Cube (k + 1) ell, p109G F x := rfl
  rw [hA, p109Step1 k ell F hF, p109Step2 k ell F hF, p109Swap k ell F hF,
    p109Step3 k hk ell hell F]

theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
      (F : (Fin (n - 1) → ℝ) → ℝ), Continuous F →
      let span : (Fin (n - 1) → ℝ) → ℝ := fun z =>
        (max 0 ((Finset.univ : Finset (Fin (n - 1))).sup'
          (by
            refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z)) -
        (min 0 ((Finset.univ : Finset (Fin (n - 1))).inf'
          (by
            refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) z))
      (∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ℓ),
          F (fun i : Fin (n - 1) =>
            x ⟨i.val, by omega⟩ - x ⟨n - 1, by omega⟩)) =
        ∫ z : Fin (n - 1) → ℝ, max 0 (ℓ - span z) * F z := by
  intro n hn ell hell F hF span
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact p109Core k (by omega : 0 < k) ell hell F hF


end SphereLib.Analysis.Internal.CarlemanMoments.AffineSlices.Proof
