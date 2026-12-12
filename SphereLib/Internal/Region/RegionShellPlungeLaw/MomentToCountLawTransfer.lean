import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.CapMoments.RegionGramProperties
open Matrix

/-! leaf SHELLLAW3_sl_assemble of blueprint SHELLLAW3 -/

namespace SphereLib.Internal.Region.RegionShellPlungeLaw.MomentToCountLawTransfer

theorem split_id (a b c d : ℝ) : (a - c * b) / d + c * (b / d) = a / d := by
  rw [← mul_div_assoc, ← add_div, sub_add_cancel]

theorem sum_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : α → ℝ) (k : ℕ) :
    (∑ i : β, (g (e.symm i) * (1 - g (e.symm i))) ^ k) = ∑ a : α, (g a * (1 - g a)) ^ k :=
  Equiv.sum_comp e.symm (fun a : α => (g a * (1 - g a)) ^ k)

theorem card_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : β => p (e.symm i))).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map (s := Finset.univ.filter p) (f := e.toEmbedding)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hi
    exact ⟨e.symm i, hi, e.apply_symm_apply i⟩
  · intro hi
    obtain ⟨x, hx, he⟩ := hi
    have hxi : x = e.symm i := by
      rw [← he]
      exact (e.symm_apply_apply x).symm
    rw [← hxi]
    exact hx

theorem eig_bound (Ω : Set (ℝ × ℝ)) (L : ℕ) (hΩ : MeasurableSet Ω)
    (hH : (SphereLib.Slepian.regionGram Ω L).IsHermitian) (a : SphereLib.Slepian.HarmonicIndex L) :
    0 ≤ hH.eigenvalues a ∧ hH.eigenvalues a ≤ 1 := by
  have hq := (SphereLib.Internal.CapMoments.RegionGramProperties.main Ω L hΩ).2.2
  refine And.intro ?_ ?_
  · rw [hH.eigenvalues_eq]
    exact (hq ⇑(hH.eigenvectorBasis a)).1
  · rw [hH.eigenvalues_eq]
    refine le_trans (hq ⇑(hH.eigenvectorBasis a)).2 ?_
    have hcomm : (star ⇑(hH.eigenvectorBasis a) ⬝ᵥ ⇑(hH.eigenvectorBasis a))
        = (⇑(hH.eigenvectorBasis a) ⬝ᵥ star ⇑(hH.eigenvectorBasis a)) :=
      _root_.dotProduct_comm _ _
    rw [hcomm, ← EuclideanSpace.inner_eq_star_dotProduct]
    change RCLike.re (inner ℂ (hH.eigenvectorBasis a) (hH.eigenvectorBasis a)) ≤ 1
    rw [inner_self_eq_norm_sq, hH.eigenvectorBasis.norm_eq_one a]
    norm_num

theorem main :
    (∀ (N : ℕ → ℕ) (lam : (L : ℕ) → Fin (N L) → ℝ) (C : ℝ),
      (∀ L i, 0 ≤ lam L i ∧ lam L i ≤ 1) →
      (∀ j : ℕ, Filter.Tendsto
        (fun L : ℕ => (∑ i, (lam L i * (1 - lam L i)) ^ (j + 1)) / (L * Real.log L)) Filter.atTop
        (nhds (C * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j))) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        Filter.Tendsto
          (fun L : ℕ => ((Finset.univ.filter (fun i => ε < lam L i ∧ lam L i < 1 - ε)).card : ℝ) / (L * Real.log L))
          Filter.atTop (nhds (2 * C * Real.log ((1 - ε) / ε)))) →
    (∀ Θ : ℝ, 0 < Θ → Θ < Real.pi → ∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto
        (fun L : ℕ => SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Θ} L n / (L * Real.log L))
        Filter.atTop (nhds (2 * Real.sin Θ * SphereLib.Slepian.symMomentConstant n))) →
    (∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C → ∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto
        (fun L : ℕ => (SphereLib.Slepian.regionMoment Ω L n -
            P / (2 * Real.pi) * SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L n) / (L * Real.log L))
        Filter.atTop (nhds 0)) →
    (∀ (Ω : Set (ℝ × ℝ)) (L n : ℕ) (hH : (SphereLib.Slepian.regionGram Ω L).IsHermitian),
        SphereLib.Slepian.regionMoment Ω L n = ∑ i, ((hH.eigenvalues i) * (1 - hH.eigenvalues i)) ^ n) →
    ∀ (Ω : Set (ℝ × ℝ)) (P κ τ C : ℝ), MeasurableSet Ω → 0 < P → 0 < τ →
      SphereLib.Slepian.crossingBound Ω P → SphereLib.Slepian.cellCondition Ω P κ τ C →
      ∀ hH : ∀ L : ℕ, (SphereLib.Slepian.regionGram Ω L).IsHermitian, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Filter.Tendsto
        (fun L : ℕ => ((Finset.univ.filter (fun i => ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) /
          (L * Real.log L))
        Filter.atTop (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
  intro hCA hCAP hST hSL
  intro Ω P κ τ C hΩ hP hτ hcb hcc hH ε hε0 hε12
  have hcL : ∀ L : ℕ,
      (Finset.univ.filter (fun i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)) =>
        ε < (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
          ∧ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) < 1 - ε)).card
        = (Finset.univ.filter (fun i : SphereLib.Slepian.HarmonicIndex L =>
        ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card := by
    intro L
    exact card_reindex (Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L))
      (fun a : SphereLib.Slepian.HarmonicIndex L =>
        ε < (hH L).eigenvalues a ∧ (hH L).eigenvalues a < 1 - ε)
  have hbound : ∀ (L : ℕ) (i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L))),
      0 ≤ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
        ∧ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) ≤ 1 := by
    intro L i
    exact eig_bound Ω L hΩ (hH L) ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
  have hmom : ∀ j : ℕ, Filter.Tendsto
      (fun L : ℕ => (∑ i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)),
        ((hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) *
          (1 - (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i))) ^ (j + 1)) /
        (L * Real.log L)) Filter.atTop
      (nhds (P / (2 * Real.pi ^ 3) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)) := by
    intro j
    have hn : 1 ≤ j + 1 := by omega
    have hst := hST Ω P κ τ C hΩ hP hτ hcb hcc (j + 1) hn
    have hcap := hCAP (Real.pi / 2) (div_pos Real.pi_pos zero_lt_two)
      (div_lt_self Real.pi_pos one_lt_two) (j + 1) hn
    have hpt : ∀ L : ℕ,
        (SphereLib.Slepian.regionMoment Ω L (j + 1)
            - P / (2 * Real.pi) * SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L (j + 1))
            / (L * Real.log L)
          + P / (2 * Real.pi)
            * (SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L (j + 1) / (L * Real.log L))
        = SphereLib.Slepian.regionMoment Ω L (j + 1) / (L * Real.log L) := by
      intro L
      exact split_id (SphereLib.Slepian.regionMoment Ω L (j + 1))
        (SphereLib.Slepian.regionMoment {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} L (j + 1))
        (P / (2 * Real.pi)) (L * Real.log L)
    have hconst : 0 + P / (2 * Real.pi) * (2 * Real.sin (Real.pi / 2) * SphereLib.Slepian.symMomentConstant (j + 1))
        = P / (2 * Real.pi ^ 3) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j := by
      have hsm : SphereLib.Slepian.symMomentConstant (j + 1)
          = (1 / (2 * Real.pi ^ 2)) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j := by
        show (1 / (2 * Real.pi ^ 2)) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ ((j + 1) - 1) = _
        rw [Nat.add_sub_cancel]
      rw [zero_add, Real.sin_pi_div_two, hsm]
      field_simp [Real.pi_ne_zero]
    have hchain : Filter.Tendsto (fun L : ℕ => SphereLib.Slepian.regionMoment Ω L (j + 1) / (L * Real.log L))
        Filter.atTop (nhds (P / (2 * Real.pi ^ 3) * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j)) := by
      rw [← hconst]
      exact Filter.Tendsto.congr hpt
        (Filter.Tendsto.add hst (Filter.Tendsto.const_mul (P / (2 * Real.pi)) hcap))
    have hsum : ∀ L : ℕ,
        (∑ i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)),
          ((hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) *
            (1 - (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i))) ^ (j + 1))
        = SphereLib.Slepian.regionMoment Ω L (j + 1) := by
      intro L
      have h1 : (∑ i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)),
          ((hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) *
            (1 - (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i))) ^ (j + 1))
          = ∑ a : SphereLib.Slepian.HarmonicIndex L,
            (((hH L).eigenvalues a) * (1 - (hH L).eigenvalues a)) ^ (j + 1) :=
        sum_reindex (Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L))
          (fun a : SphereLib.Slepian.HarmonicIndex L => (hH L).eigenvalues a) (j + 1)
      rw [h1, ← hSL Ω L (j + 1) (hH L)]
    refine Filter.Tendsto.congr (fun L => ?_) hchain
    have hL : SphereLib.Slepian.regionMoment Ω L (j + 1) / (L * Real.log L)
        = (∑ i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)),
          ((hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) *
            (1 - (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i))) ^ (j + 1))
          / (L * Real.log L) := by
      rw [hsum]
    exact hL
  have hcount : Filter.Tendsto
      (fun L : ℕ => ((Finset.univ.filter (fun i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)) =>
        ε < (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
          ∧ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) < 1 - ε)).card : ℝ)
        / (L * Real.log L)) Filter.atTop
      (nhds (2 * (P / (2 * Real.pi ^ 3)) * Real.log ((1 - ε) / ε))) :=
    hCA (fun L => Fintype.card (SphereLib.Slepian.HarmonicIndex L))
      (fun (L : ℕ) (i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L))) =>
        (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i))
      (P / (2 * Real.pi ^ 3)) hbound hmom ε hε0 hε12
  have hlim : 2 * (P / (2 * Real.pi ^ 3)) * Real.log ((1 - ε) / ε)
      = P / Real.pi ^ 3 * Real.log ((1 - ε) / ε) := by
    field_simp [Real.pi_ne_zero]
  have hfin : Filter.Tendsto
      (fun L : ℕ => ((Finset.univ.filter (fun i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)) =>
        ε < (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
          ∧ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) < 1 - ε)).card : ℝ)
        / (L * Real.log L)) Filter.atTop
      (nhds (P / Real.pi ^ 3 * Real.log ((1 - ε) / ε))) := by
    rw [← hlim]
    exact hcount
  refine Filter.Tendsto.congr (fun L => ?_) hfin
  have hL : ((Finset.univ.filter (fun i : Fin (Fintype.card (SphereLib.Slepian.HarmonicIndex L)) =>
      ε < (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i)
        ∧ (hH L).eigenvalues ((Fintype.equivFin (SphereLib.Slepian.HarmonicIndex L)).symm i) < 1 - ε)).card : ℝ)
      / (L * Real.log L)
      = ((Finset.univ.filter (fun i : SphereLib.Slepian.HarmonicIndex L =>
      ε < (hH L).eigenvalues i ∧ (hH L).eigenvalues i < 1 - ε)).card : ℝ) / (L * Real.log L) := by
    rw [hcL]
  exact hL



end SphereLib.Internal.Region.RegionShellPlungeLaw.MomentToCountLawTransfer
