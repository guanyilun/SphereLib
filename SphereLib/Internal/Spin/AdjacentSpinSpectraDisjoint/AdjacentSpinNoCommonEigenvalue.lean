import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.SpinBlockCommutatorIdentity
import SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula
import SphereLib.Internal.Spin.AdjacentSpinEigenvectorCrossing

/-! leaf NOCROSS_whole of blueprint NOCROSS -/

namespace SphereLib.Internal.Spin.AdjacentSpinSpectraDisjoint.AdjacentSpinNoCommonEigenvalue

noncomputable def eigenspc {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Module.End.eigenspace (Matrix.mulVecLin G) μ

lemma mem_eigenspc {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {x : Fin n → ℂ} :
    x ∈ eigenspc G μ ↔ G.mulVec x = μ • x := by
  change x ∈ Module.End.eigenspace (Matrix.mulVecLin G) μ ↔ _
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

lemma common_eig {n : ℕ} (G J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ)
    (hGJ : J * G = G * J) (hGv : G.mulVec v = μ • v) (hv : v ≠ 0) :
    ∃ χ : ℂ, ∃ v' : Fin n → ℂ, v' ≠ 0 ∧ G.mulVec v' = μ • v' ∧ J.mulVec v' = χ • v' := by
  have hvE : v ∈ eigenspc G μ := (mem_eigenspc (G := G) (μ := μ) (x := v)).mpr hGv
  have hE : eigenspc G μ ≠ ⊥ := fun h => hv ((Submodule.eq_bot_iff (eigenspc G μ)).mp h v hvE)
  have hswap : ∀ x : Fin n → ℂ, G.mulVec (J.mulVec x) = J.mulVec (G.mulVec x) := by
    intro x
    calc G.mulVec (J.mulVec x) = (G * J).mulVec x := Matrix.mulVec_mulVec x G J
      _ = (J * G).mulVec x := by rw [hGJ]
      _ = J.mulVec (G.mulVec x) := (Matrix.mulVec_mulVec x J G).symm
  have hinv : ∀ x ∈ eigenspc G μ, (Matrix.mulVecLin J) x ∈ eigenspc G μ := by
    intro x hx
    have hx' : G.mulVec x = μ • x := (mem_eigenspc (G := G) (μ := μ) (x := x)).mp hx
    apply (mem_eigenspc (G := G) (μ := μ) (x := J.mulVec x)).mpr
    rw [hswap, hx', Matrix.mulVec_smul]
  haveI hNontriv : Nontrivial (eigenspc G μ) := Submodule.nontrivial_iff_ne_bot.mpr hE
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue
    ((Matrix.mulVecLin J).restrict hinv : Module.End ℂ (eigenspc G μ))
  obtain ⟨v', hv'⟩ := hχ.exists_hasEigenvector
  refine ⟨χ, v', ?_, ?_, ?_⟩
  · exact fun h => hv'.2 ((Submodule.coe_eq_zero).mp h)
  · exact (mem_eigenspc (G := G) (μ := μ) (x := (v' : Fin n → ℂ))).mp v'.property
  · have h1 := congrArg Subtype.val hv'.apply_eq_smul
    rw [LinearMap.coe_restrict_apply, Submodule.coe_smul] at h1
    simpa [Matrix.mulVecLin_apply] using h1

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (μ : ℂ)
  (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ)
  (w : Fin (L + 1 - SphereLib.Slepian.spinStart (s - 1) m) → ℂ),
  1 ≤ s → 0 < Θ → Θ < Real.pi → v ≠ 0 → w ≠ 0 →
  (SphereLib.Slepian.spinBlock s Θ L m).mulVec v = μ • v →
  (SphereLib.Slepian.spinBlock (s - 1) Θ L m).mulVec w = μ • w → False := by
  intro s Θ L m μ v w hs hΘ hΘp hv hw hgv hgw
  have hcomm1 : (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ s Θ L m)
        * SphereLib.Slepian.spinBlock s Θ L m
      = SphereLib.Slepian.spinBlock s Θ L m
          * (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ s Θ L m) :=
    SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.main s Θ L m hΘ hΘp
  have hcomm2 : (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ (s - 1) Θ L m)
        * SphereLib.Slepian.spinBlock (s - 1) Θ L m
      = SphereLib.Slepian.spinBlock (s - 1) Θ L m
          * (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ (s - 1) Θ L m) :=
    SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.main (s - 1) Θ L m hΘ hΘp
  obtain ⟨χ, v', hv', hgv', hjv'⟩ :=
    common_eig (SphereLib.Slepian.spinBlock s Θ L m)
      (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ s Θ L m) μ v hcomm1 hgv hv
  obtain ⟨χ', w', hw', hgw', hjw'⟩ :=
    common_eig (SphereLib.Slepian.spinBlock (s - 1) Θ L m)
      (SphereLib.Internal.Spin.SpinBlockCommutatorIdentity.cwJ (s - 1) Θ L m) μ w hcomm2 hgw hw
  have hF : (∑ i, v' i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ))
      ≠ 0 := SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula.main s Θ L m χ v' hΘ hΘp hv' hjv'
  have hW : (∑ j, w' j
      * (SphereLib.Slepian.spinFun (s - 1) m (SphereLib.Slepian.spinStart (s - 1) m + j) Θ : ℂ))
      ≠ 0 := SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula.main (s - 1) Θ L m χ' w' hΘ hΘp hw' hjw'
  have hcross := SphereLib.Internal.Spin.AdjacentSpinEigenvectorCrossing.main s Θ L m μ v' w' hs hΘ hΘp hgv' hgw'
  exact (mul_eq_zero.mp hcross).elim hF hW


end SphereLib.Internal.Spin.AdjacentSpinSpectraDisjoint.AdjacentSpinNoCommonEigenvalue
