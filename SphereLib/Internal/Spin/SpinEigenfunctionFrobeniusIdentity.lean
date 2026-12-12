import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula

/-! node FROB assembled -/

namespace SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity

theorem whole : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ),
  0 < Θ → Θ < Real.pi → v ≠ 0 →
  let b := Real.cos Θ
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  let J : Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
    fun i j =>
      let n := SphereLib.Slepian.spinStart s m + i.val
      let k := SphereLib.Slepian.spinStart s m + j.val
      ((if k = n then diag n else if k = n + 1 then off n else if n = k + 1 then off k else 0 : ℝ) : ℂ)
  J.mulVec v = χ • v →
  (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ)) ≠ 0 := by first | exact SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula.main | (apply SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity.SpinEigenfunctionFrobeniusFormula.main <;> assumption)

theorem main : ∀ (s : ℕ) (Θ : ℝ) (L : ℕ) (m : ℤ) (χ : ℂ) (v : Fin (L + 1 - SphereLib.Slepian.spinStart s m) → ℂ),
  0 < Θ → Θ < Real.pi → v ≠ 0 →
  let b := Real.cos Θ
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  let J : Matrix (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) (Fin (L + 1 - SphereLib.Slepian.spinStart s m)) ℂ :=
    fun i j =>
      let n := SphereLib.Slepian.spinStart s m + i.val
      let k := SphereLib.Slepian.spinStart s m + j.val
      ((if k = n then diag n else if k = n + 1 then off n else if n = k + 1 then off k else 0 : ℝ) : ℂ)
  J.mulVec v = χ • v →
  (∑ i, v i * (SphereLib.Slepian.spinFun s m (SphereLib.Slepian.spinStart s m + i) Θ : ℂ)) ≠ 0 := whole


end SphereLib.Internal.Spin.SpinEigenfunctionFrobeniusIdentity
