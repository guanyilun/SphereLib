import Mathlib
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.BulkCountInputs

/-!
# The block's Christoffel–Darboux kernel

The block of order `m` is the Gram matrix of the orthonormal functions `Pᵢ = assocLegendreN (m+i) m` on the cap
`(cos Θ, 1)`.  Its kernel `capKernel L m x y = Σᵢ Pᵢ(x) Pᵢ(y)`, restricted to cap × complement, is the kernel of the
crossing operator, and the block moments `symMoment` are its cyclic moments.  The model moments are cyclic moments too
(`modelMoment_eq_cycMoment`), so `CapComparison` compares two instances of `cycMoment`.
-/

namespace SphereLib.Slepian

open SphereLib.Analysis

/-- The Christoffel–Darboux kernel of block `m` with band limit `L`. -/
noncomputable def capKernel (L m : ℕ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (L + 1 - m), assocLegendreN (m + i) m x * assocLegendreN (m + i) m y

theorem modelMoment_eq_cycMoment (n : ℕ) (R₁ R₂ : ℝ) :
    modelMoment n R₁ R₂ = cycMoment n (Set.Ioo 0 R₁) (Set.Ioo 0 R₂) sincKernel := rfl

end SphereLib.Slepian
