import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude

/-! definitions of blueprint T1 -/

namespace SphereLib.Internal.CapLaw.CapTraceFormula.Defs

noncomputable def t1Shifted (l : ℕ) : Polynomial ℝ :=
  (Polynomial.shiftedLegendre l).map (Int.castRingHom ℝ)

noncomputable def t1Weight : Polynomial ℝ := 1 - Polynomial.X ^ 2

noncomputable def t1Jet (l m : ℕ) : Polynomial ℝ :=
  Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)

noncomputable def t1Ratio (l m : ℕ) : ℝ :=
  ((l - m).factorial : ℝ) / ((l + m).factorial : ℝ)

noncomputable def t1Lambda (l m : ℕ) : ℝ :=
  ((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1)

noncomputable def t1Square (l m : ℕ) : Polynomial ℝ :=
  Polynomial.C (t1Ratio l m) * t1Weight ^ m * t1Jet l m ^ 2

noncomputable def t1Flux (l m : ℕ) : Polynomial ℝ :=
  Polynomial.C (t1Ratio l m) * t1Weight ^ m * t1Jet l m * t1Jet l (m + 1)

noncomputable def t1Kernel (l k : ℕ) : Polynomial ℝ :=
  t1Square l 0 + 2 * ∑ m ∈ Finset.range k, t1Square l (m + 1)


end SphereLib.Internal.CapLaw.CapTraceFormula.Defs
