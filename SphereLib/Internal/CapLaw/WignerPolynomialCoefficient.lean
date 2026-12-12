import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.CapLaw.WignerPolynomialCoefficient.PolynomialCoefficientIdentity

/-! node P052 assembled -/

namespace SphereLib.Internal.CapLaw.WignerPolynomialCoefficient

theorem whole : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := SphereLib.Internal.CapLaw.WignerPolynomialCoefficient.PolynomialCoefficientIdentity.main

theorem main : ∀ (l m : ℕ) (β : ℝ), m ≤ l → 0 ≤ β → β ≤ Real.pi →
  Real.sqrt (((((l + m).factorial * (l - m).factorial : ℕ) : ℝ) /
      ((l.factorial * l.factorial : ℕ) : ℝ))) *
    ((Polynomial.C (Real.cos (β / 2)) * Polynomial.X + Polynomial.C (Real.sin (β / 2))) ^ l *
      (Polynomial.C (-Real.sin (β / 2)) * Polynomial.X + Polynomial.C (Real.cos (β / 2))) ^ l).coeff (l + m) =
  (-1 : ℝ) ^ m *
    Real.sqrt ((((l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
    (1 - Real.cos β ^ 2) ^ ((m : ℝ) / 2) *
    (Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)).eval (Real.cos β) := whole


end SphereLib.Internal.CapLaw.WignerPolynomialCoefficient
