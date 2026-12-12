import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Internal.Foundations.TotalVarianceLaw.Defs
open SphereLib.Internal.Foundations.TotalVarianceLaw.Defs

/-! leaf T2_t2_cd of blueprint T2 -/

namespace SphereLib.Internal.Foundations.TotalVarianceLaw.ChristoffelDarbouxKernelIdentity

theorem main
    (h0 : ∀ x : ℝ, (t2P 0).eval x = 1)
    (h1 : ∀ x : ℝ, (t2P 1).eval x = x)
    (hrec : ∀ (l : ℕ) (x : ℝ), ((l : ℝ) + 2) * (t2P (l+2)).eval x =
      (2 * (l : ℝ) + 3) * x * (t2P (l+1)).eval x - ((l : ℝ) + 1) * (t2P l).eval x) :
    ∀ (L : ℕ) (x : ℝ), (1 - x) * (t2Q L).eval x = t2N L * ((t2P L).eval x - (t2P (L+1)).eval x) := by
  intro L x
  have htel : ∀ n : ℕ, (1 - x) * (t2Q n).eval x =
      ((n : ℝ) + 1) * ((t2P n).eval x - (t2P (n+1)).eval x) := by
    intro n
    induction n with
    | zero =>
        simp [t2Q, h0 x, h1 x]
    | succ n ih =>
        have hsum : (t2Q (n+1)).eval x = (t2Q n).eval x +
            (2 * ((n+1 : ℕ) : ℝ) + 1) * (t2P (n+1)).eval x := by
          simp [t2Q, Finset.sum_range_succ]
        rw [hsum, mul_add, ih]
        have hr := hrec n x
        push_cast at hr ⊢
        nlinarith
  simpa [t2N] using htel L


end SphereLib.Internal.Foundations.TotalVarianceLaw.ChristoffelDarbouxKernelIdentity
