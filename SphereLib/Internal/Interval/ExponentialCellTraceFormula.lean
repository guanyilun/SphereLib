import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Internal.Interval.ExponentialCellTraceFormula.ExponentialCellTraceRepresentation

/-! node ECCELL assembled -/

namespace SphereLib.Internal.Interval.ExponentialCellTraceFormula

theorem whole : ∀ (W : ℝ), 0 < W → ∀ (n : ℕ), 1 ≤ n → ∀ (A B : ℝ → ℝ → ℂ),
  Continuous (fun p : ℝ × ℝ => A p.1 p.2) → Continuous (fun p : ℝ × ℝ => B p.1 p.2) →
  let C : (m : ℕ) → (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun m K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  Filter.Tendsto (fun m : ℕ => ((C m A * C m B) ^ n).trace) Filter.atTop
    (nhds (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, A (w.2 ((finRotate n).symm i)) (w.1 i) * B (w.1 i) (w.2 i))) := SphereLib.Internal.Interval.ExponentialCellTraceFormula.ExponentialCellTraceRepresentation.main

theorem main : ∀ (W : ℝ), 0 < W → ∀ (n : ℕ), 1 ≤ n → ∀ (A B : ℝ → ℝ → ℂ),
  Continuous (fun p : ℝ × ℝ => A p.1 p.2) → Continuous (fun p : ℝ × ℝ => B p.1 p.2) →
  let C : (m : ℕ) → (ℝ → ℝ → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun m K i j =>
    ((m / (2 * W) : ℝ) : ℂ) *
      ∫ x in (-W + 2 * W * (i.val : ℝ) / m)..(-W + 2 * W * ((i.val : ℝ) + 1) / m),
        ∫ y in (-W + 2 * W * (j.val : ℝ) / m)..(-W + 2 * W * ((j.val : ℝ) + 1) / m), K x y
  Filter.Tendsto (fun m : ℕ => ((C m A * C m B) ^ n).trace) Filter.atTop
    (nhds (∫ w in (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)) ×ˢ
        (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-W) W)),
      ∏ i : Fin n, A (w.2 ((finRotate n).symm i)) (w.1 i) * B (w.1 i) (w.2 i))) := whole


end SphereLib.Internal.Interval.ExponentialCellTraceFormula
