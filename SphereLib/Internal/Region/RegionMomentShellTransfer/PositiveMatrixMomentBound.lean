import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs
import SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryPositiveSquareRoots
import SphereLib.Internal.Region.RegionMomentShellTransfer.MatrixTraceMomentEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceTermEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.SecondTraceTermEstimate
import SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceMomentBound
import SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveComplementaryMatrixDecomposition
import SphereLib.Internal.Region.MaskedTraceMomentBound
open Matrix
open SphereLib.Internal.Region.RegionMomentShellTransfer.MomentTransferDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.ShellDecouplingDefs
open SphereLib.Internal.Region.RegionMomentShellTransfer.TrimWeightDefs

/-! node SHELLTRANS3_st_decouple_sd_ge2_sg_full_sf_mat assembled -/

namespace SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveMatrixMomentBound

theorem sm_roots :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ), G.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      ∃ P Q : Matrix ι ι ℂ, star P = P ∧ star Q = Q ∧ P * P = G ∧ Q * Q = 1 - G ∧ P * Q = Q * P := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryPositiveSquareRoots.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.ComplementaryPositiveSquareRoots.main <;> assumption)

theorem sm_t3 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.MatrixTraceMomentEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.MatrixTraceMomentEstimate.main <;> assumption)

theorem t1_x1 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Region.MaskedTraceMomentBound.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceTermEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceTermEstimate.main <;> assumption)

theorem t1_x2 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Region.MaskedTraceMomentBound.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.SecondTraceTermEstimate.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.SecondTraceTermEstimate.main <;> assumption)

theorem t1_assemble :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Region.MaskedTraceMomentBound.hs (Q * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * (1 - G) * P) ^ k * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      SphereLib.Internal.Region.MaskedTraceMomentBound.hs (Q * (P * (1 - G) * P) ^ k * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * P * (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))) ≤ Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re) + Real.sqrt ((Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
|((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
  |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceMomentBound.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.FirstTraceMomentBound.main <;> assumption)

theorem sm_t1 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
        |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
  t1_assemble t1_x1 t1_x2

theorem sm_assemble :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ), G.IsHermitian →
      (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
      ∃ P Q : Matrix ι ι ℂ, star P = P ∧ star Q = Q ∧ P * P = G ∧ Q * Q = 1 - G ∧ P * Q = Q * P) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) →
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G P Q : Matrix ι ι ℂ) (d : ι → ℝ) (k m : ℕ),
      star P = P → star Q = Q → P * P = G → Q * Q = 1 - G → P * Q = Q * P → (∀ i, 0 ≤ d i ∧ d i ≤ 1) →
      |((P * (1 - G) * P) ^ k * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) ∧
        |((P * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * P) ^ m * (P * Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * P) * (P * (1 - G) * P) ^ k).trace.re| ≤ 2 * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re + (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re)) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
(∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
|(((1 - G) * G) ^ n).trace.re -
    (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
  ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
    (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) := by first | exact SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveComplementaryMatrixDecomposition.main | (apply SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveComplementaryMatrixDecomposition.main <;> assumption)

theorem main :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ),
G.IsHermitian → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re) → (∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ ((1 - G) *ᵥ x)).re) →
(∀ i, 0 ≤ d i ∧ d i ≤ 1) → 1 ≤ n →
|(((1 - G) * G) ^ n).trace.re -
    (((1 - Matrix.diagonal (fun i => (d i : ℂ))) * (1 - G) * (1 - Matrix.diagonal (fun i => (d i : ℂ))) * G) ^ n).trace.re|
  ≤ 5 * (n : ℝ) * ((Matrix.diagonal (fun i => (d i : ℂ)) * G * (1 - G)).trace.re +
    (Matrix.diagonal (fun i => (d i : ℂ)) * (1 - G) * Matrix.diagonal (fun i => (d i : ℂ)) * G).trace.re) :=
  sm_assemble sm_roots sm_t3 sm_t1


end SphereLib.Internal.Region.RegionMomentShellTransfer.PositiveMatrixMomentBound
