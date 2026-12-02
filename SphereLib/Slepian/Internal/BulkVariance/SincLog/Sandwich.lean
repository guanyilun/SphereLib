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
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Slepian.Internal.BulkVariance.Defs
import SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.BulkVariance.Defs
open SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs

/-! The proof of `BulkVariance.SincLog.Sandwich`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.SincLog.Sandwich

theorem main : SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSandwich := by
  unfold SphereLib.Slepian.Internal.BulkVariance.SincLog.Defs.slSandwich
  intro K a₀ a₁ a b ha₀ ha₀a haa₁ ha₀b hba₁ hK
  let f : ℝ → ℝ → ℝ := fun t s => K t s ^ 2
  have hf : Continuous (Function.uncurry f) := by
    have hEq : Function.uncurry f = (Function.uncurry K) ^ 2 := by
      funext p
      rfl
    rw [hEq]
    exact hK.pow 2
  have hscont (t : ℝ) : Continuous (fun s : ℝ => f t s) := by
    exact hf.comp (continuous_const.prodMk continuous_id)
  have hslice (t : ℝ) (x y : ℝ) :
      IntervalIntegrable (fun s : ℝ => f t s) MeasureTheory.volume x y :=
    (hscont t).intervalIntegrable x y
  let G₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..a₀, f t s
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..b, f t s
  let G₁ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..a₁, f t s
  have hG₀ : Continuous G₀ := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf 0 a₀
  have hG : Continuous G := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf 0 b
  have hG₁ : Continuous G₁ := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf 0 a₁
  have hinner₀ (t : ℝ) : G₀ t ≤ G t := by
    dsimp [G₀, G]
    exact intervalIntegral.integral_mono_interval le_rfl ha₀ ha₀b
      (Filter.Eventually.of_forall fun s => show 0 ≤ f t s from by
        dsimp [f]
        exact sq_nonneg (K t s)) (hslice t 0 b)
  have hinner₁ (t : ℝ) : G t ≤ G₁ t := by
    dsimp [G, G₁]
    exact intervalIntegral.integral_mono_interval le_rfl (ha₀.trans ha₀b) hba₁
      (Filter.Eventually.of_forall fun s => show 0 ≤ f t s from by
        dsimp [f]
        exact sq_nonneg (K t s)) (hslice t 0 a₁)
  have hG_nonneg (t : ℝ) : 0 ≤ G t := by
    dsimp [G]
    exact intervalIntegral.integral_nonneg_of_forall (ha₀.trans ha₀b)
      (fun s => show 0 ≤ f t s from by dsimp [f]; exact sq_nonneg (K t s))
  have houter₀ : (∫ t in (0 : ℝ)..a₀, G₀ t) ≤ ∫ t in (0 : ℝ)..a₀, G t := by
    exact intervalIntegral.integral_mono_on ha₀
      (hG₀.intervalIntegrable 0 a₀) (hG.intervalIntegrable 0 a₀)
      (fun t _ => hinner₀ t)
  have houter₁ : (∫ t in (0 : ℝ)..a₀, G t) ≤ ∫ t in (0 : ℝ)..a, G t := by
    exact intervalIntegral.integral_mono_interval le_rfl ha₀ ha₀a
      (Filter.Eventually.of_forall hG_nonneg) (hG.intervalIntegrable 0 a)
  have houter₂ : (∫ t in (0 : ℝ)..a, G t) ≤ ∫ t in (0 : ℝ)..a₁, G t := by
    exact intervalIntegral.integral_mono_interval le_rfl (ha₀.trans ha₀a) haa₁
      (Filter.Eventually.of_forall hG_nonneg) (hG.intervalIntegrable 0 a₁)
  have houter₃ : (∫ t in (0 : ℝ)..a₁, G t) ≤ ∫ t in (0 : ℝ)..a₁, G₁ t := by
    have ha₁ : 0 ≤ a₁ := ha₀.trans (ha₀a.trans haa₁)
    exact intervalIntegral.integral_mono_on ha₁
      (hG.intervalIntegrable 0 a₁) (hG₁.intervalIntegrable 0 a₁)
      (fun t _ => hinner₁ t)
  constructor
  · change (∫ t in (0 : ℝ)..a₀, ∫ s in (0 : ℝ)..a₀, K t s ^ 2) ≤
      ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, K t s ^ 2
    calc
      (∫ t in (0 : ℝ)..a₀, ∫ s in (0 : ℝ)..a₀, K t s ^ 2) =
          ∫ t in (0 : ℝ)..a₀, G₀ t := by simp [G₀, f]
      _ ≤ ∫ t in (0 : ℝ)..a₀, G t := houter₀
      _ ≤ ∫ t in (0 : ℝ)..a, G t := houter₁
      _ = ∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, K t s ^ 2 := by simp [G, f]
  · change (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, K t s ^ 2) ≤
      ∫ t in (0 : ℝ)..a₁, ∫ s in (0 : ℝ)..a₁, K t s ^ 2
    calc
      (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, K t s ^ 2) =
          ∫ t in (0 : ℝ)..a, G t := by simp [G, f]
      _ ≤ ∫ t in (0 : ℝ)..a₁, G t := houter₂
      _ ≤ ∫ t in (0 : ℝ)..a₁, G₁ t := houter₃
      _ = ∫ t in (0 : ℝ)..a₁, ∫ s in (0 : ℝ)..a₁, K t s ^ 2 := by simp [G₁, f]


end SphereLib.Slepian.Internal.BulkVariance.SincLog.Sandwich
