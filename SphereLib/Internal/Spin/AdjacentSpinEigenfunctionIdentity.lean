import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Internal.Spin.WignerSmallDLadderDerivative
import SphereLib.Internal.Spin.WignerSmallDLoweringDerivative
import SphereLib.Internal.Spin.WignerSmallDOrthogonality

/-! leaf INTERTWINE_whole of blueprint INTERTWINE -/

namespace SphereLib.Internal.Spin.AdjacentSpinEigenfunctionIdentity

-- INTERTWINE_whole: block intertwining by integration by parts.
-- With n = 1 - s and T g = g' + ((n cos - m)/sin) g, the ladder lemmas SPINLADDER/SPINLOWER give
-- T (spinFun (s-1) m l) = c_l * spinFun s m l and T^dag (spinFun s m l') = c_{l'} * spinFun (s-1) m l',
-- so d/dtheta [sin * u * c_{l'} * V] = c_l c_{l'} (U V sin) - c_{l'}^2 (u g sin), and the FTC on
-- [0, Theta] (the endpoint 0 contributes nothing since sin 0 = 0) is the claim.

theorem itw_index (s : ℕ) (hs : 1 ≤ s) : (-((s - 1 : ℕ) : ℤ) - 1) = -(s : ℤ) := by omega

theorem itw_coef (q s : ℕ) (hs : 1 ≤ s) :
    Real.sqrt (((q : ℝ) + (((-((s - 1 : ℕ) : ℤ) : ℤ) : ℝ))) *
        ((q : ℝ) - (((-((s - 1 : ℕ) : ℤ) : ℤ) : ℝ)) + 1)) =
      Real.sqrt (((q : ℝ) - s + 1) * ((q : ℝ) + s)) := by
  have h : ((((-((s - 1 : ℕ) : ℤ) : ℤ) : ℝ))) = 1 - s := by
    push_cast
    rw [Nat.cast_sub hs]
    push_cast
    ring
  congr 1
  rw [h]
  ring

theorem itw_ladd_up_raw (l : ℕ) (m j : ℤ) (θ : ℝ) (hθ0 : 0 < θ) (hθp : θ < Real.pi) :
    HasDerivAt (fun b : ℝ => Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m j b)
      (Real.sqrt (((l : ℝ) + j) * ((l : ℝ) - j + 1)) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (j - 1) θ) -
        ((j * Real.cos θ - m) / Real.sin θ) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m j θ)) θ := by
  have h := SphereLib.Internal.Spin.WignerSmallDLadderDerivative.main l m j θ hθ0 hθp
  have hmul := (hasDerivAt_const θ (Real.sqrt ((2 * (l : ℝ) + 1) / 2))).mul h
  convert hmul using 1
  ring

theorem itw_ladd_low_raw (l : ℕ) (m j : ℤ) (θ : ℝ) (hθ0 : 0 < θ) (hθp : θ < Real.pi) :
    HasDerivAt (fun b : ℝ => Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (j - 1) b)
      (-Real.sqrt (((l : ℝ) + j) * ((l : ℝ) - j + 1)) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m j θ) -
        (Real.cos θ / Real.sin θ) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (j - 1) θ) +
        ((j * Real.cos θ - m) / Real.sin θ) *
          (Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (j - 1) θ)) θ := by
  have h := SphereLib.Internal.Spin.WignerSmallDLoweringDerivative.main l m j θ hθ0 hθp
  have hmul := (hasDerivAt_const θ (Real.sqrt ((2 * (l : ℝ) + 1) / 2))).mul h
  convert hmul using 1
  ring

/-- Spin raising: T (spinFun (s-1) m l) = c_l * spinFun s m l, T g = g' + ((n cos - m)/sin) g,
n = 1 - s.  In the rearranged form used below: the derivative of spinFun (s-1) is
c_l * spinFun s minus the first-order term. -/
theorem itw_ladd_up (s : ℕ) (m : ℤ) (l : ℕ) (θ : ℝ) (hs : 1 ≤ s) (hθ0 : 0 < θ) (hθp : θ < Real.pi) :
    HasDerivAt (fun b : ℝ => SphereLib.Slepian.spinFun (s - 1) m l b)
      (Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * SphereLib.Slepian.spinFun s m l θ -
        ((((-((s - 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.cos θ - m) / Real.sin θ) *
          SphereLib.Slepian.spinFun (s - 1) m l θ) θ := by
  have hraw := itw_ladd_up_raw l m (-((s - 1 : ℕ) : ℤ)) θ hθ0 hθp
  rw [itw_index s hs] at hraw
  rw [itw_coef l s hs] at hraw
  exact hraw

/-- Spin lowering: the derivative of spinFun s m l is -c_l * spinFun (s-1) minus cot times itself
plus the same first-order term. -/
theorem itw_ladd_low (s : ℕ) (m : ℤ) (l : ℕ) (θ : ℝ) (hs : 1 ≤ s) (hθ0 : 0 < θ) (hθp : θ < Real.pi) :
    HasDerivAt (fun b : ℝ => SphereLib.Slepian.spinFun s m l b)
      (-Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * SphereLib.Slepian.spinFun (s - 1) m l θ -
        (Real.cos θ / Real.sin θ) * SphereLib.Slepian.spinFun s m l θ +
        ((((-((s - 1 : ℕ) : ℤ) : ℤ) : ℝ) * Real.cos θ - m) / Real.sin θ) *
          SphereLib.Slepian.spinFun s m l θ) θ := by
  have hraw := itw_ladd_low_raw l m (-((s - 1 : ℕ) : ℤ)) θ hθ0 hθp
  rw [itw_index s hs] at hraw
  rw [itw_coef l s hs] at hraw
  exact hraw

/-- The two first-order terms cancel in the product derivative; the cos/sin term cancels against
the derivative of sin. -/
theorem itw_value_collapse (θ : ℝ) (hsin : Real.sin θ ≠ 0) (A U g V cl cl' X : ℝ) :
    (((Real.cos θ * A + Real.sin θ * (cl * U - (X / Real.sin θ) * A)) * cl') * V +
        (Real.sin θ * A * cl') * (-cl' * g - (Real.cos θ / Real.sin θ) * V + (X / Real.sin θ) * V)) =
      cl * cl' * (U * V * Real.sin θ) - cl' ^ 2 * (A * g * Real.sin θ) := by
  field_simp [hsin]
  ring

theorem itw_spin_cont (s : ℕ) (m : ℤ) (l : ℕ) :
    Continuous (fun b : ℝ => SphereLib.Slepian.spinFun s m l b) := by
  show Continuous (fun b : ℝ =>
    Real.sqrt ((2 * (l : ℝ) + 1) / 2) * SphereLib.Wigner.smallD l m (-(s : ℤ)) b)
  exact continuous_const.mul
    (SphereLib.Internal.Spin.WignerSmallDOrthogonality.wons_smallD_cont l m (-(s : ℤ)))

/-- d/dtheta [sin theta * spinFun (s-1) m l theta * c_{l'} * spinFun s m l' theta] is the difference
of the two integrands of the claim. -/
theorem itw_prod_deriv (s : ℕ) (m : ℤ) (l l' : ℕ) (θ : ℝ) (hs : 1 ≤ s) (hθ0 : 0 < θ) (hθp : θ < Real.pi) :
    HasDerivAt
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b)
      (Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ * Real.sin θ) -
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l θ * SphereLib.Slepian.spinFun (s - 1) m l' θ * Real.sin θ)) θ := by
  have hA := itw_ladd_up s m l θ hs hθ0 hθp
  have hB := itw_ladd_low s m l' θ hs hθ0 hθp
  have hsin0 : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθp).ne'
  have h1 := (Real.hasDerivAt_sin θ).mul hA
  have h2 := h1.mul_const (Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)))
  have h3 := h2.mul hB
  convert h3 using 1
  exact (itw_value_collapse θ hsin0 _ _ _ _ _ _ _).symm

theorem itw_core (s : ℕ) (m : ℤ) (l l' : ℕ) (Θ : ℝ) (hs : 1 ≤ s) (hΘ : 0 < Θ) (hΘp : Θ < Real.pi)
    (hl : SphereLib.Slepian.spinStart (s - 1) m ≤ l) (hl' : SphereLib.Slepian.spinStart s m ≤ l') :
    Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        (∫ θ in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ * Real.sin θ) =
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (∫ θ in (0 : ℝ)..Θ,
            SphereLib.Slepian.spinFun (s - 1) m l θ * SphereLib.Slepian.spinFun (s - 1) m l' θ * Real.sin θ) +
        Real.sin Θ * SphereLib.Slepian.spinFun (s - 1) m l Θ * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          SphereLib.Slepian.spinFun s m l' Θ := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Θ,
      HasDerivAt (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b)
        ((fun x => Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
              (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) -
            Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
              (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x *
                Real.sin x)) x) x := by
    intro x hx
    exact itw_prod_deriv s m l l' x hs hx.1 (lt_trans hx.2 hΘp)
  have hcontF : ContinuousOn (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) (Set.Icc 0 Θ) :=
    ((Real.continuous_sin.mul (itw_spin_cont (s - 1) m l)).mul continuous_const).mul
      (itw_spin_cont s m l') |>.continuousOn
  have hGc : Continuous (fun x : ℝ => Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) *
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
      (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x)) :=
    continuous_const.mul ((itw_spin_cont s m l).mul (itw_spin_cont s m l') |>.mul Real.continuous_sin)
  have hHc : Continuous (fun x : ℝ => Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
      (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) :=
    continuous_const.mul ((itw_spin_cont (s - 1) m l).mul (itw_spin_cont (s - 1) m l') |>.mul Real.continuous_sin)
  have hint : IntervalIntegrable
      (fun x => Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) -
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x))
      MeasureTheory.volume 0 Θ :=
    (hGc.sub hHc).intervalIntegrable 0 Θ
  have hkey : (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) -
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) =
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) Θ -
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΘ.le hcontF hderiv hint
  have hsplit : (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) -
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) =
      (∫ x in (0 : ℝ)..Θ,
          Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
            (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x)) -
      (∫ x in (0 : ℝ)..Θ,
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
            (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) :=
    intervalIntegral.integral_sub (hGc.intervalIntegrable 0 Θ) (hHc.intervalIntegrable 0 Θ)
  have hG2 : (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x)) =
      Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        (∫ x in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) :=
    intervalIntegral.integral_const_mul _ _
  have hH2 : (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) =
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
        (∫ x in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x) :=
    intervalIntegral.integral_const_mul _ _
  have hF0' : Real.sin 0 * SphereLib.Slepian.spinFun (s - 1) m l 0 *
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' 0 = 0 := by
    rw [Real.sin_zero]
    ring
  have hF0 : (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) 0 = 0 := hF0'
  have hFΘ : (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) Θ =
      Real.sin Θ * SphereLib.Slepian.spinFun (s - 1) m l Θ * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        SphereLib.Slepian.spinFun s m l' Θ := rfl
  have hA : (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
          (SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x)) -
      (∫ x in (0 : ℝ)..Θ,
        Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
          (SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x)) =
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) Θ -
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) 0 := by
    rw [← hsplit]
    exact hkey
  have hB : Real.sqrt (((l : ℝ) - s + 1) * ((l : ℝ) + s)) * Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) *
        (∫ x in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun s m l x * SphereLib.Slepian.spinFun s m l' x * Real.sin x) -
      Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) ^ 2 *
        (∫ x in (0 : ℝ)..Θ,
          SphereLib.Slepian.spinFun (s - 1) m l x * SphereLib.Slepian.spinFun (s - 1) m l' x * Real.sin x) =
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) Θ -
      (fun b : ℝ => Real.sin b * SphereLib.Slepian.spinFun (s - 1) m l b *
          Real.sqrt (((l' : ℝ) - s + 1) * ((l' : ℝ) + s)) * SphereLib.Slepian.spinFun s m l' b) 0 := by
    rw [← hG2, ← hH2]
    exact hA
  rw [hFΘ, hF0] at hB
  linarith

theorem main : ∀ (s : ℕ) (m : ℤ) (l l' : ℕ) (Θ : ℝ), 1 ≤ s → 0 < Θ → Θ < Real.pi →
  SphereLib.Slepian.spinStart (s - 1) m ≤ l → SphereLib.Slepian.spinStart s m ≤ l' →
  let c : ℕ → ℝ := fun q => Real.sqrt (((q : ℝ) - s + 1) * ((q : ℝ) + s))
  c l * c l' * (∫ θ in (0 : ℝ)..Θ,
      SphereLib.Slepian.spinFun s m l θ * SphereLib.Slepian.spinFun s m l' θ * Real.sin θ) =
    c l' ^ 2 * (∫ θ in (0 : ℝ)..Θ,
      SphereLib.Slepian.spinFun (s - 1) m l θ * SphereLib.Slepian.spinFun (s - 1) m l' θ * Real.sin θ) +
    Real.sin Θ * SphereLib.Slepian.spinFun (s - 1) m l Θ * c l' * SphereLib.Slepian.spinFun s m l' Θ := by
  intro s m l l' Θ hs hΘ hΘp hl hl'
  exact itw_core s m l l' Θ hs hΘ hΘp hl hl'


end SphereLib.Internal.Spin.AdjacentSpinEigenfunctionIdentity
