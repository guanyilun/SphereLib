import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.SpinBlocks
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity
import SphereLib.Internal.Spin.WignerSmallDOrthogonality

/-! leaf IEXP3_whole of blueprint IEXP3 -/

namespace SphereLib.Internal.Spin.SpinEigenfunctionRecurrence.SpinEigenfunctionRecurrenceFormula

theorem alpha_eq (q : ℕ) (m : ℤ) (s : ℕ) :
    SphereLib.Wigner.smallDAlpha q m (-(s : ℤ)) =
      Real.sqrt (((q : ℝ) ^ 2 - (m : ℝ) ^ 2) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / (q : ℝ) := by
  simp only [SphereLib.Wigner.smallDAlpha]
  push_cast
  rw [neg_sq]

theorem normUp (q : ℕ) :
    Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (4 * ((q : ℝ) + 1) ^ 2 - 1)
      = (2 * (q : ℝ) + 1) * Real.sqrt ((2 * ((q : ℝ) + 1) + 1) / 2) := by
  have h1 : (0:ℝ) ≤ 2 * (q : ℝ) + 1 := by positivity
  have h2 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) + 1 := by positivity
  have h3 : 4 * ((q : ℝ) + 1) ^ 2 - 1 = (2 * (q : ℝ) + 1) * (2 * ((q : ℝ) + 1) + 1) := by ring
  have h5 : Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) + 1) = 2 * (q : ℝ) + 1 :=
    Real.mul_self_sqrt h1
  calc
    Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (4 * ((q : ℝ) + 1) ^ 2 - 1)
        = Real.sqrt ((2 * (q : ℝ) + 1) / 2) *
            (Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * ((q : ℝ) + 1) + 1)) := by
              rw [h3, Real.sqrt_mul h1]
    _ = (Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (2 * (q : ℝ) + 1)) *
            Real.sqrt (2 * ((q : ℝ) + 1) + 1) := by ring
    _ = (Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) + 1) / Real.sqrt 2) *
            Real.sqrt (2 * ((q : ℝ) + 1) + 1) := by
              rw [Real.sqrt_div h1 2, div_mul_eq_mul_div]
    _ = ((2 * (q : ℝ) + 1) / Real.sqrt 2) * Real.sqrt (2 * ((q : ℝ) + 1) + 1) := by rw [h5]
    _ = (2 * (q : ℝ) + 1) * (Real.sqrt (2 * ((q : ℝ) + 1) + 1) / Real.sqrt 2) := by
              rw [div_mul_eq_mul_div, mul_div_assoc]
    _ = (2 * (q : ℝ) + 1) * Real.sqrt ((2 * ((q : ℝ) + 1) + 1) / 2) := by rw [← Real.sqrt_div h2 2]

theorem normDown (q : ℕ) (hq : 1 ≤ q) :
    Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1)
      = (2 * (q : ℝ) + 1) * Real.sqrt ((2 * ((q : ℝ) - 1) + 1) / 2) := by
  have h1 : (0:ℝ) ≤ 2 * (q : ℝ) + 1 := by positivity
  have h2 : (0:ℝ) ≤ 2 * ((q : ℝ) - 1) + 1 := by
    have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have h3 : 4 * (q : ℝ) ^ 2 - 1 = (2 * (q : ℝ) + 1) * (2 * ((q : ℝ) - 1) + 1) := by ring
  have h5 : Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) + 1) = 2 * (q : ℝ) + 1 :=
    Real.mul_self_sqrt h1
  calc
    Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1)
        = Real.sqrt ((2 * (q : ℝ) + 1) / 2) *
            (Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * ((q : ℝ) - 1) + 1)) := by
              rw [h3, Real.sqrt_mul h1]
    _ = (Real.sqrt ((2 * (q : ℝ) + 1) / 2) * Real.sqrt (2 * (q : ℝ) + 1)) *
            Real.sqrt (2 * ((q : ℝ) - 1) + 1) := by ring
    _ = (Real.sqrt (2 * (q : ℝ) + 1) * Real.sqrt (2 * (q : ℝ) + 1) / Real.sqrt 2) *
            Real.sqrt (2 * ((q : ℝ) - 1) + 1) := by
              rw [Real.sqrt_div h1 2, div_mul_eq_mul_div]
    _ = ((2 * (q : ℝ) + 1) / Real.sqrt 2) * Real.sqrt (2 * ((q : ℝ) - 1) + 1) := by rw [h5]
    _ = (2 * (q : ℝ) + 1) * (Real.sqrt (2 * ((q : ℝ) - 1) + 1) / Real.sqrt 2) := by
              rw [div_mul_eq_mul_div, mul_div_assoc]
    _ = (2 * (q : ℝ) + 1) * Real.sqrt ((2 * ((q : ℝ) - 1) + 1) / 2) := by rw [← Real.sqrt_div h2 2]

theorem alpha_shift (A Np Nn W1 t a D : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) (hW : W1 ≠ 0)
    (h : Nn * W1 = t * Np) : (A / (a * W1)) * (Np * D) = A * Nn / (a * t) * D := by
  have hp : Np = Nn * W1 / t := by
    apply eq_div_of_mul_eq ht
    rw [mul_comm]
    exact h.symm
  rw [hp]
  field_simp [ha, ht, hW]


theorem spin_cos_rec (s : ℕ) (m : ℤ) (n : ℕ) (θ : ℝ) (hn : 1 ≤ n)
    (hstart : SphereLib.Slepian.spinStart s m ≤ n) :
    ((n : ℝ) * ((n : ℝ) + 1)) * (Real.cos θ * SphereLib.Slepian.spinFun s m n θ) =
      ((n : ℝ) * ((n : ℝ) + 1)) *
          ((Real.sqrt (((((n + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((((n + 1 : ℕ) : ℝ) ^ 2 - (s : ℝ) ^ 2))) /
              (((n + 1 : ℕ) : ℝ) * Real.sqrt (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1))) *
            SphereLib.Slepian.spinFun s m (n + 1) θ) +
        ((n : ℝ) * ((n : ℝ) + 1)) *
          ((Real.sqrt ((((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (s : ℝ) ^ 2))) /
              ((n : ℝ) * Real.sqrt (4 * (n : ℝ) ^ 2 - 1))) *
            SphereLib.Slepian.spinFun s m (n - 1) θ) -
      ((m : ℝ) * (s : ℝ)) * SphereLib.Slepian.spinFun s m n θ := by
  have hm : m.natAbs ≤ n := (max_le_iff.mp hstart).1
  have hsL : s ≤ n := (max_le_iff.mp hstart).2
  have hm' : |m| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hm
  have hs' : |-(s : ℤ)| ≤ (n : ℤ) := by simpa using hsL
  have hrec := SphereLib.Wigner.smallD_recursion n m (-(s : ℤ)) θ hn hm' hs'
  push_cast at hrec
  rw [alpha_eq (n+1) m s, alpha_eq n m s] at hrec
  push_cast at hrec
  have hf (k : ℕ) : SphereLib.Slepian.spinFun s m k θ
      = Real.sqrt ((2 * (k:ℝ) + 1) / 2) * SphereLib.Wigner.smallD k m (-(s:ℤ)) θ := rfl
  have hcast : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hf n, hf (n+1), hf (n-1), hcast]
  push_cast
  have hq1 : ((n:ℝ) + 1) ≠ 0 := by positivity
  have hq0 : (n:ℝ) ≠ 0 := by positivity
  have hn1 : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
  have hW1 : Real.sqrt (4 * ((n:ℝ) + 1) ^ 2 - 1) ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg (n:ℝ)]
  have hW0 : Real.sqrt (4 * (n:ℝ) ^ 2 - 1) ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg (n:ℝ)]
  rw [alpha_shift (Real.sqrt ((((n:ℝ) + 1) ^ 2 - (m:ℝ) ^ 2) * (((n:ℝ) + 1) ^ 2 - (s:ℝ) ^ 2)))
        (Real.sqrt ((2 * ((n:ℝ) + 1) + 1) / 2)) (Real.sqrt ((2 * (n:ℝ) + 1) / 2))
        (Real.sqrt (4 * ((n:ℝ) + 1) ^ 2 - 1)) (2 * (n:ℝ) + 1) ((n:ℝ) + 1)
        (SphereLib.Wigner.smallD (n + 1) m (-(s:ℤ)) θ) hq1 hn1 hW1 (normUp n),
      alpha_shift (Real.sqrt (((n:ℝ) ^ 2 - (m:ℝ) ^ 2) * ((n:ℝ) ^ 2 - (s:ℝ) ^ 2)))
        (Real.sqrt ((2 * ((n:ℝ) - 1) + 1) / 2)) (Real.sqrt ((2 * (n:ℝ) + 1) / 2))
        (Real.sqrt (4 * (n:ℝ) ^ 2 - 1)) (2 * (n:ℝ) + 1) (n:ℝ)
        (SphereLib.Wigner.smallD (n - 1) m (-(s:ℤ)) θ) hq0 hn1 hW0 (normDown n hn)]
  apply sub_eq_zero.mp
  have hX : ((n:ℝ) * ((n:ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hq1, hq0, hn1, hX] at hrec ⊢
  linear_combination (norm := (ring_nf; try ring)) (-Real.sqrt ((2 * (n:ℝ) + 1) / 2)) * hrec

theorem n_core (s L : ℕ) (m : ℤ) (b : ℝ) (n : ℕ) (θ : ℝ)
    (hstart : SphereLib.Slepian.spinStart s m ≤ n) (hle : n ≤ L) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hn : 1 ≤ n) :
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  (-((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
      Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
      (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ =
    (if n = 0 then 0 else off (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) + diag n * SphereLib.Slepian.spinFun s m n θ +
      off n * SphereLib.Slepian.spinFun s m (n + 1) θ) := by
  intro α diag off
  have ha (q : ℕ) : α q = Real.sqrt (((q : ℝ) ^ 2 - (m : ℝ) ^ 2) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1)) := rfl
  have hd (k : ℕ) : diag k = -((k : ℝ) * ((k : ℝ) + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((k : ℝ) * ((k : ℝ) + 1)))) := rfl
  have ho (k : ℕ) : off k = ((k : ℝ) * ((k : ℝ) + 2) - (L : ℝ) * (L + 2)) * α (k + 1) := rfl
  simp only [ha, hd, ho]
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hpred]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  push_cast
  rw [if_neg (by omega : ¬ (n = 0))]
  have hX : ((n:ℝ) * ((n:ℝ) + 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hX
  linear_combination (norm := (push_cast; field_simp [hX]; ring_nf; try ring))
    (((n:ℝ) * ((n:ℝ) + 1)) - ((L:ℝ) * ((L:ℝ) + 2))) * (spin_cos_rec s m n θ hn hstart)
      + ((n:ℝ) * ((n:ℝ) + 1)) *
        (SphereLib.Internal.Spin.SpinEigenfunctionDerivativeIdentity.main s m n θ hn hstart hθ hπ)

theorem zero_core (s L : ℕ) (m : ℤ) (b : ℝ) (n : ℕ) (θ : ℝ)
    (hstart : SphereLib.Slepian.spinStart s m ≤ n) (hle : n ≤ L) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hn : n = 0) :
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  (-((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
      Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
      (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ =
    (if n = 0 then 0 else off (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) + diag n * SphereLib.Slepian.spinFun s m n θ +
      off n * SphereLib.Slepian.spinFun s m (n + 1) θ) := by
  subst hn
  have hs : s = 0 := by
    have h1 := (max_le_iff.mp hstart).2
    omega
  have hm : m = 0 := by
    have h1 := (max_le_iff.mp hstart).1
    have h2 : m.natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp h2
  subst hs
  subst hm
  intro α diag off
  have ha (q : ℕ) : α q = Real.sqrt (((q : ℝ) ^ 2 - ((0:ℤ) : ℝ) ^ 2) * ((q : ℝ) ^ 2 - ((0:ℕ) : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1)) := rfl
  have hd (k : ℕ) : diag k = -((k : ℝ) * ((k : ℝ) + 1) * b + ((0:ℕ) : ℝ) * ((0:ℤ) : ℝ) * (1 - ((L : ℝ) * (L + 2) + 1) / ((k : ℝ) * ((k : ℝ) + 1)))) := rfl
  have ho (k : ℕ) : off k = ((k : ℝ) * ((k : ℝ) + 2) - (L : ℝ) * (L + 2)) * α (k + 1) := rfl
  simp only [ha, hd, ho]
  push_cast

  have hsmall0 : SphereLib.Wigner.smallD 0 0 0 θ = 1 :=
    SphereLib.Internal.Spin.WignerSmallDOrthogonality.wons_smallD_zero θ
  have hsmall1 : SphereLib.Wigner.smallD 1 0 0 θ = Real.cos θ :=
    SphereLib.Internal.Spin.WignerSmallDOrthogonality.wons_smallD_one θ
  have hf0 : SphereLib.Slepian.spinFun 0 0 0 θ = Real.sqrt ((2 * ((0:ℕ) : ℝ) + 1) / 2) := by
    simp [SphereLib.Slepian.spinFun, hsmall0]
  have hf1 : SphereLib.Slepian.spinFun 0 0 1 θ
      = Real.sqrt ((2 * ((1:ℕ) : ℝ) + 1) / 2) * Real.cos θ := by
    simp [SphereLib.Slepian.spinFun, hsmall1]
  have hderiv : deriv (fun t : ℝ => SphereLib.Slepian.spinFun 0 0 0 t) θ = 0 := by
    have h2 : (fun t : ℝ => SphereLib.Slepian.spinFun 0 0 0 t) = fun _ => Real.sqrt ((2 * ((0:ℕ) : ℝ) + 1) / 2) :=
      funext (fun t => by simp [SphereLib.Slepian.spinFun, SphereLib.Internal.Spin.WignerSmallDOrthogonality.wons_smallD_zero])
    rw [h2]
    exact deriv_const _ _
  rw [hf0, hf1, hderiv]
  have hkey : Real.sqrt ((2 * ((1:ℕ) : ℝ) + 1) / 2) = Real.sqrt ((2 * ((0:ℕ) : ℝ) + 1) / 2) * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (2 * ((0:ℕ) : ℝ) + 1) / 2)]
    congr 1
    norm_num
  rw [hkey]
  norm_num
  field_simp
  try ring

theorem main : ∀ (s L : ℕ) (m : ℤ) (b : ℝ) (n : ℕ) (θ : ℝ), SphereLib.Slepian.spinStart s m ≤ n → n ≤ L → 0 < θ → θ < Real.pi →
  let α : ℕ → ℝ := fun q => Real.sqrt ((((q : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ((q : ℝ) ^ 2 - (s : ℝ) ^ 2)) / ((q : ℝ) * Real.sqrt (4 * (q : ℝ) ^ 2 - 1))
  let diag : ℕ → ℝ := fun n => -((n : ℝ) * (n + 1) * b + (s : ℝ) * m * (1 - ((L : ℝ) * (L + 2) + 1) / ((n : ℝ) * (n + 1))))
  let off : ℕ → ℝ := fun n => ((n : ℝ) * (n + 2) - (L : ℝ) * (L + 2)) * α (n + 1)
  (-((n : ℝ) * (n + 1)) * (b - Real.cos θ) * SphereLib.Slepian.spinFun s m n θ +
      Real.sin θ * deriv (fun t => SphereLib.Slepian.spinFun s m n t) θ -
      (L : ℝ) * (L + 2) * Real.cos θ * SphereLib.Slepian.spinFun s m n θ =
    (if n = 0 then 0 else off (n - 1) * SphereLib.Slepian.spinFun s m (n - 1) θ) + diag n * SphereLib.Slepian.spinFun s m n θ +
      off n * SphereLib.Slepian.spinFun s m (n + 1) θ) := by
  intro s L m b n θ hstart hle hθ hπ
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact zero_core s L m b n θ hstart hle hθ hπ h0
  · exact n_core s L m b n θ hstart hle hθ hπ hn


end SphereLib.Internal.Spin.SpinEigenfunctionRecurrence.SpinEigenfunctionRecurrenceFormula
