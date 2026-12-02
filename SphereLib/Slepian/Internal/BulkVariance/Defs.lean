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

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/

/-! Definitions used by the proof of `BulkVariance`. -/

namespace SphereLib.Slepian.Internal.BulkVariance.Defs

noncomputable def t3k (l : ℕ) : ℝ := (l : ℝ) + 1 / 2

noncomputable def t3u (l m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (Real.sin t) * SphereLib.Slepian.assocLegendreN l m (Real.cos t)

noncomputable def t3q (l m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - ((m : ℝ) / (t3k l * Real.sin t)) ^ 2)

noncomputable def t3phase (l m : ℕ) (t : ℝ) : ℝ :=
  ((l : ℝ) - m) * Real.pi / 2 + t3k l * ∫ z in Real.pi / 2..t, t3q l m z

noncomputable def t3v (l m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) / Real.sqrt (t3q l m t) * Real.cos (t3phase l m t)

noncomputable def t3a (l m : ℕ) : ℝ :=
  Real.sqrt ((((l : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) / ((2 * l + 1) * (2 * l + 3)))

def t3bulk (Θ δ : ℝ) (L m : ℕ) : Prop := (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L

noncomputable def t3J (Θ d : ℝ) : Set ℝ := Set.Icc (Θ - d) (Real.pi / 2 + d)

def t3good (Θ δ d : ℝ) : Prop :=
  0 < d ∧ 0 < Θ - d ∧ Real.pi / 2 + d < Real.pi ∧
    ∀ t ∈ t3J Θ d, (1 - δ / 2) * Real.sin Θ ≤ Real.sin t

noncomputable def t3K (L m : ℕ) (t s : ℝ) : ℝ :=
  ∑ i : Fin (L + 1 - m), t3u (m + i.val) m t * t3u (m + i.val) m s

noncomputable def t3mass (K : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  ∫ t in a..b, ∫ s in c..d, K t s ^ 2

noncomputable def t3model (k : ℝ) (q : ℝ → ℝ) (t s : ℝ) : ℝ :=
  let z := ∫ w in t..s, q w
  Real.sqrt (q t * q s) * (k / Real.pi) * Real.sinc (k * z)

noncomputable def t3sinc (k : ℝ) (t s : ℝ) : ℝ :=
  (k / Real.pi) * Real.sinc (k * (t + s))

noncomputable def t3c : ℝ := 1 / (2 * Real.pi ^ 2)

noncomputable def t3binom (n : ℕ) : ℝ := (Nat.choose (2 * n) n : ℝ) / 4 ^ n

def t3ode (u : ℝ → ℝ) (k : ℝ) (q r : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ContDiffAt ℝ 2 u t ∧ deriv (deriv u) t + (k ^ 2 * q t ^ 2 + r t) * u t = 0

def t3reg (q r : ℝ → ℝ) (J : Set ℝ) (B : ℝ) : Prop :=
  ∀ t ∈ J, ContDiffAt ℝ 2 q t ∧ 1 / B ≤ q t ∧ q t ≤ B ∧
    |deriv q t| ≤ B ∧ |deriv (deriv q) t| ≤ B ∧ |r t| ≤ B

noncomputable def t3r (t : ℝ) : ℝ := 1 / (4 * Real.sin t ^ 2)

def t3init (Θ δ : ℝ) (B : ℝ) : Prop :=
  ∀ L m l : ℕ, t3bulk Θ δ L m → (l = L ∨ l = L + 1) →
    |t3u l m (Real.pi / 2) - t3v l m (Real.pi / 2)| +
      |deriv (t3u l m) (Real.pi / 2) - deriv (t3v l m) (Real.pi / 2)| / t3k l ≤ B / t3k l

def t3wkb (Θ δ d B : ℝ) : Prop :=
  ∀ L m l : ℕ, t3bulk Θ δ L m → (l = L ∨ l = L + 1) → ∀ t ∈ t3J Θ d,
    |t3u l m t - t3v l m t| ≤ B / t3k l ∧ |t3u l m t| ≤ B ∧ |deriv (t3u l m) t| ≤ B * t3k l

def t3shell (Θ δ d B : ℝ) : Prop :=
  ∀ L m : ℕ, t3bulk Θ δ L m → ∀ t ∈ Set.Icc (Θ - d) Θ, ∀ s ∈ Set.Icc Θ (Θ + d),
    1 / t3k L ≤ s - t → |t3K L m t s - t3model (t3k L) (t3q L m) t s| ≤ B

def t3core (Θ δ d B : ℝ) : Prop :=
  ∀ L m : ℕ, t3bulk Θ δ L m → ∀ t ∈ Set.Icc (Θ - d) Θ, ∀ s ∈ Set.Icc Θ (Θ + d),
    |t3K L m t s| ≤ B * t3k L

noncomputable def t3gap (L m : ℕ) (t : ℝ) : ℝ :=
  Real.arccos (Real.cos t / Real.sqrt (1 - ((m : ℝ) / t3k L) ^ 2))

def t3ortho : Prop :=
  ∀ l j m : ℕ, m ≤ l → m ≤ j →
    (∫ t in (0 : ℝ)..Real.pi, t3u l m t * t3u j m t) = if l = j then 1 else 0

def t3rec : Prop :=
  ∀ l m : ℕ, m ≤ l → ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
    Real.cos t * t3u l m t = t3a l m * t3u (l + 1) m t +
      (if m < l then t3a (l - 1) m * t3u (l - 1) m t else 0)

def t3cd : Prop :=
  ∀ L m : ℕ, m ≤ L → ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
    (Real.cos t - Real.cos s) * t3K L m t s = t3a L m *
      (t3u (L + 1) m t * t3u L m s - t3u L m t * t3u (L + 1) m s)

def t3eqData : Prop :=
  ∀ l m : ℕ, m ≤ l →
    if Even (l - m) then
      t3u l m (Real.pi / 2) = (-1 : ℝ) ^ ((l - m) / 2) *
        Real.sqrt (t3k l * t3binom ((l + m) / 2) * t3binom ((l - m) / 2)) ∧
      deriv (t3u l m) (Real.pi / 2) = 0
    else
      t3u l m (Real.pi / 2) = 0 ∧
      deriv (t3u l m) (Real.pi / 2) =
        -Real.sqrt (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) - 1)) * ((l : ℝ) ^ 2 - (m : ℝ) ^ 2)) *
          t3u (l - 1) m (Real.pi / 2)

def t3regBulk (Θ δ d B : ℝ) : Prop :=
  ∀ L m l : ℕ, t3bulk Θ δ L m → (l = L ∨ l = L + 1) →
    t3reg (t3q l m) t3r (t3J Θ d) B

def t3angularODE : Prop :=
  ∀ l m : ℕ, m ≤ l → t3ode (t3u l m) (t3k l) (t3q l m) t3r
    {t | 0 < t ∧ t < Real.pi ∧ (m : ℝ) < t3k l * Real.sin t}

def t3gapBulk (Θ δ d B : ℝ) : Prop :=
  ∀ L m : ℕ, t3bulk Θ δ L m →
    |t3a L m - Real.sqrt (1 - ((m : ℝ) / t3k L) ^ 2) / 2| ≤ B / t3k L ∧
    ∀ t ∈ t3J Θ d,
      |t3q (L + 1) m t - t3q L m t| ≤ B / t3k L ∧
      |t3phase (L + 1) m t - t3phase L m t - t3gap L m t| ≤ B / t3k L

def t3Kcont : Prop := ∀ L m : ℕ, Continuous (Function.uncurry (t3K L m))

def t3residual (Θ δ d B : ℝ) : Prop :=
  ∀ L m l : ℕ, t3bulk Θ δ L m → (l = L ∨ l = L + 1) → ∀ t ∈ t3J Θ d,
    ContDiffAt ℝ 2 (t3v l m) t ∧ |t3v l m t| ≤ B ∧ |deriv (t3v l m) t| ≤ B * t3k l ∧
    |deriv (deriv (t3v l m)) t + ((t3k l) ^ 2 * (t3q l m t) ^ 2 + t3r t) * t3v l m t| ≤ B

noncomputable def t3P (l m : ℕ) : Polynomial ℝ := Polynomial.derivative^[m] (SphereLib.Slepian.legendrePoly l)

def t3polyODE (l m : ℕ) : Prop :=
  (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative (t3P l m)) -
      Polynomial.C (2 * ((m : ℝ) + 1)) * Polynomial.X * Polynomial.derivative (t3P l m) +
      Polynomial.C (((l : ℝ) - m) * ((l : ℝ) + m + 1)) * t3P l m = 0

def t3binomRate : Prop :=
  ∀ n : ℕ, 1 ≤ n → |Real.sqrt (Real.pi * (n : ℝ)) * t3binom n - 1| ≤ 1 / (8 * (n : ℝ))

def t3squareFormula : Prop :=
  ∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → 0 ≤ a →
    (∫ t in (0 : ℝ)..a, ∫ s in (0 : ℝ)..a, f (t + s)) =
      (∫ r in (0 : ℝ)..a, r * f r) + ∫ r in a..(2 * a), (2 * a - r) * f r


end SphereLib.Slepian.Internal.BulkVariance.Defs
