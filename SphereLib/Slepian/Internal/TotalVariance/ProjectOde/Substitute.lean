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
import SphereLib.Slepian.Internal.TotalVariance.Defs
import SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! Internal: machine-found (2026-11-30 to 2026-12-01) and checked by Lean; kept as found.  Use the public statements in `SphereLib.Slepian.PlungeLaw`, `SphereLib.Slepian.CapPlungeLawAnalytic`, `SphereLib.Analysis.MomentsToCount` and `SphereLib.Wigner.SmallDLegendre`. -/
open SphereLib.Slepian.Internal.TotalVariance.Defs
open SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs

/-! The proof of `TotalVariance.ProjectOde.Substitute`. -/

namespace SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Substitute

theorem main :
    SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Defs.poRhoPow →
      ∀ (l m : ℕ) (c : ℝ → ℝ) (q : Polynomial ℝ),
        (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          c y = SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ^ m * q.eval y) →
        (∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          (1 - y^2) * deriv (deriv c) y - 2 * y * deriv c y -
            (m : ℝ) ^ 2 * c y / (1 - y^2) =
              -SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * c y) →
        ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m q +
            Polynomial.C (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m) * q).eval y = 0 := by
  intro hpow l m c q hrep hode y hy
  let g : ℝ → ℝ := fun z => SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho z ^ m
  let a : ℝ → ℝ := fun z =>
    -(m : ℝ) * (z * g z / (1 - z ^ 2))
  let b : ℝ → ℝ := fun z =>
    -(m : ℝ) *
      (((g z + z * a z) * (1 - z ^ 2) - (z * g z) * (-2 * z)) /
        (1 - z ^ 2) ^ 2)
  have hy' : -1 < y ∧ y < 1 := Set.mem_Ioo.mp hy
  have hdpos : 0 < 1 - y ^ 2 := by nlinarith
  have hdne : 1 - y ^ 2 ≠ 0 := ne_of_gt hdpos
  have hrhone : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho y ≠ 0 := by
    dsimp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Rho]
    exact Real.sqrt_ne_zero'.mpr hdpos
  have hg_ne : g y ≠ 0 := by
    dsimp [g]
    exact pow_ne_zero m hrhone
  have hgp (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
      HasDerivAt g (a z) z := by
    have h := hpow m z hz
    convert h using 1 <;> dsimp [g, a] <;> ring
  have hgp_eq (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
      deriv g z = a z := (hgp z hz).deriv
  have hden : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2) using 1
    · ext z
      simp
    · simp
  have hga : HasDerivAt (fun z : ℝ => z * g z) (g y + y * a y) y := by
    convert (hasDerivAt_id y).mul (hgp y hy) using 1
    · ext z
      rfl
    · simp
  have hrat := hga.div hden hdne
  have hscale := hrat.const_mul (-(m : ℝ))
  have ha : HasDerivAt (fun z : ℝ => a z) (b y) y := by
    convert hscale using 1 <;> dsimp [a, b] <;> field_simp [hdne] <;> ring
  have hnearGP : deriv g =ᶠ[nhds y] fun z => a z := by
    filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with z hz
    exact hgp_eq z hz
  have hpp : HasDerivAt (deriv g) (b y) y :=
    ha.congr_of_eventuallyEq hnearGP
  have hc1 (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
      deriv c z = a z * q.eval z + g z * q.derivative.eval z := by
    have hz' : -1 < z ∧ z < 1 := Set.mem_Ioo.mp hz
    have hnear : c =ᶠ[nhds z] fun w => g w * q.eval w := by
      filter_upwards [Ioo_mem_nhds hz'.1 hz'.2] with w hw
      simpa [g] using hrep w hw
    have hprod := (hgp z hz).mul (q.hasDerivAt z)
    have hprod' := hprod.congr_of_eventuallyEq hnear
    simpa [g, a, mul_assoc] using hprod'.deriv
  have hc2 :
      deriv (deriv c) y =
        b y * q.eval y + 2 * a y * q.derivative.eval y +
          g y * q.derivative.derivative.eval y := by
    have hnear : deriv c =ᶠ[nhds y]
        fun z => a z * q.eval z + g z * q.derivative.eval z := by
      filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with z hz
      exact hc1 z hz
    have hleft := ha.mul (q.hasDerivAt y)
    have hright := (hgp y hy).mul (q.derivative.hasDerivAt y)
    have hsum := hleft.add hright
    have heq := hsum.congr_of_eventuallyEq hnear
    calc
      deriv (deriv c) y =
          (b y * q.eval y + a y * q.derivative.eval y) +
            (a y * q.derivative.eval y + g y * q.derivative.derivative.eval y) := heq.deriv
      _ = b y * q.eval y + 2 * a y * q.derivative.eval y +
            g y * q.derivative.derivative.eval y := by ring
  have hbase :
      (1 - y ^ 2) * deriv (deriv c) y - 2 * y * deriv c y -
        (m : ℝ) ^ 2 * c y / (1 - y ^ 2) +
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * c y = 0 := by
    rw [hode y hy]
    ring
  rw [hc2, hc1 y hy, hrep y hy] at hbase
  have hcalc :
      (1 - y ^ 2) *
          (b y * q.eval y + 2 * a y * q.derivative.eval y +
            g y * q.derivative.derivative.eval y) -
        2 * y * (a y * q.eval y + g y * q.derivative.eval y) -
        (m : ℝ) ^ 2 * (g y * q.eval y) / (1 - y ^ 2) +
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 * (g y * q.eval y) =
      g y * ((1 - y ^ 2) * q.derivative.derivative.eval y -
        2 * ((m : ℝ) + 1) * y * q.derivative.eval y +
        (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 -
          (m : ℝ) * ((m : ℝ) + 1)) * q.eval y) := by
    dsimp [a, b]
    field_simp [hdne]
    ring
  rw [hcalc] at hbase
  have heig : SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l 0 -
      (m : ℝ) * ((m : ℝ) + 1) =
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m := by
    simp [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig]
  rw [heig] at hbase
  have hbracket :
      (1 - y ^ 2) * q.derivative.derivative.eval y -
        2 * ((m : ℝ) + 1) * y * q.derivative.eval y +
        SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m * q.eval y = 0 := by
    exact (mul_eq_zero.mp hbase).resolve_left hg_ne
  have heval :
      (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op m q +
          Polynomial.C (SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m) * q).eval y =
        (1 - y ^ 2) * q.derivative.derivative.eval y -
          2 * ((m : ℝ) + 1) * y * q.derivative.eval y +
          SphereLib.Slepian.Internal.TotalVariance.Defs.t2Eig l m * q.eval y := by
    simp only [SphereLib.Slepian.Internal.TotalVariance.Defs.t2Op, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one]
    ring
  rw [heval]
  exact hbracket


end SphereLib.Slepian.Internal.TotalVariance.ProjectOde.Substitute
