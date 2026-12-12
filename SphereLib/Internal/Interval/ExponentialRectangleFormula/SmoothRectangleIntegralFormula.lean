import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.BulkCountInputs

/-! leaf ECRECT_whole of blueprint ECRECT -/

namespace SphereLib.Internal.Interval.ExponentialRectangleFormula.SmoothRectangleIntegralFormula


theorem ecBand (σ u : ℝ) (hσ : σ = 1 ∨ σ = -1) (hu : u ∈ Set.Ioo (-1) 1) : σ * u ∈ Set.Ioo (-1) 1 := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  have h1 : |σ * u| = |u| := by rw [abs_mul, hs, one_mul]
  have h2 : |σ * u| < 1 := by rw [h1]; exact abs_lt.2 (Set.mem_Ioo.1 hu)
  exact Set.mem_Ioo.2 (abs_lt.1 h2)

theorem ecSigSq (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with h | h <;> rw [h] <;> ring

theorem ecDiffG (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) (u : ℝ)
    (hu : u ∈ Set.Ioo (-1) 1) : DifferentiableAt ℝ g u := by
  have h : DifferentiableOn ℝ g (Set.Ioo (-1) 1) :=
    ContDiffOn.differentiableOn hg (by norm_num)
  exact DifferentiableOn.differentiableAt h (isOpen_Ioo.mem_nhds hu)

theorem ecDiffDG (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) (u : ℝ)
    (hu : u ∈ Set.Ioo (-1) 1) : DifferentiableAt ℝ (deriv g) u := by
  have h1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (-1) 1) :=
    ContDiffOn.deriv_of_isOpen hg isOpen_Ioo (by norm_num)
  have h2 : DifferentiableOn ℝ (deriv g) (Set.Ioo (-1) 1) :=
    ContDiffOn.differentiableOn h1 (by norm_num)
  exact DifferentiableOn.differentiableAt h2 (isOpen_Ioo.mem_nhds hu)

theorem ecContD1 (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) :
    ContinuousOn (deriv g) (Set.Ioo (-1) 1) :=
  ContDiffOn.continuousOn_deriv_of_isOpen hg isOpen_Ioo (by norm_num)

theorem ecContD2 (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) :
    ContinuousOn (deriv (deriv g)) (Set.Ioo (-1) 1) :=
  ContDiffOn.continuousOn_deriv_of_isOpen
    (ContDiffOn.deriv_of_isOpen hg isOpen_Ioo (by norm_num)) isOpen_Ioo le_rfl

theorem ecHasDerivAffR (σ y z : ℝ) : HasDerivAt (fun s : ℝ => σ * (s - y)) σ z := by
  have h := (hasDerivAt_id' z).sub_const y
  have h2 : HasDerivAt (fun s : ℝ => σ * (s - y)) (σ * 1) z := h.const_mul σ
  simpa only [mul_one] using h2

theorem ecHasDerivAffAdd (σ y z : ℝ) : HasDerivAt (fun s : ℝ => σ * (s + y)) σ z := by
  have h := (hasDerivAt_id' z).add_const y
  have h2 : HasDerivAt (fun s : ℝ => σ * (s + y)) (σ * 1) z := h.const_mul σ
  simpa only [mul_one] using h2

theorem ecHasDerivAffL (σ s t : ℝ) : HasDerivAt (fun u : ℝ => σ * (s - u)) (-σ) t := by
  have h := HasDerivAt.const_sub s (hasDerivAt_id' t)
  have h2 : HasDerivAt (fun u : ℝ => σ * (s - u)) (σ * -1) t := h.const_mul σ
  simpa only [mul_neg_one] using h2

theorem ecHasDerivGSub (g : ℝ → ℝ) (σ y z : ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1))
    (hz : σ * (z - y) ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun s : ℝ => g (σ * (s - y))) (σ * deriv g (σ * (z - y))) z := by
  have hdg : DifferentiableAt ℝ g (σ * (z - y)) := ecDiffG g hg _ hz
  have h3 : HasDerivAt (fun s : ℝ => g (σ * (s - y))) (deriv g (σ * (z - y)) * σ) z :=
    (hdg.hasDerivAt).comp z (ecHasDerivAffR σ y z)
  rw [mul_comm (deriv g (σ * (z - y))) σ] at h3
  exact h3

theorem ecHasDerivGAdd (g : ℝ → ℝ) (σ y z : ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1))
    (hz : σ * (z + y) ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun s : ℝ => g (σ * (s + y))) (σ * deriv g (σ * (z + y))) z := by
  have hdg : DifferentiableAt ℝ g (σ * (z + y)) := ecDiffG g hg _ hz
  have h3 : HasDerivAt (fun s : ℝ => g (σ * (s + y))) (deriv g (σ * (z + y)) * σ) z :=
    (hdg.hasDerivAt).comp z (ecHasDerivAffAdd σ y z)
  rw [mul_comm (deriv g (σ * (z + y))) σ] at h3
  exact h3

theorem ecHasDerivDG (g : ℝ → ℝ) (σ s t : ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1))
    (hσ : σ = 1 ∨ σ = -1) (hz : σ * (s - t) ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun u : ℝ => σ * deriv g (σ * (s - u)))
      (-(deriv (deriv g)) (σ * (s - t))) t := by
  have hdg : DifferentiableAt ℝ (deriv g) (σ * (s - t)) := ecDiffDG g hg _ hz
  have hinner : HasDerivAt (fun u : ℝ => σ * (s - u)) (-σ) t := ecHasDerivAffL σ s t
  have h3c : HasDerivAt (deriv g ∘ fun u : ℝ => σ * (s - u))
      (deriv (deriv g) (σ * (s - t)) * (-σ)) t := (hdg.hasDerivAt).comp t hinner
  have h3 : HasDerivAt (fun u : ℝ => deriv g (σ * (s - u)))
      (deriv (deriv g) (σ * (s - t)) * (-σ)) t := h3c
  have h4 : HasDerivAt (fun u : ℝ => σ * deriv g (σ * (s - u)))
      (σ * (deriv (deriv g) (σ * (s - t)) * (-σ))) t := h3.const_mul σ
  have hval : σ * (deriv (deriv g) (σ * (s - t)) * (-σ)) = -(deriv (deriv g)) (σ * (s - t)) := by
    rw [mul_neg, mul_neg, mul_left_comm, ecSigSq σ hσ, mul_one]
  simpa only [hval] using h4

theorem ecInner (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) (σ W s y : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (_hW : 0 < W) (hWs : W < 1 / 2)
    (hs : s ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t))
      = σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W)) := by
  have hmem : ∀ t ∈ Set.uIcc (-W) y, σ * (s - t) ∈ Set.Ioo (-1) 1 := by
    intro t ht
    have hle : -W ≤ y := hy.1
    rw [Set.uIcc_of_le hle] at ht
    have ht' : t ∈ Set.Icc (-W) W := Set.mem_Icc.2 ⟨ht.1, le_trans ht.2 hy.2⟩
    have a1 : -W ≤ s := hs.1
    have a2 : s ≤ W := hs.2
    have b1 : -W ≤ t := ht'.1
    have b2 : t ≤ W := ht'.2
    have h1 : s - t < 1 := by linarith
    have h2 : -1 < s - t := by linarith
    exact ecBand σ (s - t) hσ (Set.mem_Ioo.2 ⟨h2, h1⟩)
  have hderiv : ∀ t ∈ Set.uIcc (-W) y,
      HasDerivAt (fun u : ℝ => σ * deriv g (σ * (s - u)))
        (-(deriv (deriv g)) (σ * (s - t))) t :=
    fun t ht => ecHasDerivDG g σ s t hg hσ (hmem t ht)
  have ha : ContinuousOn (fun t : ℝ => σ * (s - t)) (Set.uIcc (-W) y) :=
    (by fun_prop : Continuous fun t : ℝ => σ * (s - t)).continuousOn
  have hpos : ContinuousOn (fun t : ℝ => deriv (deriv g) (σ * (s - t))) (Set.uIcc (-W) y) :=
    (ecContD2 g hg).comp ha (fun t ht => hmem t ht)
  have hint : IntervalIntegrable (fun t : ℝ => -(deriv (deriv g)) (σ * (s - t)))
      MeasureTheory.volume (-W) y :=
    (hpos.intervalIntegrable).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have key : s - -W = s + W := by ring
  simpa only [key] using hftc

theorem ecOuter (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1)) (σ W x y : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hW : 0 < W) (hWs : W < 1 / 2)
    (hx : x ∈ Set.Icc (-W) W) (hy : y ∈ Set.Icc (-W) W) :
    ∫ s in (-W)..x, (σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W)))
      = g (σ * (x - y)) - g (σ * (x + W)) - g (σ * (-W - y)) + g 0 := by
  have hmem : ∀ s ∈ Set.uIcc (-W) x, σ * (s - y) ∈ Set.Ioo (-1) 1 ∧
      σ * (s + W) ∈ Set.Ioo (-1) 1 := by
    intro s hs
    have hle : -W ≤ x := hx.1
    rw [Set.uIcc_of_le hle] at hs
    have hs' : s ∈ Set.Icc (-W) W := Set.mem_Icc.2 ⟨hs.1, le_trans hs.2 hx.2⟩
    have a1 : -W ≤ s := hs'.1
    have a2 : s ≤ W := hs'.2
    have b1 : -W ≤ y := hy.1
    have b2 : y ≤ W := hy.2
    have h1 : s - y < 1 := by linarith
    have h2 : -1 < s - y := by linarith
    have h3 : s + W < 1 := by linarith
    have h4 : -1 < s + W := by linarith
    exact ⟨ecBand σ (s - y) hσ (Set.mem_Ioo.2 ⟨h2, h1⟩),
      ecBand σ (s + W) hσ (Set.mem_Ioo.2 ⟨h4, h3⟩)⟩
  have hderiv : ∀ s ∈ Set.uIcc (-W) x,
      HasDerivAt (fun s : ℝ => g (σ * (s - y)) - g (σ * (s + W)))
        (σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W))) s := by
    intro s hs
    exact HasDerivAt.sub (ecHasDerivGSub g σ y s hg (hmem s hs).1)
      (ecHasDerivGAdd g σ W s hg (hmem s hs).2)
  have haA : ContinuousOn (fun s : ℝ => σ * (s - y)) (Set.uIcc (-W) x) :=
    (by fun_prop : Continuous fun s : ℝ => σ * (s - y)).continuousOn
  have haB : ContinuousOn (fun s : ℝ => σ * (s + W)) (Set.uIcc (-W) x) :=
    (by fun_prop : Continuous fun s : ℝ => σ * (s + W)).continuousOn
  have hA : ContinuousOn (fun s : ℝ => σ * deriv g (σ * (s - y))) (Set.uIcc (-W) x) :=
    continuousOn_const.mul ((ecContD1 g hg).comp haA (fun s hs => (hmem s hs).1))
  have hB : ContinuousOn (fun s : ℝ => σ * deriv g (σ * (s + W))) (Set.uIcc (-W) x) :=
    continuousOn_const.mul ((ecContD1 g hg).comp haB (fun s hs => (hmem s hs).2))
  have hint : IntervalIntegrable
      (fun s : ℝ => σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W)))
      MeasureTheory.volume (-W) x :=
    (hA.intervalIntegrable).sub (hB.intervalIntegrable)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h : ∫ s in (-W)..x, (σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W)))
      = g (σ * (x - y)) - g (σ * (x + W)) - (g (σ * (-W - y)) - g 0) := by
    simpa only [neg_add_cancel, mul_zero] using hftc
  rw [h]
  ring

theorem main : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 2 g (Set.Ioo (-1) 1) → ∀ (W : ℝ), 0 < W → W < 1 / 2 → ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
  ∀ x ∈ Set.Icc (-W) W, ∀ y ∈ Set.Icc (-W) W,
    g (σ * (x - y)) = g (σ * (-W - y)) + g (σ * (x + W)) - g 0 +
      ∫ s in (-W)..x, ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t)) := by
  intro g hg W hW hWs σ hσ x hx y hy
  have hinner : ∀ s ∈ Set.uIcc (-W) x,
      ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t))
        = σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W)) := by
    intro s hs
    have hle : -W ≤ x := hx.1
    rw [Set.uIcc_of_le hle] at hs
    have hs' : s ∈ Set.Icc (-W) W := Set.mem_Icc.2 ⟨hs.1, le_trans hs.2 hx.2⟩
    exact ecInner g hg σ W s y hσ hW hWs hs' hy
  have hdouble : ∫ s in (-W)..x, ∫ t in (-W)..y, -(deriv (deriv g)) (σ * (s - t))
      = ∫ s in (-W)..x, (σ * deriv g (σ * (s - y)) - σ * deriv g (σ * (s + W))) :=
    intervalIntegral.integral_congr (fun s hs => hinner s hs)
  have houter := ecOuter g hg σ W x y hσ hW hWs hx hy
  rw [hdouble, houter]
  ring


end SphereLib.Internal.Interval.ExponentialRectangleFormula.SmoothRectangleIntegralFormula
