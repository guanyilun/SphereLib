import Mathlib
import SphereLib.Internal.Foundations.LibraryPrelude
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound
import SphereLib.Internal.CapMoments.RegionTraceFormula
import SphereLib.Internal.CapMoments.RotatedCapMomentInvariance
import SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral
open Matrix

/-! leaf ROTINV_whole of blueprint ROTINV -/

namespace SphereLib.Internal.Region.RegionRotationInvariance


/-! # Rotation invariance of the cyclic trace of two masks

For a band limit `L`, degree weight `f`, and sphere regions `E₁, E₂`, the trace of the `n`-th power
of `F · R(pre(rot E₁)) · F · R(pre(rot E₂))` does not depend on the rotation `U` (`F` the diagonal
degree multiplier, `R Ω L` the Gram matrix of the harmonics over the chart region `Ω`).

The argument: expand `tr(M ^ n)` into cyclic walks on the harmonic index (`walk_two`, via
`KernelForm.kform_trace_cyclic`) and turn walk entries into chart integrals (`prod_entry_int`, via
`TRACEFORM_whole.tf_entry_integral`).  The addition theorem `MULTHS_whole.wadd` evaluates the
harmonic sums of a walk as products of the weighted Legendre kernel `KZ` (`walk_kernel`), so the
trace becomes the double chart integral of the product kernel `CPROD`.  That chart integral equals
the spherical double integral `CYCI` of masks and inner-product kernels against the pushforward
measure `rcMuPi` (`cprod_split`, `push1`, `ich_eq`), which is rotation invariant (`trans_cyc`,
`ROTCAP_whole.rc_mu_pi_map`).  Real integrals may be cast into `ℂ` inside (`cast_ich`).  The case
`n = 0` is trivial.  Short aliases below stand for the SphereLib staging API; its lemmas are
restated in the alias vocabulary before being rewritten with.
-/
abbrev HI := SphereLib.Slepian.HarmonicIndex
noncomputable abbrev cv := SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound.cvec
noncomputable abbrev tfY := SphereLib.Internal.CapMoments.RegionTraceFormula.tfY
noncomputable abbrev tfChi := SphereLib.Internal.CapMoments.RegionTraceFormula.tfChi
noncomputable abbrev tfA := SphereLib.Internal.CapMoments.RegionTraceFormula.tfA
noncomputable abbrev tfG := SphereLib.Internal.CapMoments.RegionTraceFormula.tfG
noncomputable abbrev tfBox := SphereLib.Internal.CapMoments.RegionTraceFormula.tfBox
noncomputable abbrev tfBoxPi := SphereLib.Internal.CapMoments.RegionTraceFormula.tfBoxPi
noncomputable abbrev tfCd := SphereLib.Internal.CapMoments.RegionTraceFormula.tfCd
abbrev RcV := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.RcV
noncomputable abbrev rcPoint := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint
noncomputable abbrev rcBasePi := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcBasePi
noncomputable abbrev rcAngPi := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcAngPi
noncomputable abbrev rcMuPi := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMuPi

/-! ### The weighted Legendre kernel -/

/-- The weighted addition-theorem kernel `KZ L f t = ∑_{l ≤ L} (2l + 1)/(4π) · f l · P̄ₗ(t)`. -/
noncomputable def KZ (L : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) / (4 * Real.pi) * f l *
    (SphereLib.Slepian.legendrePoly l).eval t

/-- The product kernel over a cycle: box indicators, region masks, sines, and two `KZ` factors
per index. -/
noncomputable def CPROD (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, tfBox.indicator (fun _ => (1:ℝ)) (x i) * tfChi A (x i).1 (x i).2 * Real.sin (x i).1 *
    tfBox.indicator (fun _ => (1:ℝ)) (y i) * tfChi B (y i).1 (y i).2 * Real.sin (y i).1 *
    KZ L f (tfCd (x i) (y ((finRotate n).symm i))) * KZ L f (tfCd (y i) (x i))

/-! Library lemmas, restated in the alias vocabulary above. -/
lemma tfA_split (L : ℕ) (Ω : Set (ℝ × ℝ)) (a b : HI L) (θ φ : ℝ) : tfA L Ω a b θ φ
      = ((tfChi Ω θ φ * Real.sin θ : ℝ) : ℂ) * (tfY L a θ φ * star (tfY L b θ φ)) :=
  SphereLib.Internal.CapMoments.RegionTraceFormula.tfA_split L Ω a b θ φ
lemma tfCd_eq (θ φ θ' φ' : ℝ) : tfCd (θ, φ) (θ', φ') = Real.cos θ * Real.cos θ' + Real.sin θ *
  Real.sin θ' * Real.cos (φ - φ') :=
  SphereLib.Internal.CapMoments.RegionTraceFormula.tfCd_eq θ φ θ' φ'
lemma tf_entry_integral (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) (a b : HI L) :
    tfG L Ω a b = ∫ p : ℝ × ℝ, tfBox.indicator (fun q : ℝ × ℝ => tfA L Ω a b q.1 q.2) p :=
  SphereLib.Internal.CapMoments.RegionTraceFormula.tf_entry_integral L Ω hΩ a b
lemma tf_indicator_integrable (L : ℕ) (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω) (a b : HI L) :
    MeasureTheory.Integrable (tfBox.indicator (fun p : ℝ × ℝ => tfA L Ω a b p.1 p.2))
      MeasureTheory.volume :=
  SphereLib.Internal.CapMoments.RegionTraceFormula.tf_indicator_integrable L Ω hΩ a b
lemma tfBoxPi_measurable (k : ℕ) : MeasurableSet (tfBoxPi k) :=
  SphereLib.Internal.CapMoments.RegionTraceFormula.tfBoxPi_measurable k
lemma rc_inner (p q : ℝ × ℝ) : inner ℝ (rcPoint p) (rcPoint q) = tfCd p q :=
  (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_inner p q).trans rfl
lemma rc_base_pi_eq (n : ℕ) : MeasureTheory.volume.restrict (tfBoxPi n) = rcBasePi n :=
  (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_base_pi_eq n).symm
lemma rc_ang_pi_int (n : ℕ) (F : (Fin n → ℝ × ℝ) → ℝ) : (∫ p : Fin n → ℝ × ℝ, F p ∂(rcAngPi n))
      = ∫ p : Fin n → ℝ × ℝ, (∏ i : Fin n, Real.sin (p i).1) * F p ∂(rcBasePi n) :=
  SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_ang_pi_int n F

lemma rc_point_pi_map (n : ℕ) : (rcAngPi n).map (fun p i => rcPoint (p i)) = rcMuPi n :=
  SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_point_pi_map n

/-! ### The addition theorem at chart points -/

/-- The weighted harmonic sum at two chart points is `KZ` at their chordal product. -/
lemma ker_w (L : ℕ) (f : ℕ → ℝ) (θ φ θ' φ' : ℝ) (h1 : 0 ≤ θ) (h2 : θ ≤ Real.pi) (h3 : 0 ≤ θ') (h4 :
  θ' ≤ Real.pi) :
    (∑ a : HI L, cv L f a * (tfY L a θ φ * star (tfY L a θ' φ'))) = (((KZ L f (tfCd (θ, φ) (θ',
      φ'))) : ℝ) : ℂ) := by
  rw [tfCd_eq]
  exact SphereLib.Internal.Crossing.ProductHilbertSchmidtBound.HilbertSchmidtCycleTraceBound.wadd L f θ φ θ' φ' h1 h2 h3 h4

/-- Points of the chart box lie in `[0, π] × [0, 2π]`, the range the addition theorem needs. -/
lemma mem_box {p : ℝ × ℝ} (hp : p ∈ tfBox) : 0 ≤ p.1 ∧ p.1 ≤ Real.pi ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 *
  Real.pi := by
  have hp' : p ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := hp
  rcases Set.mem_prod.mp hp' with ⟨ha, hb⟩
  exact ⟨(Set.mem_Ioo.mp ha).1.le, (Set.mem_Ioo.mp ha).2.le, (Set.mem_Ioo.mp hb).1.le,
    (Set.mem_Ioo.mp hb).2.le⟩

/-! ### Cyclic walks and their pointwise factorisation -/

/-- Entry of the four-factor walk matrix as a one-index sum. -/
lemma entry_eq (L : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (a b : HI L) :
    (Matrix.diagonal (cv L f) * tfG L A * Matrix.diagonal (cv L f) * tfG L B) a b
      = ∑ c : HI L, cv L f a * tfG L A a c * cv L f c * tfG L B c b := by
  have h : (Matrix.diagonal (cv L f) * tfG L A * Matrix.diagonal (cv L f) * tfG L B)
      = (Matrix.diagonal (cv L f) * tfG L A) * (Matrix.diagonal (cv L f) * tfG L B) :=
    mul_assoc _ _ _
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  ring

/-- The trace of the `n`-th power is a sum over cyclic walks on the harmonic index. -/
lemma walk_two (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (hn : 1 ≤ n) :
    ((Matrix.diagonal (cv L f) * tfG L A * Matrix.diagonal (cv L f) * tfG L B) ^ n).trace = ∑ u :
      Fin n → HI L, ∑ v : Fin n → HI L,
          ∏ i : Fin n, cv L f (u i) * tfG L A (u i) (v i) * cv L f (v i) * tfG L B (v i) (u
            (finRotate n i)) := by
  rw [SphereLib.Slepian.Internal.KernelForm.Proof.kform_trace_cyclic _ n hn]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.prod_congr rfl (fun i _ => entry_eq L f A B (u i) (u (finRotate n i)))]
  exact Fintype.prod_sum (fun (i : Fin n) (c : HI L) =>
      cv L f (u i) * tfG L A (u i) c * cv L f c * tfG L B c (u (finRotate n i)))
lemma prod3_split {ι : Type} [Fintype ι] {R : Type} [CommSemiring R] (a b c : ι → R) :
    (∏ i, a i * b i * c i) = (∏ i, a i) * (∏ i, b i) * (∏ i, c i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

lemma prod4_split {ι : Type} [Fintype ι] {R : Type} [CommSemiring R] (a b c d : ι → R) :
    (∏ i, a i * b i * c i * d i) = (∏ i, a i) * (∏ i, b i) * (∏ i, c i) * (∏ i, d i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- The `u` half of a walk: edge weights with the two harmonics seen at `x i` and `y i`. -/
noncomputable def cycleU (L n : ℕ) (f : ℕ → ℝ) (x y : Fin n → ℝ × ℝ) (u : Fin n → HI L) : ℂ :=
  ∏ i : Fin n, cv L f (u i) * (tfY L (u i) (x i).1 (x i).2 * star (tfY L (u (finRotate n i)) (y i).1
    (y i).2))

/-- The `v` half of a walk: edge weights with the two harmonics seen at `y i` and `x i`. -/
noncomputable def cycleV (L n : ℕ) (f : ℕ → ℝ) (x y : Fin n → ℝ × ℝ) (v : Fin n → HI L) : ℂ :=
  ∏ i : Fin n, cv L f (v i) * (tfY L (v i) (y i).1 (y i).2 * star (tfY L (v i) (x i).1 (x i).2))

/-- Per-`u, v` factorisation: the two entry products split into chart weights times the two
walk halves. -/
lemma pair_split (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) (u v : Fin n → HI
  L) :
    (∏ i : Fin n, cv L f (u i) * tfA L A (u i) (v i) (x i).1 (x i).2) *
      (∏ i : Fin n, cv L f (v i) * tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2)
    = (((∏ i : Fin n, tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
      (((∏ i : Fin n, tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) * cycleU L n f x y u *
        cycleV L n f x y v := by
  have hp : ∀ i : Fin n, (cv L f (u i) * tfA L A (u i) (v i) (x i).1 (x i).2) *
        (cv L f (v i) * tfA L B (v i) (u (finRotate n i)) (y i).1 (y i).2) = ((tfChi A (x i).1 (x
          i).2 * Real.sin (x i).1 : ℝ) : ℂ) *
        ((tfChi B (y i).1 (y i).2 * Real.sin (y i).1 : ℝ) : ℂ) * (cv L f (u i) * (tfY L (u i) (x
          i).1 (x i).2 *
          star (tfY L (u (finRotate n i)) (y i).1 (y i).2))) *
        (cv L f (v i) * (tfY L (v i) (y i).1 (y i).2 * star (tfY L (v i) (x i).1 (x i).2))) := by
    intro i
    rw [tfA_split, tfA_split]
    ring
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hp i)]
  rw [prod4_split (fun i : Fin n => ((tfChi A (x i).1 (x i).2 * Real.sin (x i).1 : ℝ) : ℂ))
    (fun i : Fin n => ((tfChi B (y i).1 (y i).2 * Real.sin (y i).1 : ℝ) : ℂ))
    (fun i : Fin n => cv L f (u i) * (tfY L (u i) (x i).1 (x i).2 * star (tfY L (u (finRotate n i))
      (y i).1 (y i).2)))
    (fun i : Fin n => cv L f (v i) * (tfY L (v i) (y i).1 (y i).2 * star (tfY L (v i) (x i).1 (x
      i).2)))]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod]
  rfl

/-- Reindexing the conjugate harmonic along the cycle. -/
lemma conj_reindex (L n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → HI L) : (∏ i : Fin n, star (tfY L (u
  (finRotate n i)) (y i).1 (y i).2))
      = ∏ i : Fin n, star (tfY L (u i) (y ((finRotate n).symm i)).1 (y ((finRotate n).symm
        i)).2) := by
  have h := Equiv.prod_comp (finRotate n).symm (fun j : Fin n => star (tfY L (u (finRotate n j)) (y
    j).1 (y j).2))
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The `u` walk sums collapse to a product of `KZ` factors, one per cycle edge. -/
lemma cycleU_sum (L n : ℕ) (f : ℕ → ℝ) (x y : Fin n → ℝ × ℝ) (hx : ∀ i : Fin n, x i ∈ tfBox) (hy : ∀
  i : Fin n, y i ∈ tfBox) :
    (∑ u : Fin n → HI L, cycleU L n f x y u) = (∏ i : Fin n, (((KZ L f (tfCd (x i) (y ((finRotate
      n).symm i)))) : ℝ) : ℂ)) := by
  have hshift : ∀ u : Fin n → HI L, cycleU L n f x y u = ∏ i : Fin n, cv L f (u i) * (tfY L (u i) (x
    i).1 (x i).2 *
          star (tfY L (u i) (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2)) := by
    intro u
    unfold cycleU
    rw [Finset.prod_congr rfl (fun i _ => (mul_assoc _ _ _).symm), Finset.prod_mul_distrib]
    rw [conj_reindex L n x y u, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  simp only [hshift]
  have h : (∑ u : Fin n → HI L, ∏ i : Fin n, cv L f (u i) * (tfY L (u i) (x i).1 (x i).2 *
        star (tfY L (u i) (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2)))
      = (∏ i : Fin n, ∑ c : HI L, cv L f c * (tfY L c (x i).1 (x i).2 *
        star (tfY L c (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2))) :=
    (Fintype.prod_sum (fun (i : Fin n) (c : HI L) => cv L f c * (tfY L c (x i).1 (x i).2 *
      star (tfY L c (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2)))).symm
  rw [h]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact ker_w L f (x i).1 (x i).2 (y ((finRotate n).symm i)).1 (y ((finRotate n).symm i)).2 (mem_box
    (hx i)).1 (mem_box (hx i)).2.1
    (mem_box (hy ((finRotate n).symm i))).1 (mem_box (hy ((finRotate n).symm i))).2.1

/-- The `v` walk sums collapse to a product of `KZ` factors, one per cycle edge. -/
lemma cycleV_sum (L n : ℕ) (f : ℕ → ℝ) (x y : Fin n → ℝ × ℝ) (hx : ∀ i : Fin n, x i ∈ tfBox) (hy : ∀
  i : Fin n, y i ∈ tfBox) :
    (∑ v : Fin n → HI L, cycleV L n f x y v) = (∏ i : Fin n, (((KZ L f (tfCd (y i) (x i))) : ℝ) :
      ℂ)) := by
  show (∑ v : Fin n → HI L, ∏ i : Fin n, cv L f (v i) * (tfY L (v i) (y i).1 (y i).2 * star (tfY L
    (v i) (x i).1 (x i).2))) = _
  have h : (∑ v : Fin n → HI L, ∏ i : Fin n, cv L f (v i) * (tfY L (v i) (y i).1 (y i).2 * star (tfY
    L (v i) (x i).1 (x i).2)))
      = (∏ i : Fin n, ∑ c : HI L, cv L f c * (tfY L c (y i).1 (y i).2 * star (tfY L c (x i).1 (x
        i).2))) :=
    (Fintype.prod_sum (fun (i : Fin n) (c : HI L) => cv L f c * (tfY L c (y i).1 (y i).2 * star (tfY
      L c (x i).1 (x i).2)))).symm
  rw [h]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact ker_w L f (y i).1 (y i).2 (x i).1 (x i).2 (mem_box (hy i)).1 (mem_box (hy i)).2.1 (mem_box
    (hx i)).1 (mem_box (hx i)).2.1

/-- The four cast products of `pair_split` recombine into the cast of `CPROD`. -/
lemma kernel_cast (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ)
    (hx : ∀ i : Fin n, x i ∈ tfBox) (hy : ∀ i : Fin n, y i ∈ tfBox) :
    (((∏ i : Fin n, tfChi A (x i).1 (x i).2 * Real.sin (x i).1) : ℝ) : ℂ) *
      (((∏ i : Fin n, tfChi B (y i).1 (y i).2 * Real.sin (y i).1) : ℝ) : ℂ) *
      (∏ i : Fin n, (((KZ L f (tfCd (x i) (y ((finRotate n).symm i)))) : ℝ) : ℂ)) *
      (∏ i : Fin n, (((KZ L f (tfCd (y i) (x i))) : ℝ) : ℂ)) = (((CPROD L n f A B x y : ℝ) :
        ℂ)) := by
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg Complex.ofReal ?_
  unfold CPROD
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Set.indicator_of_mem (hx i) (fun _ => (1:ℝ)), Set.indicator_of_mem (hy i) (fun _ => (1:ℝ))]
  ring

/-- The `x`-factor of the walk integrand: edge weights and `A`-entries along the cycle. -/
noncomputable def Pp (L n : ℕ) (f : ℕ → ℝ) (A : Set (ℝ × ℝ)) (u v : Fin n → HI L) : (Fin n → ℝ × ℝ)
  → ℂ :=
  fun x => ∏ i : Fin n, cv L f (u i) * (tfBox.indicator (fun q : ℝ × ℝ => tfA L A (u i) (v i) q.1
    q.2) (x i))

/-- The `y`-factor of the walk integrand: edge weights and `B`-entries along the cycle. -/
noncomputable def Qq (L n : ℕ) (f : ℕ → ℝ) (B : Set (ℝ × ℝ)) (u v : Fin n → HI L) : (Fin n → ℝ × ℝ)
  → ℂ :=
  fun y => ∏ i : Fin n, cv L f (v i) * (tfBox.indicator (fun q : ℝ × ℝ => tfA L B (v i) (u
    (finRotate n i)) q.1 q.2) (y i))

lemma pp_drop (L n : ℕ) (f : ℕ → ℝ) (A : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) (hx : ∀ i : Fin n, x i ∈
  tfBox) (u v : Fin n → HI L) :
    Pp L n f A u v x = ∏ i : Fin n, cv L f (u i) * tfA L A (u i) (v i) (x i).1 (x i).2 := by
  unfold Pp
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Set.indicator_of_mem (hx i) (fun q : ℝ × ℝ => tfA L A (u i) (v i) q.1 q.2)]

lemma qq_drop (L n : ℕ) (f : ℕ → ℝ) (B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) (hy : ∀ i : Fin n, y i ∈
  tfBox) (u v : Fin n → HI L) :
    Qq L n f B u v y = ∏ i : Fin n, cv L f (v i) * tfA L B (v i) (u (finRotate n i)) (y i).1 (y
      i).2 := by
  unfold Qq
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Set.indicator_of_mem (hy i) (fun q : ℝ × ℝ => tfA L B (v i) (u (finRotate n i)) q.1 q.2)]
lemma pp_zero (L n : ℕ) (f : ℕ → ℝ) (A : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ)
    {j : Fin n} (hj : x j ∉ tfBox) (u v : Fin n → HI L) : Pp L n f A u v x = 0 := by
  unfold Pp
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Set.indicator_of_notMem hj (fun q : ℝ × ℝ => tfA L A (u j) (v j) q.1 q.2), mul_zero]

lemma qq_zero (L n : ℕ) (f : ℕ → ℝ) (B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ)
    {j : Fin n} (hj : y j ∉ tfBox) (u v : Fin n → HI L) : Qq L n f B u v y = 0 := by
  unfold Qq
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Set.indicator_of_notMem hj (fun q : ℝ × ℝ => tfA L B (v j) (u (finRotate n j)) q.1 q.2),
    mul_zero]

/-- **Walk kernel.**  The double walk sum over the chart box is the cast of `CPROD`. -/
lemma walk_kernel (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ)
    (hx : ∀ i : Fin n, x i ∈ tfBox) (hy : ∀ i : Fin n, y i ∈ tfBox) :
    (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, Pp L n f A u v x * Qq L n f B u v y) = (((CPROD L n f A
      B x y : ℝ) : ℂ)) := by
  simp only [pp_drop L n f A x y hx, qq_drop L n f B x y hy]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => pair_split L n f A B x y u
    v))]
  conv_lhs => simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [cycleU_sum L n f x y hx hy, cycleV_sum L n f x y hx hy, kernel_cast L n f A B x y hx hy]

/-! ### From walk entries to integrals -/

/-- A product of two integrals is the double integral of the product. -/
lemma integral_prod_mul {m : ℕ} (F G : (Fin m → ℝ × ℝ) → ℂ) : (∫ x : Fin m → ℝ × ℝ, F x) * (∫ y :
  Fin m → ℝ × ℝ, G y)
      = ∫ x : Fin m → ℝ × ℝ, ∫ y : Fin m → ℝ × ℝ, F x * G y := by
  have h1 : (∫ x : Fin m → ℝ × ℝ, ∫ y : Fin m → ℝ × ℝ, F x * G y) = ∫ x : Fin m → ℝ × ℝ, F x * ∫ y :
    Fin m → ℝ × ℝ, G y := by
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall (fun x : Fin m → ℝ × ℝ => MeasureTheory.integral_const_mul (F
      x) G)
  rw [h1]
  exact (MeasureTheory.integral_mul_const (∫ y : Fin m → ℝ × ℝ, G y) F).symm

/-- Finite sums may be exchanged with integrals. -/
lemma sum_integral {X : Type} [MeasureTheory.MeasureSpace X] {ι : Type} [Fintype ι]
    (g : ι → X → ℂ) (hg : ∀ i : ι, MeasureTheory.Integrable (g i)) : (∑ i : ι, ∫ x : X, g i x) = ∫ x
      : X, ∑ i : ι, g i x :=
  (MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg i)).symm

/-- Two nested finite sums may be exchanged with an integral. -/
lemma sum2_integral {X : Type} [MeasureTheory.MeasureSpace X] {α β : Type} [Fintype α] [Fintype β]
  (g : α → β → X → ℂ)
    (hg : ∀ i : α, ∀ j : β, MeasureTheory.Integrable (g i j)) :
    (∑ i : α, ∑ j : β, ∫ x : X, g i j x) = ∫ x : X, ∑ i : α, ∑ j : β, g i j x := by
  have s1 : (∑ i : α, ∑ j : β, ∫ x : X, g i j x) = (∑ i : α, ∫ x : X, ∑ j : β, g i j x) :=
    Finset.sum_congr rfl (fun i _ => sum_integral (fun j => g i j) (fun j => hg i j))
  have s2 : (∑ i : α, ∫ x : X, ∑ j : β, g i j x) = ∫ x : X, ∑ i : α, ∑ j : β, g i j x :=
    sum_integral (fun i x => ∑ j : β, g i j x) (fun i => MeasureTheory.integrable_finsetSum
      Finset.univ (fun j _ => hg i j))
  exact s1.trans s2

/-- Products of box indicators against integrable entries are integrable; covers `Pp` and `Qq`. -/
lemma prod_integrable (L n : ℕ) (f : ℕ → ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (a b : Fin n →
  HI L) : MeasureTheory.Integrable
      (fun w : Fin n → ℝ × ℝ => ∏ i : Fin n, cv L f (a i) * (tfBox.indicator (fun q : ℝ × ℝ => tfA L
        S (a i) (b i) q.1 q.2) (w i)))
      MeasureTheory.volume :=
  MeasureTheory.Integrable.fintype_prod (fun i =>
    (tf_indicator_integrable L S hS (a i) (b i)).const_mul (cv L f (a i)))

/-- A product of entries over the cycle is the integral of the coordinatewise product. -/
lemma prod_entry (L n : ℕ) (f : ℕ → ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (a b : Fin n → HI L)
  :
    (∏ i : Fin n, cv L f (a i) * tfG L S (a i) (b i)) = ∫ w : Fin n → ℝ × ℝ, ∏ i : Fin n, cv L f (a
      i) *
          (tfBox.indicator (fun q : ℝ × ℝ => tfA L S (a i) (b i) q.1 q.2) (w i)) := by
  have h1 : ∀ i : Fin n, cv L f (a i) * tfG L S (a i) (b i) = ∫ p : ℝ × ℝ, cv L f (a i) *
          (tfBox.indicator (fun q : ℝ × ℝ => tfA L S (a i) (b i) q.1 q.2) p) := by
    intro i
    rw [tf_entry_integral L S hS (a i) (b i)]
    exact (MeasureTheory.integral_const_mul (cv L f (a i)) (tfBox.indicator (fun q : ℝ × ℝ => tfA L
      S (a i) (b i) q.1 q.2))).symm
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  exact (MeasureTheory.integral_fintype_prod_volume_eq_prod _).symm

/-- A walk entry is the double integral of `Pp x * Qq y`. -/
lemma prod_entry_int (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB :
  MeasurableSet B) (u v : Fin n → HI L) :
    (∏ i : Fin n, cv L f (u i) * tfG L A (u i) (v i) * cv L f (v i) * tfG L B (v i) (u (finRotate n
      i)))
      = ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y := by
  have hconv : ∀ i : Fin n, cv L f (u i) * tfG L A (u i) (v i) * cv L f (v i) * tfG L B (v i) (u
    (finRotate n i))
      = (cv L f (u i) * tfG L A (u i) (v i)) * (cv L f (v i) * tfG L B (v i) (u (finRotate n
        i))) := fun i => by ring
  rw [Finset.prod_congr rfl (fun i _ => hconv i), Finset.prod_mul_distrib]
  have hAint : (∏ i : Fin n, cv L f (u i) * tfG L A (u i) (v i)) = ∫ x : Fin n → ℝ × ℝ, Pp L n f A u
    v x := prod_entry L n f A hA u v
  have hBint : (∏ i : Fin n, cv L f (v i) * tfG L B (v i) (u (finRotate n i))) = ∫ y : Fin n → ℝ ×
    ℝ, Qq L n f B u v y :=
    prod_entry L n f B hB v (fun i => u (finRotate n i))
  rw [hAint, hBint]
  exact integral_prod_mul (Pp L n f A u v) (Qq L n f B u v)

/-- Outside the box both sides of the kernel identity vanish. -/
lemma pt_zero (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) {j : Fin n} (hj : x j
  ∉ tfBox ∨ y j ∉ tfBox) :
    (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, Pp L n f A u v x * Qq L n f B u v y) = 0 ∧ (((CPROD L n
      f A B x y : ℝ) : ℂ) = 0) := by
  have hP : ∀ u v : Fin n → HI L, Pp L n f A u v x * Qq L n f B u v y = 0 := by
    intro u v
    rcases hj with hj | hj
    · rw [pp_zero L n f A x y hj u v, zero_mul]
    · rw [qq_zero L n f B x y hj u v, mul_zero]
  have hsum : (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, Pp L n f A u v x * Qq L n f B u v y) = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hP u v
  have hker : CPROD L n f A B x y = 0 := by
    unfold CPROD
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases hj with hj | hj
    · rw [Set.indicator_of_notMem hj (fun _ => (1:ℝ))]
      ring
    · rw [Set.indicator_of_notMem hj (fun _ => (1:ℝ))]
      ring
  exact ⟨hsum, by rw [hker, Complex.ofReal_zero]⟩

/-- The walk double sum is `CPROD` pointwise, box indicators included. -/
lemma pt_kernel (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (x y : Fin n → ℝ × ℝ) :
    (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, Pp L n f A u v x * Qq L n f B u v y) = (((CPROD L n f A
      B x y : ℝ) : ℂ)) := by
  by_cases hx : ∀ i : Fin n, x i ∈ tfBox
  · by_cases hy : ∀ i : Fin n, y i ∈ tfBox
    · exact walk_kernel L n f A B x y hx hy
    · rw [not_forall] at hy
      obtain ⟨j, hj⟩ := hy
      exact (pt_zero L n f A B x y (Or.inr hj)).1 ▸ (pt_zero L n f A B x y (Or.inr hj)).2 ▸ rfl
  · rw [not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact (pt_zero L n f A B x y (Or.inl hj)).1 ▸ (pt_zero L n f A B x y (Or.inl hj)).2 ▸ rfl

/-- **Trace formula.**  The trace is the double chart integral of the product kernel. -/
lemma trace_formula (L n : ℕ) (f : ℕ → ℝ) (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB :
  MeasurableSet B) (hn : 1 ≤ n) :
    ((Matrix.diagonal (cv L f) * tfG L A * Matrix.diagonal (cv L f) * tfG L B) ^ n).trace
      = (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, (((CPROD L n f A B x y : ℝ) : ℂ))) := by
  rw [walk_two L n f A B hn]
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => prod_entry_int L n f A B hA
    hB u v))]
  have hW : ∀ u v : Fin n → HI L, ∀ x : Fin n → ℝ × ℝ,
      MeasureTheory.Integrable (fun y : Fin n → ℝ × ℝ => Pp L n f A u v x * Qq L n f B u v y) := by
    intro u v x
    exact (prod_integrable L n f B hB v (fun i => u (finRotate n i))).const_mul (Pp L n f A u v x)
  have hG : ∀ u v : Fin n → HI L, MeasureTheory.Integrable
      (fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y) := by
    intro u v
    have h1 : (fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y)
        = fun x : Fin n → ℝ × ℝ => Pp L n f A u v x * ∫ y : Fin n → ℝ × ℝ, Qq L n f B u v y := by
      funext x
      exact MeasureTheory.integral_const_mul (Pp L n f A u v x) (Qq L n f B u v)
    rw [h1]
    exact (prod_integrable L n f A hA u v).mul_const _
  have s1 : (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, ∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, Pp L
    n f A u v x * Qq L n f B u v y)
      = ∫ x : Fin n → ℝ × ℝ, (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, ∫ y : Fin n → ℝ × ℝ, Pp L n f
        A u v x * Qq L n f B u v y) :=
    sum2_integral (fun (u : Fin n → HI L) (v : Fin n → HI L) (x : Fin n → ℝ × ℝ) =>
      ∫ y : Fin n → ℝ × ℝ, Pp L n f A u v x * Qq L n f B u v y) (fun u v => hG u v)
  have s2 : ∀ x : Fin n → ℝ × ℝ, (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, ∫ y : Fin n → ℝ × ℝ, Pp L
    n f A u v x * Qq L n f B u v y)
        = ∫ y : Fin n → ℝ × ℝ, (∑ u : Fin n → HI L, ∑ v : Fin n → HI L, Pp L n f A u v x * Qq L n f
          B u v y) :=
    fun x => sum2_integral (fun (u : Fin n → HI L) (v : Fin n → HI L) (y : Fin n → ℝ × ℝ) =>
        Pp L n f A u v x * Qq L n f B u v y) (fun u v => hW u v x)
  rw [s1.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall s2))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  exact pt_kernel L n f A B x y

/-! ### Chart integrals, masks, and the spherical measure -/

/-- The preimage of a sphere set under the chart parametrisation. -/
def PRE (E : Set (Fin 3 → ℝ)) : Set (ℝ × ℝ) :=
  {p | SphereLib.Slepian.toSphere p.1 p.2 ∈ E}

/-- The rotation `U` on sphere sets, as a pullback along `U.transpose`. -/
def ROTU (U : Matrix (Fin 3) (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {x | U.transpose *ᵥ x ∈ E}

/-- Membership mask of a sphere set at a spherical point. -/
noncomputable def MSK (E : Set (Fin 3 → ℝ)) (w : RcV) : ℝ :=
  E.indicator (fun _ => (1:ℝ)) (WithLp.ofLp w)

/-- The kernel `KZ` of the inner product of two spherical points. -/
noncomputable def KZI (L : ℕ) (f : ℕ → ℝ) (a b : RcV) : ℝ :=
  KZ L f (inner ℝ a b)

/-- The chart weight: box indicators and sines along the cycle. -/
noncomputable def WGT (n : ℕ) (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1

/-- Chart points mapped to spherical points. -/
noncomputable def RPT (n : ℕ) (x : Fin n → ℝ × ℝ) : Fin n → RcV :=
  fun i => rcPoint (x i)

/-- The spherical product kernel: masks and two `KZI` factors per cycle index. -/
noncomputable def RPROD (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (u v : Fin n → RcV) : ℝ :=
  ∏ i : Fin n, MSK E (u i) * MSK F (v i) * KZI L f (u i) (v ((finRotate n).symm i)) * KZI L f (v i)
    (u i)

/-- The spherical double integral of `RPROD` against `rcMuPi n`. -/
noncomputable def CYCI (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) : ℝ :=
  ∫ u : Fin n → RcV, (∫ v : Fin n → RcV, RPROD L n f E F u v ∂(rcMuPi n)) ∂(rcMuPi n)
lemma msk_chart (E : Set (Fin 3 → ℝ)) (p : ℝ × ℝ) : MSK E (rcPoint p) = tfChi (PRE E) p.1 p.2 := rfl
lemma kzi_chart (L : ℕ) (f : ℕ → ℝ) (p q : ℝ × ℝ) : KZI L f (rcPoint p) (rcPoint q) = KZ L f (tfCd p
  q) := by
  show KZ L f (inner ℝ (rcPoint p) (rcPoint q)) = KZ L f (tfCd p q)
  rw [rc_inner]
lemma kzi_cont (L : ℕ) (f : ℕ → ℝ) : Continuous (KZ L f) := by
  unfold KZ
  fun_prop
lemma pre_meas (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) : MeasurableSet (PRE E) := by
  unfold PRE
  exact SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_cont_sphere.measurable hE
lemma rotu_meas (U : Matrix (Fin 3) (Fin 3) ℝ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) :
  MeasurableSet (ROTU U E) := by
  unfold ROTU
  exact hE.preimage (by fun_prop)
lemma msk_meas (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) : Measurable (fun w : RcV => MSK E
  w) := by
  have h2 : Measurable (fun w : RcV => WithLp.ofLp w) := by fun_prop
  exact ((measurable_const.indicator hE).comp h2)
lemma kzi_pair (L : ℕ) (f : ℕ → ℝ) : Measurable (fun p : RcV × RcV => KZ L f (inner ℝ p.1 p.2)) :=
  (kzi_cont L f).measurable.comp (Continuous.inner continuous_fst continuous_snd).measurable
lemma factor_msk_fst (n : ℕ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (i : Fin n) :
    Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) => MSK E (w.1 i)) :=
  (msk_meas E hE).comp ((measurable_pi_apply i).comp measurable_fst)
lemma factor_msk_snd (n : ℕ) (E : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (i : Fin n) :
    Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) => MSK E (w.2 i)) :=
  (msk_meas E hE).comp ((measurable_pi_apply i).comp measurable_snd)

lemma factor_kzi (L n : ℕ) (f : ℕ → ℝ) (i j : Fin n) :
    Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) => KZI L f (w.1 i) (w.2 j)) := by
  show Measurable ((fun p : RcV × RcV => KZ L f (inner ℝ p.1 p.2)) ∘
    fun w : (Fin n → RcV) × (Fin n → RcV) => ((w.1 i : RcV), (w.2 j : RcV)))
  exact (kzi_pair L f).comp (((measurable_pi_apply i).comp measurable_fst).prod
    ((measurable_pi_apply j).comp measurable_snd))

lemma factor_kzi' (L n : ℕ) (f : ℕ → ℝ) (i j : Fin n) :
    Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) => KZI L f (w.2 i) (w.1 j)) := by
  show Measurable ((fun p : RcV × RcV => KZ L f (inner ℝ p.1 p.2)) ∘
    fun w : (Fin n → RcV) × (Fin n → RcV) => ((w.2 i : RcV), (w.1 j : RcV)))
  exact (kzi_pair L f).comp (((measurable_pi_apply i).comp measurable_snd).prod
    ((measurable_pi_apply j).comp measurable_fst))

lemma rprod_pair_meas (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (hF :
  MeasurableSet F) :
    Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) => RPROD L n f E F w.1 w.2) := by
  show Measurable (fun w : (Fin n → RcV) × (Fin n → RcV) =>
    ∏ i : Fin n, MSK E (w.1 i) * MSK F (w.2 i) * KZI L f (w.1 i) (w.2 ((finRotate n).symm i)) * KZI
      L f (w.2 i) (w.1 i))
  refine Finset.measurable_prod _ (fun i _ => ?_)
  exact Measurable.mul (Measurable.mul (Measurable.mul (factor_msk_fst n E hE i) (factor_msk_snd n F
    hF i))
      (factor_kzi L n f i ((finRotate n).symm i))) (factor_kzi' L n f i i)

lemma rprod_meas_right (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (hF :
  MeasurableSet F) (u : Fin n → RcV) :
    Measurable (fun v : Fin n → RcV => RPROD L n f E F u v) := by
  have hv : Measurable (fun v : Fin n → RcV => (u, v)) :=
    Measurable.prod measurable_const measurable_id
  exact (rprod_pair_meas L n f E F hE hF).comp hv
lemma rcMuPi_sfinite (n : ℕ) : MeasureTheory.SFinite (rcMuPi n) := by
  letI := SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_mu_finite
  show MeasureTheory.SFinite (MeasureTheory.Measure.pi fun _ : Fin n =>
    SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcMu)
  infer_instance

lemma rprod_int_measurable (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (hF
  : MeasurableSet F) :
    Measurable (fun u : Fin n → RcV => ∫ v : Fin n → RcV, RPROD L n f E F u v ∂(rcMuPi n)) := by
  haveI := rcMuPi_sfinite n
  have hs : MeasureTheory.StronglyMeasurable (fun w : (Fin n → RcV) × (Fin n → RcV) => RPROD L n f E
    F w.1 w.2) :=
    (rprod_pair_meas L n f E F hE hF).stronglyMeasurable
  exact hs.integral_prod_right'.measurable

/-- Pushforward of the `WGT`-weighted chart integral to the spherical integral against `rcMuPi`. -/
lemma push1 (n : ℕ) (H : (Fin n → RcV) → ℝ) (hH : Measurable H) : (∫ x : Fin n → ℝ × ℝ, WGT n x * H
  (RPT n x))
      = ∫ u : Fin n → RcV, H u ∂(rcMuPi n) := by
  have hpoint : ∀ x : Fin n → ℝ × ℝ, WGT n x * H (RPT n x) = (tfBoxPi n).indicator
          (fun z : Fin n → ℝ × ℝ => (∏ i : Fin n, Real.sin (z i).1) * H (RPT n z)) x := by
    intro x
    by_cases hx : x ∈ tfBoxPi n
    · rw [Set.indicator_of_mem hx]
      have hi : ∀ i : Fin n, tfBox.indicator (fun _ => (1:ℝ)) (x i) = (1:ℝ) :=
        fun i => Set.indicator_of_mem (hx i (Set.mem_univ i)) (fun _ => (1:ℝ))
      unfold WGT
      rw [Finset.prod_congr rfl (fun i _ => by rw [hi i, one_mul])]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ∉ tfBox := by
        by_contra hcon
        apply hx
        intro i _
        by_contra hnn
        exact hcon ⟨i, hnn⟩
      unfold WGT
      have hz : tfBox.indicator (fun _ => (1:ℝ)) (x j) = 0 :=
        Set.indicator_of_notMem hj (fun _ => (1:ℝ))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hz]; ring), zero_mul]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint),
    MeasureTheory.integral_indicator (tfBoxPi_measurable n), rc_base_pi_eq n, ← rc_ang_pi_int n (fun
      x : Fin n → ℝ × ℝ => H (RPT n x))]
  have hT : AEMeasurable (fun x : Fin n → ℝ × ℝ => RPT n x) (rcAngPi n) :=
    (Measurable.of_eval (fun i : Fin n =>
      (SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rcPoint_cont).measurable.comp
        (measurable_pi_apply i))).aemeasurable
  rw [← rc_point_pi_map n]
  exact (MeasureTheory.integral_map hT hH.aestronglyMeasurable).symm

/-- One index of `CPROD` for preimage regions, in mask/kernel form. -/
lemma cprod_factor (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (x y : Fin n → ℝ × ℝ) (i : Fin n) :
    (tfBox.indicator (fun _ => (1:ℝ)) (x i) * tfChi (PRE E) (x i).1 (x i).2 * Real.sin (x i).1 *
      tfBox.indicator (fun _ => (1:ℝ)) (y i) * tfChi (PRE F) (y i).1 (y i).2 * Real.sin (y i).1 *
      KZ L f (tfCd (x i) (y ((finRotate n).symm i))) * KZ L f (tfCd (y i) (x i)))
    = (tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1) * (tfBox.indicator (fun _ =>
      (1:ℝ)) (y i) * Real.sin (y i).1) *
      (MSK E (rcPoint (x i)) * MSK F (rcPoint (y i)) * KZI L f (rcPoint (x i)) (rcPoint (y
        ((finRotate n).symm i))) *
        KZI L f (rcPoint (y i)) (rcPoint (x i))) := by
  rw [← msk_chart E (x i), ← msk_chart F (y i), ← kzi_chart L f (x i) (y ((finRotate n).symm i)), ←
    kzi_chart L f (y i) (x i)]
  ring

/-- `CPROD` for preimage regions is chart weights times the spherical kernel at the chart images. -/
lemma cprod_split (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (x y : Fin n → ℝ × ℝ) : CPROD L n f
  (PRE E) (PRE F) x y
      = WGT n x * WGT n y * RPROD L n f E F (RPT n x) (RPT n y) := by
  unfold CPROD
  rw [Finset.prod_congr rfl (fun i _ => cprod_factor L n f E F x y i)]
  rw [prod3_split (fun i : Fin n => tfBox.indicator (fun _ => (1:ℝ)) (x i) * Real.sin (x i).1)
    (fun i : Fin n => tfBox.indicator (fun _ => (1:ℝ)) (y i) * Real.sin (y i).1)
    (fun i : Fin n => MSK E (rcPoint (x i)) * MSK F (rcPoint (y i)) * KZI L f (rcPoint (x i))
      (rcPoint (y ((finRotate n).symm i))) *
      KZI L f (rcPoint (y i)) (rcPoint (x i)))]
  rfl

/-- The double chart integral of `CPROD` is the spherical double integral `CYCI`. -/
lemma ich_eq (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) (hE : MeasurableSet E) (hF :
  MeasurableSet F) :
    (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) = CYCI L n f E
      F := by
  have hinner : ∀ x : Fin n → ℝ × ℝ, (∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y)
        = WGT n x * ∫ v : Fin n → RcV, RPROD L n f E F (RPT n x) v ∂(rcMuPi n) := by
    intro x
    have hs1 : (∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) = ∫ y : Fin n → ℝ × ℝ,
            WGT n y * (WGT n x * RPROD L n f E F (RPT n x) (RPT n y)) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun y : Fin n → ℝ × ℝ => by
        rw [cprod_split L n f E F x y]; ring)
    have hs2 : (∫ y : Fin n → ℝ × ℝ, WGT n y * (WGT n x * RPROD L n f E F (RPT n x) (RPT n y)))
        = ∫ v : Fin n → RcV, WGT n x * RPROD L n f E F (RPT n x) v ∂(rcMuPi n) :=
      push1 n (fun v : Fin n → RcV => WGT n x * RPROD L n f E F (RPT n x) v)
        (Measurable.mul measurable_const (rprod_meas_right L n f E F hE hF (RPT n x)))
    exact hs1.trans (hs2.trans (MeasureTheory.integral_const_mul (WGT n x) (fun v : Fin n → RcV =>
      RPROD L n f E F (RPT n x) v)))
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)]
  exact push1 n (fun u : Fin n → RcV => ∫ v : Fin n → RcV, RPROD L n f E F u v ∂(rcMuPi n))
    (rprod_int_measurable L n f E F hE hF)

/-! ### Rotation transport -/

/-- The linear isometry of the spherical points induced by the orthogonal matrix `U`. -/
noncomputable def RU (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) : RcV ≃ₗᵢ[ℝ] RcV :=
  (SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_iso U hV).choose

lemma ru_spec (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) (x : Fin 3 → ℝ) :
    WithLp.ofLp (RU U hV (WithLp.toLp 2 x)) = U *ᵥ x :=
  (SphereLib.Internal.Crossing.SphereRotationInvariantIntegral.RotationInvariantSphereIntegral.sphrot_iso U hV).choose_spec x

/-- Masks transport along the rotation: `ROTU U E` at `RU U w` is `E` at `w`. -/
lemma msk_rot (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (E : Set (Fin 3 → ℝ)) (w : RcV) : MSK (ROTU U E) (RU U hV w) = MSK E w := by
  have h1 : WithLp.ofLp (RU U hV w) = U *ᵥ WithLp.ofLp w := ru_spec U hV (WithLp.ofLp w)
  have h2 : WithLp.ofLp (RU U hV w) ∈ ROTU U E ↔ WithLp.ofLp w ∈ E := by
    rw [h1]
    show U.transpose *ᵥ (U *ᵥ WithLp.ofLp w) ∈ E ↔ WithLp.ofLp w ∈ E
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  unfold MSK
  by_cases hc : WithLp.ofLp (RU U hV w) ∈ ROTU U E
  · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (h2.mp hc)]
  · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (mt h2.mpr hc)]

/-- The kernel `KZI` is invariant under the rotation. -/
lemma kzi_rot (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (L : ℕ) (f : ℕ → ℝ) (a b : RcV) : KZI L f (RU U hV a) (RU U hV b) = KZI L f a b := by
  unfold KZI
  rw [(RU U hV).inner_map_map a b]

/-- Coordinatewise rotation of a tuple of spherical points. -/
noncomputable def RPT2 (n : ℕ) (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1)
    (w : Fin n → RcV) : Fin n → RcV := fun i => RU U hV (w i)
lemma rcMuPi_map_rpt2 (n : ℕ) (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) : (rcMuPi
  n).map (RPT2 n U hV) = rcMuPi n :=
  SphereLib.Internal.CapMoments.RotatedCapMomentInvariance.rc_mu_pi_map n (RU U hV)

/-- Integrals of real functions against `rcMuPi n` may be composed with the coordinatewise
rotation. -/
lemma integral_rpt2 (n : ℕ) (U : Matrix (Fin 3) (Fin 3) ℝ) (hV : U.transpose * U = 1) (F : (Fin n →
  RcV) → ℝ) (hF : Measurable F) :
    (∫ w : Fin n → RcV, F w ∂(rcMuPi n)) = ∫ p : Fin n → RcV, F (RPT2 n U hV p) ∂(rcMuPi n) := by
  have hT : AEMeasurable (RPT2 n U hV) (rcMuPi n) :=
    (Measurable.of_eval (fun i : Fin n =>
      (RU U hV).continuous.measurable.comp (measurable_pi_apply i))).aemeasurable
  calc
    (∫ w : Fin n → RcV, F w ∂(rcMuPi n)) = ∫ w : Fin n → RcV, F w ∂((rcMuPi n).map (RPT2 n U
      hV)) := by
          rw [rcMuPi_map_rpt2 n U hV]
    _ = ∫ p : Fin n → RcV, F (RPT2 n U hV p) ∂(rcMuPi n) :=
      MeasureTheory.integral_map hT hF.aestronglyMeasurable

/-- **Rotation invariance.**  The spherical double integral `CYCI` is unchanged when both
regions are rotated by `U`. -/
lemma trans_cyc (L n : ℕ) (f : ℕ → ℝ) (E₁ E₂ : Set (Fin 3 → ℝ))
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) : CYCI L n f (ROTU U E₁) (ROTU U E₂) = CYCI L
      n f E₁ E₂ := by
  have hV : U.transpose * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
  have hpt : ∀ p q : Fin n → RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p) (RPT2 n U hV
    q) = RPROD L n f E₁ E₂ p q := by
    intro p q
    unfold RPROD RPT2
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [msk_rot U hV E₁ (p i), msk_rot U hV E₂ (q i), kzi_rot U hV L f (p i) (q ((finRotate n).symm
      i)), kzi_rot U hV L f (q i) (p i)]
  have houter : (∫ u : Fin n → RcV, (∫ v : Fin n → RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v
    ∂(rcMuPi n)) ∂(rcMuPi n))
      = (∫ p : Fin n → RcV, (∫ w : Fin n → RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U hV p)
        (RPT2 n U hV w) ∂(rcMuPi n))
          ∂(rcMuPi n)) := by
    rw [integral_rpt2 n U hV (fun u : Fin n → RcV => ∫ v : Fin n → RcV, RPROD L n f (ROTU U E₁)
      (ROTU U E₂) u v ∂(rcMuPi n))
      (rprod_int_measurable L n f (ROTU U E₁) (ROTU U E₂) (rotu_meas U E₁ hE₁) (rotu_meas U E₂
        hE₂))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    exact integral_rpt2 n U hV (fun v : Fin n → RcV => RPROD L n f (ROTU U E₁) (ROTU U E₂) (RPT2 n U
      hV p) v)
      (rprod_meas_right L n f (ROTU U E₁) (ROTU U E₂) (rotu_meas U E₁ hE₁) (rotu_meas U E₂ hE₂)
        (RPT2 n U hV p))
  show (∫ u : Fin n → RcV, (∫ v : Fin n → RcV, RPROD L n f (ROTU U E₁) (ROTU U E₂) u v ∂(rcMuPi n))
    ∂(rcMuPi n))
    = (∫ u : Fin n → RcV, (∫ v : Fin n → RcV, RPROD L n f E₁ E₂ u v ∂(rcMuPi n)) ∂(rcMuPi n))
  rw [houter]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  exact hpt p w

/-! ### Casting real integrals into `ℂ` -/

lemma cast_ich (L n : ℕ) (f : ℕ → ℝ) (E F : Set (Fin 3 → ℝ)) :
    (∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, (((CPROD L n f (PRE E) (PRE F) x y : ℝ) : ℂ)))
      = (((∫ x : Fin n → ℝ × ℝ, ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) : ℝ) :
        ℂ) := by
  have h1 : ∀ x : Fin n → ℝ × ℝ, (∫ y : Fin n → ℝ × ℝ, (((CPROD L n f (PRE E) (PRE F) x y : ℝ) :
    ℂ)))
        = (((∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE F) x y) : ℝ) : ℂ) :=
    fun x => integral_ofReal (f := fun y : Fin n → ℝ × ℝ => CPROD L n f (PRE E) (PRE F) x y)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)]
  exact integral_ofReal (f := fun x : Fin n → ℝ × ℝ => ∫ y : Fin n → ℝ × ℝ, CPROD L n f (PRE E) (PRE
    F) x y)

theorem main : ∀ (E₁ E₂ : Set (Fin 3 → ℝ)) (U : Matrix (Fin 3) (Fin 3) ℝ) (L n : ℕ) (f : ℕ → ℝ),
      MeasurableSet E₁ → MeasurableSet E₂ → U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      let pre : Set (Fin 3 → ℝ) → Set (ℝ × ℝ) := fun E => {p | SphereLib.Slepian.toSphere p.1 p.2 ∈
        E}
      let rot : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun E => {x | U.transpose *ᵥ x ∈ E}
      let F := SphereLib.Slepian.degreeMultiplier L f
      let R := SphereLib.Slepian.regionGram
      ((F * R (pre (rot E₁)) L * F * R (pre (rot E₂)) L) ^ n).trace
        = ((F * R (pre E₁) L * F * R (pre E₂) L) ^ n).trace := by
  intro E₁ E₂ U L n f hE₁ hE₂ hU
  show ((Matrix.diagonal (cv L f) * tfG L (PRE (ROTU U E₁)) * Matrix.diagonal (cv L f) * tfG L (PRE
    (ROTU U E₂))) ^ n).trace
    = ((Matrix.diagonal (cv L f) * tfG L (PRE E₁) * Matrix.diagonal (cv L f) * tfG L (PRE E₂)) ^
      n).trace
  have hA : MeasurableSet (PRE (ROTU U E₁)) := pre_meas (ROTU U E₁) (rotu_meas U E₁ hE₁)
  have hB : MeasurableSet (PRE (ROTU U E₂)) := pre_meas (ROTU U E₂) (rotu_meas U E₂ hE₂)
  have hC : MeasurableSet (PRE E₁) := pre_meas E₁ hE₁
  have hD : MeasurableSet (PRE E₂) := pre_meas E₂ hE₂
  by_cases hn : n = 0
  · subst hn
    rw [pow_zero, pow_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hL := trace_formula L n f (PRE (ROTU U E₁)) (PRE (ROTU U E₂)) hA hB hn1
    have hR := trace_formula L n f (PRE E₁) (PRE E₂) hC hD hn1
    rw [hL, hR, cast_ich L n f (ROTU U E₁) (ROTU U E₂), cast_ich L n f E₁ E₂]
    congr 1
    exact (ich_eq L n f (ROTU U E₁) (ROTU U E₂) (rotu_meas U E₁ hE₁) (rotu_meas U E₂ hE₂)).trans
      ((trans_cyc L n f E₁ E₂ U hU hE₁ hE₂).trans (ich_eq L n f E₁ E₂ hE₁ hE₂).symm)

end SphereLib.Internal.Region.RegionRotationInvariance
