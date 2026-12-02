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
import SphereLib.Slepian.CapPlungeLawAnalytic
import SphereLib.Wigner.Swap
import SphereLib.Wigner.Cyclic
import SphereLib.Wigner.SmallD
import SphereLib.Wigner.SmallDSymmetry
import SphereLib.Wigner.SmallDValues
import SphereLib.Wigner.SmallDGenerating
import SphereLib.Wigner.SmallDOrthogonality
import SphereLib.Analysis.MomentsToCount
import SphereLib.Wigner.SmallDLegendre
import SphereLib.Slepian.BulkCountInputs
import SphereLib.Analysis.KernelForms
import SphereLib.Slepian.CapKernel
import SphereLib.Analysis.Internal.KernelTransport.WeightedComposition

/-! The proof of `KernelTransport`. -/

namespace SphereLib.Analysis.Internal.KernelTransport.Proof





/-! # Transport of kernels under change of variables (development file) -/

/-- One-dimensional change of variables (integral form). -/
theorem tr1 (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ℝ)
    (hs : MeasurableSet s) (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hinj : Set.InjOn φ s) :
    (∫ z in φ '' s, g z) = ∫ x in s, |φ' x| * g (φ x) := by
  simpa only [smul_eq_mul] using
    (MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs hφ hinj g)

/-- One-dimensional change of variables (lintegral form). -/
theorem tr1l (s : Set ℝ) (φ φ' : ℝ → ℝ) (g : ℝ → ENNReal)
    (hs : MeasurableSet s) (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hinj : Set.InjOn φ s) :
    (∫⁻ z in φ '' s, g z) = ∫⁻ x in s, ENNReal.ofReal |φ' x| * g (φ x) :=
  MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs hφ hinj g

/-- The derivative of the coordinatewise map on `Fin n → ℝ`. -/
noncomputable def trDpi (n : ℕ) (φ' : ℝ → ℝ) (p : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n =>
    (ContinuousLinearMap.toSpanSingleton ℝ (φ' (p i))).comp (ContinuousLinearMap.proj i)

theorem trDpi_apply (n : ℕ) (φ' : ℝ → ℝ) (p v : Fin n → ℝ) :
    trDpi n φ' p v = fun i : Fin n => φ' (p i) * v i := by
  funext i
  simp [trDpi, mul_comm]

theorem trFderivPi (n : ℕ) (s : Set ℝ) (φ φ' : ℝ → ℝ) (p : Fin n → ℝ)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hp : ∀ i : Fin n, p i ∈ s) :
    HasFDerivWithinAt (fun x : Fin n → ℝ => fun i => φ (x i)) (trDpi n φ' p)
      (Set.univ.pi fun _ : Fin n => s) p := by
  have hpi : ∀ i : Fin n,
      HasFDerivWithinAt (fun x : Fin n → ℝ => φ (x i))
        ((ContinuousLinearMap.proj i).comp (trDpi n φ' p))
        (Set.univ.pi fun _ : Fin n => s) p := by
    intro i
    have hcomp : ((ContinuousLinearMap.proj i).comp (trDpi n φ' p))
        = (ContinuousLinearMap.toSpanSingleton ℝ (φ' (p i))).comp
            (ContinuousLinearMap.proj i) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [trDpi, mul_comm]
    rw [hcomp]
    exact HasFDerivWithinAt.comp p (hφ (p i) (hp i))
      (HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_apply i p))
      (fun x hx => hx i (Set.mem_univ i))
  exact (hasFDerivAtFilter_pi'.2 (fun i => by
    exact hpi i))

theorem trDetPi (n : ℕ) (φ' : ℝ → ℝ) (p : Fin n → ℝ) :
    (trDpi n φ' p).det = ∏ i : Fin n, φ' (p i) := by
  rw [trDpi, ContinuousLinearMap.det_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact ContinuousLinearMap.det_toSpanSingleton (φ' (p i))

theorem trInjOnPi (n : ℕ) (φ : ℝ → ℝ) (s : Set ℝ) (hinj : Set.InjOn φ s) :
    Set.InjOn (fun x : Fin n → ℝ => fun i => φ (x i)) (Set.univ.pi fun _ : Fin n => s) := by
  intro x hx y hy h
  funext i
  exact hinj (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) (congrFun h i)

theorem trImagePi (n : ℕ) (φ : ℝ → ℝ) (s : Set ℝ) :
    (fun x : Fin n → ℝ => fun i => φ (x i)) '' (Set.univ.pi fun _ : Fin n => s)
      = Set.univ.pi fun _ : Fin n => φ '' s := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro u ⟨x, hx, rfl⟩ i hi
    exact ⟨x i, hx i (Set.mem_univ i), rfl⟩
  · intro u hu
    refine ⟨fun i => Classical.choose (hu i (Set.mem_univ i)), ?_, ?_⟩
    · intro i hi
      exact (Classical.choose_spec (hu i (Set.mem_univ i))).1
    · funext i
      exact (Classical.choose_spec (hu i (Set.mem_univ i))).2

/-- Change of variables on a box in `Fin n → ℝ`. -/
theorem trn (n : ℕ) (s : Set ℝ) (φ φ' : ℝ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (hs : MeasurableSet s) (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hinj : Set.InjOn φ s) :
    (∫ u in Set.univ.pi fun _ : Fin n => φ '' s, F u)
      = ∫ x in Set.univ.pi fun _ : Fin n => s,
        (∏ i : Fin n, |φ' (x i)|) * F (fun i => φ (x i)) := by
  have hsm : MeasurableSet (Set.univ.pi fun _ : Fin n => s) :=
    MeasurableSet.univ_pi (fun i => hs)
  have key := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume hsm
    (fun x hx => trFderivPi n s φ φ' x hφ (fun i => hx i (Set.mem_univ i)))
    (trInjOnPi n φ s hinj) F
  rw [trImagePi] at key
  rw [key]
  apply MeasureTheory.setIntegral_congr_fun hsm
  intro x hx
  simp only [trDetPi]
  rw [smul_eq_mul]
  congr 1
  exact Finset.abs_prod (Finset.univ : Finset (Fin n)) (fun i : Fin n => φ' (x i))



/-! ## Pair change of variables on `ℝ × ℝ` -/

theorem tr2 (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t) :
    (∫ p in (φ '' s) ×ˢ (ψ '' t), G p.1 p.2)
      = ∫ p in s ×ˢ t, G (φ p.1) (ψ p.2) * (|φ' p.1| * |ψ' p.2|) := by
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map φ ψ
  let df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1)).prodMap
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2))
  have hST : MeasurableSet (s ×ˢ t) := hs.prod ht
  have himg : f '' (s ×ˢ t) = (φ '' s) ×ˢ (ψ '' t) := by
    dsimp [f]
    rw [Set.prodMap_image_prod]
  have hfderiv : ∀ p ∈ s ×ˢ t, HasFDerivWithinAt f (df p) (s ×ˢ t) p := by
    intro p hp
    have hfp : HasFDerivWithinAt φ (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1))
        (Prod.fst '' (s ×ˢ t)) p.1 :=
      (HasDerivWithinAt.hasFDerivWithinAt (hφ p.1 hp.1)).mono (Set.fst_image_prod_subset s t)
    have hhp : HasFDerivWithinAt ψ (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2))
        (Prod.snd '' (s ×ˢ t)) p.2 :=
      (HasDerivWithinAt.hasFDerivWithinAt (hψ p.2 hp.2)).mono (Set.snd_image_prod_subset s t)
    convert HasFDerivWithinAt.prodMap (p := p) hfp hhp using 1 <;> rfl
  have hinj : Set.InjOn f (s ×ˢ t) := by
    intro p hp q hpq hpq'
    apply Prod.ext
    · exact hinjφ hp.1 hpq.1 (congrArg Prod.fst hpq')
    · exact hinjψ hp.2 hpq.2 (congrArg Prod.snd hpq')
  have hdet (p : ℝ × ℝ) : (df p).det = φ' p.1 * ψ' p.2 := by
    rw [ContinuousLinearMap.det]
    have hl : (df p).toLinearMap = LinearMap.prodMap
        (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2)) := rfl
    rw [hl, LinearMap.det_prodMap, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      ContinuousLinearMap.det_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton]
  have hmain := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hST hfderiv hinj (fun p : ℝ × ℝ => G p.1 p.2)
  rw [himg] at hmain
  calc
    (∫ p in (φ '' s) ×ˢ (ψ '' t), G p.1 p.2)
        = ∫ p in s ×ˢ t, |(df p).det| * G (φ p.1) (ψ p.2) := by
          simpa [f, smul_eq_mul] using hmain
    _ = ∫ p in s ×ˢ t, G (φ p.1) (ψ p.2) * (|φ' p.1| * |ψ' p.2|) := by
          apply MeasureTheory.setIntegral_congr_fun hST
          intro p hp
          change |(df p).det| * G (φ p.1) (ψ p.2) = G (φ p.1) (ψ p.2) * (|φ' p.1| * |ψ' p.2|)
          rw [hdet, abs_mul]
          ring

/-! ## Pair change of variables on `(Fin n → ℝ) × (Fin n → ℝ)` -/

theorem tr2n (n : ℕ) (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t) :
    (∫ w in (Set.pi Set.univ (fun _ : Fin n => φ '' s))
          ×ˢ (Set.pi Set.univ (fun _ : Fin n => ψ '' t)), G w.1 w.2)
      = ∫ w in (Set.pi Set.univ (fun _ : Fin n => s))
          ×ˢ (Set.pi Set.univ (fun _ : Fin n => t)),
        G (fun i => φ (w.1 i)) (fun i => ψ (w.2 i)) * (∏ i : Fin n, |φ' (w.1 i)|)
          * (∏ i : Fin n, |ψ' (w.2 i)|) := by
  classical
  let V := Fin n → ℝ
  let S : Set V := Set.pi Set.univ (fun _ : Fin n => s)
  let T : Set V := Set.pi Set.univ (fun _ : Fin n => t)
  let U : Set V := Set.pi Set.univ (fun _ : Fin n => φ '' s)
  let W : Set V := Set.pi Set.univ (fun _ : Fin n => ψ '' t)
  let F : V → V := Pi.map fun _ : Fin n => φ
  let H : V → V := Pi.map fun _ : Fin n => ψ
  let f : V × V → V × V := Prod.map F H
  let dF : V → V →L[ℝ] V := fun x =>
    ContinuousLinearMap.pi (fun i =>
      ((φ' (x i)) • (ContinuousLinearMap.id ℝ ℝ)).comp (ContinuousLinearMap.proj i))
  let dH : V → V →L[ℝ] V := fun y =>
    ContinuousLinearMap.pi (fun i =>
      ((ψ' (y i)) • (ContinuousLinearMap.id ℝ ℝ)).comp (ContinuousLinearMap.proj i))
  let df : V × V → (V × V) →L[ℝ] (V × V) := fun p => (dF p.1).prodMap (dH p.2)
  have hS : MeasurableSet S := by
    dsimp [S]
    exact MeasurableSet.pi Set.countable_univ (fun i hi => hs)
  have hT : MeasurableSet T := by
    dsimp [T]
    exact MeasurableSet.pi Set.countable_univ (fun i hi => ht)
  have hST : MeasurableSet (S ×ˢ T) := hS.prod hT
  have hFimg : F '' S = U := by
    dsimp [F, S, U]
    simpa using (Set.piMap_image_univ_pi (fun _ : Fin n => φ) (fun _ : Fin n => s))
  have hHimg : H '' T = W := by
    dsimp [H, T, W]
    simpa using (Set.piMap_image_univ_pi (fun _ : Fin n => ψ) (fun _ : Fin n => t))
  have himg : f '' (S ×ˢ T) = U ×ˢ W := by
    dsimp [f]
    rw [Set.prodMap_image_prod, hFimg, hHimg]
  have hFderiv : ∀ x ∈ S, HasFDerivWithinAt F (dF x) S x := by
    intro x hx
    apply (hasFDerivWithinAt_pi).2
    intro i
    simpa [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using
      (hφ (x i) (hx i (Set.mem_univ i))).comp_hasFDerivWithinAt x
        ((hasFDerivAt_apply i x).hasFDerivWithinAt)
        (by intro z hz; exact hz i (Set.mem_univ i))
  have hHderiv : ∀ y ∈ T, HasFDerivWithinAt H (dH y) T y := by
    intro y hy
    apply (hasFDerivWithinAt_pi).2
    intro i
    simpa [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using
      (hψ (y i) (hy i (Set.mem_univ i))).comp_hasFDerivWithinAt y
        ((hasFDerivAt_apply i y).hasFDerivWithinAt)
        (by intro z hz; exact hz i (Set.mem_univ i))
  have hfderiv : ∀ p ∈ S ×ˢ T, HasFDerivWithinAt f (df p) (S ×ˢ T) p := by
    intro p hp
    have hfp : HasFDerivWithinAt F (dF p.1) (Prod.fst '' (S ×ˢ T)) p.1 :=
      (hFderiv p.1 hp.1).mono (Set.fst_image_prod_subset S T)
    have hhp : HasFDerivWithinAt H (dH p.2) (Prod.snd '' (S ×ˢ T)) p.2 :=
      (hHderiv p.2 hp.2).mono (Set.snd_image_prod_subset S T)
    convert HasFDerivWithinAt.prodMap (p := p) hfp hhp using 1 <;> rfl
  have hinj : Set.InjOn f (S ×ˢ T) := by
    intro p hp q hq hpq
    apply Prod.ext
    · apply funext
      intro i
      apply hinjφ (hp.1 i (Set.mem_univ i)) (hq.1 i (Set.mem_univ i))
      exact congrFun (congrArg Prod.fst hpq) i
    · apply funext
      intro i
      apply hinjψ (hp.2 i (Set.mem_univ i)) (hq.2 i (Set.mem_univ i))
      exact congrFun (congrArg Prod.snd hpq) i
  have hdetF (x : V) : (dF x).det = ∏ i : Fin n, φ' (x i) := by
    change (ContinuousLinearMap.pi (fun i =>
      ((φ' (x i)) • (ContinuousLinearMap.id ℝ ℝ)).comp
        (ContinuousLinearMap.proj i))).det = _
    rw [ContinuousLinearMap.det_pi]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, LinearMap.det_id]
  have hdetH (y : V) : (dH y).det = ∏ i : Fin n, ψ' (y i) := by
    change (ContinuousLinearMap.pi (fun i =>
      ((ψ' (y i)) • (ContinuousLinearMap.id ℝ ℝ)).comp
        (ContinuousLinearMap.proj i))).det = _
    rw [ContinuousLinearMap.det_pi]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, LinearMap.det_id]
  have hdet (p : V × V) : (df p).det = (∏ i : Fin n, φ' (p.1 i)) * (∏ i : Fin n, ψ' (p.2 i)) := by
    rw [ContinuousLinearMap.det]
    have hl : (df p).toLinearMap =
        LinearMap.prodMap (dF p.1).toLinearMap (dH p.2).toLinearMap := rfl
    rw [hl, LinearMap.det_prodMap, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      hdetF, hdetH]
  letI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure V) :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  haveI : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (V × V)) := by
    simpa only [MeasureTheory.volume] using
      (inferInstance : MeasureTheory.Measure.IsAddHaarMeasure
        ((MeasureTheory.volume : MeasureTheory.Measure V).prod
          (MeasureTheory.volume : MeasureTheory.Measure V)))
  have hmain := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hST hfderiv hinj (fun p : V × V => G p.1 p.2)
  rw [himg] at hmain
  calc
    (∫ w in U ×ˢ W, G w.1 w.2) =
        ∫ p in S ×ˢ T, |(df p).det| * G (F p.1) (H p.2) := by
          simpa [f, smul_eq_mul] using hmain
    _ = ∫ p in S ×ˢ T,
        G (F p.1) (H p.2) * (∏ i : Fin n, |φ' (p.1 i)|) *
          (∏ i : Fin n, |ψ' (p.2 i)|) := by
          apply MeasureTheory.setIntegral_congr_fun hST
          intro p hp
          change |(df p).det| * G (F p.1) (H p.2) =
            (G (F p.1) (H p.2) * (∏ i : Fin n, |φ' (p.1 i)|)) *
              (∏ i : Fin n, |ψ' (p.2 i)|)
          rw [hdet, abs_mul, Finset.abs_prod, Finset.abs_prod]
          ring

/-! ## Algebraic identity for the cyclic product weight -/

theorem trWeight (n : ℕ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∏ i : Fin n,
        (Real.sqrt |φ' (w.1 i)| * Real.sqrt |ψ' (w.2 i)| * X (φ (w.1 i)) (ψ (w.2 i)))
          * (Real.sqrt |φ' (w.1 i)| * Real.sqrt |ψ' (w.2 (finRotate n i))|
              * X (φ (w.1 i)) (ψ (w.2 (finRotate n i)))))
      = (∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 i)) * X (φ (w.1 i)) (ψ (w.2 (finRotate n i))))
          * ((∏ i : Fin n, |φ' (w.1 i)|) * (∏ i : Fin n, |ψ' (w.2 i)|)) := by
  have h3 (a b c : Fin n → ℝ) : (∏ i : Fin n, a i * b i * c i)
      = (∏ i : Fin n, a i) * (∏ i : Fin n, b i) * (∏ i : Fin n, c i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hA : (∏ i : Fin n, Real.sqrt |φ' (w.1 i)|) * (∏ i : Fin n, Real.sqrt |φ' (w.1 i)|)
      = ∏ i : Fin n, |φ' (w.1 i)| := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => Real.mul_self_sqrt (abs_nonneg (φ' (w.1 i))))
  have hB : (∏ i : Fin n, Real.sqrt |ψ' (w.2 i)|) * (∏ i : Fin n, Real.sqrt |ψ' (w.2 i)|)
      = ∏ i : Fin n, |ψ' (w.2 i)| := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => Real.mul_self_sqrt (abs_nonneg (ψ' (w.2 i))))
  have hrot : (∏ i : Fin n, Real.sqrt |ψ' (w.2 (finRotate n i))|)
      = (∏ i : Fin n, Real.sqrt |ψ' (w.2 i)|) := by
    refine Finset.prod_bij (fun i _ => (finRotate n) i) (fun i _ => Finset.mem_univ _) ?_ ?_
      (fun i _ => rfl)
    · intro a1 _ a2 _ h
      exact (Equiv.injective (finRotate n)) h
    · intro b _
      exact ⟨(finRotate n).symm b, Finset.mem_univ _, (finRotate n).apply_symm_apply b⟩
  have hX : (∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 i)))
        * (∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 (finRotate n i))))
      = ∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 i)) * X (φ (w.1 i)) (ψ (w.2 (finRotate n i))) :=
    (Finset.prod_mul_distrib).symm
  have hmain : ((∏ i : Fin n, Real.sqrt |φ' (w.1 i)|) * (∏ i : Fin n, Real.sqrt |φ' (w.1 i)|))
        * ((∏ i : Fin n, Real.sqrt |ψ' (w.2 i)|)
            * (∏ i : Fin n, Real.sqrt |ψ' (w.2 (finRotate n i))|))
      = (∏ i : Fin n, |φ' (w.1 i)|) * (∏ i : Fin n, |ψ' (w.2 i)|) := by
    rw [hrot, hA, hB]
  have key : (∏ i : Fin n,
        (Real.sqrt |φ' (w.1 i)| * Real.sqrt |ψ' (w.2 i)| * X (φ (w.1 i)) (ψ (w.2 i)))
          * (Real.sqrt |φ' (w.1 i)| * Real.sqrt |ψ' (w.2 (finRotate n i))|
              * X (φ (w.1 i)) (ψ (w.2 (finRotate n i)))))
      = ((∏ i : Fin n, Real.sqrt |φ' (w.1 i)|) * (∏ i : Fin n, Real.sqrt |φ' (w.1 i)|))
        * ((∏ i : Fin n, Real.sqrt |ψ' (w.2 i)|)
            * (∏ i : Fin n, Real.sqrt |ψ' (w.2 (finRotate n i))|))
        * ((∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 i)))
            * (∏ i : Fin n, X (φ (w.1 i)) (ψ (w.2 (finRotate n i))))) := by
    rw [Finset.prod_mul_distrib, h3, h3]
    ring
  rw [key, hmain, hX]
  ring

/-! ## Transport of `cycMoment` -/

theorem tr_cyc (n : ℕ) (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t) :
    SphereLib.Analysis.cycMoment n (φ '' s) (ψ '' t) X
      = SphereLib.Analysis.cycMoment n s t
          (fun x y => Real.sqrt |φ' x| * Real.sqrt |ψ' y| * X (φ x) (ψ y)) := by
  dsimp only [SphereLib.Analysis.cycMoment]
  rw [tr2n n s t φ ψ φ' ψ'
      (fun u v => ∏ i : Fin n, X (u i) (v i) * X (u i) (v (finRotate n i)))
      hs ht hφ hψ hinjφ hinjψ]
  refine MeasureTheory.setIntegral_congr_fun
    ((MeasurableSet.pi Set.countable_univ (fun i _ => hs)).prod
      (MeasurableSet.pi Set.countable_univ (fun i _ => ht))) (fun w hw => ?_)
  have h := trWeight n φ ψ φ' ψ' X w
  rw [h]
  ring

/-! ## Transport of `hsNormSq` -/

theorem tr_hs (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t) :
    SphereLib.Analysis.hsNormSq (φ '' s) (ψ '' t) X
      = SphereLib.Analysis.hsNormSq s t
          (fun x y => Real.sqrt |φ' x| * Real.sqrt |ψ' y| * X (φ x) (ψ y)) := by
  dsimp only [SphereLib.Analysis.hsNormSq]
  rw [tr2 s t φ ψ φ' ψ' (fun u v => X u v ^ 2) hs ht hφ hψ hinjφ hinjψ]
  refine MeasureTheory.setIntegral_congr_fun (hs.prod ht) (fun p hp => ?_)
  have h1 : 0 ≤ |φ' p.1| := abs_nonneg _
  have h2 : 0 ≤ |ψ' p.2| := abs_nonneg _
  rw [mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

/-! ## Transport of `IsHS` -/

theorem tr_ishs (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t)
    (hφne : ∀ x ∈ s, φ' x ≠ 0) (hψne : ∀ y ∈ t, ψ' y ≠ 0) :
    (SphereLib.Analysis.IsHS (φ '' s) (ψ '' t) X ↔
      SphereLib.Analysis.IsHS s t
        (fun x y => Real.sqrt |φ' x| * Real.sqrt |ψ' y| * X (φ x) (ψ y))) := by
  let V := ℝ × ℝ
  let S : Set V := s ×ˢ t
  let f : V → V := Prod.map φ ψ
  let df : V → V →L[ℝ] V := fun p =>
    (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1)).prodMap
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2))
  let d : V → ENNReal := fun p => ENNReal.ofReal (|φ' p.1| * |ψ' p.2|)
  let μ : MeasureTheory.Measure V := MeasureTheory.volume.restrict S
  let μd : MeasureTheory.Measure V := μ.withDensity d
  let ρ : MeasureTheory.Measure S :=
    MeasureTheory.Measure.comap (↑) (MeasureTheory.volume.withDensity d)
  let root : V → ℝ := fun p => Real.sqrt (|φ' p.1| * |ψ' p.2|)
  let comp : V → ℝ := fun p => X (φ p.1) (ψ p.2)
  have hS : MeasurableSet S := hs.prod ht
  have hFder : ∀ p ∈ S, HasFDerivWithinAt f (df p) S p := by
    intro p hp
    have hfp : HasFDerivWithinAt φ (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1))
        (Prod.fst '' (s ×ˢ t)) p.1 :=
      (HasDerivWithinAt.hasFDerivWithinAt (hφ p.1 hp.1)).mono (Set.fst_image_prod_subset s t)
    have hhp : HasFDerivWithinAt ψ (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2))
        (Prod.snd '' (s ×ˢ t)) p.2 :=
      (HasDerivWithinAt.hasFDerivWithinAt (hψ p.2 hp.2)).mono (Set.snd_image_prod_subset s t)
    convert HasFDerivWithinAt.prodMap (p := p) hfp hhp using 1 <;> rfl
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    apply Prod.ext
    · exact hinjφ hp.1 hq.1 (congrArg Prod.fst hpq)
    · exact hinjψ hp.2 hq.2 (congrArg Prod.snd hpq)
  have hdet (p : V) : (df p).det = φ' p.1 * ψ' p.2 := by
    rw [ContinuousLinearMap.det]
    have hl : (df p).toLinearMap = LinearMap.prodMap
        (ContinuousLinearMap.toSpanSingleton ℝ (φ' p.1))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ' p.2)) := rfl
    rw [hl, LinearMap.det_prodMap, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      ContinuousLinearMap.det_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton]
  have hdens_eq : (fun p : V => ENNReal.ofReal |(df p).det|)
      = (fun p : V => ENNReal.ofReal (|φ' p.1| * |ψ' p.2|)) := by
    funext p
    rw [hdet, abs_mul]
  have hEmb : MeasurableEmbedding (S.domRestrict f) :=
    MeasureTheory.measurableEmbedding_of_fderivWithin hS hFder hinj
  have hpush : MeasureTheory.Measure.map (S.domRestrict f) ρ
      = MeasureTheory.volume.restrict (f '' S) := by
    have hlem : MeasureTheory.Measure.map (S.domRestrict f)
        (MeasureTheory.Measure.comap (↑) (MeasureTheory.volume.withDensity
          (fun p : V => ENNReal.ofReal |(df p).det|)))
        = MeasureTheory.volume.restrict (f '' S) :=
      MeasureTheory.restrict_map_withDensity_abs_det_fderiv_eq_addHaar
        (μ := MeasureTheory.volume) hS hFder hinj
    rw [hdens_eq] at hlem
    exact hlem
  have himg : f '' S = (φ '' s) ×ˢ (ψ '' t) := by
    dsimp [f, S]
    rw [Set.prodMap_image_prod]
  have hmapval : MeasureTheory.Measure.map (fun x : S => (x : V)) ρ = μd := by
    dsimp [ρ, μd, μ]
    rw [(MeasurableEmbedding.subtype_coe hS).map_comap, Subtype.range_coe,
      MeasureTheory.restrict_withDensity hS]
  have hdens : AEMeasurable d μ := by
    have hlem : AEMeasurable (fun p : V => ENNReal.ofReal |(df p).det|)
        (MeasureTheory.volume.restrict S) :=
      MeasureTheory.aemeasurable_ofReal_abs_det_fderivWithin
        (μ := MeasureTheory.volume) hS hFder
    rw [hdens_eq] at hlem
    exact hlem
  have hdnz : ∀ᵐ p ∂μ, d p ≠ 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem hS] with p hp
    simp [d, hφne p.1 hp.1, hψne p.2 hp.2]
  have hac₁ : MeasureTheory.Measure.AbsolutelyContinuous μd μ :=
    MeasureTheory.withDensity_absolutelyContinuous μ d
  have hac₂ : MeasureTheory.Measure.AbsolutelyContinuous μ μd :=
    MeasureTheory.withDensity_absolutelyContinuous' hdens hdnz
  have hrootAM : AEMeasurable root μ := by
    dsimp [root]
    have habs : AEMeasurable (fun p : V => |φ' p.1| * |ψ' p.2|) μ := by
      have ht := ENNReal.measurable_toReal.comp_aemeasurable hdens
      have heq : (fun p : V => |φ' p.1| * |ψ' p.2|) = ENNReal.toReal ∘ d := by
        funext p
        simp [d, ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact heq ▸ ht
    exact Real.continuous_sqrt.measurable.comp_aemeasurable habs
  have hrootSM : MeasureTheory.AEStronglyMeasurable root μ := hrootAM.aestronglyMeasurable
  have hrootne : ∀ p ∈ S, root p ≠ 0 := by
    intro p hp
    dsimp [root]
    exact (Real.sqrt_pos.2
      (mul_pos (abs_pos.mpr (hφne p.1 hp.1)) (abs_pos.mpr (hψne p.2 hp.2)))).ne'
  have hAEMmap :
      MeasureTheory.AEStronglyMeasurable (fun q : V => X q.1 q.2)
          (MeasureTheory.volume.restrict (f '' S)) ↔
        MeasureTheory.AEStronglyMeasurable (fun x : S => X (φ (x : V).1) (ψ (x : V).2)) ρ := by
    rw [← hpush]
    exact hEmb.aestronglyMeasurable_map_iff
  have hAEMsub :
      MeasureTheory.AEStronglyMeasurable (fun x : S => X (φ (x : V).1) (ψ (x : V).2)) ρ ↔
        MeasureTheory.AEStronglyMeasurable comp μd := by
    change MeasureTheory.AEStronglyMeasurable (fun x : S => comp x) ρ ↔
      MeasureTheory.AEStronglyMeasurable comp μd
    rw [← hmapval]
    exact (MeasurableEmbedding.subtype_coe hS).aestronglyMeasurable_map_iff
      (g := comp) |>.symm
  have hAEMdensity :
      MeasureTheory.AEStronglyMeasurable comp μd ↔
        MeasureTheory.AEStronglyMeasurable comp μ := by
    constructor
    · intro h
      exact MeasureTheory.AEStronglyMeasurable.mono_ac
        (ν := μ) (μ := μd) (f := comp) hac₂ h
    · intro h
      exact MeasureTheory.AEStronglyMeasurable.mono_ac
        (ν := μd) (μ := μ) (f := comp) hac₁ h
  have hAEMmul :
      MeasureTheory.AEStronglyMeasurable (fun p => root p * comp p) μ ↔
        MeasureTheory.AEStronglyMeasurable comp μ := by
    constructor
    · intro h
      have hdiv : MeasureTheory.AEStronglyMeasurable
          (fun p => root p * comp p / root p) μ := h.div₀ hrootSM
      apply hdiv.congr
      filter_upwards [MeasureTheory.ae_restrict_mem hS] with p hp
      simp [hrootne p hp]
    · intro h
      exact hrootSM.mul h
  have hAEM :
      MeasureTheory.AEStronglyMeasurable (fun q : V => X q.1 q.2)
          (MeasureTheory.volume.restrict ((φ '' s) ×ˢ (ψ '' t))) ↔
        MeasureTheory.AEStronglyMeasurable (fun p => root p * comp p) μ := by
    rw [← himg]
    exact hAEMmap.trans (hAEMsub.trans (hAEMdensity.trans hAEMmul.symm))
  have hint :
      MeasureTheory.Integrable (fun q : V => X q.1 q.2 ^ 2)
          (MeasureTheory.volume.restrict ((φ '' s) ×ˢ (ψ '' t))) ↔
        MeasureTheory.Integrable (fun p : V => (root p * comp p) ^ 2) μ := by
    rw [← himg]
    show MeasureTheory.IntegrableOn (fun q : V => X q.1 q.2 ^ 2) (f '' S) ↔
      MeasureTheory.IntegrableOn (fun p : V => (root p * comp p) ^ 2) S
    have h2 : ∀ p : V, (root p * comp p) ^ 2
        = |(df p).det| * X (f p).1 (f p).2 ^ 2 := by
      intro p
      have e : X (f p).1 (f p).2 = X (φ p.1) (ψ p.2) := rfl
      show (Real.sqrt (|φ' p.1| * |ψ' p.2|) * X (φ p.1) (ψ p.2)) ^ 2
        = |(df p).det| * X (f p).1 (f p).2 ^ 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _)), e, hdet, abs_mul]
      try ring
    rw [show (fun p : V => (root p * comp p) ^ 2)
        = (fun p : V => |(df p).det| * X (f p).1 (f p).2 ^ 2) from funext h2]
    have lem := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := MeasureTheory.volume) hS hFder hinj (fun q : V => X q.1 q.2 ^ 2)
    simpa only [smul_eq_mul] using lem
  have hmem :
      MeasureTheory.MemLp (fun q : V => X q.1 q.2) 2
          (MeasureTheory.volume.restrict ((φ '' s) ×ˢ (ψ '' t))) ↔
        MeasureTheory.MemLp (fun p : V => root p * comp p) 2 μ := by
    constructor
    · intro hg
      apply (MeasureTheory.memLp_two_iff_integrable_sq
        (hAEM.mp hg.aestronglyMeasurable)).2
      exact hint.mp ((MeasureTheory.memLp_two_iff_integrable_sq
        hg.aestronglyMeasurable).1 hg)
    · intro hf
      apply (MeasureTheory.memLp_two_iff_integrable_sq
        (hAEM.mpr hf.aestronglyMeasurable)).2
      exact hint.mpr ((MeasureTheory.memLp_two_iff_integrable_sq
        hf.aestronglyMeasurable).1 hf)
  dsimp only [SphereLib.Analysis.IsHS]
  have h2 : (fun p : V => root p * comp p)
      = fun p : ℝ × ℝ => Real.sqrt |φ' p.1| * Real.sqrt |ψ' p.2| * X (φ p.1) (ψ p.2) := by
    funext p
    dsimp [root, comp]
    rw [Real.sqrt_mul (abs_nonneg _)]
  rw [h2] at hmem
  exact hmem

/-! ## Partial inverse and helper congruences -/

noncomputable def trInv (φ : ℝ → ℝ) (s : Set ℝ) (u : ℝ) : ℝ :=
  Classical.epsilon (fun x : ℝ => x ∈ s ∧ φ x = u)

theorem trInv_spec (φ : ℝ → ℝ) (s : Set ℝ) {u : ℝ} (hu : ∃ x ∈ s, φ x = u) :
    trInv φ s u ∈ s ∧ φ (trInv φ s u) = u :=
  Classical.epsilon_spec hu

theorem trInv_eq {φ : ℝ → ℝ} {s : Set ℝ} (hinj : Set.InjOn φ s) {x : ℝ} (hx : x ∈ s) :
    trInv φ s (φ x) = x := by
  have hu : ∃ y ∈ s, φ y = φ x := ⟨x, hx, rfl⟩
  have h := trInv_spec φ s hu
  exact hinj h.1 hx h.2

theorem trMemLpCongr {f g : ℝ → ℝ} {μ : MeasureTheory.Measure ℝ} (h : f =ᵐ[μ] g) :
    MeasureTheory.MemLp f 2 μ ↔ MeasureTheory.MemLp g 2 μ :=
  MeasureTheory.memLp_congr_ae h

/-! ## The bilinear form identity -/

theorem trBil (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (F G : ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t) :
    (∫ p in s ×ˢ t,
        (Real.sqrt |φ' p.1| * F (φ p.1))
          * (Real.sqrt |φ' p.1| * Real.sqrt |ψ' p.2| * X (φ p.1) (ψ p.2))
          * (Real.sqrt |ψ' p.2| * G (ψ p.2)))
      = ∫ p in (φ '' s) ×ˢ (ψ '' t), F p.1 * X p.1 p.2 * G p.2 := by
  rw [tr2 s t φ ψ φ' ψ' (fun u v => F u * X u v * G v) hs ht hφ hψ hinjφ hinjψ]
  refine MeasureTheory.setIntegral_congr_fun (hs.prod ht) (fun p hp => ?_)
  have h1 : 0 ≤ |φ' p.1| := abs_nonneg _
  have h2 : 0 ≤ |ψ' p.2| := abs_nonneg _
  have e1 : Real.sqrt |φ' p.1| * Real.sqrt |φ' p.1| = |φ' p.1| := Real.mul_self_sqrt h1
  have e2 : Real.sqrt |ψ' p.2| * Real.sqrt |ψ' p.2| = |ψ' p.2| := Real.mul_self_sqrt h2
  calc (Real.sqrt |φ' p.1| * F (φ p.1))
        * (Real.sqrt |φ' p.1| * Real.sqrt |ψ' p.2| * X (φ p.1) (ψ p.2))
        * (Real.sqrt |ψ' p.2| * G (ψ p.2))
      = (Real.sqrt |φ' p.1| * Real.sqrt |φ' p.1|)
        * (Real.sqrt |ψ' p.2| * Real.sqrt |ψ' p.2|)
        * (F (φ p.1) * X (φ p.1) (ψ p.2) * G (ψ p.2)) := by ring
  _ = |φ' p.1| * |ψ' p.2| * (F (φ p.1) * X (φ p.1) (ψ p.2) * G (ψ p.2)) := by rw [e1, e2]
  _ = (F (φ p.1) * X (φ p.1) (ψ p.2) * G (ψ p.2)) * (|φ' p.1| * |ψ' p.2|) := by ring

/-! ## Transport of `FormBound` -/

theorem tr_form (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hφ : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hψ : ∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y)
    (hinjφ : Set.InjOn φ s) (hinjψ : Set.InjOn ψ t)
    (hφne : ∀ x ∈ s, φ' x ≠ 0) (hψne : ∀ y ∈ t, ψ' y ≠ 0) (c : ℝ) :
    (SphereLib.Analysis.FormBound (φ '' s) (ψ '' t) X c ↔
      SphereLib.Analysis.FormBound s t
        (fun x y => Real.sqrt |φ' x| * Real.sqrt |ψ' y| * X (φ x) (ψ y)) c) := by
  constructor
  · intro hFB
    intro f g hf hg
    let F : ℝ → ℝ := fun u => f (trInv φ s u) / Real.sqrt |φ' (trInv φ s u)|
    let G : ℝ → ℝ := fun v => g (trInv ψ t v) / Real.sqrt |ψ' (trInv ψ t v)|
    have hF1 : ∀ x ∈ s, Real.sqrt |φ' x| * F (φ x) = f x := by
      intro x hx
      have hi : trInv φ s (φ x) = x := trInv_eq hinjφ hx
      have hsq : Real.sqrt |φ' x| ≠ 0 :=
        (Real.sqrt_pos.2 (abs_pos.mpr (hφne x hx))).ne'
      dsimp [F]
      rw [hi, mul_comm, div_mul_cancel₀ (f x) hsq]
    have hG1 : ∀ y ∈ t, Real.sqrt |ψ' y| * G (ψ y) = g y := by
      intro y hy
      have hi : trInv ψ t (ψ y) = y := trInv_eq hinjψ hy
      have hsq : Real.sqrt |ψ' y| ≠ 0 :=
        (Real.sqrt_pos.2 (abs_pos.mpr (hψne y hy))).ne'
      dsimp [G]
      rw [hi, mul_comm, div_mul_cancel₀ (g y) hsq]
    have hPφ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main s φ φ' F hs hφ hinjφ hφne
    have hPψ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main t ψ ψ' G ht hψ hinjψ hψne
    have hmemF : MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (φ '' s)) := by
      apply hPφ.1.2
      refine (trMemLpCongr ?_).mpr hf
      filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
      exact hF1 x hx
    have hmemG : MeasureTheory.MemLp G 2 (MeasureTheory.volume.restrict (ψ '' t)) := by
      apply hPψ.1.2
      refine (trMemLpCongr ?_).mpr hg
      filter_upwards [MeasureTheory.ae_restrict_mem ht] with y hy
      exact hG1 y hy
    have hnormF : (∫ u in φ '' s, F u ^ 2) = ∫ x in s, f x ^ 2 := by
      rw [hPφ.2]
      refine MeasureTheory.setIntegral_congr_fun hs (fun x hx => ?_)
      have h1 : 0 ≤ |φ' x| := abs_nonneg _
      rw [← Real.sq_sqrt h1, ← mul_pow]
      exact congrArg (fun z => z ^ 2) (hF1 x hx)
    have hnormG : (∫ v in ψ '' t, G v ^ 2) = ∫ y in t, g y ^ 2 := by
      rw [hPψ.2]
      refine MeasureTheory.setIntegral_congr_fun ht (fun y hy => ?_)
      have h1 : 0 ≤ |ψ' y| := abs_nonneg _
      rw [← Real.sq_sqrt h1, ← mul_pow]
      exact congrArg (fun z => z ^ 2) (hG1 y hy)
    have hbil : (∫ p in s ×ˢ t, f p.1
          * (Real.sqrt |φ' p.1| * Real.sqrt |ψ' p.2| * X (φ p.1) (ψ p.2)) * g p.2)
        = ∫ p in (φ '' s) ×ˢ (ψ '' t), F p.1 * X p.1 p.2 * G p.2 := by
      rw [← trBil s t φ ψ φ' ψ' X F G hs ht hφ hψ hinjφ hinjψ]
      refine MeasureTheory.setIntegral_congr_fun (hs.prod ht) (fun p hp => ?_)
      rw [← hF1 p.1 hp.1, ← hG1 p.2 hp.2]
    have hineq := hFB F G hmemF hmemG
    rw [hnormF, hnormG] at hineq
    rw [hbil]
    exact hineq
  · intro hW
    intro F G hmemF hmemG
    let f : ℝ → ℝ := fun x => Real.sqrt |φ' x| * F (φ x)
    let g : ℝ → ℝ := fun y => Real.sqrt |ψ' y| * G (ψ y)
    have hmemf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict s) := by
      have hPφ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main s φ φ' F hs hφ hinjφ hφne
      exact hPφ.1.1 hmemF
    have hmemg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict t) := by
      have hPψ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main t ψ ψ' G ht hψ hinjψ hψne
      exact hPψ.1.1 hmemG
    have hnormf : (∫ x in s, f x ^ 2) = ∫ u in φ '' s, F u ^ 2 := by
      have hPφ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main s φ φ' F hs hφ hinjφ hφne
      rw [hPφ.2]
      refine MeasureTheory.setIntegral_congr_fun hs (fun x hx => ?_)
      have h1 : 0 ≤ |φ' x| := abs_nonneg _
      show (Real.sqrt |φ' x| * F (φ x)) ^ 2 = |φ' x| * F (φ x) ^ 2
      rw [mul_pow, Real.sq_sqrt h1]
    have hnormg : (∫ y in t, g y ^ 2) = ∫ v in ψ '' t, G v ^ 2 := by
      have hPψ := SphereLib.Analysis.Internal.KernelTransport.WeightedComposition.main t ψ ψ' G ht hψ hinjψ hψne
      rw [hPψ.2]
      refine MeasureTheory.setIntegral_congr_fun ht (fun y hy => ?_)
      have h1 : 0 ≤ |ψ' y| := abs_nonneg _
      show (Real.sqrt |ψ' y| * G (ψ y)) ^ 2 = |ψ' y| * G (ψ y) ^ 2
      rw [mul_pow, Real.sq_sqrt h1]
    have hbil : (∫ p in s ×ˢ t, f p.1
          * (Real.sqrt |φ' p.1| * Real.sqrt |ψ' p.2| * X (φ p.1) (ψ p.2)) * g p.2)
        = ∫ p in (φ '' s) ×ˢ (ψ '' t), F p.1 * X p.1 p.2 * G p.2 :=
      trBil s t φ ψ φ' ψ' X F G hs ht hφ hψ hinjφ hinjψ
    have hineq := hW f g hmemf hmemg
    rw [hnormf, hnormg] at hineq
    rw [← hbil]
    exact hineq

theorem main :
∀ (n : ℕ) (s t : Set ℝ) (φ ψ φ' ψ' : ℝ → ℝ) (X : ℝ → ℝ → ℝ), 1 ≤ n →
  MeasurableSet s → MeasurableSet t →
  (∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) → (∀ y ∈ t, HasDerivWithinAt ψ (ψ' y) t y) →
  Set.InjOn φ s → Set.InjOn ψ t → (∀ x ∈ s, φ' x ≠ 0) → (∀ y ∈ t, ψ' y ≠ 0) →
  let W : ℝ → ℝ → ℝ := fun x y => Real.sqrt |φ' x| * Real.sqrt |ψ' y| * X (φ x) (ψ y)
  SphereLib.Analysis.cycMoment n (φ '' s) (ψ '' t) X = SphereLib.Analysis.cycMoment n s t W ∧
  SphereLib.Analysis.hsNormSq (φ '' s) (ψ '' t) X = SphereLib.Analysis.hsNormSq s t W ∧
  (SphereLib.Analysis.IsHS (φ '' s) (ψ '' t) X ↔ SphereLib.Analysis.IsHS s t W) ∧
  ∀ c : ℝ, SphereLib.Analysis.FormBound (φ '' s) (ψ '' t) X c ↔ SphereLib.Analysis.FormBound s t W c := by
  intro n s t φ ψ φ' ψ' X hn hs ht hφ hψ hinjφ hinjψ hφne hψne
  dsimp only
  exact ⟨tr_cyc n s t φ ψ φ' ψ' X hs ht hφ hψ hinjφ hinjψ,
    tr_hs s t φ ψ φ' ψ' X hs ht hφ hψ hinjφ hinjψ,
    tr_ishs s t φ ψ φ' ψ' X hs ht hφ hψ hinjφ hinjψ hφne hψne,
    fun c => tr_form s t φ ψ φ' ψ' X hs ht hφ hψ hinjφ hinjψ hφne hψne c⟩


end SphereLib.Analysis.Internal.KernelTransport.Proof
