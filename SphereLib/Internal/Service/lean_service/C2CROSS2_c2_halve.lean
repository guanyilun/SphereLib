import Mathlib
import SphereLib.Internal.Service.Base
import SphereLib.Slepian.RegionCells
import SphereLib.Internal.Service.lean_service.C2CROSS2Defs
import SphereLib.Internal.Service.lean_service.COMPCROSS_whole
open Matrix
open SphereLib.Internal.Service.lean_service.C2CROSS2Defs

/-! leaf C2CROSS2_c2_halve of blueprint C2CROSS2 -/

namespace SphereLib.Internal.Service.lean_service.C2CROSS2_c2_halve

/- C2CROSS2_c2_halve: the ordered crossing integral with h = 1_Omega is half of c2Pair (1_Omega) g.

Strategy (blueprint hint "Symmetry"): for indicator values in {0,1},
  |chi x - chi y| = chi x * (1 - chi y) + chi y * (1 - chi x).
The first summand is the integrand F of the statement; the second is F with the two points
swapped.  The Fubini swap of the two (theta, phi) blocks (SphereLib.Staging.lean_service.
COMPCROSS_whole.comp_swap4) identifies their integrals, so c2Pair = 2 * (statement LHS).
All measure-theoretic glue is imported from COMPCROSS_whole (comp_swap4, comp_iter4,
comp_box2, comp_box4, comp_abs5, comp_ind_bound, comp_full_meas, comp_dist_swap). -/

noncomputable def c2h_chi (Omega : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  Omega.indicator (fun _ => (1 : ℝ))

noncomputable def c2h_sw (F : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun th ph th' ph' => F th' ph' th ph

noncomputable def c2h_F (Omega : Set (ℝ × ℝ)) (g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun th ph th' ph' => c2h_chi Omega (th, ph) * (1 - c2h_chi Omega (th', ph')) *
    g (SphereLib.Slepian.sphereDist th ph th' ph') * Real.sin th * Real.sin th'

noncomputable def c2h_K (Omega : Set (ℝ × ℝ)) (g : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun th ph th' ph' => g (SphereLib.Slepian.sphereDist th ph th' ph') *
    |c2h_chi Omega (th, ph) - c2h_chi Omega (th', ph')| * Real.sin th * Real.sin th'

noncomputable def c2h_I4 (F : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ th in (0 : ℝ)..Real.pi, ∫ ph in (0 : ℝ)..(2 * Real.pi),
    ∫ th' in (0 : ℝ)..Real.pi, ∫ ph' in (0 : ℝ)..(2 * Real.pi), F th ph th' ph'

-- |a - b| = a (1 - b) + b (1 - a) for indicators (values in {0, 1})
theorem c2h_ind_id (Omega : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    |Omega.indicator (fun _ => (1 : ℝ)) x - Omega.indicator (fun _ => (1 : ℝ)) y|
      = Omega.indicator (fun _ => (1 : ℝ)) x * (1 - Omega.indicator (fun _ => (1 : ℝ)) y)
        + Omega.indicator (fun _ => (1 : ℝ)) y * (1 - Omega.indicator (fun _ => (1 : ℝ)) x) := by
  by_cases hx : x ∈ Omega
  · by_cases hy : y ∈ Omega
    · rw [Set.indicator_of_mem hx (fun _ => (1 : ℝ)), Set.indicator_of_mem hy (fun _ => (1 : ℝ))]
      norm_num
    · rw [Set.indicator_of_mem hx (fun _ => (1 : ℝ)),
        Set.indicator_of_notMem hy (fun _ => (1 : ℝ))]
      norm_num
  · by_cases hy : y ∈ Omega
    · rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ)),
        Set.indicator_of_mem hy (fun _ => (1 : ℝ))]
      norm_num
    · rw [Set.indicator_of_notMem hx (fun _ => (1 : ℝ)),
        Set.indicator_of_notMem hy (fun _ => (1 : ℝ))]
      norm_num

-- Fubini swap of the two blocks, in the c2h_I4 packaging (COMPCROSS_whole.comp_swap4)
theorem c2h_I4_swap (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)) (M : ℝ)
    (hB : ∀ th ph th' ph', |F th ph th' ph'| ≤ M) :
    c2h_I4 F = c2h_I4 (c2h_sw F) :=
  SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_swap4 F hM M hB

-- additivity of the 4-fold integral, via the product form of COMPCROSS_whole.comp_iter4
theorem c2h_I4_add (F G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hMF : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2))
    (hMG : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2))
    (MF MG : ℝ) (hBF : ∀ th ph th' ph', |F th ph th' ph'| ≤ MF)
    (hBG : ∀ th ph th' ph', |G th ph th' ph'| ≤ MG) :
    c2h_I4 (fun th ph th' ph' => F th ph th' ph' + G th ph th' ph') = c2h_I4 F + c2h_I4 G := by
  have hF4 : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
        SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 F hMF MF hBF
  have hG4 : MeasureTheory.Integrable
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2)
      (MeasureTheory.Measure.prod SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
        SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box4 G hMG MG hBG
  have hFin : ∀ x : ℝ × ℝ,
      MeasureTheory.Integrable (fun y : ℝ × ℝ => F x.1 x.2 y.1 y.2)
        SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM := by
    intro x
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box2 (fun th' ph' => F x.1 x.2 th' ph')
      (by
        change Measurable (fun z : ℝ × ℝ => F x.1 x.2 z.1 z.2)
        have hz : Measurable (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by fun_prop
        have hcomp : (fun z : ℝ × ℝ => F x.1 x.2 z.1 z.2)
            = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => F w.1.1 w.1.2 w.2.1 w.2.2)
                ∘ (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by
          funext z; rfl
        rw [hcomp]; exact hMF.comp hz)
      MF (fun a b => hBF x.1 x.2 a b)
  have hGin : ∀ x : ℝ × ℝ,
      MeasureTheory.Integrable (fun y : ℝ × ℝ => G x.1 x.2 y.1 y.2)
        SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM := by
    intro x
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_box2 (fun th' ph' => G x.1 x.2 th' ph')
      (by
        change Measurable (fun z : ℝ × ℝ => G x.1 x.2 z.1 z.2)
        have hz : Measurable (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by fun_prop
        have hcomp : (fun z : ℝ × ℝ => G x.1 x.2 z.1 z.2)
            = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => G w.1.1 w.1.2 w.2.1 w.2.2)
                ∘ (fun z : ℝ × ℝ => ((x.1, x.2), z)) := by
          funext z; rfl
        rw [hcomp]; exact hMG.comp hz)
      MG (fun a b => hBG x.1 x.2 a b)
  have hkey : ∀ x : ℝ × ℝ,
      (∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 + G x.1 x.2 y.1 y.2
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
        = (∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
          + (∫ y : ℝ × ℝ, G x.1 x.2 y.1 y.2 ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    fun x => MeasureTheory.integral_add (hFin x) (hGin x)
  have hSF : MeasureTheory.SFinite SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM := by
    unfold SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
    infer_instance
  have hsumM : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      F w.1.1 w.1.2 w.2.1 w.2.2 + G w.1.1 w.1.2 w.2.1 w.2.2) := hMF.add hMG
  have hsumB : ∀ th ph th' ph',
      |F th ph th' ph' + G th ph th' ph'| ≤ MF + MG := by
    intro th ph th' ph'
    exact (abs_add_le _ _).trans (add_le_add (hBF th ph th' ph') (hBG th ph th' ph'))
  have hsum_iter : c2h_I4 (fun th ph th' ph' => F th ph th' ph' + G th ph th' ph')
      = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 + G x.1 x.2 y.1 y.2
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_iter4
      (fun th ph th' ph' => F th ph th' ph' + G th ph th' ph') hsumM (MF + MG) hsumB
  have hF_iter : c2h_I4 F = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2
      ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
      ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_iter4 F hMF MF hBF
  have hG_iter : c2h_I4 G = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, G x.1 x.2 y.1 y.2
      ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
      ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_iter4 G hMG MG hBG
  calc c2h_I4 (fun th ph th' ph' => F th ph th' ph' + G th ph th' ph')
      = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 + G x.1 x.2 y.1 y.2
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) := hsum_iter
    _ = (∫ x : ℝ × ℝ,
          (∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2 ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
          + (∫ y : ℝ × ℝ, G x.1 x.2 y.1 y.2 ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
        MeasureTheory.integral_congr_ae
          (MeasureTheory.ae_of_all (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
            (fun x => hkey x))
    _ = (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, F x.1 x.2 y.1 y.2
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM)
        + (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, G x.1 x.2 y.1 y.2
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM
          ∂SphereLib.Internal.Service.lean_service.COMPCROSS_whole.cboxM) :=
        MeasureTheory.integral_add
          (MeasureTheory.Integrable.integral_prod_left hF4)
          (MeasureTheory.Integrable.integral_prod_left hG4)
    _ = c2h_I4 F + c2h_I4 G := by
        rw [← hF_iter, ← hG_iter]

theorem main : ∀ (Ω : Set (ℝ × ℝ)) (g : ℝ → ℝ), MeasurableSet Ω → Measurable g → (∀ t, 0 ≤ g t) →
(∃ M, ∀ t, g t ≤ M) →
(∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
  ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
    Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
      g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ') =
  SphereLib.Internal.Service.lean_service.C2CROSS2Defs.c2Pair (Ω.indicator (fun _ => (1 : ℝ))) g / 2 := by
  intro Ω g hΩ hg hg0 hgB
  obtain ⟨M, hBg⟩ := hgB
  have hM0 : 0 ≤ M := le_trans (hg0 0) (hBg 0)
  have hgabs : ∀ t : ℝ, |g t| ≤ M := by
    intro t
    have h1 := hg0 t
    have h2 := hBg t
    rw [abs_of_nonneg h1]
    exact h2
  have hFmeas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2h_F Ω g w.1.1 w.1.2 w.2.1 w.2.2) :=
    SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_full_meas Ω g hg hΩ
  have hFbound : ∀ θ φ θ' φ', |c2h_F Ω g θ φ θ' φ'| ≤ M := by
    intro θ φ θ' φ'
    change |Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
        g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'| ≤ M
    exact SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_abs5
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω (θ, φ)).1
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_ind_bound Ω (θ', φ')).2
      (hgabs (SphereLib.Slepian.sphereDist θ φ θ' φ'))
      (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ') hM0
  have hSmeas : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      c2h_sw (c2h_F Ω g) w.1.1 w.1.2 w.2.1 w.2.2) := by
    have hcomp : (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2h_sw (c2h_F Ω g) w.1.1 w.1.2 w.2.1 w.2.2)
        = (fun w : (ℝ × ℝ) × (ℝ × ℝ) => c2h_F Ω g w.1.1 w.1.2 w.2.1 w.2.2) ∘ Prod.swap := by
      funext w; rfl
    rw [hcomp]; exact hFmeas.comp measurable_swap
  have hSbound : ∀ θ φ θ' φ', |c2h_sw (c2h_F Ω g) θ φ θ' φ'| ≤ M :=
    fun θ φ θ' φ' => hFbound θ' φ' θ φ
  have hpt : ∀ θ φ θ' φ', c2h_K Ω g θ φ θ' φ'
      = c2h_F Ω g θ φ θ' φ' + c2h_sw (c2h_F Ω g) θ φ θ' φ' := by
    intro θ φ θ' φ'
    change g (SphereLib.Slepian.sphereDist θ φ θ' φ')
        * |Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')|
        * Real.sin θ * Real.sin θ'
      = Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ'
        + Ω.indicator (fun _ => (1 : ℝ)) (θ', φ') * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ, φ)) *
          g (SphereLib.Slepian.sphereDist θ' φ' θ φ) * Real.sin θ' * Real.sin θ
    rw [c2h_ind_id Ω (θ, φ) (θ', φ')]
    rw [show SphereLib.Slepian.sphereDist θ' φ' θ φ = SphereLib.Slepian.sphereDist θ φ θ' φ' from
      (SphereLib.Internal.Service.lean_service.COMPCROSS_whole.comp_dist_swap θ φ θ' φ').symm]
    ring
  have hptK : c2h_K Ω g = fun θ φ θ' φ' =>
      c2h_F Ω g θ φ θ' φ' + c2h_sw (c2h_F Ω g) θ φ θ' φ' := by
    funext θ φ θ' φ'
    exact hpt θ φ θ' φ'
  have hL : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..Real.pi, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        Ω.indicator (fun _ => (1 : ℝ)) (θ, φ) * (1 - Ω.indicator (fun _ => (1 : ℝ)) (θ', φ')) *
          g (SphereLib.Slepian.sphereDist θ φ θ' φ') * Real.sin θ * Real.sin θ')
      = c2h_I4 (c2h_F Ω g) := rfl
  have hC2 : SphereLib.Internal.Service.lean_service.C2CROSS2Defs.c2Pair (Ω.indicator (fun _ => (1 : ℝ))) g
      = c2h_I4 (c2h_K Ω g) := rfl
  rw [hL, hC2]
  rw [hptK]
  rw [c2h_I4_add (c2h_F Ω g) (c2h_sw (c2h_F Ω g)) hFmeas hSmeas M M hFbound hSbound]
  rw [← c2h_I4_swap (c2h_F Ω g) hFmeas M hFbound]
  rw [← two_mul]
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (by ring)


end SphereLib.Internal.Service.lean_service.C2CROSS2_c2_halve
