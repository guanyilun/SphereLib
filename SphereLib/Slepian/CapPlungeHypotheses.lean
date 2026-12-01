import SphereLib.Slepian.CapBlocks

/-!
# The analytic inputs of the fixed-cap plunge law, as named hypotheses (Stage B)

The fixed-cap law `plungeCount Θ L ε / (L log L) → (2/π²) sin Θ log((1-ε)/ε)` follows from four inputs about the
blocks of `CapBlocks.lean`.  Each is stated here as a proposition, so that the gluing argument can be checked in Lean
now and each input proved (or cited) separately.

* `SpectrumInUnit`: every block's eigenvalues lie in `[0, 1]` (orthonormality of `P̄_l^m` on `[-1,1]`; to prove).
* `BulkCountLaw`: uniformly over the bulk orders `m ≤ (1-δ) L sin Θ`, `blockPlunge / log L → log((1-ε)/ε) / π²`
  (the claimed proof's steps 2-4: threshold shift, WKB on the collar, the one-cut model and its Landau–Widom count).
* `TotalVarianceLaw`: `totalVariance / (L log L) → sin Θ / π²` (step 5, the spherical variance budget).
* `BulkVarianceLaw`: uniformly over the bulk, `blockVariance / log L → 1/(2π²)` (steps 3-4).
-/

namespace SphereLib.Slepian

def SpectrumInUnit (Θ : ℝ) : Prop :=
  ∀ (L m : ℕ) (i : Fin (L + 1 - m)),
    0 ≤ (capBlock_isHermitian Θ L m).eigenvalues i ∧ (capBlock_isHermitian Θ L m).eigenvalues i ≤ 1

def BulkCountLaw (Θ ε : ℝ) : Prop :=
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |(blockPlunge Θ L m ε : ℝ) / Real.log L - Real.log ((1 - ε) / ε) / Real.pi ^ 2| ≤ η

def TotalVarianceLaw (Θ : ℝ) : Prop :=
  Filter.Tendsto (fun L : ℕ => totalVariance Θ L / (L * Real.log L)) Filter.atTop
    (nhds (Real.sin Θ / Real.pi ^ 2))

def BulkVarianceLaw (Θ : ℝ) : Prop :=
  ∀ δ > 0, ∀ η > 0, ∀ᶠ L : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * Real.sin Θ * L →
    |blockVariance Θ L m / Real.log L - 1 / (2 * Real.pi ^ 2)| ≤ η

end SphereLib.Slepian
