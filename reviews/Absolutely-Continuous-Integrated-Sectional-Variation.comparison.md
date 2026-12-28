# Fidelity Audit Comparison: `Absolutely-Continuous-Integrated-Sectional-Variation`

Verdict: PASS

## 1. Reconstructed Source Premises and Quantifiers (Before Reading Note or Lean)

From `evansgariepy` (*Measure Theory and Fine Properties of Functions*, Revised Edition, 2015), specifically §1.3 (Signed and vector Radon measures and total variation of density measures, pp. 25–26), §1.4 Theorem 1.22 (Fubini's and Tonelli's Theorems, pp. 30–31), §5.1 (Example on pp. 197–198 showing $\|Du\|(V) = \int_V |Df| \, dx$ when $Du = \mathcal{L}^n \lfloor Df$ for $Df \in L^1$), and §5.10.2 (Slicing of $BV$ functions on cylinders, Lemma 5.7 and Theorem 5.22, pp. 247–249):

- **Setting and quantifiers:** Let $(\Omega_1, \mu_1)$ and $(\Omega_2, \mu_2)$ be $\sigma$-finite measure spaces (specifically, the time interval $(0, T) \subset \mathbb{R}$ equipped with restricted 1D Lebesgue measure $\mu_1 = \mathcal{L}^1\lfloor_{(0, T)}$ and the $d$-dimensional spatial domain $\Omega_2 = \mathbb{T}^d$ equipped with normalized Haar measure $\mu_2 = \mu_{\mathbb{T}^d}$, with product cylinder measure $\mu = \mu_1 \otimes \mu_2$).
- **Premises:**
  1. $h \in L^1(\mu_1 \otimes \mu_2)$ is an integrable scalar density on the product space.
  2. $A \subset \mathbb{R}$ and $B \subset \Omega_2$ are measurable sets.
- **Conclusion:**
  Let $\nu = (\mu_1 \otimes \mu_2)\lfloor h$ be the signed measure with density $h$, and for each $x \in \Omega_2$, let $\nu_x = \mu_1 \lfloor h(\cdot, x)$ be the slice signed measure on $(0, T)$ (which is well-defined for $\mu_2$-a.e. $x$ since $h(\cdot, x) \in L^1(\mu_1)$ for $\mu_2$-a.e. $x$ by Fubini's theorem). Then the total variation $|\nu|$ on the measurable rectangle $A \times B$ equals the integral over $x \in B$ of the slice total variations $|\nu_x|(A)$:
  $$|\nu|(A \times B) = \int_B |\nu_x|(A) \, d\mu_2(x).$$

## 2. Comparison: Source vs. Vault Note vs. Lean / Challenge

### Vault Note (`vault/AnalysisBase/BoundedVariation/Absolutely-Continuous-Integrated-Sectional-Variation.md`)
- States that for an integrable function $h$ on the open-time cylinder $(0, T) \times \mathbb{T}^d$ equipped with $\mu_{d,T} = \mathcal{L}^1|_{(0,T)} \otimes \mu_{\mathbb{T}^d}$ and measurable sets $A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{T}^d$,
  $$\left|\mu_{d,T}\lfloor h\right|(A \times B) = \int_B \left|(\mathcal{L}^1|_{(0,T)})\lfloor h(\cdot, x)\right|(A) \, d\mu_{\mathbb{T}^d}(x).$$
- Matches the reconstructed source statement specialized to the project's canonical periodic cylinder $(0,T) \times \mathbb{T}^d$.

### Lean Challenge (`Challenges/AnalysisBase/BoundedVariation/Sectional.lean`)
```lean
theorem time_density_variation {d : ℕ} {T : ℝ}
    {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hi : Integrable h (cylinderMeasure d T))
    {A : Set ℝ} {B : Set (UnitAddTorus (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((cylinderMeasure d T).withDensityᵥ h).variation (A ×ˢ B) =
      ∫⁻ x in B,
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A
        ∂torusMeasure d
```

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `standing` | Spatial dimension of the unit torus $\mathbb{T}^d = \text{UnitAddTorus (Fin } d\text{)}$. |
| `{T : ℝ}` | `standing` | Time horizon defining the open time interval $(0, T) = \text{Ioo } 0\ T$. |
| `{h : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Real-valued scalar density function $h(t, x)$ on the cylinder, defined on the ambient type $\mathbb{R} \times \mathbb{T}^d$ per Decision D3 (`docs/SPEC_CHANGES.md`) and `section 14` of `plan.md`. |
| `(hi : Integrable h (cylinderMeasure d T))` | `source` | Integrability hypothesis $h \in L^1((0, T) \times \mathbb{T}^d, \mu_{d,T})$. |
| `{A : Set ℝ}` | `source` | Time subset $A \subseteq \mathbb{R}$. |
| `{B : Set (UnitAddTorus (Fin d))}` | `source` | Spatial subset $B \subseteq \mathbb{T}^d$. |
| `(hA : MeasurableSet A)` | `source` | Measurability of $A$. |
| `(hB : MeasurableSet B)` | `source` | Measurability of $B$. |

### Independent Proof Sketch for the Cylinder/Torus Formulation (`section 14` of `plan.md` & `SPEC_CHANGES`)
By definition, `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, which is a product of finite (hence $\sigma$-finite) measures. Since `hi : Integrable h (cylinderMeasure d T)`, Mathlib's lemma for the variation of `withDensityᵥ` (`variation_withDensityᵥ` / `SignedMeasure.variation_withDensityᵥ`) gives, for the measurable product set `hA.prod hB : MeasurableSet (A ×ˢ B)`,
$$((\text{cylinderMeasure } d\ T).\text{withDensityᵥ } h).\text{variation } (A \times^s B) = \int^- z \text{ in } A \times^s B, \|h(z)\|_+ \, \partial(\text{cylinderMeasure } d\ T).$$
By Tonelli's theorem on the restricted product measure `(cylinderMeasure d T).restrict (A ×ˢ B) = ((volume.restrict (Ioo 0 T)).restrict A).prod ((torusMeasure d).restrict B)` (`MeasureTheory.lintegral_prod_symm`), this equals
$$\int^- x \text{ in } B, \left(\int^- t \text{ in } A, \|h(t, x)\|_+ \, \partial(\text{volume.restrict (Ioo } 0\ T))\right) \partial(\text{torusMeasure } d).$$
Furthermore, by Fubini's theorem (`Integrable.prod_right_ae`), for `torusMeasure d`-almost every $x$, the slice `fun t => h (t, x)` is integrable with respect to `volume.restrict (Ioo 0 T)`. For every such $x$, `variation_withDensityᵥ` on `hA` yields
$$((\text{volume.restrict (Ioo } 0\ T)).\text{withDensityᵥ } (\text{fun } t \Rightarrow h(t, x))).\text{variation } A = \int^- t \text{ in } A, \|h(t, x)\|_+ \, \partial(\text{volume.restrict (Ioo } 0\ T)).$$
Using `setLIntegral_congr_fun_ae` over $B$, the outer `∫⁻ x in B, ... ∂torusMeasure d` agrees with the iterated lintegra, proving the identity.

## 4. Witness/Constant Dependencies and Definitions in Closure

- **Witness and constant dependencies:** None. The conclusion is an exact equality in `ℝ≥0∞`.
- **Definitions in closure:**
  - `AnalysisBase.Domains.torusMeasure`: `Measure.pi (fun _ => AddCircle.haarAddCircle)`, the normalized product Haar probability measure on `UnitAddTorus (Fin d)` (`lean/AnalysisBase/Spec/Domains/Torus.lean`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: `(volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, the product measure on `(0, T) × 𝕋^d` viewed on `ℝ × UnitAddTorus (Fin d)` (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`).
  - `MeasureTheory.Measure.withDensityᵥ` and `MeasureTheory.VectorMeasure.variation`: standard Mathlib definitions of the signed/vector measure with density and its total variation measure.

## 5. Vacuity, Junk Values, Readability, and Traps

- **Vacuity check:** For $T > 0$, `cylinderMeasure d T` has positive finite mass $T$, and `Integrable h (cylinderMeasure d T)` is inhabited by all $L^1$ functions on the cylinder.
- **Junk-value check:** In Mathlib, `μ.withDensityᵥ f` is defined to be `0` if `f` is not `μ`-integrable. On the `torusMeasure d`-null set of points $x \in B$ where `fun t => h (t, x)` fails to be integrable on `Ioo 0 T`, the integrand `((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A` evaluates to `(0 : SignedMeasure ℝ).variation A = 0`. Since the set of such $x$ has `torusMeasure d`-measure zero by `hi.prod_right_ae`, this junk value occurs only on a null set and does not affect the Lebesgue integral `∫⁻ x in B, ... ∂torusMeasure d`. Similarly, on the LHS, `hi : Integrable h (cylinderMeasure d T)` is explicitly assumed, so `(cylinderMeasure d T).withDensityᵥ h` is never in the non-integrable junk branch.
- **Readability and weak-target check:** The statement is concise, readable, and retains the full strength of the source identity for general measurable sets $A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{T}^d$.

## 6. Mechanical Checks (`mfg.py coherence`)

- Ran `python3 tools/mfg.py coherence`: `coherence: 244 notes, 0 problems` (no mechanical warnings).
