# Fidelity Audit Comparison: `Signed-Derivative-Decomposition-Null-Sets`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §1.6.2, Theorem 1.31 ("Radon–Nikodym / Lebesgue Decomposition", p. 52), and §5.1 ("Notation", pp. 196–197).
- **Source context and premises**:
  - Given a finite signed measure $\mu$ and a $\sigma$-finite positive measure $\rho$, the Lebesgue decomposition writes $\mu = f_\mu \rho + \mu_s$ where $f_\mu = d\mu/d\rho \in L^1(\rho)$ and $\mu_s \perp \rho$.
  - Because $f_\mu \rho$ and $\mu_s$ are mutually singular, $|\mu| = |f_\mu \rho| + |\mu_s|$.
- **Source conclusion and quantifiers**:
  - For any subset $s$ with $|\mu|(s) = 0$, both $|\mu_s|(s) = 0$ and $|f_\mu \rho|(s) = 0$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Signed-Derivative-Decomposition-Null-Sets.md`)**:
  States that for a measurable space $(X, \mathcal{A})$, a finite signed measure $\mu$ on $X$, a $\sigma$-finite positive measure $\rho$ on $X$, and any $s \subseteq X$ (not necessarily measurable) with $|\mu|(s) = 0$, both the singular part $\mu_s$ and the absolutely continuous part $f_\mu \rho$ have zero variation on $s$: $|\mu_s|(s) = 0$ and $|f_\mu \rho|(s) = 0$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean`)**:
  ```lean
  theorem signedMeasure_decomposition_null {α : Type*} [MeasurableSpace α]
      (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
      {s : Set α} (hμ : μ.variation s = 0) :
      (μ.singularPart ρ).variation s = 0 ∧
        (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation s = 0
  ```
- **Mathematical Fidelity & Independent Proof Sketch for General Setting (`plan.md` section 14)**:
  - In Mathlib, `μ.variation` is a positive `Measure α` (evaluated on arbitrary sets $s \subseteq \alpha$ via its outer measure).
  - By `SignedMeasure.singularPart_le` / mutual singularity of `μ.singularPart ρ` and `ρ.withDensityᵥ (μ.rnDeriv ρ)`, the total variation measure `(μ.singularPart ρ).totalVariation` (which equals `(μ.singularPart ρ).variation` by `SignedMeasure.totalVariation_eq_variation`) is bounded above by `μ.totalVariation = μ.variation` as a `Measure α`, so `μ.variation s = 0` implies `(μ.singularPart ρ).variation s = 0` for any set $s \subseteq \alpha$.
  - Since `[SigmaFinite ρ]` holds, `SignedMeasure.rnDeriv_add_singularPart` gives `ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ = μ`, so `ρ.withDensityᵥ (μ.rnDeriv ρ) = μ - μ.singularPart ρ`. By subadditivity of variation (`VectorMeasure.variation_sub_le`), `(ρ.withDensityᵥ (μ.rnDeriv ρ)).variation s ≤ μ.variation s + (μ.singularPart ρ).variation s = 0 + 0 = 0`.
  - No measurability hypothesis on $s$ is needed because `Measure` inequalities hold on all subsets via the outer measure.
  - Non-vacuity: $\mu = 0$ and $s = \emptyset$ on any measurable space $\alpha$ with $\rho = 0$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `ruled` | General measurable space allowed by `plan.md` section 14 (no geometry enters; used for both Euclidean domains `E d` and the time-torus cylinder `ℝ × UnitAddTorus (Fin d)`), verified by proof sketch above. |
| `[MeasurableSpace α]` | `typing` | Measurable space structure on $\alpha$. |
| `(μ : SignedMeasure α)` | `source` | Finite signed measure $\mu$. |
| `(ρ : Measure α)` | `source` | Reference positive measure $\rho$. |
| `[SigmaFinite ρ]` | `source` | $\sigma$-finiteness of $\rho$, required for the Radon–Nikodym / Lebesgue decomposition. |
| `{s : Set α}` | `source` | Subset $s \subseteq \alpha$. |
| `(hμ : μ.variation s = 0)` | `source` | Hypothesis that $|\mu|(s) = 0$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a conjunction of two equalities in `ℝ≥0∞` depending on `α`, `μ`, `ρ`, and `s`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - Uses only Mathlib definitions: `MeasurableSpace`, `MeasureTheory.SignedMeasure`, `MeasureTheory.Measure`, `MeasureTheory.SigmaFinite`, `MeasureTheory.VectorMeasure.variation`, `MeasureTheory.SignedMeasure.singularPart`, `MeasureTheory.SignedMeasure.rnDeriv`, `MeasureTheory.Measure.withDensityᵥ`. No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
