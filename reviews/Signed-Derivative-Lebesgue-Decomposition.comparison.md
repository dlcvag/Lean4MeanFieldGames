# Fidelity Audit Comparison: `Signed-Derivative-Lebesgue-Decomposition`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §1.6.2, Theorem 1.31 ("Radon–Nikodym / Lebesgue Decomposition", p. 52), and §5.1 ("Notation", pp. 196–197).
- **Source context and premises**:
  - Given a finite signed measure $\mu$ and a $\sigma$-finite positive measure $\rho$ on a measurable space $(\alpha, \mathcal{M})$.
- **Source conclusion and quantifiers**:
  - The Radon–Nikodym density $f_\mu = d\mu/d\rho$ is $\rho$-integrable ($f_\mu \in L^1(\rho)$),
  - $\mu = f_\mu \rho + \mu_s$, where $\mu_s$ is the singular part of $\mu$ with respect to $\rho$,
  - The variation $|\mu_s|$ is mutually singular with respect to $\rho$ ($|\mu_s| \perp \rho$),
  - The variation of the absolutely continuous signed measure $f_\mu \rho$ equals the positive measure $|f_\mu| \rho$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Signed-Derivative-Lebesgue-Decomposition.md`)**:
  States that for a measurable space $(X, \mathcal{A})$, a finite signed measure $\mu$ on $X$, and a $\sigma$-finite positive measure $\rho$ on $X$, with $f_\mu = d\mu/d\rho$ and singular part $\mu_s$: $f_\mu$ is $\rho$-integrable, $\mu = f_\mu \rho + \mu_s$, $|\mu_s| \perp \rho$, and $|f_\mu \rho| = |f_\mu| \rho$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean`)**:
  ```lean
  theorem signedMeasure_decomposition {α : Type*} [MeasurableSpace α]
      (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ] :
      Integrable (μ.rnDeriv ρ) ρ ∧
        μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ ∧
        (μ.singularPart ρ).variation ⟂ₘ ρ ∧
        (ρ.withDensityᵥ (μ.rnDeriv ρ)).variation =
          ρ.withDensity (fun x => ‖μ.rnDeriv ρ x‖ₑ)
  ```
- **Mathematical Fidelity & Independent Proof Sketch for General Setting (`plan.md` section 14)**:
  - For any measurable space $\alpha$, `μ : SignedMeasure α`, and `ρ : Measure α` with `[SigmaFinite ρ]`:
    1. `SignedMeasure.integrable_rnDeriv μ ρ` establishes `Integrable (μ.rnDeriv ρ) ρ`.
    2. `(SignedMeasure.rnDeriv_add_singularPart μ ρ).symm` establishes `μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ`.
    3. `SignedMeasure.mutuallySingular_singularPart μ ρ` gives `(μ.singularPart ρ).totalVariation ⟂ₘ ρ`, and `SignedMeasure.totalVariation_eq_variation` rewrites `(μ.singularPart ρ).totalVariation` to `(μ.singularPart ρ).variation`.
    4. `Measure.variation_withDensityᵥ (SignedMeasure.integrable_rnDeriv μ ρ)` establishes `(ρ.withDensityᵥ (μ.rnDeriv ρ)).variation = ρ.withDensity (fun x => ‖μ.rnDeriv ρ x‖ₑ)`.
  - Non-vacuity: $\mu = 0$ and $\rho = 0$ on any measurable space $\alpha$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `ruled` | General measurable space allowed by `plan.md` section 14 (no geometry enters; used for both Euclidean domains `E d` and the time-torus cylinder `ℝ × UnitAddTorus (Fin d)`), verified by proof sketch above. |
| `[MeasurableSpace α]` | `typing` | Measurable space structure on $\alpha$. |
| `(μ : SignedMeasure α)` | `source` | Finite signed measure $\mu$. |
| `(ρ : Measure α)` | `source` | Reference positive measure $\rho$. |
| `[SigmaFinite ρ]` | `source` | $\sigma$-finiteness of $\rho$, required for the Radon–Nikodym / Lebesgue decomposition. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a conjunction of four propositions depending on `α`, `μ`, and `ρ`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - Uses only Mathlib definitions: `MeasurableSpace`, `MeasureTheory.SignedMeasure`, `MeasureTheory.Measure`, `MeasureTheory.SigmaFinite`, `MeasureTheory.Integrable`, `MeasureTheory.SignedMeasure.rnDeriv`, `MeasureTheory.SignedMeasure.singularPart`, `MeasureTheory.Measure.withDensityᵥ`, `MeasureTheory.Measure.withDensity`, `MeasureTheory.VectorMeasure.variation`, `MeasureTheory.Measure.MutuallySingular` (`⟂ₘ`), `enorm` (`‖·‖ₑ`). No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
