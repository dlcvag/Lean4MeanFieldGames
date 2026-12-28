# Fidelity Audit Comparison: `Signed-Derivative-Lebesgue-Decomposition-Uniqueness`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §1.6.2, Theorem 1.31 and Definition 1.23 ("Radon–Nikodym / Lebesgue Decomposition", p. 52), and §5.1 ("Notation", pp. 196–197).
- **Source context and premises**:
  - Given a finite signed measure $\mu$ and a $\sigma$-finite positive measure $\rho$ on a measurable space $(\alpha, \mathcal{M})$, suppose $f : \alpha \to \mathbb{R}$ is $\rho$-integrable ($f \in L^1(\rho)$), $\nu$ is a finite signed measure whose variation $|\nu|$ is mutually singular with respect to $\rho$ ($|\nu| \perp \rho$), and $\mu = f \rho + \nu$.
- **Source conclusion and quantifiers**:
  - The Lebesgue decomposition is unique: $f = d\mu/d\rho$ $\rho$-almost everywhere, and $\nu$ equals the canonical singular part $\mu_s$ of $\mu$ with respect to $\rho$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Signed-Derivative-Lebesgue-Decomposition-Uniqueness.md`)**:
  States that for a measurable space $(X, \mathcal{A})$, a finite signed measure $\mu$ on $X$, a $\sigma$-finite positive measure $\rho$ on $X$, a $\rho$-integrable function $f : X \to \mathbb{R}$, and a finite signed measure $\nu$ with $|\nu| \perp \rho$ such that $\mu = f \rho + \nu$, we have $f = f_\mu$ $\rho$-almost everywhere and $\nu = \mu_s$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean`)**:
  ```lean
  theorem signedMeasure_decomposition_unique {α : Type*} [MeasurableSpace α]
      (μ : SignedMeasure α) (ρ : Measure α) [SigmaFinite ρ]
      {f : α → ℝ} {ν : SignedMeasure α} (hf : Integrable f ρ)
      (hν : ν.variation ⟂ₘ ρ) (hμ : μ = ρ.withDensityᵥ f + ν) :
      f =ᵐ[ρ] μ.rnDeriv ρ ∧ ν = μ.singularPart ρ
  ```
- **Mathematical Fidelity & Independent Proof Sketch for General Setting (`plan.md` section 14)**:
  - For any measurable space $\alpha$, `μ, ν : SignedMeasure α`, `ρ : Measure α` with `[SigmaFinite ρ]`, and `f : α → ℝ` with `hf : Integrable f ρ`:
    - Rewriting `hν : ν.variation ⟂ₘ ρ` via `SignedMeasure.totalVariation_eq_variation` gives `ν ⟂ᵥ ρ` (`ν.totalVariation ⟂ₘ ρ`).
    - Since `μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ` and `μ = ρ.withDensityᵥ f + ν`, the difference `ρ.withDensityᵥ f - ρ.withDensityᵥ (μ.rnDeriv ρ) = μ.singularPart ρ - ν` is both absolutely continuous with respect to $\rho$ and mutually singular with respect to $\rho$, hence zero.
    - Therefore `ν = μ.singularPart ρ` (`SignedMeasure.eq_singularPart`) and `f =ᵐ[ρ] μ.rnDeriv ρ` (`SignedMeasure.ae_eq_rnDeriv`).
  - Non-vacuity: $\mu = 0$, $\rho = 0$, $f = 0$, and $\nu = 0$ on any measurable space $\alpha$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `ruled` | General measurable space allowed by `plan.md` section 14 (no geometry enters; used for both Euclidean domains `E d` and the time-torus cylinder `ℝ × UnitAddTorus (Fin d)`), verified by proof sketch above. |
| `[MeasurableSpace α]` | `typing` | Measurable space structure on $\alpha$. |
| `(μ : SignedMeasure α)` | `source` | Finite signed measure $\mu$. |
| `(ρ : Measure α)` | `source` | Reference positive measure $\rho$. |
| `[SigmaFinite ρ]` | `source` | $\sigma$-finiteness of $\rho$, required for the Radon–Nikodym / Lebesgue decomposition. |
| `{f : α → ℝ}` | `source` | Candidate Radon–Nikodym density $f$. |
| `{ν : SignedMeasure α}` | `source` | Candidate singular part $\nu$. |
| `(hf : Integrable f ρ)` | `source` | Hypothesis that $f \in L^1(\rho)$. |
| `(hν : ν.variation ⟂ₘ ρ)` | `source` | Hypothesis that $|\nu| \perp \rho$. |
| `(hμ : μ = ρ.withDensityᵥ f + ν)` | `source` | Hypothesis that $\mu = f \rho + \nu$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a conjunction of two propositions depending on `α`, `μ`, `ρ`, `f`, and `ν`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - Uses only Mathlib definitions: `MeasurableSpace`, `MeasureTheory.SignedMeasure`, `MeasureTheory.Measure`, `MeasureTheory.SigmaFinite`, `MeasureTheory.Integrable`, `MeasureTheory.VectorMeasure.variation`, `MeasureTheory.Measure.MutuallySingular` (`⟂ₘ`), `MeasureTheory.Measure.withDensityᵥ`, `Filter.EventuallyEq` (`=ᵐ[...]`), `MeasureTheory.SignedMeasure.rnDeriv`, `MeasureTheory.SignedMeasure.singularPart`. No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
