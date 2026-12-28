# Fidelity Audit Comparison: `Vallee-Poussin`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Problem 23, question D1 (printed p. 468).

- **Measure space:** Let $(\Omega, \mathcal{M}, \mu)$ be a finite measure space ($\mu(\Omega) < \infty$).
- **Superlinear function:** Let $G : [0, \infty) \to [0, \infty)$ be a continuous function such that $\lim_{t \to \infty} \frac{G(t)}{t} = +\infty$.
- **Family and integral bound:** Let $(f_i)_{i \in \iota}$ be a family of functions in $L^1(\Omega, \mu)$ and let $C \in \mathbb{R}$ be a constant such that for all $i \in \iota$,
  $$\int_\Omega G(|f_i(x)|) \, d\mu(x) \le C.$$
- **Conclusion:** The family $(f_i)_{i \in \iota}$ is equi-integrable and bounded in $L^1(\Omega, \mu)$ (i.e., uniformly integrable in $L^1(\Omega, \mu)$).

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `typing` | Carrier type of the measure space. |
| `{_ : MeasurableSpace α}` | `typing` | Measurable space structure on `α`. |
| `{μ : Measure α}` | `source` | Measure on `α`. |
| `[IsFiniteMeasure μ]` | `source` | Standing assumption of Brezis Problem 23(D) that $\mu(\alpha) < \infty$. |
| `{ι : Type*}` | `source` | Index type of the family $(f_i)_{i \in \iota}$. |
| `{f : ι → α → ℝ}` | `source` | Indexed family of real-valued functions $(f_i)_{i \in \iota}$. |
| `(hf : ∀ i, Integrable (f i) μ)` | `source` | Hypothesis $f_i \in L^1(\mu)$ for every $i \in \iota$. |
| `{G : ℝ → ℝ}` | `source` | The superlinear function $G$ (extended to $\mathbb{R}$, restricted in use to $[0, \infty)$). |
| `(_hG0 : ∀ t, 0 ≤ t → 0 ≤ G t)` | `source` | Nonnegativity $G(t) \ge 0$ for $t \ge 0$. |
| `(_hGc : ContinuousOn G (Set.Ici 0))` | `source` | Continuity of $G$ on $[0, \infty)$. |
| `(hG : Tendsto (fun t => G t / t) atTop atTop)` | `source` | Superlinear growth $\lim_{t \to \infty} G(t)/t = +\infty$. |
| `{C : ℝ}` | `source` | Uniform upper bound constant $C$. |
| `(hC : ∀ i, ∫⁻ x, ENNReal.ofReal (G \lvert f i x \rvert) ∂μ ≤ ENNReal.ofReal C)` | `source` | Uniform bound $\int_\alpha G(\lvert f_i(x) \rvert) \, d\mu(x) \le C$ for all $i \in \iota$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `UniformIntegrable f 1 μ` is a `Prop` packaging uniform integrability and uniform $L^1(\mu)$ boundedness; no constants are hidden.
- **Vacuity and junk values:** Using the lower Lebesgue integral `∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C` avoids the Bochner integral junk-value trap (where a non-integrable $G(|f_i|)$ would have Bochner integral $0 \le C$). Since $G(t) \ge 0$ for $t \ge 0$ and $G$ is continuous on $[0, \infty)$, `ENNReal.ofReal (G |f i x|)` is a.e. measurable and equals the nonnegative extended value of $G(|f_i(x)|)$, so the bound $\le \text{ENNReal.ofReal } C < \infty$ genuinely forces $G(|f_i|) \in L^1(\mu)$ with integral at most $\max(C, 0)$.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Vallee-Poussin.md` matches `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le` and `Challenges.AnalysisBase.Lp.ValleePoussin` (first theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`MeasureTheory.IsFiniteMeasure`, `MeasureTheory.Integrable`, `ContinuousOn`, `Filter.Tendsto`, `MeasureTheory.lintegral`, `MeasureTheory.UniformIntegrable`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Vallee-Poussin`.
