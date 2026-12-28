# Fidelity Audit Comparison: `Vallee-Poussin-Converse`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Problem 23, question D2 (printed p. 469).

- **Measure space:** Let $(\Omega, \mathcal{M}, \mu)$ be a finite measure space ($\mu(\Omega) < \infty$).
- **Family and uniform integrability hypothesis:** Let $(f_i)_{i \in \iota}$ be a family of functions in $L^1(\Omega, \mu)$ that is equi-integrable and bounded in $L^1(\Omega, \mu)$ (i.e., uniformly integrable in $L^1(\Omega, \mu)$).
- **Conclusion:** There exist a nonnegative, convex, (strictly) increasing function $G : [0, \infty) \to [0, \infty)$ satisfying $\lim_{t \to \infty} \frac{G(t)}{t} = +\infty$ and a constant $C \in \mathbb{R}$ such that for all $i \in \iota$,
  $$\int_\Omega G(|f_i(x)|) \, d\mu(x) \le C.$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `typing` | Carrier type of the measure space. |
| `{_ : MeasurableSpace α}` | `typing` | Measurable space structure on `α`. |
| `{μ : Measure α}` | `source` | Measure on `α`. |
| `[IsFiniteMeasure μ]` | `source` | Standing assumption of Brezis Problem 23(D) that $\mu(\alpha) < \infty$. |
| `{ι : Type*}` | `source` | Index type of the family $(f_i)_{i \in \iota}$. |
| `{f : ι → α → ℝ}` | `source` | Indexed family of real-valued functions $(f_i)_{i \in \iota}$. |
| `(hf : ∀ i, Integrable (f i) μ)` | `source` | Hypothesis $f_i \in L^1(\mu)$ for every $i \in \iota$. |
| `(hui : UniformIntegrable f 1 μ)` | `source` | Uniform integrability and $L^1(\mu)$ boundedness of the family $(f_i)_{i \in \iota}$. |

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The existential witnesses `G : ℝ → ℝ` and `C : ℝ` are quantified outside `∀ i : ι`, so a single function $G$ and a single uniform constant $C$ serve for the entire family $(f_i)_{i \in \iota}$, matching Brezis. Moreover, requiring `StrictMonoOn G (Set.Ici 0)` strengthens Brezis's increasing condition without any loss of generality (and since $G$ is convex and strictly increasing on $[0, \infty)$ with finite values, it is automatically continuous on $(0, \infty)$ and Borel measurable on $[0, \infty)$).
- **Vacuity and junk values:** Using the lower Lebesgue integral `∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C` avoids the Bochner integral junk-value trap. Because $G(t) \ge 0$ for all $t \ge 0$ (`∀ t, 0 ≤ t → 0 ≤ G t`), `ENNReal.ofReal (G |f i x|)` never truncates negative values to zero, and because $G$ is strictly increasing on $[0, \infty)$ and $f_i$ is measurable, `ENNReal.ofReal (G |f i x|)` is a.e. measurable.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Vallee-Poussin-Converse.md` matches `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable` and `Challenges.AnalysisBase.Lp.ValleePoussin` (second theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`MeasureTheory.IsFiniteMeasure`, `MeasureTheory.Integrable`, `MeasureTheory.UniformIntegrable`, `ConvexOn`, `StrictMonoOn`, `Filter.Tendsto`, `MeasureTheory.lintegral`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Vallee-Poussin-Converse`.
