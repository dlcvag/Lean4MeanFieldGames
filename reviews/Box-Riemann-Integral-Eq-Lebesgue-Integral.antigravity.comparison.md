# Fidelity Audit: `Box-Riemann-Integral-Eq-Lebesgue-Integral`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** None (`sources: []`, tagged `project-lemma`). Per `plan.md` section 7 (decided 22 November 2026 on project lemmas), a project lemma with no printed source may be approved if its Fidelity section says plainly that it has no printed source, carries the `project-lemma` tag, and the auditor verifies its truth with a proof sketch. (Friedman, *Foundations of Modern Analysis*, Theorem 2.11.2, is background only for the 1D interval case.)

- **Mathematical statement:** Let $\iota$ be a finite index set, $I = \prod_{i \in \iota} (l_i, u_i]$ a nondegenerate box in $\mathbb{R}^\iota$ ($l_i < u_i$), $\overline{I} = \prod_{i \in \iota} [l_i, u_i]$, and $f : \mathbb{R}^\iota \to \mathbb{R}$ Riemann-integrable on $I$. Then $f$ is Lebesgue-integrable on $\overline{I}$, and the Riemann integral of $f$ over $I$ equals the Lebesgue integral $\int_{\overline{I}} f(x)\,dx$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{ι : Type u_1}` | `typing` | Index type of $\mathbb{R}^\iota$. |
| `[Fintype ι]` | `ruled` | Finiteness of the index set in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{I : BoxIntegral.Box ι}` | `ruled` | Nondegenerate box $I = \prod_i (l_i, u_i]$ ($l_i < u_i$) in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{f : (ι → ℝ) → ℝ}` | `ruled` | Real-valued function on $\mathbb{R}^\iota$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume)` | `ruled` | Riemann integrability hypothesis on $I$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for the project lemma)

- **Empty index set (`IsEmpty ι`):** $\mathbb{R}^\iota$ is a singleton of Lebesgue measure $1$; $f$ is trivially integrable on $\overline{I}$ and both integrals equal $f(0)$.
- **General finite $\iota$:** By `Box-Riemann-Integrable-Bounded-And-Continuous-AE`, $f$ is bounded on $\overline{I}$ (say $|f| \le M$ on $\overline{I}$) and continuous within $\overline{I}$ at $\mathcal{L}^\iota$-a.e. $x \in \overline{I}$. Since $\overline{I}$ is compact (hence has finite measure) and $f$ is bounded and a.e. continuous on $\overline{I}$, $f$ is a.e. measurable and bounded on $\overline{I}$, so `IntegrableOn f (Box.Icc I) volume` holds. Take a sequence of tagged partitions $\pi_k$ of $I$ with mesh $\to 0$, and let $s_k$ be the step function equal to $f(t_J)$ on each $J \in \pi_k$. Then $|s_k| \le M$ on $I$, $\int_{\overline{I}} s_k = \sum_{J \in \pi_k} f(t_J)\operatorname{vol}(J)$ (the Riemann sum, since $\partial\overline{I}$ and subbox boundaries have measure $0$), and $s_k(x) \to f(x)$ at every continuity point $x \in \operatorname{int}(\overline{I})$ (hence a.e. on $\overline{I}$). By Dominated Convergence, $\int_{\overline{I}} s_k \to \int_{\overline{I}} f$, while by Riemann integrability the Riemann sums converge to `BoxIntegral.integral I Riemann f volume`. Uniqueness of limits gives equality of the two integrals.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants; the conclusion is the conjunction of Lebesgue integrability on $\overline{I}$ and equality of the two integrals.

## 4. Source against note

- Front matter has `sources: []` and includes `"project-lemma"` in `tags`.
- Fidelity section explicitly states: "No source prints this result; it is a project lemma. The book cited above is background only."
- Complies fully with the 22 November 2026 ruling in `plan.md` section 7.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - Finite index set $\iota$, box $I$, closed box $\overline{I}$, $f : \mathbb{R}^\iota \to \mathbb{R}$, Riemann-integrable on $I$ ↔ `{ι : Type u_1} [Fintype ι] {I : BoxIntegral.Box ι} {f : (ι → ℝ) → ℝ} (hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume)`.
  - $f$ is Lebesgue-integrable on $\overline{I}$ ↔ `MeasureTheory.IntegrableOn f (BoxIntegral.Box.Icc I) MeasureTheory.volume`.
  - $\int_I f\,d\mathrm{vol} = \int_{\overline{I}} f(x)\,dx$ ↔ `BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume = ∫ (x : ι → ℝ) in BoxIntegral.Box.Icc I, f x`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $\iota = \mathrm{Fin}\ 1$, $I = (0, 1]$, $f \equiv 1$: `hf` holds, `IntegrableOn` holds, and both integrals equal $1$.
- **Junk values:** Both integrals are certified genuine: `hf` guarantees the Riemann box integral is not a junk default, and the first conjunct `IntegrableOn f (Box.Icc I) volume` guarantees the Lebesgue integral is not a junk default.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear, standard mathematical language.
- **Weak targets:** Full $d$-dimensional consistency theorem between Riemann and Lebesgue integrals on boxes.
- **Known traps:** None triggered.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Riemann-Integral-Eq-Lebesgue-Integral` / `integrableOn_and_boxIntegral_eq_of_riemannIntegrable`.
