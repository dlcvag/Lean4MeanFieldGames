# Fidelity Audit: `Box-Lebesgue-Criterion-Riemann-Integrability`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** None (`sources: []`, tagged `project-lemma`). Per `plan.md` section 7 (decided 22 November 2026 on project lemmas), a project lemma with no printed source may be approved if its Fidelity section says plainly that it has no printed source, carries the `project-lemma` tag, and the auditor verifies its truth with a proof sketch. (Friedman, *Foundations of Modern Analysis*, Theorem 2.11.1, is background only for the 1D interval case.)

- **Mathematical statement:** Let $\iota$ be a finite index set, $I = \prod_{i \in \iota} (l_i, u_i]$ a nondegenerate box in $\mathbb{R}^\iota$ ($l_i < u_i$), $\overline{I} = \prod_{i \in \iota} [l_i, u_i]$ its closure, and $f : \mathbb{R}^\iota \to \mathbb{R}$. Then $f$ is Riemann-integrable on $I$ if and only if $f(\overline{I})$ is bounded in $\mathbb{R}$ and $f$ is continuous within $\overline{I}$ at $\mathcal{L}^\iota$-almost every $x \in \overline{I}$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Lp.boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{ι : Type u_1}` | `typing` | Index type of the coordinate space $\mathbb{R}^\iota$. |
| `[Fintype ι]` | `ruled` | Finiteness of the index set $\iota$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{I : BoxIntegral.Box ι}` | `ruled` | Nondegenerate box $I = \prod_i (l_i, u_i]$ ($l_i < u_i$) in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{f : (ι → ℝ) → ℝ}` | `ruled` | Real-valued function on $\mathbb{R}^\iota$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for the project lemma)

- **Empty index set (`IsEmpty ι`):** $\mathbb{R}^\iota$ is a singleton, so $\overline{I}$ and $f(\overline{I})$ are singletons; every function is bounded, continuous everywhere, and Riemann-integrable on the singleton box.
- **($\Rightarrow$) Necessity:** Suppose $f$ is Riemann-integrable on $I$.
  - *Boundedness:* Pick a mesh $\delta > 0$ so that all Riemann sums of mesh $< \delta$ lie within $1$ of the integral, and fix a partition $\pi_0$ of $I$ with mesh $< \delta$. Every $x \in \overline{I}$ lies in $\overline{J}$ for some $J \in \pi_0$ (with $\operatorname{vol}(J) > 0$). Varying only the tag of $J$ to $x$ changes the Riemann sum by $(f(x) - f(t_J))\operatorname{vol}(J)$, which has magnitude $< 2$; hence $|f(x)| \le |f(t_J)| + 2/\min_{K \in \pi_0} \operatorname{vol}(K)$, proving `Bornology.IsBounded (f '' Box.Icc I)`.
  - *A.e. continuity within $\overline{I}$:* For each $n \ge 1$, the oscillation set $D_n = \{x \in \overline{I} : \operatorname{osc}_{\overline{I}}(f, x) \ge 1/n\}$ has Lebesgue measure $0$: given $\varepsilon > 0$, take a partition of mesh $< \delta$ where any two choices of tags yield Riemann sums differing by $< \varepsilon / (2n)$, and choose tags on each subbox $J$ meeting $D_n$ whose values differ by at least $1/(2n)$ to bound the total volume of those subboxes by $2\varepsilon$. Taking the countable union over $n \ge 1$ shows the discontinuity set of $f|_{\overline{I}}$ has measure $0$.
- **($\Leftarrow$) Sufficiency:** Suppose $f$ is bounded on $\overline{I}$ and continuous within $\overline{I}$ at $\mathcal{L}^\iota$-a.e. $x \in \overline{I}$. Since $\partial\overline{I}$ has measure $0$, the discontinuity set $D$ of $f|_{\overline{I}}$ has measure $0$. Given $\varepsilon > 0$ and a bound $|f| \le M$ on $\overline{I}$, cover $D$ by a countable (hence, on each compact exhaustion, or via Vitali/compactness for the closed oscillation sets $D_n$) collection of open boxes of total volume $< \varepsilon/(4M+1)$. On the compact complement in $\overline{I}$, $f$ is uniformly continuous within $\overline{I}$, so for sufficiently small mesh the upper and lower Darboux sums (and hence any two Riemann sums) differ by $< \varepsilon$. By Cauchy completeness of $\mathbb{R}$, $f$ is Riemann-integrable on $I$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants; the conclusion is an equivalence of propositions.

## 4. Source against note

- Front matter has `sources: []` and includes `"project-lemma"` in `tags`.
- Fidelity section explicitly states: "No source prints this result; it is a project lemma. The book cited above is background only."
- Complies fully with the 22 November 2026 ruling in `plan.md` section 7.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - Finite index set $\iota$ ↔ `{ι : Type u_1} [Fintype ι]`
  - Box $I = \prod_i (l_i, u_i]$ with $l_i < u_i$ ↔ `{I : BoxIntegral.Box ι}`
  - Closed box $\overline{I} = \prod_i [l_i, u_i]$ ↔ `BoxIntegral.Box.Icc I`
  - $f : \mathbb{R}^\iota \to \mathbb{R}$ ↔ `{f : (ι → ℝ) → ℝ}`
  - Riemann-integrable on $I$ ↔ `BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume`
  - $f(\overline{I})$ bounded in $\mathbb{R}$ ↔ `Bornology.IsBounded (f '' BoxIntegral.Box.Icc I)`
  - Continuous within $\overline{I}$ at $\mathcal{L}^\iota$-a.e. $x \in \overline{I}$ ↔ `∀ᵐ (x : ι → ℝ) ∂MeasureTheory.volume.restrict (BoxIntegral.Box.Icc I), ContinuousWithinAt f (BoxIntegral.Box.Icc I) x`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $\iota = \mathrm{Fin}\ 1$, $I = (0, 1]$: both sides hold for $f \equiv 0$ and both sides fail for $f(x) = 1/x(0)$ (unbounded on $[0,1]$).
- **Junk values:** No integral or derivative values appear in the statement; all components (`BoxIntegral.Integrable`, `Bornology.IsBounded`, `ContinuousWithinAt`) are predicates.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Full $d$-dimensional biconditional characterization of Riemann integrability on a box.
- **Known traps:** Continuity is `ContinuousWithinAt f (Box.Icc I)` and the measure is `volume.restrict (Box.Icc I)`, so values of $f$ outside $\overline{I}$ do not affect either side.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Lebesgue-Criterion-Riemann-Integrability` / `boxIntegrable_riemann_iff_isBounded_and_continuousWithinAt_ae`.
