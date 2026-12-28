# Fidelity Audit: `Box-Riemann-Integrable-Bounded-And-Continuous-AE`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** None (`sources: []`, tagged `project-lemma`). Per `plan.md` section 7 (decided 22 November 2026 on project lemmas), a project lemma with no printed source may be approved if its Fidelity section says plainly that it has no printed source, carries the `project-lemma` tag, and the auditor verifies its truth with a proof sketch.

- **Mathematical statements:** Let $\iota$ be a finite index set, $I = \prod_{i \in \iota} (l_i, u_i]$ a nondegenerate box in $\mathbb{R}^\iota$ ($l_i < u_i$), and $\overline{I} = \prod_{i \in \iota} [l_i, u_i]$.
  1. If $E$ is a real normed space and $f : \mathbb{R}^\iota \to E$ is Riemann-integrable on $I$, then $f(\overline{I})$ is bounded in $E$.
  2. If $f : \mathbb{R}^\iota \to \mathbb{R}$ is Riemann-integrable on $I$, then $f$ is continuous within $\overline{I}$ at $\mathcal{L}^\iota$-almost every $x \in \overline{I}$.

## 2. Table of binders and hypotheses

Both declarations (`isBounded_image_Icc_of_boxIntegrable_riemann` and `continuousWithinAt_ae_of_boxIntegrable_riemann`) use only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{ι : Type u_1}` (both) | `typing` | Index type of $\mathbb{R}^\iota$. |
| `[Fintype ι]` (both) | `ruled` | Finiteness of the index set in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{E : Type u_2}` (first) | `typing` | Codomain carrier type for boundedness. |
| `[NormedAddCommGroup E]` (first) | `ruled` | Normed additive group structure on $E$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `[NormedSpace ℝ E]` (first) | `ruled` | Real normed space structure on $E$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{I : BoxIntegral.Box ι}` (both) | `ruled` | Nondegenerate box $I = \prod_i (l_i, u_i]$ ($l_i < u_i$) in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `{f : (ι → ℝ) → E}` / `{f : (ι → ℝ) → ℝ}` | `ruled` | Function on $\mathbb{R}^\iota$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hf : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume)` (both) | `ruled` | Riemann integrability hypothesis on $I$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for both parts of the project lemma)

- **Empty index set (`IsEmpty ι`):** $\mathbb{R}^\iota$ is a singleton, so $\overline{I}$ and $f(\overline{I})$ are singletons; $f(\overline{I})$ is trivially bounded, and $f$ is trivially continuous everywhere.
- **Part 1 (`isBounded_image_Icc_of_boxIntegrable_riemann`):** By Riemann integrability, there exist $L \in E$ and $\delta > 0$ such that every Riemann tagged partition $\pi$ of $I$ with mesh $< \delta$ has $\|\sum_{J \in \pi} \operatorname{vol}(J) \cdot f(t_J) - L\| < 1$. Fix one such partition $\pi_0$ of $I$; every $J \in \pi_0$ has $\operatorname{vol}(J) > 0$. Any $x \in \overline{I}$ lies in $\overline{J}$ for some $J \in \pi_0$. Replacing only the tag $t_J$ of $J$ by $x$ keeps the partition valid with mesh $< \delta$ and changes the Riemann sum by $\operatorname{vol}(J) \cdot (f(x) - f(t_J))$, whose norm is $< 2$. Hence $\|f(x)\| \le \max_{K \in \pi_0} \|f(t_K)\| + 2 / \min_{K \in \pi_0} \operatorname{vol}(K)$ for all $x \in \overline{I}$, so $f(\overline{I})$ is bounded.
- **Part 2 (`continuousWithinAt_ae_of_boxIntegrable_riemann`):** For each $n \in \mathbb{N}$, let $D_n = \{x \in \overline{I} : \operatorname{osc}_{\overline{I}}(f, x) \ge 1/(n+1)\}$. Given $\varepsilon > 0$, choose $\delta > 0$ so that any two Riemann sums of mesh $< \delta$ differ by $< \varepsilon / (4(n+1))$, and fix a partition $\pi$ of $I$ of mesh $< \delta$. The finite union of boundary faces $\bigcup_{J \in \pi} \partial\overline{J}$ has $\mathcal{L}^\iota$-measure $0$. Every point of $D_n \setminus \bigcup_{J \in \pi} \partial\overline{J}$ lies in the interior of some $J \in \pi$, where $\sup_{\overline{J}} f - \inf_{\overline{J}} f \ge 1/(n+1)$. Choosing tags $s_J, t_J \in \overline{J}$ with $f(s_J) - f(t_J) \ge 1/(2(n+1))$ on those subboxes (and identical tags on all other subboxes) gives $\sum_{J} \operatorname{vol}(J) \le \varepsilon$. Thus $\mathcal{L}^\iota(D_n) = 0$. The discontinuity set of $f|_{\overline{I}}$ is $\bigcup_{n \in \mathbb{N}} D_n$, which therefore has $\mathcal{L}^\iota$-measure $0$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants in either conclusion; both conclusions are predicates (`Bornology.IsBounded` and `∀ᵐ ..., ContinuousWithinAt ...`).

## 4. Source against note

- Front matter has `sources: []` and includes `"project-lemma"` in `tags`.
- Fidelity section explicitly states: "No source prints this result; it is a project lemma. The book cited above is background only."
- Fidelity section accurately explains that the note covers two Lean declarations with different codomain hypotheses (arbitrary real normed space $E$ vs $\mathbb{R}$).
- Complies fully with the 22 November 2026 ruling in `plan.md` section 7.

## 5. Note against Lean

- Both parts of the Statement match their respective Lean declarations term-for-term:
  - First bullet (real normed space $E$, $f(\overline{I})$ bounded) ↔ `isBounded_image_Icc_of_boxIntegrable_riemann`.
  - Second bullet (real-valued $f$, $\mathcal{L}^\iota$-a.e. continuity within $\overline{I}$) ↔ `continuousWithinAt_ae_of_boxIntegrable_riemann`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Constant functions (and continuous functions) on any box $I$ satisfy `hf`, and both conclusions hold nontrivially.
- **Junk values:** No integral or derivative values appear in either statement; all predicates (`BoxIntegral.Integrable`, `Bornology.IsBounded`, `ContinuousWithinAt`) are genuine.
- **Definitions:** Only standard Mathlib definitions are used.
- **Readability:** Clear, standard mathematical language.
- **Weak targets:** Exact necessity directions of the $d$-dimensional Lebesgue criterion.
- **Known traps:** Continuity is `ContinuousWithinAt f (Box.Icc I)` with `volume.restrict (Box.Icc I)`, depending only on values of $f$ on $\overline{I}$.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Box-Riemann-Integrable-Bounded-And-Continuous-AE` or either of its Lean declarations.
