# Fidelity Audit: `Hilbert-Schmidt-Abstract-Compact`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** None (`sources: []`, tagged `project-lemma`). Per `plan.md` section 7 (decided 22 November 2026 on project lemmas), a project lemma with no printed source may be approved if its Fidelity section says plainly that it has no printed source, carries the `project-lemma` tag, and the auditor verifies its truth with a proof sketch.

- **Mathematical statement:** Let $H$ be a real Hilbert space, $\iota$ an arbitrary index set, $(b_i)_{i \in \iota}$ a Hilbert basis of $H$, and $T : H \to H$ a bounded linear operator such that $(\|T b_i\|^2)_{i \in \iota}$ is summable. Then $T$ is a compact operator (the image of some neighborhood of $0$ is relatively compact).

## 2. Table of binders and hypotheses

The statement `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis` uses only Mathlib types and predicates (no project-defined structures):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{H : Type u_1}` | `typing` | Carrier type of the Hilbert space. |
| `{ι : Type u_2}` | `typing` | Index type for the Hilbert basis. |
| `[NormedAddCommGroup H]` | `ruled` | Real Hilbert space structure for the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `[InnerProductSpace ℝ H]` | `ruled` | Real inner product space structure for the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `[CompleteSpace H]` | `ruled` | Completeness of $H$ for the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(T : H →L[ℝ] H)` | `ruled` | Bounded linear operator $T : H \to H$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(b : HilbertBasis ι ℝ H)` | `ruled` | Hilbert basis $(b_i)_{i \in \iota}$ of $H$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(h_sum : Summable fun i => ‖T (b i)‖ ^ 2)` | `ruled` | Hilbert–Schmidt summability hypothesis $\sum_{i \in \iota} \|T b_i\|^2 < \infty$ in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for the project lemma)

For each finite subset $F \subseteq \iota$, define the finite-rank continuous linear operator $T_F : H \to_L H$ by $T_F(x) = \sum_{i \in F} \langle b_i, x \rangle T(b_i)$. For every $x \in H$, the Hilbert basis expansion $x = \sum_{i \in \iota} \langle b_i, x \rangle b_i$ converges unconditionally in norm, so by continuity of $T$,
$$(T - T_F)(x) = \sum_{i \notin F} \langle b_i, x \rangle T(b_i).$$
For any finite $G \subseteq \iota \setminus F$, the triangle inequality, Cauchy–Schwarz, and Parseval's identity give
$$\left\|\sum_{i \in G} \langle b_i, x \rangle T(b_i)\right\| \le \left(\sum_{i \in G} |\langle b_i, x \rangle|^2\right)^{1/2} \left(\sum_{i \in G} \|T(b_i)\|^2\right)^{1/2} \le \|x\| \left(\sum_{i \notin F} \|T(b_i)\|^2\right)^{1/2}.$$
Passing to the limit over finite $G \subseteq \iota \setminus F$ gives $\|T - T_F\| \le \left(\sum_{i \notin F} \|T(b_i)\|^2\right)^{1/2}$. Because $(\|T(b_i)\|^2)_{i \in \iota}$ is summable, for every $\varepsilon > 0$ there is a finite $F \subseteq \iota$ with $\|T - T_F\| < \varepsilon$. Each $T_F$ has finite-dimensional range and is therefore a compact operator; since the set of compact operators is closed in the operator norm topology on $H \to_L H$, $T$ is compact. This holds for arbitrary $\iota$ (including empty, finite, or uncountable) and without assuming separability of $H$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants in the conclusion; `IsCompactOperator ⇑T` is a predicate on `T`.

## 4. Source against note

- Front matter has `sources: []` and includes `"project-lemma"` in `tags`.
- Fidelity section explicitly states: "No source prints this result; it is a project lemma. The book cited above is background only."
- Complies fully with the 22 November 2026 ruling in `plan.md` section 7.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - Real Hilbert space $H$ ↔ `{H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`
  - Index set $\iota$ and Hilbert basis $(b_i)_{i \in \iota}$ ↔ `{ι : Type u_2} (b : HilbertBasis ι ℝ H)`
  - Bounded linear operator $T : H \to H$ ↔ `(T : H →L[ℝ] H)`
  - Family $(\|T b_i\|^2)_{i \in \iota}$ is summable ↔ `(h_sum : Summable fun i => ‖T (b i)‖ ^ 2)`
  - $T$ is a compact operator (image of some neighborhood of $0$ is relatively compact) ↔ `IsCompactOperator ⇑T`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $H = \mathbb{R}$, $\iota = \mathrm{Unit}$, standard basis $b$, and $T = \mathrm{id}$.
- **Junk values:** `Summable` is genuine unconditional summability (no `tsum` default-zero trap), and `IsCompactOperator` is a predicate.
- **Definitions:** Only standard Mathlib definitions are used (`HilbertBasis`, `ContinuousLinearMap`, `Summable`, `IsCompactOperator`).
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Exact abstract Hilbert–Schmidt compactness theorem, valid without separability assumptions.
- **Known traps:** None triggered.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `Hilbert-Schmidt-Abstract-Compact` / `isCompactOperator_of_summable_norm_sq_hilbertBasis`.
