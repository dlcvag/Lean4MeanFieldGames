# Audit comparison: `Caratheodory-Jointly-Measurable`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter VIII, §1.3, Definition 1.2 and Proposition 1.1 (printed p. 234), with standing setting $\Omega \subseteq \mathbb{R}^n$ (p. 231) and Definition 1.1 (p. 232).
- **Premises in source:**
  - In Ekeland–Témam, an open set $\Omega \subseteq \mathbb{R}^n$ with Lebesgue measure, a Borel set $B \subseteq \mathbb{R}^p$, and a Carathéodory integrand $f : \Omega \times B \to \overline{\mathbb{R}}$ (measurable in $x$ for each $y$, continuous in $y$ for a.e. $x$).
  - Here, a general measurable space $(X, \mathcal{M})$, $m \in \mathbb{N}$, and real-valued $f : X \times \mathbb{R}^m \to \mathbb{R}$ measurable in $x$ for every $y$ and continuous in $y$ for every $x$.
- **Conclusion in source:** $f$ is jointly measurable with respect to $\mathcal{M} \otimes \mathcal{B}(\mathbb{R}^m)$.

## Binder table

Target declaration: `AnalysisBase.Lp.caratheodory_jointly_measurable` in `Challenges.AnalysisBase.Lp.CaratheodoryFunctions`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type u_1}`, `[MeasurableSpace X]` | ruled | Generalizes Ekeland–Témam's open set $\Omega \subseteq \mathbb{R}^n$ to an arbitrary measurable space, as permitted by plan.md section 14; see generalization proof sketch below. |
| `{m : ℕ}` | source | Dimension $m$ of the Euclidean parameter space $\mathbb{R}^m$. |
| `{f : X × EuclideanSpace ℝ (Fin m) → ℝ}` | ruled | Real-valued function on $X \times \mathbb{R}^m$ (restricting Ekeland–Témam's extended-real functions on $\Omega \times B$); satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hmeas : ∀ y, Measurable (fun x => f (x, y)))` | source | Measurability of $x \mapsto f(x, y)$ for every $y \in \mathbb{R}^m$. |
| `(hcont : ∀ x, Continuous (fun y => f (x, y)))` | ruled | Continuity of $y \mapsto f(x, y)$ for every $x \in X$ (rather than a.e. $x$); satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |

## Generalization proof sketch

For any measurable space $(X, \mathcal{M})$ and separable metric space $Y = \mathbb{R}^m$ with a countable dense subset $D \subseteq \mathbb{R}^m$, continuity in $y$ implies that for any open $U \subseteq \mathbb{R}$, $f^{-1}(U)$ is expressible via countable unions and intersections of rectangles $\{x : f(x, d) \in V_k\} \times B(d, 1/j)$ ($d \in D$), each belonging to $\mathcal{M} \otimes \mathcal{B}(\mathbb{R}^m)$. Hence $f$ is jointly measurable without any measure or topology on $X$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** The conclusion is the `Measurable f` predicate on the product measurable space `X × EuclideanSpace ℝ (Fin m)` to `ℝ`, with no default values or representative changes.
- **Note vs. Lean:** The note's Statement and Fidelity section match `caratheodory_jointly_measurable` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Caratheodory-Jointly-Measurable`.
