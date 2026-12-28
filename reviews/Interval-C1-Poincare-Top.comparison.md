# Audit comparison: `Interval-C1-Poincare-Top`

Verdict: PASS

## Source reconstruction

This is a `project-lemma` (not printed in a source; it is the $p = \infty$ endpoint companion to `Interval-C1-Poincare`, motivated by the 1D Poincaré argument in Brezis (2011), Proposition 8.13, p. 218, and the 22 November 2026 endpoint convention in `plan.md` section 7).

Reconstructed statement: for $a \le b$ in $\mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R}$ of class $C^1$ on an open neighborhood of $[a, b]$ with $u(a) = 0$,
$$
\|u\|_{L^\infty([a, b])} \le (b - a) \|u'\|_{L^\infty([a, b])},
$$
with essential suprema taken with respect to Lebesgue measure restricted to $[a, b]$.

## Proof sketch

If $a = b$, then $\mathrm{vol}([a, b]) = 0$, so the restricted measure is zero and the left-hand side `eLpNorm u ⊤ (volume.restrict (Icc a b))` is $0 \le \text{RHS}$.
If $a < b$, then `u` is $C^1$ at every $x \in [a, b]$, so `deriv u` is continuous on $[a, b]$ and `HasDerivAt u (deriv u t) t` holds for all $t \in [a, b]$. Since $a < b$, any point $t_0 \in [a, b]$ where $\|(u'(t_0))\| > M := \|u'\|_{L^\infty([a, b])}$ would have a neighborhood in $[a, b]$ of positive Lebesgue measure on which $\|u'\| > M$, contradicting the definition of the essential supremum; hence $\|u'(t)\| \le M$ for all $t \in [a, b]$. Applying the Mean Value Theorem on $[a, x]$ for any $x \in [a, b]$ gives $\|u(x)\| = \|u(x) - u(a)\| \le (x - a) M \le (b - a) M$. Taking the essential supremum over $x \in [a, b]$ gives the result.

## Fidelity and sanity checks

- **Note vs. Lean/challenge:** `Challenges.AnalysisBase.Sobolev.BoxPoincare` declares `AnalysisBase.Sobolev.interval_c1_poincare_top` with the exact signature in the note. By compactness of `[a, b]`, `∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` is equivalent to $u$ being $C^1$ on an open neighborhood of $[a, b]$.
- **Vacuity and junk values:** `ContDiffAt ℝ 1 u x` guarantees `DifferentiableAt ℝ u x` on $[a, b]$, so `deriv u` is genuine on $[a, b]$. `a ≤ b` ensures `ENNReal.ofReal (b - a)` equals $b - a$ without truncation. When $a = b$, both sides are $0$.
- **Definitions and readability:** Only Mathlib definitions (`eLpNorm`, `volume.restrict`, `Icc`, `ContDiffAt`, `deriv`, `ENNReal.ofReal`) are used; the statement is concise and matches `Interval-C1-Poincare` at `p = ⊤`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | source | Endpoints of the closed interval $[a, b]$. |
| `(hle : a ≤ b)` | source | Ensures $[a, b]$ is nonempty and $b - a \ge 0$ (degenerate case $a = b$ included with both norms $0$). |
| `{u : ℝ → ℝ}` | source | Real-valued function on $\mathbb{R}$. |
| `(hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)` | source | $C^1$ regularity on an open neighborhood of $[a, b]$ (project-lemma hypothesis matching `Interval-C1-Poincare`). |
| `(hua : u a = 0)` | source | Left-endpoint vanishing condition $u(a) = 0$. |
