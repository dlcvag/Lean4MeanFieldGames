# Audit comparison: `Coercive-Static-Hamiltonian`

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, Section 1.8, equation `\eqref{con:H-coercive}`, lines 1506–1511):

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. The coercivity assumption `\eqref{con:H-coercive}` states:
1. $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$) for all $R > 0$.
2. $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$, i.e., for every $M \in \mathbb{R}$ there exists $R > 0$ such that $\inf_{x \in \mathbb{R}^n} H(x, p) \ge M$ whenever $|p| \ge R$.

## Definition verdicts

1. **Body:** PASS. `IsCoerciveStaticHamiltonian H` is a `Prop`-valued structure with three fields: `bdd_ball` (boundedness of `Function.uncurry H` on `Set.univ ×ˢ Metric.ball 0 R` for all `R > 0`), `uc_ball` (uniform continuity of `Function.uncurry H` on `Set.univ ×ˢ Metric.ball 0 R` for all `R > 0`), and `coercive` (`Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop`). Together `bdd_ball` and `uc_ball` are equivalent to $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$, and `coercive` is equivalent to $\lim_{|p| \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$.
2. **Carrier or type:** PASS. `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` with `{n : ℕ}` matches $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ in curried form, and the product uniformity on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` is equivalent to the Euclidean metric on $\mathbb{R}^{2n}$.
3. **Representative-independence:** PASS. No quotient or equivalence class representatives appear; the predicate depends only on the function $H$.
4. **Characterization vs. consistency:** PASS. The three fields give an exact if-and-only-if characterization of Tran's `\eqref{con:H-coercive}` (both open and closed balls $B(0, R)$ yield the same condition when quantified over all $R > 0$).
5. **Arbitrary choice / junk values:** PASS. `⨅ x, H x p` in `ℝ` could return the junk value `0` if the range were empty or not bounded below, but `EuclideanSpace ℝ (Fin n)` is always nonempty (`0`) and `bdd_ball (‖p‖ + 1)` guarantees that `x ↦ H x p` is bounded (in particular bounded below) for every `p`. Thus `⨅ x, H x p` is always the genuine infimum. No `Classical.choose`, derivative, integral, or division appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately describes all three fields, the open ball convention, the cobounded filter, the `n = 0` degenerate case, and the non-vacuity examples ($H(x, p) = \|p\|^2$, $H(x, p) = \|p\|^2 + \sin x_1$).
- **Mechanical warnings:** None reported for `Coercive-Static-Hamiltonian`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran `\eqref{con:H-coercive}`. |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `bdd_ball : ∀ R > 0, Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))` | source | Boundedness part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$. |
| `uc_ball : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)` | source | Uniform continuity part of $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$. |
| `coercive : Tendsto (fun p => ⨅ x, H x p) (Bornology.cobounded _) atTop` | source | Coercivity $\lim_{\text{abs}(p) \to \infty} \inf_{x \in \mathbb{R}^n} H(x, p) = +\infty$. |
