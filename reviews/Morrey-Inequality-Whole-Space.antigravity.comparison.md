Verdict: PASS

Note: `Morrey-Inequality-Whole-Space` (`vault/AnalysisBase/Sobolev/Morrey-Inequality-Whole-Space.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.3, Theorem 9.12 (Morrey) and Remark 11, printed p. 282.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisSobolevWholeSpace.lean` (`AnalysisBase.Sobolev.w1p_holderWith_ae_eq_value_wholeSpace`, `AnalysisBase.Sobolev.w1p_exists_bound_ae_eq_value_wholeSpace`, `AnalysisBase.Sobolev.w1p_exists_lipschitz_ae_eq_value_wholeSpace`).

## Source premises

Brezis (2011), Theorem 9.12 and Remark 11 (printed p. 282):
- Ambient space is $\mathbb{R}^N$ with Lebesgue measure (standing setting of Section 9.3.A); $W^{1,p}$ is defined for $1 \le p \le \infty$ (standing convention of Section 9.1).
- $p > N$.
- Conclusions:
  1. Inequality (24): $W^{1,p}(\mathbb{R}^N) \subset L^\infty(\mathbb{R}^N)$ with continuous injection (i.e., there exists $C = C(p, N)$ such that $\lVert u \rVert_{L^\infty} \le C \lVert u \rVert_{W^{1,p}}$ for all $u \in W^{1,p}(\mathbb{R}^N)$).
  2. Inequality (25) and Remark 11: for all $u \in W^{1,p}(\mathbb{R}^N)$,
     $$\lvert u(x) - u(y) \rvert \le C \lvert x - y \rvert^\alpha \lVert \nabla u \rVert_p \qquad \text{for a.e. } x, y \in \mathbb{R}^N,$$
     where $\alpha = 1 - N/p$ and $C = C(p, N)$, which implies (Remark 11) the existence of a continuous representative $\tilde{u} \in C(\mathbb{R}^N)$ equal a.e. to $u$ satisfying the Hölder bound everywhere on $\mathbb{R}^N$. (When $p = \infty$, $\alpha = 1$.)

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Theorem 9.12.

## Binders and hypotheses

All three declarations share the ambient space and measure binders; the range $N < p \le \infty$ is split between $N < p < \infty$ (`w1p_holderWith_ae_eq_value_wholeSpace`, `w1p_exists_bound_ae_eq_value_wholeSpace`) and $p = \infty$ (`w1p_exists_lipschitz_ae_eq_value_wholeSpace`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | standing | Ambient space generalizing $\mathbb{R}^N$ |
| `[MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]` | standing | Finite-dimensional real inner product space of dimension $N = \operatorname{finrank}_{\mathbb{R}}(E)$ |
| `{mu : Measure E} [mu.IsAddHaarMeasure]` | standing | Additive Haar measure generalizing Lebesgue measure on $\mathbb{R}^N$ |
| `{p : ℝ≥0}` (in `w1p_holderWith_ae_eq_value_wholeSpace` and `w1p_exists_bound_ae_eq_value_wholeSpace`) | source | Finite exponent $p < \infty$ (the $p = \infty$ case of (25) is separated into `w1p_exists_lipschitz_ae_eq_value_wholeSpace`) |
| `[Fact (1 ≤ (p : ℝ≥0∞))]` (in `w1p_holderWith_ae_eq_value_wholeSpace` and `w1p_exists_bound_ae_eq_value_wholeSpace`) | standing | Standing condition $1 \le p$ for $W^{1,p}$ (automatically satisfied when $N \ge 1$ and $p > N$) |
| `(hp : (finrank ℝ E : ℝ≥0) < p)` (in `w1p_holderWith_ae_eq_value_wholeSpace` and `w1p_exists_bound_ae_eq_value_wholeSpace`) | source | Matches $p > N$ |
| `(u : W1p mu ⊤ (p : ℝ≥0∞))` (in `w1p_holderWith_ae_eq_value_wholeSpace`, universally quantified inside conclusion in `w1p_exists_bound_ae_eq_value_wholeSpace`, and `u : W1p mu ⊤ ⊤` in `w1p_exists_lipschitz_ae_eq_value_wholeSpace`) | source | Matches $u \in W^{1,p}(\mathbb{R}^N)$ |

## Conclusion, junk values, and vacuity

- **Conclusions and constants:**
  - `w1p_holderWith_ae_eq_value_wholeSpace` gives a representative `g` equal a.e. to `TauCeti.W1p.value u` satisfying `HolderWith (C * ‖TauCeti.W1p.gradient u‖₊) (1 - finrank ℝ E / p) g`, where the explicit factor `C` depends only on `finrank ℝ E`, `mu.real (Metric.ball 0 1)`, and `p` (matching $C(p, N)$ for $\mu = \text{volume}$). Holding everywhere for `g` (Remark 11) implies Brezis's a.e. inequality (25).
  - `w1p_exists_bound_ae_eq_value_wholeSpace` gives `∃ C : ℝ, ∀ u, ∃ g, value u =ᵐ[mu] g ∧ ∀ x, |g x| ≤ C * ‖u‖`, where `C` is independent of `u`, matching inequality (24) / continuous embedding $W^{1,p} \subset L^\infty$ for $N < p < \infty$. (For $p = \infty$, $W^{1,\infty} \subset L^\infty$ holds by definition of `W1p`.)
  - `w1p_exists_lipschitz_ae_eq_value_wholeSpace` gives `∃ C : ℝ, ∀ u : W1p mu ⊤ ⊤, ∃ g, value u =ᵐ[mu] g ∧ ∀ x y, |g x - g y| ≤ C * ‖TauCeti.W1p.gradient u‖ * dist x y`, matching inequality (25) at $p = \infty$ ($\alpha = 1$).
- **Junk values:** In `1 - finrank ℝ E / p` (in `ℝ≥0`), `hp : (finrank ℝ E : ℝ≥0) < p` guarantees `finrank ℝ E / p < 1`, so subtraction is non-truncated; similarly `p - finrank ℝ E ≠ 0` in the denominator of the explicit constant. All exponents and `W1p` norms are exact. Note that for $N = 0$, $p > 0$ makes $E = \{0\}$ so `mu.real (Metric.ball 0 1) > 0` (by `IsAddHaarMeasure`), and $0$ in the denominator only happens if `finrank ℝ E = 0`, wait — check $N = 0$: if `finrank ℝ E = 0`, `(finrank ℝ E : ℝ) * mu.real (Metric.ball 0 1) = 0`, so in Lean `2 ^ 1 / 0 = 0` gives `HolderWith 0 (1 - 0) g`, which is true on a 0-dimensional space because any two points `x, y` in a 0-dimensional normed space are equal (`x = y = 0`), so `edist (g x) (g y) = 0 ≤ 0 * ...` holds vacuously anyway! For all $N \ge 1$, `finrank ℝ E * mu.real (Metric.ball 0 1) > 0` and all denominators are strictly positive.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $E = \mathbb{R}$, $p = 2$, `mu = volume`).
