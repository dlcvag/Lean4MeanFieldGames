Verdict: PASS

Note: `Sobolev-Embedding-Lq-Lipschitz-Domain` (`vault/AnalysisBase/Sobolev/Sobolev-Embedding-Lq-Lipschitz-Domain.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.3, Corollary 9.14, printed pp. 284–285.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisLipschitzEmbedding.lean` (`AnalysisBase.Sobolev.exists_eLpNorm_value_le_enorm`).

## Source premises

Brezis (2011), Corollary 9.14 (printed pp. 284–285, with Section 9.3.B standing domain assumption p. 284):
- $\Omega \subseteq \mathbb{R}^N$ is an open set of class $C^1$ with $\Omega$ bounded, or else $\Omega = \mathbb{R}^N_+$ (standing hypothesis of Section 9.3.B).
- $1 \le p \le \infty$.
- Conclusion:
  - if $p < N$: $W^{1,p}(\Omega) \subset L^{p^\star}(\Omega)$ continuously, where $1/p^\star = 1/p - 1/N$ (and on bounded $\Omega$, in $L^q(\Omega)$ for all $q \in [1, p^\star]$);
  - if $p = N$: $W^{1,p}(\Omega) \subset L^q(\Omega)$ continuously for all $q \in [p, +\infty)$ (and on bounded $\Omega$, for all $q \in [1, +\infty)$);
  - if $p > N$: $W^{1,p}(\Omega) \subset L^\infty(\Omega)$ continuously, with the Hölder bound $\lvert u(x) - u(y) \rvert \le C \lVert u \rVert_{W^{1,p}} \lvert x - y \rvert^\alpha$ a.e. ($\alpha = 1 - N/p$).

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Corollary 9.14.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Dimension $N = n + 1 \ge 1$ of `Ambient (n + 1)` with Lebesgue `volume` |
| `{Ω : Opens (Ambient (n + 1))}` | source | Open set $\Omega \subseteq \mathbb{R}^N$ |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | ruled (plan.md, section 7, restricted statements) | Bounded domain restriction stated in title, Statement, and `## Fidelity` (omitting unbounded domains with bounded boundary and $\mathbb{R}^N_+$) |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | source | Generalizes $\Omega$ of class $C^1$ (`HasC1Boundary` implies `HasLipschitzBoundary`) |
| `{p q : ℝ≥0∞}` | source | Integrability exponents $p, q$ |
| `[Fact (1 ≤ p)]` | source | Matches $1 \le p$ |
| `(hp : p ≠ ⊤)` | ruled (plan.md, section 7 and section 14) | `## Fidelity` explains that for bounded $\Omega$ at $p = \infty$ the $L^q$ embedding is the trivial inclusion $L^\infty \subset L^q$, while the nontrivial $p = \infty$ embedding is proved in `Lipschitz-Domain-Morrey` |
| `(hq1 : 1 ≤ q)` | source | Standard lower bound $q \ge 1$ |
| `(hq : q ≠ ⊤)` | ruled (plan.md, section 7 and section 14) | Scoped to finite $q < \infty$ in the title, Statement, and `## Fidelity`; the $p > N$, $q = \infty$ and Hölder cases are proved separately in `Lipschitz-Domain-Morrey` |
| `(hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)` | source | Single inequality expressing $q \le p^\star$ when $p < N$, and every finite $q \ge 1$ when $p \ge N$ |

## Conclusion, junk values, and vacuity

- **Conclusion and constant dependence:** Asserts `∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p, eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q (volume.restrict Ω) ≤ C * ‖u‖ₑ`. Because `C ≠ ⊤` is independent of `u` and `‖u‖ₑ < ∞` for $u \in W^{1,p}(\Omega)$, this establishes both $u \in L^q(\Omega)$ and the continuous embedding $W^{1,p}(\Omega) \subset L^q(\Omega)$ with constant depending only on $\Omega, p, q, n$.
- **Junk values:** Both `eLpNorm` and `‖u‖ₑ` are genuine extended norms on `W1p` elements on open bounded $\Omega$; no `fderiv`, division by zero, or unverified integrals appear.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., unit ball in $\mathbb{R}^3$, $p = 2$, $q = 6$).
