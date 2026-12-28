# Fidelity audit of `Lipschitz-Domain-Ehrling`

## Premises from the source

- **Evans (2010), §5.8.1, Theorem 1 (p. 290)** (Poincaré's inequality):
  - $U \subseteq \mathbb{R}^d$ bounded, connected, open, with $C^1$ boundary; $1 \le p \le \infty$.
- **Gilbarg and Trudinger (2001), Theorem 7.26 (p. 171)**:
  - Standing convention: a domain $\Omega \subseteq \mathbb{R}^d$ is a bounded, open, connected set.
- This note is a `project-lemma` deriving two consequences on a bounded connected Lipschitz domain $\Omega \subseteq \mathbb{R}^{n+1}$ for $1 \le p \le \infty$:
  1. Ehrling's interpolation inequality: for $1 \le q \le \infty$ with $\frac{1}{p} < \frac{1}{q} + \frac{1}{n+1}$ and every $\varepsilon > 0$, there is $C_\varepsilon < \infty$ (depending only on $n, \Omega, p, q, \varepsilon$) such that $\|u\|_{L^q(\Omega)} \le \varepsilon \|\nabla u\|_{L^p(\Omega)} + C_\varepsilon \|u\|_{L^1(\Omega)}$ for all $u \in W^{1,p}(\Omega)$.
  2. Norm equivalence: there is $C < \infty$ (depending only on $n, \Omega, p$) such that $\|u\|_{W^{1,p}(\Omega)} \le C(\|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^1(\Omega)})$ for all $u \in W^{1,p}(\Omega)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hc : IsConnected (Ω : Set (Ambient (n + 1))))` | `standing` | Standing domain assumption in Gilbarg–Trudinger (and explicit in Evans §5.8.1 Theorem 1, used via Poincaré's inequality). |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p \le \infty$, including $p = \infty$. |
| `{q : ℝ≥0∞}`, `(hq1 : 1 ≤ q)` in item 1 | `source` | Target exponent $1 \le q \le \infty$, including $q = \infty$. |
| `(hpq : p⁻¹ < q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)` in item 1 | `source` | Subcritical condition $\frac{1}{p} < \frac{1}{q} + \frac{1}{n+1}$. Sharp even at $n = 0, p = 1, q = \infty$ (concentrating spikes on $(0, 1)$ violate the $\varepsilon$-inequality for $\varepsilon < 1/2$). |
| `{ε : ℝ≥0∞}`, `(hε : 0 < ε)` in item 1 | `source` | Tolerance $\varepsilon > 0$. |

## Theorem verdicts (constants and witnesses)

- In `exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary`, `C : ℝ≥0∞` (with `C ≠ ⊤`) is quantified outside `∀ u`, so it depends only on `n, Ω, p, q, ε` and not on `u`.
- In `exists_enorm_le_of_hasLipschitzBoundary`, `C : ℝ≥0∞` (with `C ≠ ⊤`) is quantified outside `∀ u`, so it depends only on `n, Ω, p` and not on `u`.

## Source vs. note vs. Lean

- Source against note: Project lemma; the note clearly explains its relation to Evans §5.8.1 and Gilbarg–Trudinger Theorem 7.26, includes both endpoints ($p = \infty$, and $q = \infty$ when $p > n + 1$), and explains why the strict inequality is needed.
- Note against Lean: Both declarations (`exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary` and `exists_enorm_le_of_hasLipschitzBoundary`) match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzPoincare` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values (`eLpNorm` and `‖·‖ₑ` on `W1p` elements).

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Ehrling`.

Verdict: PASS
