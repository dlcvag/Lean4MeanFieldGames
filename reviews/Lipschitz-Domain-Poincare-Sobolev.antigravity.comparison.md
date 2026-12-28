# Fidelity audit of `Lipschitz-Domain-Poincare-Sobolev`

## Premises from the source

- **Evans (2010), §5.8.1, Theorem 1 (p. 290)** (Poincaré's inequality):
  - Hypotheses: $U \subseteq \mathbb{R}^d$ bounded, connected, open, with $C^1$ boundary; $1 \le p \le \infty$.
  - Conclusion: $\|u - (u)_U\|_{L^p(U)} \le C(d, p, U) \|Du\|_{L^p(U)}$ for all $u \in W^{1,p}(U)$.
- **Gilbarg and Trudinger (2001), Theorem 7.26 (p. 171)**:
  - Standing assumption: $\Omega \subseteq \mathbb{R}^d$ bounded, connected, open, $C^{0,1}$.
  - Sobolev embeddings up to $p^*$ (for $p < d$) and into $L^\infty$ (for $p > d$).
- This note is a `project-lemma` combining Poincaré's inequality with the Sobolev/Morrey embeddings on bounded connected Lipschitz domains for all $1 \le p \le \infty$ and all valid target exponents $q$ (both mean-value and zero-set forms, including $q = \infty$ when $p > n + 1$ or $n = 0$).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hc : IsConnected (Ω : Set (Ambient (n + 1))))` | `source` | Connectedness of $\Omega$ (necessary: fails on two disjoint balls). Also implies $\Omega$ is nonempty, so $0 < \operatorname{vol}(\Omega) < \infty$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p \le \infty$. |
| `{q : ℝ≥0∞}`, `(hq1 : 1 ≤ q)` in finite-$q$ theorems | `source` | Target exponent $1 \le q$. |
| `(hq : q ≠ ⊤)` in finite-$q$ theorems | `ruled` | `plan.md` section 14 ("Endpoints"): needed because $\frac{1}{p} \le \frac{1}{q} + \frac{1}{n+1}$ at $q = \infty$ would allow $p = n + 1 \ge 2$, where $W^{1,n+1} \not\subseteq L^\infty$. The valid $q = \infty$ cases are stated separately in the other two theorems. |
| `(hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)` in finite-$q$ theorems | `source` | Subcritical/critical Sobolev exponent relation $q \le p^*$ (or any finite $q$ for $p \ge n + 1$). |
| `(hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0)` in $q = \infty$ theorems | `source` | Exact sharp condition for $W^{1,p}(\Omega) \hookrightarrow L^\infty(\Omega)$. |
| `{θ : ℝ≥0∞}`, `(hθ : 0 < θ)` in zero-set theorems | `source` | Positive measure fraction $\theta > 0$ of $\{x \in \Omega : u(x) = 0\}$. |

## Theorem verdicts (constants and witnesses)

- In the two mean-value theorems, `C : ℝ≥0∞` (`C ≠ ⊤`) is quantified outside `∀ u`, so `C` depends only on `n, Ω, p, q` (or `n, Ω, p` for `q = ⊤`), independent of `u`.
- In the two zero-set theorems, `C : ℝ≥0∞` (`C ≠ ⊤`) is quantified outside `∀ u`, so `C` depends only on `n, Ω, p, q, θ` (or `n, Ω, p, θ` for `q = ⊤`), independent of `u`.

## Source vs. note vs. Lean

- Source against note: Project lemma; the note clearly explains its relation to Evans §5.8.1 and Gilbarg–Trudinger Theorem 7.26, covers all endpoints ($p = \infty$, and $q = \infty$ in the separate theorems), and explains why $q \ne \infty$ is kept in the first two theorems.
- Note against Lean: All four declarations (`exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`, `exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary`, `exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary`, `exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary`) match the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzPoincare` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball). No junk values: since $\Omega$ is bounded, open, and connected, $0 < \operatorname{vol}(\Omega) < \infty$ and every $u \in W^{1,p}(\Omega)$ ($p \ge 1$) is integrable on $\Omega$, so the set average `⨍ y in Ω, value u y` is genuine.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure and no missing links for `Lipschitz-Domain-Poincare-Sobolev`. (It prints a task-lease warning `LIPSCHITZ-POINCARE-SOBOLEV is lease lapsed`, unrelated to statement fidelity.)

Verdict: PASS
