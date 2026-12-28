# Fidelity audit: `Evaluation-Set-Convex`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Evaluation-Set-Convex.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.convex_evalSet` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:33-35`, proved in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:532-534`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Lemma 6.1 (`lem: F lam convex`, statement lines 116–118, proof lines 161–179; setup lines 105–114)
- **Fingerprint:** `272952d1d431f761294932b2be7ef19c2d097056fef2fa2cb5a4efbd54ba33b2`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Setup (lines 105–114):** Fix $h > 0$. For $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, define $H_\phi(y, p) = \max_{\lvert v \rvert \le h}(p \cdot v - \phi(y, v))$ and
  $$\mathcal{F}_\lambda = \bigl\{(\phi, u) \in C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n) : u \text{ solves } \lambda u + H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n\bigr\}.$$
- **Lemma 6.1 (`lem: F lam convex`, lines 116–118):** For $\lambda > 0$, the set $\mathcal{F}_\lambda$ is convex.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.convex_evalSet`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{T}^n$ and $\mathbb{R}^n$ (lines 17, 105, 113); also valid at $n = 0$. |
| `{h : ℝ}`, `(hh : 0 < h)` | `source` | Positive control-ball radius $h > 0$ (line 105), ensuring `closedBall 0 h` is nonempty and compact (so `sSup` in `evalHamiltonian` is a genuine maximum) and $H_\phi$ is coercive in $p$. |
| `{lam : ℝ}`, `(_hlam : 0 < lam)` | `source` | Positive discount parameter $\lambda > 0$ (line 117; not used by the proof, and $\lambda = 0$ is covered by `Cell-Evaluation-Cone-Convex`). |

## Constants and witness dependencies

- The conclusion `Convex ℝ (evalSet (n := n) h lam)` asserts full real convexity (`a • x + b • y ∈ evalSet h lam` for all `a, b ≥ 0` with `a + b = 1`), introducing no existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. Matches Tran (2021) Lemma 6.1 (`lem: F lam convex`, `chapter-convextorus.tex`, lines 116–118) directly, proving full real convexity (`Convex ℝ`) rather than only midpoint convexity as written in lines 171–177 of the proof, and documenting the periodic-lift representation of `Evaluation-Cones`.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Evaluation-Set-Convex.md`, `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:33-35`, and `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:532-534`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $h = \lambda = 1$ satisfies the hypotheses (also at $n = 0$); `(0, 0) ∈ evalSet h lam` shows nonemptiness, while `(-1, 0) ∉ evalSet h lam` (since $H_{-1}(y, 0) = 1 > 0$) and discontinuous pairs are excluded. Because `0 < h` and every $\phi$ in `evalSet h lam` is continuous on $\mathbb{R}^n \times \overline{B}_h$, `sSup` in `evalHamiltonian` is always a genuine maximum with no junk value.
- **Readability and weak targets:** Clear, exact statement of Lemma 6.1.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.convex_evalSet` is listed in `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.
