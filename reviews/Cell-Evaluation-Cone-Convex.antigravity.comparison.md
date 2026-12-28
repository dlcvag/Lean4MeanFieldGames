# Fidelity audit: `Cell-Evaluation-Cone-Convex`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Cell-Evaluation-Cone-Convex.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:52-57`, proved in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:616-624`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Lemma 6.5 (`lem: F0 G0`, lines 315–328; control-ball setup lines 105–109)
- **Fingerprint:** `9e69d2f93f45d69a6dde4ff223ee690923bde319105a742e55b106ea55384bdb`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Setup (lines 105–109, 315–323):** Fix $h > 0$ (line 105). For $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, define $H_\phi(y, p) = \max_{\lvert v \rvert \le h}(p \cdot v - \phi(y, v))$ (line 108). Define $\mathcal{F}_0 = \{(\phi, u) \in C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n) : u \text{ solves } H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n\}$ (line 318) and $\mathcal{G}_0 = \{\phi : (\phi, u) \in \mathcal{F}_0\}$ (line 322).
- **Lemma 6.5 (`lem: F0 G0`, lines 325–328):** The set $\mathcal{F}_0$ is convex. Besides, $\mathcal{G}_0$ is a convex cone in $C(\mathbb{T}^n \times \overline{B}_h)$ with vertex at the origin (meaning $\mathcal{G}_0$ is convex, $0 \in \mathcal{G}_0$, and $s f \in \mathcal{G}_0$ for every $s \ge 0$ and $f \in \mathcal{G}_0$).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{T}^n$ and $\mathbb{R}^n$ (lines 17, 105, 316); also valid at $n = 0$. |
| `{h : ℝ}` | `source` | Radius $h$ of the compact control ball $\overline{B}_h$ (line 105). |
| `(hh : 0 < h)` | `source` | Positivity $h > 0$ (line 105); ensures $\overline{B}_h$ is nonempty and compact (so `sSup` in `evalHamiltonian` is a genuine maximum) and makes $H_\phi$ coercive in $p$ so viscosity subsolutions are Lipschitz. |

## Constants and witness dependencies

- The conclusion asserts convexity of `evalSetZero h` and the three convex-cone properties of `evalConeZero h` (convexity, membership of `0`, and closure under nonnegative scalar multiplication `s • f` for `0 ≤ s`), introducing no existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. Matches Tran (2021) Lemma 6.5 (`lem: F0 G0`, `chapter-convextorus.tex`, lines 318–328) directly, unfolding "convex cone with vertex at the origin" into its three standard clauses and documenting the periodic-lift ambient representation of `Evaluation-Cones`.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Cell-Evaluation-Cone-Convex.md`, `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:52-57`, `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:41-97`, and `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:616-624`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $h = 1 > 0$ satisfies the hypothesis (also at $n = 0$); `(0, 0) ∈ evalSetZero h` and `0 ∈ evalConeZero h` show nonemptiness, while functions discontinuous on $\mathbb{R}^n \times \overline{B}_h$ (or negative constants $\phi \equiv -1$, for which $H_{-1}(y, 0) = 1 > 0$ fails the subsolution inequality at a maximum of continuous periodic $u$) are excluded. Because `0 < h` and every $\phi$ in `evalSetZero h` is continuous on $\mathbb{R}^n \times \overline{B}_h$, `sSup` in `evalHamiltonian` is always taken over a nonempty compact set and yields a genuine maximum with no junk value.
- **Readability and weak targets:** Clear, faithful statement of Lemma 6.5.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.evalSetZero_convex_and_evalConeZero_isConvexCone` is listed in `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.
