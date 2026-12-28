# Fidelity audit: `Evaluation-Cone-Convex-Cone`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Evaluation-Cone-Convex-Cone.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.evalCone_isConvexCone` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:41-46`, proved in `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:605-610`)
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones` (`Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Lemma 6.2 (`lem: G z lam cone`, statement lines 126–128, proof lines 183–193; definitions lines 105–123)
- **Fingerprint:** `d94bf7a9788150962c8c6dabb9ed09ca461e399faad9e28f192303156e3c355a`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Setup (lines 105–123):** Fix $h > 0$. For $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, set $H_\phi(y, p) = \max_{\lvert v \rvert \le h}(p \cdot v - \phi(y, v))$ and $\mathcal{F}_\lambda = \{(\phi, u) \in C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n) : \lambda u + H_\phi(y, Du) \le 0 \text{ in } \mathbb{T}^n\}$. For $(z, \lambda) \in \mathbb{T}^n \times (0, \infty)$, define the evaluation cone $\mathcal{G}_{z, \lambda} = \{\phi - \lambda u(z) : (\phi, u) \in \mathcal{F}_\lambda\} \subset C(\mathbb{T}^n \times \overline{B}_h)$.
- **Lemma 6.2 (`lem: G z lam cone`, lines 126–128):** For $(z, \lambda) \in \mathbb{T}^n \times (0, \infty)$, $\mathcal{G}_{z, \lambda}$ is a convex cone in $C(\mathbb{T}^n \times \overline{B}_h)$ with vertex at the origin (convex, contains $0$, and closed under multiplication by scalars $s \ge 0$).

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.evalCone_isConvexCone`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `standing` | Ambient Euclidean dimension $n$ of $\mathbb{T}^n$ and $\mathbb{R}^n$ (lines 17, 105, 127); also valid at $n = 0$. |
| `{h : ℝ}`, `(hh : 0 < h)` | `source` | Positive radius $h > 0$ of the compact control ball $\overline{B}_h$ (line 105), ensuring `closedBall 0 h` is nonempty and compact (so `sSup` in `evalHamiltonian` is a genuine maximum) and $H_\phi$ is coercive. |
| `{lam : ℝ}`, `(_hlam : 0 < lam)` | `source` | Positive discount parameter $\lambda > 0$ (line 127; not used in the proof, and $\lambda = 0$ is covered by `Cell-Evaluation-Cone-Convex`). |
| `(z : EuclideanSpace ℝ (Fin n))` | `source` | Evaluation point $z \in \mathbb{T}^n$, lifted to $\mathbb{R}^n$ (line 127; since every $u$ in $\mathcal{F}_\lambda$ is $\mathbb{Z}^n$-periodic, $u(z)$ depends only on $z \bmod \mathbb{Z}^n$). |

## Constants and witness dependencies

- The conclusion asserts convexity of `evalCone h z lam`, membership of `0`, and closure under `s • f` for `0 ≤ s`, introducing no existential constants or witnesses.

## Comparison checks

- **Source against note:** Faithful. Matches Tran (2021) Lemma 6.2 (`lem: G z lam cone`, `chapter-convextorus.tex`, lines 126–128) directly, unfolding "convex cone with vertex at the origin" into its three clauses and documenting the ambient periodic-lift representation of `Evaluation-Cones`.
- **Note against Lean:** Exact match across `vault/PDEBase/HamiltonJacobi/Evaluation-Cone-Convex-Cone.md`, `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:41-46`, and `lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:605-610`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $h = \lambda = 1$ and $z = 0$ satisfy the hypotheses (also at $n = 0$), `0 ∈ evalCone h z lam` shows nonemptiness, and functions discontinuous on $\mathbb{R}^n \times \overline{B}_h$ (or negative constants $\phi \equiv -1$, for which any continuous periodic subsolution satisfies $\lambda u(y) + 1 \le 0$ so $\phi - \lambda u(z) = -1 - \lambda u(z) \ge 0$ at a minimum of $u$, wait — even simpler, $\phi \equiv -1$ with $u \equiv -1/\lambda$ gives $\phi - \lambda u(z) = 0$, whereas $\phi(y, v) \equiv -1$ cannot lie in $\mathcal{G}_{z, \lambda}$ since $(\varphi, u) \in \mathcal{F}_\lambda$ implies at a global maximum $y_0$ of $u$ that $\lambda u(y_0) - \varphi(y_0, 0) \le 0$, so $\varphi(y_0, 0) - \lambda u(z) \ge \varphi(y_0, 0) - \lambda u(y_0) \ge 0$, excluding every strictly negative constant function!) are excluded. With `0 < h` and continuity on $\mathbb{R}^n \times \overline{B}_h$, `sSup` in `evalHamiltonian` is a genuine maximum with no junk value.
- **Readability and weak targets:** Clear, faithful statement of Lemma 6.2.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.evalCone_isConvexCone` is listed in `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.
