# Audit comparison: `Frechet-Differentials-Touching`

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):

Let $\Omega \subset \mathbb{R}^n$ be an open set and $f : \Omega \to \mathbb{R}$ be a continuous function. Then for $x \in \Omega$ and $p \in \mathbb{R}^n$:
1. $p \in D^+ f(x)$ if and only if there exists $\varphi \in C^1(\Omega, \mathbb{R})$ such that $D\varphi(x) = p$ and $f - \varphi$ has a local maximum at $x$.
2. $p \in D^- f(x)$ if and only if there exists $\varphi \in C^1(\Omega, \mathbb{R})$ such that $D\varphi(x) = p$ and $f - \varphi$ has a local minimum at $x$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** All four theorems in `Challenges.PDEBase.HamiltonJacobi.FrechetTouching` (`mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`, `mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`, `mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`, `mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`) match the note and Tran Theorem 1.8 faithfully. The `ContDiffOn ℝ 1 φ Ω` versions match Tran's $\varphi \in C^1(\Omega, \mathbb{R})$ verbatim, while the `ContDiff ℝ 1 φ` versions provide a globally $C^1$ touching function (a stronger forward direction and equivalent overall).
- **Constants and witnesses:** The existential witness $\varphi$ may depend on $f, x, p, \Omega$ as in Tran Theorem 1.8. No normalization $\varphi(x) = f(x)$ is required in Tran's statement or in Lean.
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $f \equiv 0$, $x = 0$, $p = 0$, $\varphi \equiv 0$. `gradient φ x` is always a genuine gradient because `ContDiff ℝ 1 φ` (or `ContDiffOn ℝ 1 φ Ω` together with `hΩ : IsOpen Ω` and `hx : x ∈ Ω`) implies `DifferentiableAt ℝ φ x`. Since $\Omega$ is open and $x \in \Omega$, `IsLocalMax`/`IsLocalMin` in $\mathbb{R}^n$ agrees with local extremum in $\Omega$.
- **Mechanical warnings:** None reported for `Frechet-Differentials-Touching`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.8. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Subset $\Omega \subset \mathbb{R}^n$ in Tran Theorem 1.8. |
| `(hΩ : IsOpen Ω)` | source | Stated "$\Omega \subset \mathbb{R}^n$ be an open set" in Tran Theorem 1.8 (line 404). |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $f$ (totalized on $\mathbb{R}^n$; only values near $x \in \Omega$ enter). |
| `(hf : ContinuousOn f Ω)` | source | Stated "$f : \Omega \to \mathbb{R}$ be a continuous function" in Tran Theorem 1.8 (line 404). |
| `{x : EuclideanSpace ℝ (Fin n)}` | source | Point $x$ at which the differential is evaluated. |
| `(hx : x ∈ Ω)` | source | Stated "$x \in \Omega$" in Tran Theorem 1.8 (line 405). |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Candidate supergradient/subgradient vector $p \in \mathbb{R}^n$. |
