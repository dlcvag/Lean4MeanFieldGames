Verdict: PASS

## Source reconstruction (`project-lemma`)

`Quadratic-Strict-Convexity` (`vault/MFG/LinearQuadratic/Quadratic-Strict-Convexity.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Let $f(y) = \frac{1}{2} p \lVert y \rVert^2 + \langle b, y \rangle_{\mathbb{R}} + g$ on `EuclideanSpace ℝ (Fin d)` (for any $d \in \mathbb{N}$). Take any $x, y \in \mathbb{R}^d$ with $x \ne y$ and weights $s, r > 0$ satisfying $s + r = 1$ (note `convex_univ` holds trivially; when $d = 0$, $x \ne y$ is vacuous since `EuclideanSpace ℝ (Fin 0)` is a singleton). Expanding the inner product for $z = s \cdot x + r \cdot y$ using $s + r = 1$ gives $s \lVert x \rVert^2 + r \lVert y \rVert^2 - \lVert s x + r y \rVert^2 = s r \lVert x - y \rVert^2$, while linear and constant terms match identically:
$$f(s \cdot x + r \cdot y) = s f(x) + r f(y) - \frac{1}{2} p\, s r\, \lVert x - y \rVert^2.$$
Because $s > 0$, $r > 0$, and $x \ne y$ implies $\lVert x - y \rVert^2 > 0$:
- If $p > 0$, then $\frac{1}{2} p s r \lVert x - y \rVert^2 > 0$, so $f(s \cdot x + r \cdot y) < s f(x) + r f(y)$, establishing `StrictConvexOn ℝ univ f`.
- If $p < 0$, then $\frac{1}{2} p s r \lVert x - y \rVert^2 < 0$, so $s f(x) + r f(y) < f(s \cdot x + r \cdot y)$, establishing `StrictConcaveOn ℝ univ f`.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Quadratic-Strict-Convexity.md`):** States that $f(y) = \frac{1}{2} p \lVert y \rVert^2 + \langle b, y \rangle + g$ on $\mathbb{R}^d$ is strictly convex when $p > 0$ and strictly concave when $p < 0$ (and affine at $p = 0$, where neither strict property holds).
- **Challenge (`Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:61-66`):** Declares `MFG.LinearQuadratic.quadratic_strict_convexity {d : ℕ} (p g : ℝ) (b : EuclideanSpace ℝ (Fin d))`.
- **Match:** Exact correspondence between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $d = 1, p = 1, g = 0, b = 0$ gives strict convexity of $y \mapsto \frac{1}{2} y^2$; $p = -1$ gives strict concavity of $y \mapsto -\frac{1}{2} y^2$.
- **Junk values:** None; no division, limit, derivative, or partial operation appears.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 7) | Ambient Euclidean dimension in the `project-lemma`. |
| `(p g : ℝ)` | ruled (plan.md section 7) | Quadratic leading coefficient `p` and constant term `g`. |
| `(b : EuclideanSpace ℝ (Fin d))` | ruled (plan.md section 7) | Linear term coefficient $b \in \mathbb{R}^d$. |
