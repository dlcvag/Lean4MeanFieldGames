Verdict: PASS

## Source reconstruction (`project-lemma`)

`Hamiltonian-Completion-Of-Squares` (`vault/MFG/LinearQuadratic/Hamiltonian-Completion-Of-Squares.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

For any $d \in \mathbb{N}$ (including $d = 0$) and $p, a \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$:
1. **Identity:** Expanding $\lVert a + p \rVert^2 = \langle a + p, a + p \rangle_{\mathbb{R}} = \lVert a \rVert^2 + 2\langle p, a \rangle_{\mathbb{R}} + \lVert p \rVert^2$ and multiplying by $\frac{1}{2}$ gives
$$\frac{1}{2}\lVert a \rVert^2 + \langle p, a \rangle_{\mathbb{R}} = -\frac{1}{2}\lVert p \rVert^2 + \frac{1}{2}\lVert a + p \rVert^2.$$
2. **Lower bound:** Since $\frac{1}{2}\lVert a + p \rVert^2 \ge 0$, $-\frac{1}{2}\lVert p \rVert^2 \le \frac{1}{2}\lVert a \rVert^2 + \langle p, a \rangle_{\mathbb{R}}$.
3. **Equality characterization:** Equality holds if and only if $\frac{1}{2}\lVert a + p \rVert^2 = 0$, i.e., $\lVert a + p \rVert = 0$, which holds iff $a + p = 0$, i.e., $a = -p$ (`norm_eq_zero`, `add_eq_zero_iff_eq_neg`). Notice when $d = 0$, `EuclideanSpace ℝ (Fin 0)` has one point $0 = -0$, and all three clauses hold cleanly.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Hamiltonian-Completion-Of-Squares.md`):** States the completion-of-squares identity $\frac{1}{2}\lVert a \rVert^2 + \langle p, a \rangle = -\frac{1}{2}\lVert p \rVert^2 + \frac{1}{2}\lVert a + p \rVert^2$, the lower bound $-\frac{1}{2}\lVert p \rVert^2 \le \frac{1}{2}\lVert a \rVert^2 + \langle p, a \rangle$, and equality iff $a = -p$ in $\mathbb{R}^d$.
- **Challenge (`Challenges/MFG/LinearQuadratic/QuadraticHJBAnsatz.lean:51-57`):** Declares `MFG.LinearQuadratic.hamiltonian_completion_of_squares {d : ℕ} (p : EuclideanSpace ℝ (Fin d))`.
- **Match:** Exact correspondence between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $d = 1, p = 2, a = 1$ gives $5/2 = -2 + 9/2 \ge -2$, while $a = -2$ attains $-2$.
- **Junk values:** None; inner product and squared norm on `EuclideanSpace ℝ (Fin d)` involve no division, limits, or arbitrary representatives.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 7) | Ambient Euclidean dimension (arbitrary $d \in \mathbb{N}$) in the `project-lemma`. |
| `(p : EuclideanSpace ℝ (Fin d))` | ruled (plan.md section 7) | Dual momentum vector $p \in \mathbb{R}^d$ in the quadratic Hamiltonian. |
