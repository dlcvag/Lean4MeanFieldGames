# Audit comparison: `Distance-To-Boundary-Eikonal`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Exercise 8 of Chapter 1 (`Exercise Eikonal`, `chapter1-HJ.tex`, lines 601–611):

Let $U \subset \mathbb{R}^n$ be a bounded domain (open, connected, nonempty) with smooth boundary (in $\mathbb{R}^n$, standing $n \ge 1$). Let $u(x) = \mathrm{dist}(x, \partial U)$ for $x \in \overline{U}$. Then $u$ is Lipschitz continuous, $u = 0$ on $\partial U$, and $u$ is a viscosity solution of $|Du| - 1 = 0$ in $U$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.EikonalDistance` declares both `infDist_frontier_isStaticViscositySolution_eikonal` and `infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded` with the exact signatures in the note. Both theorems strictly generalize Tran's Exercise 8 by dropping smoothness of $\partial U$ and connectedness of $U$; part 1 further drops boundedness and requires only `(frontier U).Nonempty`.
- **Sign check:** `fun _ _ p => ‖p‖ - 1` is the correct sign for the distance-to-boundary function (at a ridge point such as $x = 0$ for $U = (-1, 1)$, $D^+ u(0) = [-1, 1]$ satisfies $\|p\| - 1 \le 0$ and $D^- u(0) = \emptyset$).
- **Constants and witnesses:** Lipschitz constant is explicitly `1` (`LipschitzWith 1`), sharpening Tran's "Lipschitz continuous".
- **Vacuity and junk values:** Satisfiable by $U = B(0, 1)$ in $\mathbb{R}^n$ ($n > 0$). `Metric.infDist x (frontier U)` would return the junk value `0` if `frontier U = ∅`, which is excluded by `hfr_ne` in part 1 and ruled out by `hn : 0 < n`, `hU_open`, `hU_bdd`, `hU_ne` in part 2 (note that `0 < n` is essential in part 2 since $\mathbb{R}^0$ has $U = \{0\}$ bounded, open, nonempty with $\partial U = \emptyset$). No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Distance-To-Boundary-Eikonal`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Exercise 8. |
| `(hn : 0 < n)` (in part 2) | standing | Positive dimension $n \ge 1$ (standing in Tran's $\mathbb{R}^n$, and required so bounded open nonempty $U$ has nonempty frontier). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | source | Subset $U \subset \mathbb{R}^n$ in Tran Exercise 8. |
| `(hU_open : IsOpen U)` | source | Openness of the domain $U$ in Tran Exercise 8. |
| `(hfr_ne : (frontier U).Nonempty)` (in part 1) | source | Nonemptiness of $\partial U$, weaker than Tran's bounded smooth domain hypothesis (and ensures `Metric.infDist` is genuine). |
| `(hU_bdd : Bornology.IsBounded U)` (in part 2) | source | Boundedness of $U$ in Tran Exercise 8 (line 602). |
| `(hU_ne : U.Nonempty)` (in part 2) | standing | Nonemptiness of a domain $U$ in Tran Exercise 8 (required together with boundedness and $n > 0$ so $\partial U \neq \emptyset$). |
