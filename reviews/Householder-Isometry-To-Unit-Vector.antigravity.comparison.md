Verdict: PASS

# Fidelity Audit: `Householder-Isometry-To-Unit-Vector`

- **Note:** `vault/AnalysisBase/Lp/Householder-Isometry-To-Unit-Vector.md`
- **Lean declaration:** `AnalysisBase.Lp.exists_linearIsometryEquiv_map_single`
- **Challenge:** `Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix a dimension $d \ge 1$ and a unit vector $\nu \in \mathbb{R}^d$ with $\|\nu\| = 1$.
- Let $e_0 = (1, 0, \dots, 0) \in \mathbb{R}^d$.
- **Claim:** There exists a linear isometric equivalence $R : \mathbb{R}^d \to \mathbb{R}^d$ such that $R e_0 = \nu$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$. |
| `(hd : 1 ≤ d)` | source | Ensures $d \ge 1$ so the first basis vector $e_0 = \mathrm{single}\ \langle 0, hd \rangle\ 1$ exists. |
| `{ν : EuclideanSpace ℝ (Fin d)}` | source | Target vector in $\mathbb{R}^d$. |
| `(hν : ‖ν‖ = 1)` | source | Unit-norm hypothesis $\|\nu\| = 1$. |

## Proof sketch (project lemma, `plan.md` §7)

Since $\|e_0\| = 1 = \|\nu\|$, let $R$ be the orthogonal reflection across the hyperplane $(\mathbb{R} \cdot (e_0 - \nu))^\perp$ (Householder reflection; Mathlib's `Submodule.reflection` and `Submodule.reflection_sub`). Explicitly:

- If $\nu = e_0$, then $e_0 - \nu = 0$, the orthogonal complement is all of $\mathbb{R}^d$, and $R = \mathrm{id}$ satisfies $R e_0 = e_0 = \nu$.
- If $\nu \ne e_0$, then $\|e_0 - \nu\| > 0$. Writing $u = e_0 - \nu$, the reflection $R(x) = x - 2 \frac{\langle x, u \rangle}{\|u\|^2} u$ is a linear isometric equivalence, and since $\|e_0\|^2 = \|\nu\|^2 = 1$,
  $$2 \langle e_0, e_0 - \nu \rangle = 2(1 - \langle e_0, \nu \rangle) = \|e_0\|^2 - 2\langle e_0, \nu \rangle + \|\nu\|^2 = \|e_0 - \nu\|^2,$$
  so $R(e_0) = e_0 - (e_0 - \nu) = \nu$.

## Detailed comparison

1. **Quantifiers and types:** `EuclideanSpace.single ⟨0, hd⟩ 1` is exactly $e_0 = (1, 0, \dots, 0) \in \mathbb{R}^d$, and `EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` is a real linear isometric equivalence.
2. **Edge cases:** At `d = 1`, the only unit vectors are $\pm e_0$; `R = id` handles $e_0$ and `R = -id` handles $-e_0$. No junk values, divisions, integrals, or derivatives appear.
3. **Constants and witnesses:** The witness $R$ depends on $d$ and $\nu$, matching the statement.
4. **Vacuity and fidelity:** Non-vacuous for all $d \ge 1$ (e.g., $\nu = e_0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
