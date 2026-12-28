Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/Domains/Piola-Identity.md` is tagged `project-lemma` with `sources: []` (classical vector-calculus identity, with no bibliographic source printing it in this form, per `plan.md`, section 7). Its statement defines the scope:
- Let $Y : \mathbb{R}^d \to \mathbb{R}^d$ be of class $C^2$, and let $J(a) = (\partial_c Y_r(a))_{r,c}$ be its Jacobian matrix, with coordinate derivative $\partial_c$ as in `[[Smooth-Periodic-Function]]`.
- Write $\operatorname{adj} J$ for the adjugate (transpose of the cofactor matrix), so $(\operatorname{adj} J)_{ji}$ is the cofactor of entry $(i, j)$.
- Then for every point $x \in \mathbb{R}^d$ and every index $i$,
  $$\sum_{j=1}^d \partial_j\big((\operatorname{adj} J)_{ji}\big)(x) = 0.$$

## Comparison: Vault Note vs. Lean Declaration

In `Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean`:
- `piola_identity {d : ℕ} {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hY : ContDiff ℝ 2 Y) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : let J := fun a => Matrix.of (fun r c => partialDeriv c (fun y => Y y r) a); ∑ j : Fin d, partialDeriv j (fun a => (J a).adjugate j i) x = 0`

Every binder, hypothesis, index convention `(J a).adjugate j i`, and conclusion matches the vault statement directly.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md, section 7, project lemma) | Euclidean dimension $d$ matching the note ($\mathbb{R}^d$). |
| `{Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}` | ruled (plan.md, section 7, project lemma) | Map $Y : \mathbb{R}^d \to \mathbb{R}^d$ stated in the note. |
| `(hY : ContDiff ℝ 2 Y)` | ruled (plan.md, section 7, project lemma) | $C^2$ regularity of $Y$ on $\mathbb{R}^d$ stated in the note. |
| `(x : EuclideanSpace ℝ (Fin d))` | ruled (plan.md, section 7, project lemma) | Point $x \in \mathbb{R}^d$ stated in the note. |
| `(i : Fin d)` | ruled (plan.md, section 7, project lemma) | Index $i$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** Since `hY : ContDiff ℝ 2 Y` holds globally on `EuclideanSpace ℝ (Fin d)`, `partialDeriv c (fun y => Y y r)` is $C^1$ everywhere, and each `(J a).adjugate j i` is a polynomial in those entries, hence $C^1$ everywhere. Thus every `partialDeriv` call evaluates a genuine directional derivative with no differentiability junk value `0`.
- **Non-vacuity:** Non-vacuous; e.g., in $d = 2$, $Y(a) = (a_1 + a_2^2, a_2)$ is $C^2$ with non-constant adjugate $\begin{pmatrix} 1 & -2a_2 \\ 0 & 1 \end{pmatrix}$, and $\partial_1(1) + \partial_2(0) = 0$, $\partial_1(-2a_2) + \partial_2(1) = 0$. (Trivially vacuous for `d = 0`, where `Fin 0` is empty, which matches all finite dimensions $d \in \mathbb{N}$.)
- **Proof sketch:** Write `(J a).adjugate j i` (cofactor $(i, j)$ of $J(a)$) as the alternating sum over permutations $\sigma$ of `Fin d` with $\sigma(i) = j$ of $\operatorname{sgn}(\sigma) \prod_{r \ne i} J(a)_{r, \sigma(r)}$. Differentiating with $\partial_j$ by the product rule yields a sum over $(j, \sigma, r \ne i)$ of $\operatorname{sgn}(\sigma) (\partial_j \partial_{\sigma(r)} Y_r(a)) \prod_{s \notin \{i, r\}} J(a)_{s, \sigma(s)}$. For each fixed $r \ne i$, pairing $(j, \sigma)$ with $(\sigma(r), \sigma \circ (i\; r))$ flips $\operatorname{sgn}(\sigma)$ while swapping $j = \sigma(i)$ and $\sigma(r)$ and leaving the remaining product factors unchanged; symmetry of mixed second partial derivatives ($\partial_j \partial_{\sigma(r)} Y_r = \partial_{\sigma(r)} \partial_j Y_r$, from `ContDiff ℝ 2 Y`) cancels the pair to $0$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for `Piola-Identity`.
