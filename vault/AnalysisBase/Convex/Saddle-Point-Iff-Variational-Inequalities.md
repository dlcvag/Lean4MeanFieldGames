---
type: "theorem"
title: "Variational Inequality Characterization of Saddle Points"
summary: "A pair (u_bar, p_bar) in A x B is a saddle point of a convex-concave Gateaux-differentiable function L if and only if it satisfies the primal and dual first-order variational inequalities."
tags: ["analysis", "convex", "saddle-points", "variational-inequalities"]
aliases: ["Proposition VI.1.6"]
lean: ["AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be real normed spaces, let $A \subseteq V$ and $B \subseteq Z$ be convex subsets, and let $L : V \to Z \to \mathbb{R}$. Suppose that:
- for every $p \in B$, $u \mapsto L(u, p)$ is convex on $A$, and there exists $L_u' : V \to Z \to V^*$ such that for all $u \in A$ and $v \in V$, the directional derivative of $t \mapsto L(u + t v, p)$ at $0$ is $\langle L_u'(u, p), v \rangle$;
- for every $u \in A$, $p \mapsto L(u, p)$ is concave on $B$, and there exists $L_p' : V \to Z \to Z^*$ such that for all $p \in B$ and $q \in Z$, the directional derivative of $t \mapsto L(u, p + t q)$ at $0$ is $\langle L_p'(u, p), q \rangle$.

Then for $(\bar{u}, \bar{p}) \in A \times B$, $(\bar{u}, \bar{p})$ is a saddle point of $L$ on $A \times B$ if and only if

$$\langle L_u'(\bar{u}, \bar{p}), u - \bar{u} \rangle \ge 0 \quad \text{for all } u \in A$$

and

$$\langle L_p'(\bar{u}, \bar{p}), p - \bar{p} \rangle \le 0 \quad \text{for all } p \in B.$$

## Why it matters

This converts a constrained convex–concave minimax problem into a coupled system of first-order variational inequalities, which is the starting point for Euler–Lagrange equations and monotone-operator formulations of saddle-point problems.

## Proof idea

For $(\bar{u}, \bar{p}) \in A \times B$, the saddle-point condition splits into minimizing $u \mapsto L(u, \bar{p})$ on $A$ and minimizing $p \mapsto -L(\bar{u}, p)$ on $B$. Applying the first-order variational inequality characterization of convex minimization (`isMinOn_iff_variational_inequality`) to both problems gives the equivalence.

## Fidelity

This is Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.6, printed pp. 169–170, equations (1.17)–(1.20). It corrects the misprint $\partial L / \partial v$ for $\partial L / \partial p$ in equation (1.20) on p. 170. Unused Chapter VI standing hypotheses (1.13)–(1.16) are omitted. Gâteaux differentiability is stated via `HasDerivAt` at $0$ with explicit continuous linear functionals `Lu'` and `Lp'` rather than `fderiv`, avoiding any vacuous default value. Vacuity check: satisfied by $L(u, p) = u^2 - p^2$ on $\mathbb{R} \times \mathbb{R}$; explicit `hu : ubar ∈ A` and `hp : pbar ∈ B` match Definition VI.1.1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities.{u_1, u_2} {V : Type u_1}
  {Z : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Set V} {B : Set Z} (hA : Convex ℝ A) (hB : Convex ℝ B) (L : V → Z → ℝ)
  (hL_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => L u p) (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => L u p)
  {Lu' : V → Z → StrongDual ℝ V}
  (hLu : ∀ p ∈ B, ∀ u ∈ A, ∀ (v : V), HasDerivAt (fun t => L (u + t • v) p) ((Lu' u p) v) 0)
  {Lp' : V → Z → StrongDual ℝ Z}
  (hLp : ∀ u ∈ A, ∀ p ∈ B, ∀ (q : Z), HasDerivAt (fun t => L u (p + t • q)) ((Lp' u p) q) 0)
  {ubar : V} (hu : ubar ∈ A) {pbar : Z} (hp : pbar ∈ B) :
  IsSaddlePointOn A B L ubar pbar ↔
    (∀ u ∈ A, 0 ≤ (Lu' ubar pbar) (u - ubar)) ∧ ∀ p ∈ B, (Lp' ubar pbar) (p - pbar) ≤ 0
```

**Proof record:** [[Saddle-Point-Iff-Variational-Inequalities.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
