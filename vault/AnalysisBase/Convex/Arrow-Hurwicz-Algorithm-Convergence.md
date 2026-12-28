---
type: "theorem"
title: "Strong Convergence of the Arrow-Hurwicz Algorithm"
summary: "For a quadratic Lagrangian with symmetric operator A and linear coupling Phi, the Arrow-Hurwicz primal-dual iteration converges strongly in the primal variable under the coupled step-size condition."
tags: ["analysis", "convex", "optimization", "arrow-hurwicz"]
aliases: ["Proposition VII.1.2", "Arrow-Hurwicz Algorithm"]
lean: ["AnalysisBase.Convex.arrow_hurwicz_tendsto"]
challenge: "Challenges.AnalysisBase.Convex.Uzawa"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be real Hilbert spaces, let $B \subseteq Z$ be a convex subset, let $A \in \mathcal{L}(V)$ be symmetric ($\langle A u, v \rangle_V = \langle u, A v \rangle_V$ for all $u, v \in V$), let $\ell \in V$, and let $\Phi \in \mathcal{L}(V, Z)$ with Hilbert-space adjoint $\Phi^* \in \mathcal{L}(Z, V)$. Suppose $(\bar{u}, \bar{p}) \in V \times B$ is a saddle point on $V \times B$ of the quadratic Lagrangian

$$L(u, p) = \frac{1}{2} \langle A u, u \rangle_V - \langle \ell, u \rangle_V + \langle p, \Phi u \rangle_Z.$$

Let $(u_n)$ be a sequence in $V$, $(p_n)$ a sequence in $B$, and $\rho_1, \rho_2 > 0$ step sizes satisfying:
- $\rho_1 \rho_2 \|\Phi\|^2 < 2 (1 - \|I - \rho_1 A\|_{\mathcal{L}(V)})$;
- $u_{n+1} = u_n - \rho_1 (A u_n - \ell + \Phi^* p_n)$ for all $n$;
- for every $n$, $p_{n+1} \in B$ is a metric projection of $p_n + \rho_2 \Phi(u_{n+1})$ onto $B$, i.e., $\|(p_n + \rho_2 \Phi(u_{n+1})) - p_{n+1}\|_Z \le \|(p_n + \rho_2 \Phi(u_{n+1})) - q\|_Z$ for all $q \in B$.

Then $u_n \to \bar{u}$ strongly in $V$ as $n \to \infty$.

## Why it matters

Unlike Uzawa's method, which solves a full minimization problem at each step, the Arrow–Hurwicz algorithm takes a single explicit primal gradient step followed by a projected dual ascent step, making each iteration cheap for quadratic saddle-point problems.

## Proof idea

First-order optimality of $(\bar{u}, \bar{p})$ gives $A \bar{u} - \ell + \Phi^* \bar{p} = 0$ and $\langle q - \bar{p}, \Phi \bar{u} \rangle_Z \le 0$ for $q \in B$. Combining the primal error recursion $u_{n+1} - \bar{u} = (I - \rho_1 A)(u_n - \bar{u}) - \rho_1 \Phi^*(p_n - \bar{p})$ with projection non-expansiveness for $p_{n+1} - \bar{p}$ yields a weighted quadratic Lyapunov functional decreasing by a positive multiple of $\|u_{n+1} - \bar{u}\|^2$, which telescopes to zero.

## Fidelity

This is Ekeland and Témam (1999), Chapter VII, Section 1.2, Proposition 1.2, printed pp. 191–193, equations (1.33)–(1.50), written in canonical Riesz-identified form (`A : V →L[ℝ] V`, `ℓ : V`, `Φ.adjoint : Z →L[ℝ] V`). It fixes two errors in the printed text: (1) equation (1.36) on p. 191 prints $J(v) = \langle A v, v \rangle - 2 \langle \ell, v \rangle$, missing a factor of $1/2$ needed so that $J'(u) = A u - \ell$ matches (1.39) and (1.41) (without $1/2$, $V = Z = \mathbb{R}$, $B = \{1\}$, $A = I$, $\ell = 0$, $\Phi = I$ converges to $-1 \ne -1/2$); (2) p. 191 claims existence of a saddle point on unbounded closed convex $B$, which fails on $\ell^2(\mathbb{N})$ when $\Phi$ does not have closed range, so saddle-point existence is taken as a hypothesis. Vacuity check: `norm_id_sub_smul_lt_one_of_symmetric_coercive` guarantees the step condition is satisfiable whenever $A$ is symmetric and coercive; no `fderiv`, integrals, or division appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Uzawa`

**Lean:** `AnalysisBase.Convex.arrow_hurwicz_tendsto`, in `AnalysisBase.Convex.Uzawa`

```lean
AnalysisBase.Convex.arrow_hurwicz_tendsto.{u_1, u_2} {V : Type u_1} {Z : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] [CompleteSpace Z] {B : Set Z} (hB_conv : Convex ℝ B) (A : V →L[ℝ] V)
  (ℓ : V) (Φ : V →L[ℝ] Z) (hA_symm : ∀ (u v : V), inner ℝ (A u) v = inner ℝ u (A v)) {u_bar : V}
  {p_bar : Z} (hp_bar : p_bar ∈ B)
  (hsaddle :
    IsSaddlePointOn Set.univ B (fun u p => 1 / 2 * inner ℝ (A u) u - inner ℝ ℓ u + inner ℝ p (Φ u))
      u_bar p_bar)
  {u : ℕ → V} {p : ℕ → Z} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
  (hstep : ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖))
  (hu_step :
    ∀ (n : ℕ), u (n + 1) = u n - ρ₁ • (A (u n) - ℓ + (ContinuousLinearMap.adjoint Φ) (p n)))
  (hp_mem : ∀ (n : ℕ), p n ∈ B)
  (hp_proj :
    ∀ (n : ℕ), ∀ q ∈ B, ‖p n + ρ₂ • Φ (u (n + 1)) - p (n + 1)‖ ≤ ‖p n + ρ₂ • Φ (u (n + 1)) - q‖) :
  Filter.Tendsto u Filter.atTop (nhds u_bar)
```

**Proof record:** [[Arrow-Hurwicz-Algorithm-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
