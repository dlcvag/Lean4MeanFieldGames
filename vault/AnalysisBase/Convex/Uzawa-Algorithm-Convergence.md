---
type: "theorem"
title: "Strong Convergence of Uzawa's Algorithm"
summary: "Under strong monotonicity of J', Lipschitz continuity of Phi, and step sizes bounded below 2 alpha / c^2, Uzawa's primal-dual algorithm converges strongly in the primal variable to a saddle point."
tags: ["analysis", "convex", "optimization", "uzawa"]
aliases: ["Proposition VII.1.1", "Uzawa's Algorithm"]
lean: ["AnalysisBase.Convex.uzawa_tendsto"]
challenge: "Challenges.AnalysisBase.Convex.Uzawa"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a real normed space, let $Z$ be a real inner product space, and let $A \subseteq V$ and $B \subseteq Z$ be convex subsets. Let $J : V \to \mathbb{R}$ be Gâteaux differentiable on $A$ with derivative $J' : V \to V^*$ strongly monotone on $A$ with constant $\alpha > 0$:

$$\langle J'(u) - J'(v), u - v \rangle \ge \alpha \|u - v\|^2 \quad \text{for all } u, v \in A.$$

Let $\Phi : V \to Z$ satisfy:
- for every $p \in B$, $v \mapsto \langle p, \Phi(v) \rangle_Z$ is convex on $A$;
- $\|\Phi(u) - \Phi(v)\|_Z \le c \|u - v\|_V$ for all $u, v \in A$.

Suppose $(\bar{u}, \bar{p}) \in A \times B$ is a saddle point of $L(u, p) = J(u) + \langle p, \Phi(u) \rangle_Z$ on $A \times B$. Let $(u_n)$ be a sequence in $A$, $(p_n)$ a sequence in $B$, and $(\rho_n)$ a sequence of real step sizes such that:
- $0 < \rho_{\min} \le \rho_n \le \rho_{\max}$ for all $n$, with $c^2 \rho_{\max} < 2 \alpha$;
- for every $n$, $u_n$ minimizes $v \mapsto J(v) + \langle p_n, \Phi(v) \rangle_Z$ over $A$;
- for every $n$, $p_{n+1} \in B$ is a metric projection of $p_n + \rho_n \Phi(u_n)$ onto $B$, i.e., $\|(p_n + \rho_n \Phi(u_n)) - p_{n+1}\|_Z \le \|(p_n + \rho_n \Phi(u_n)) - q\|_Z$ for all $q \in B$.

Then $u_n \to \bar{u}$ strongly in $V$ as $n \to \infty$.

## Why it matters

Uzawa's algorithm is the classical primal–dual decomposition method for constrained convex optimization, turning a coupled saddle-point problem into alternating primal minimizations and projected dual gradient ascents.

## Proof idea

Using the non-expansiveness of projection onto $B$ and the first-order mixed variational inequalities at $u_n$ and $\bar{u}$, the dual error satisfies $\|p_{n+1} - \bar{p}\|^2 + \beta \|u_n - \bar{u}\|^2 \le \|p_n - \bar{p}\|^2$ with $\beta = \rho_{\min}(2\alpha - c^2 \rho_{\max}) > 0$. Telescoping this Lyapunov decrease forces $\|u_n - \bar{u}\|^2 \to 0$.

## Fidelity

This is Ekeland and Témam (1999), Chapter VII, Section 1.1, Proposition 1.1, printed pp. 186–190, equations (1.1)–(1.9) and (1.19)–(1.32). It corrects the misprint $\|u - v\|_V^2$ for $\|u - v\|_V$ in equation (1.9) on p. 187, writes the step bound (1.31) without division as $c^2 \rho_{\max} < 2 \alpha$ (valid even when $c = 0$), and takes existence of a saddle point $(\bar{u}, \bar{p})$ directly as a hypothesis (which drops boundedness of $B$ and completeness/closedness assumptions needed only for existence). Vacuity check: satisfied by $J(u) = u^2$, $\Phi(u) = u$ on $A = B = \mathbb{R}$; no `fderiv`, integrals, or division appear.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Uzawa`

**Lean:** `AnalysisBase.Convex.uzawa_tendsto`, in `AnalysisBase.Convex.Uzawa`

```lean
AnalysisBase.Convex.uzawa_tendsto.{u_1, u_2} {V : Type u_1} {Z : Type u_2} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {A : Set V} {B : Set Z}
  (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B) {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
  (hJ_deriv : ∀ u ∈ A, ∀ (w : V), HasDerivAt (fun t => J (u + t • w)) ((J' u) w) 0) {α c : ℝ}
  (hα : 0 < α) (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
  (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A fun v => inner ℝ p (Φ v))
  (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖) {u_bar : V} (hu_bar : u_bar ∈ A)
  {p_bar : Z} (hp_bar : p_bar ∈ B)
  (hsaddle : IsSaddlePointOn A B (fun u p => J u + inner ℝ p (Φ u)) u_bar p_bar) {u : ℕ → V}
  {p : ℕ → Z} {ρ : ℕ → ℝ} {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min)
  (hρ_bounds : ∀ (n : ℕ), ρ_min ≤ ρ n ∧ ρ n ≤ ρ_max) (hρ_max : c ^ 2 * ρ_max < 2 * α)
  (hu_mem : ∀ (n : ℕ), u n ∈ A)
  (hu_min : ∀ (n : ℕ), ∀ v ∈ A, J (u n) + inner ℝ (p n) (Φ (u n)) ≤ J v + inner ℝ (p n) (Φ v))
  (hp_mem : ∀ (n : ℕ), p n ∈ B)
  (hp_proj : ∀ (n : ℕ), ∀ q ∈ B, ‖p n + ρ n • Φ (u n) - p (n + 1)‖ ≤ ‖p n + ρ n • Φ (u n) - q‖) :
  Filter.Tendsto u Filter.atTop (nhds u_bar)
```

**Proof record:** [[Uzawa-Algorithm-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
