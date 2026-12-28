---
type: "theorem"
title: "Projected Gradient Descent Step"
summary: "One projected gradient step on a convex set in a Hilbert space decreases a twice Gateaux-differentiable functional with bounded second derivative by a quadratic error term."
tags: ["analysis-base", "convex", "optimization", "projected-gradient"]
aliases: ["Projected Gradient Descent Step", "Lemma VII.2.3"]
lean: ["AnalysisBase.Convex.projected_gradient_descent_step"]
challenge: "Challenges.AnalysisBase.Convex.ProjectedGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real Hilbert space, let $C \subseteq H$ be a convex set, and let $J : H \to \mathbb{R}$ be a functional. Suppose there exist $J' : H \to H$, $J'' : H \to \mathcal{L}(H, H)$, and $c_1 \in \mathbb{R}$ such that for every $x \in C$ and $v \in H$, the directional derivative of $J$ at $x$ along $v$ is $\langle J'(x), v \rangle$, the directional derivative of $J'$ at $x$ along $v$ is $J''(x) v$, and $\|J''(x)\| \le c_1$. If $\rho > 0$, $u, u' \in C$, and $u'$ is a metric projection of $u - \rho J'(u)$ onto $C$, i.e.,

$$\|(u - \rho J'(u)) - u'\| = \inf_{w \in C} \|(u - \rho J'(u)) - w\|,$$

then

$$J(u') \le J(u) + \left(\frac{c_1}{2} - \frac{1}{\rho}\right) \|u' - u\|^2.$$

## Notes

This is an abstraction of Lemma VII.2.3 (equation (2.53), p. 203) of Ekeland and Témam [@Ekeland], not the lemma itself. The book states the lemma for one functional, $J = G^*$ on $L^2(\Omega)^2$ (the dual of its minimal-surface problem; its properties are Lemma VII.2.2, p. 201), and for the iteration that projects orthogonally onto one affine subspace $C$. The statement here replaces these by an arbitrary convex set $C$ in a real Hilbert space and any functional with the listed derivative bound on $C$, which is the structure the book's proof uses; the book's lemma is the special case.  The second-order Taylor estimate along the segment $[u, u']$ combines with the variational characterization of the metric projection onto the convex set $C$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ProjectedGradient`

**Lean:** `AnalysisBase.Convex.projected_gradient_descent_step`, in `AnalysisBase.Convex.ProjectedGradient`

```lean
AnalysisBase.Convex.projected_gradient_descent_step.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC : Convex ℝ C) {J : H → ℝ} {J' : H → H}
  {J'' : H → H →L[ℝ] H} {c₁ : ℝ}
  (hJ' : ∀ x ∈ C, ∀ (v : H), HasDerivAt (fun t => J (x + t • v)) (inner ℝ (J' x) v) 0)
  (hJ'' : ∀ x ∈ C, ∀ (v : H), HasDerivAt (fun t => J' (x + t • v)) ((J'' x) v) 0)
  (hc₁ : ∀ x ∈ C, ‖J'' x‖ ≤ c₁) {u u' : H} {ρ : ℝ} (hρ : 0 < ρ) (hu : u ∈ C) (hu' : u' ∈ C)
  (hproj : ‖u - ρ • J' u - u'‖ = ⨅ w, ‖u - ρ • J' u - ↑w‖) :
  J u' ≤ J u + (c₁ / 2 - 1 / ρ) * ‖u' - u‖ ^ 2
```

**Proof record:** [[Projected-Gradient-Descent-Step.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
