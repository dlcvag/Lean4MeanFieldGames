---
type: "theorem"
title: "Projected Gradient Minimizing Sequence"
summary: "Under uniform step-size bounds below 2/c_1, projected gradient descent on a convex set produces a minimizing sequence for a convex functional bounded below with bounded second derivative."
tags: ["analysis-base", "convex", "optimization", "projected-gradient"]
aliases: ["Projected Gradient Minimizing Sequence", "Lemma VII.2.4"]
lean: ["AnalysisBase.Convex.projected_gradient_minimizing_sequence"]
challenge: "Challenges.AnalysisBase.Convex.ProjectedGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real Hilbert space, let $C \subseteq H$ be a convex set, and let $J : H \to \mathbb{R}$ be convex on $C$ and bounded below on $C$. Suppose there exist $J' : H \to H$, $J'' : H \to \mathcal{L}(H, H)$, and $c_1 \in \mathbb{R}$ such that for every $x \in C$ and $v \in H$, the directional derivative of $J$ at $x$ along $v$ is $\langle J'(x), v \rangle$, the directional derivative of $J'$ at $x$ along $v$ is $J''(x) v$, and $\|J''(x)\| \le c_1$. Let $(u_n)_{n \in \mathbb{N}}$ be a sequence in $C$ and $(\rho_n)_{n \in \mathbb{N}}$ a sequence of step sizes such that $0 < c_2 \le \rho_n \le c_3$ for all $n$ with $c_1 c_3 < 2$, and for each $n$, $u_{n+1}$ is a metric projection of $u_n - \rho_n J'(u_n)$ onto $C$, i.e.,

$$\|(u_n - \rho_n J'(u_n)) - u_{n+1}\| = \inf_{w \in C} \|(u_n - \rho_n J'(u_n)) - w\|.$$

Then $J(u_n) \to \inf_{w \in C} J(w)$ as $n \to \infty$.

## Notes

This is an abstraction of Lemma VII.2.4 (p. 204) of Ekeland and Témam [@Ekeland], not the lemma itself. The book states the lemma for one functional, $J = G^*$ on $L^2(\Omega)^2$ (the dual of its minimal-surface problem; its properties are Lemma VII.2.2, p. 201), and for the iteration that projects orthogonally onto one affine subspace $C$. The statement here replaces these by an arbitrary convex set $C$ in a real Hilbert space and any functional with the listed derivative bound on $C$, which is the structure the book's proof uses. The book's lemma as printed is not a special case of this statement, because the printed step condition (2.56) is weaker than the hypothesis here (see below); a corrected form of the book's lemma, with $c_3<2/c_1$, is a special case. The book concludes that $(-p^n)$ is a maximizing sequence of its dual problem, which is $J(u_n) \to \inf_C J$ for its $J$ and $C$.  Equation (2.56) in the printed text omits the upper bound $c_3 < 2 / c_1$ that the proof on pp. 204–205 uses to guarantee a strictly negative descent coefficient; the formalization states this condition as $c_1 c_3 < 2$ to avoid division by zero when $c_1 = 0$, and includes the boundedness below of $J$ on $C$ so that the infimum is finite. The printed lemma is false in the book's own model, so the added hypothesis is a correction of the source and not a restriction: take $\Omega=(0,1)^2$, $a\equiv1$, $f\equiv0$, $p^0=(1,0)$ and every $\rho_n=2\sqrt2$, which satisfy the printed setting and (2.56). Then $J'(-p^n)=-p^n/\sqrt2$ has divergence zero, the iteration gives $p^{n+1}=-p^n$, and the dual values stay at $-\sqrt2$ while the supremum is $-1$, so $(-p^n)$ is not maximizing. Here $c_1c_3=2\sqrt2>2$, so the example is excluded by the hypothesis $c_1c_3<2$. The omission is row 3 of `paper_registry/misprints/EkelandTemam1999.md` and the source finding `ET-VII-2-56-STEP`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ProjectedGradient`

**Lean:** `AnalysisBase.Convex.projected_gradient_minimizing_sequence`, in `AnalysisBase.Convex.ProjectedGradient`

```lean
AnalysisBase.Convex.projected_gradient_minimizing_sequence.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC : Convex ℝ C)
  {J : H → ℝ} (hJ_conv : ConvexOn ℝ C J) (hbdd : BddBelow (J '' C)) {J' : H → H}
  {J'' : H → H →L[ℝ] H} {c₁ : ℝ}
  (hJ' : ∀ x ∈ C, ∀ (v : H), HasDerivAt (fun t => J (x + t • v)) (inner ℝ (J' x) v) 0)
  (hJ'' : ∀ x ∈ C, ∀ (v : H), HasDerivAt (fun t => J' (x + t • v)) ((J'' x) v) 0)
  (hc₁ : ∀ x ∈ C, ‖J'' x‖ ≤ c₁) {u : ℕ → H} {ρ : ℕ → ℝ} {c₂ c₃ : ℝ} (hc₂ : 0 < c₂)
  (hρ : ∀ (n : ℕ), c₂ ≤ ρ n ∧ ρ n ≤ c₃) (hc₃ : c₁ * c₃ < 2) (hu : ∀ (n : ℕ), u n ∈ C)
  (hproj : ∀ (n : ℕ), ‖u n - ρ n • J' (u n) - u (n + 1)‖ = ⨅ w, ‖u n - ρ n • J' (u n) - ↑w‖) :
  Filter.Tendsto (fun n => J (u n)) Filter.atTop (nhds (sInf (J '' C)))
```

**Proof record:** [[Projected-Gradient-Minimizing-Sequence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
