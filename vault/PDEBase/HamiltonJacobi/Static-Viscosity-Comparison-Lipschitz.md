---
type: "theorem"
title: "Comparison for the static Hamilton–Jacobi equation when one function is Lipschitz"
summary: "If the Hamiltonian is uniformly continuous on slabs, a bounded continuous subsolution lies below a bounded Lipschitz supersolution, and a bounded Lipschitz subsolution lies below a bounded continuous supersolution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_right", "PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_left"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Throughout, $n \in \mathbb{N}$ and $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfies: for every $R > 0$, $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$, where $B(0, R)$ is the open ball and the product carries the product metric. Nothing else is assumed of $H$: no boundedness, no Lipschitz bound and no growth in $p$. The equation is $u + H(x, Du) = 0$ on all of $\mathbb{R}^n$, with sub- and supersolutions in the sense of [[Static-Viscosity-Subsolution]] and [[Static-Viscosity-Supersolution]].

1. (The supersolution is Lipschitz.) Let $L \ge 0$. Let $u : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, and a [[Static-Viscosity-Subsolution]]. Let $v : \mathbb{R}^n \to \mathbb{R}$ be bounded, globally $L$-Lipschitz, and a [[Static-Viscosity-Supersolution]]. Then $u(x) \le v(x)$ for every $x \in \mathbb{R}^n$. Here the function $v$, the supersolution, carries the Lipschitz bound; $u$ is only continuous.
2. (The subsolution is Lipschitz.) Let $L \ge 0$. Let $u$ be bounded, globally $L$-Lipschitz, and a [[Static-Viscosity-Subsolution]]. Let $v$ be bounded and continuous, and a [[Static-Viscosity-Supersolution]]. Then $u(x) \le v(x)$ for every $x$. Here $u$, the subsolution, carries the Lipschitz bound; $v$ is only continuous.

## Why it matters

The classical comparison principle ([[Static-Viscosity-Comparison]]) needs a Lipschitz condition on $H$ in both variables and uniform continuity of both functions. When one of the two functions is already known to be Lipschitz, as for the solution built by Perron's method ([[Perron-Static-Viscosity-Solution]]), the hypotheses on $H$ and on the other function can be relaxed greatly. This gives uniqueness of bounded continuous solutions within that setting ([[Static-Viscosity-Uniqueness-Lipschitz]]).

## Proof idea

Part 1 repeats the doubling of variables of [[Static-Viscosity-Comparison]] with the penalised function $u(x) - v(y) - \|x - y\|^2/\varepsilon^2 - \varepsilon(\|x\|^2 + \|y\|^2)$, whose maximum is attained by boundedness. Comparing the maximum with the value at the diagonal point $(x_\varepsilon, x_\varepsilon)$ and using that $v$ is $L$-Lipschitz gives $\|x_\varepsilon - y_\varepsilon\|/\varepsilon^2 \le L + 1$ for small $\varepsilon$. Hence the two test momenta, $\tfrac{2}{\varepsilon^2}(x_\varepsilon - y_\varepsilon) + 2\varepsilon x_\varepsilon$ and $\tfrac{2}{\varepsilon^2}(x_\varepsilon - y_\varepsilon) - 2\varepsilon y_\varepsilon$, stay in a fixed ball $B(0, 2L + 4)$ and their base points are at distance tending to $0$, so uniform continuity of $H$ on $\mathbb{R}^n \times B(0, 2L+4)$ closes the argument. Part 2 follows from part 1 by negation: $(u, v, H)$ is replaced by $(-v, -u, (x, p) \mapsto -H(x, -p))$, which swaps the roles of sub- and supersolution.

## Fidelity

1. Tran (2021), Remark 1.21, item 3, `chapter1-HJ.tex`, lines 999–1017 (the label is `rem:2-comment`). The book gives a short sketch for two viscosity solutions in $\mathrm{BUC}(\mathbb{R}^n)$, one of them Lipschitz, referring to Step 2 of the proof of Theorem 1.18.
2. Differences from the book:
   - The book states it for two solutions, saying how uniqueness follows. The Lean states it for one subsolution and one supersolution, in both orders, which is the form from which uniqueness follows by two applications. The solution form is in [[Static-Viscosity-Uniqueness-Lipschitz]].
   - The book takes the non-Lipschitz function in $\mathrm{BUC}$ (bounded and uniformly continuous). The Lean takes it bounded and continuous only: uniform continuity is not assumed. This is more general and consistent with the book's use, since the proof only needs the attained maximum.
   - The book's replacement assumption for $H$ is $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R > 0$. The Lean assumes only uniform continuity on each slab, without boundedness; this is weaker and is the form used by [[Coercive-Static-Hamiltonian]] for its uniform-continuity field.
   - The Lipschitz constant is not fixed in advance: $L \ge 0$ is arbitrary and the conclusion does not depend on it. In part 1 the function that is Lipschitz is $v$ (supersolution); in part 2 it is $u$ (subsolution).
   - The book's functions are viscosity solutions; the Lean needs only the one-sided inequalities, with the continuity (and boundedness) kept as separate hypotheses, as in the other static notes.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|$ (uniformly continuous on every slab), $u = -1$, $v = 1$, which are constants, bounded, Lipschitz with $L = 0$, with $D^+ = D^- = \{0\}$ and $u + H(x, 0) = -1 \le 0$, $v + H(x, 0) = 1 \ge 0$. The statement contains no derivative with a junk value: the differentials are inequality-defined sets (empty where there is no supergradient). No integral, infimum, supremum or division occurs. The conclusion is not trivially true: it fails if the hypothesis that $u$ is a subsolution is dropped.
4. Misprints: Misprints 4 and 5 of `paper_registry/misprints/Tran2021.md` concern the numbering and a letter in item 2 of Remark 1.21, not item 3. Item 3 is read as printed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparisonLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_right`, in `PDEBase.HamiltonJacobi.StaticComparisonLipschitz`

```lean
PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_right {n : ℕ} {L : NNReal}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
  (hu_cont : Continuous u) (hv_bdd : Bornology.IsBounded (Set.range v)) (hv_lip : LipschitzWith L v)
  (hu_sub : PDEBase.HamiltonJacobi.IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v)
  (x : EuclideanSpace ℝ (Fin n)) : u x ≤ v x
```

**Proof record:** [[Static-Viscosity-Comparison-Lipschitz.proof]]

## Lean dependencies

- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
<!-- generated:end -->
