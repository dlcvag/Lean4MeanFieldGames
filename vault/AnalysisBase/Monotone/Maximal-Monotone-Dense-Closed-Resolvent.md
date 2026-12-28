---
type: "theorem"
title: "Density, closedness, and resolvent of a maximal monotone linear operator"
summary: "A maximal monotone linear operator on a real Hilbert space has dense domain, closed graph, and a contractive bounded resolvent $(I + \\lambda A)^{-1}$ for every $\\lambda > 0$."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
challenge: "Challenges.AnalysisBase.Monotone.MaximalMonotoneLinear"
lean: ["AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a real Hilbert space and let $A : D(A) \subseteq H \to H$ be a [[Maximal-Monotone-Linear-Operator|maximal monotone linear operator]]. Then:

1. the domain $D(A)$ is dense in $H$;
2. $A$ is a closed operator (its graph is closed in $H \times H$);
3. for every $\lambda > 0$, the map $u \mapsto u + \lambda A u$ is a bijection from $D(A)$ onto $H$, the [[Monotone-Resolvent|resolvent]] $J_\lambda \in \mathcal{L}(H)$ is its two-sided inverse (meaning $J_\lambda(u + \lambda A u) = u$ for all $u \in D(A)$, and for each $f \in H$ there exists $u \in D(A)$ with $J_\lambda f = u$ and $u + \lambda A u = f$), and $\Vert J_\lambda \Vert_{\mathcal{L}(H)} \le 1$.

## Why it matters

Density of $D(A)$ ensures the Hilbert-space adjoint $A^*$ is well-defined, closedness allows passing to limits in $A u_n$, and the contractive resolvent $J_\lambda$ for all $\lambda > 0$ drives the Yosida approximation and Hille–Yosida theorem.

## Proof idea

For density, if $f \perp D(A)$, solving $v_0 + A v_0 = f$ and testing with $v_0$ gives $\Vert v_0 \Vert^2 \le \langle v_0 + A v_0, v_0 \rangle = 0$, hence $v_0 = 0$ and $f = 0$. For the resolvent, monotonicity gives $\Vert u \Vert \le \Vert u + \lambda A u \Vert$; surjectivity of $I + \lambda A$ for all $\lambda > 0$ follows from surjectivity at $\lambda = 1$ by a Banach contraction argument on the open-and-closed set of $\lambda > 0$ where $I + \lambda A$ is surjective. Closedness of $A$ then follows from identifying $G(A) = \{(u, f) \in H \times H : J_1(u + f) = u\}$.

## Fidelity

This is Brezis (2011), Section 7.1, Proposition 7.1, printed p. 181. The definitions it uses are in `AnalysisBase.Spec.Monotone.Linear`, and its challenge is `Challenges.AnalysisBase.Monotone.MaximalMonotoneLinear`, whose target copies the Lean signature exactly.

Vacuity check: part (c) explicitly asserts both two-sided inverse equations alongside `‖monotoneResolvent A lam‖ ≤ 1`, ruling out any degenerate `0`-branch satisfaction; all hypotheses are satisfied by any bounded monotone operator such as $A = 0$ or $A = I$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.MaximalMonotoneLinear`

**Lean:** `AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent`, in `AnalysisBase.Monotone.MaximalMonotoneLinear`

```lean
AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
  (hA : AnalysisBase.Monotone.IsMaximalMonotoneLinear A) :
  Dense ↑A.domain ∧
    A.IsClosed ∧
      ∀ ⦃lam : ℝ⦄,
        0 < lam →
          (Function.Bijective fun u => ↑u + lam • ↑A u) ∧
            (∀ (u : ↥A.domain),
                (AnalysisBase.Monotone.monotoneResolvent A lam) (↑u + lam • ↑A u) = ↑u) ∧
              (∀ (f : H),
                  ∃ u,
                    (AnalysisBase.Monotone.monotoneResolvent A lam) f = ↑u ∧ ↑u + lam • ↑A u = f) ∧
                ‖AnalysisBase.Monotone.monotoneResolvent A lam‖ ≤ 1
```

**Proof record:** [[Maximal-Monotone-Dense-Closed-Resolvent.proof]]

## Lean dependencies

- [[Maximal-Monotone-Linear-Operator]]
- [[Monotone-Resolvent]]
<!-- generated:end -->
