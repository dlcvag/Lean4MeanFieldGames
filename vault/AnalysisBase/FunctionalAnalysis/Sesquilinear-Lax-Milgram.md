---
type: "theorem"
title: "Sesquilinear Lax–Milgram Theorem"
summary: "Every continuous linear functional on a real or complex Hilbert space is uniquely represented by a bounded sesquilinear form that is coercive in modulus."
tags: ["functional-analysis", "hilbert-space", "lax-milgram", "sesquilinear-form"]
aliases: ["Sesquilinear-Lax-Milgram", "Friedman Theorem 6.2.7"]
lean: ["AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $B : H \times H \to \mathbb{K}$ be a continuous sesquilinear form (linear in its first argument and conjugate-linear in its second argument). Suppose there exists a real constant $c > 0$ such that

$$c \|x\|^2 \le \lvert B(x, x) \rvert \qquad \text{for all } x \in H.$$

Then for every continuous linear functional $f \in H^\star$, there exists a unique $z \in H$ such that $f(x) = B(x, z)$ for all $x \in H$.

## Why it matters

The sesquilinear Lax–Milgram theorem provides existence and uniqueness for linear variational problems on both real and complex Hilbert spaces, including non-symmetric elliptic PDEs and complex-valued resolvent equations where coercivity holds in modulus rather than only in the real part.

## Proof idea

For each $y \in H$, the map $x \mapsto B(x, y)$ belongs to $H^\star$, so by the Fréchet–Riesz isomorphism there is a unique bounded linear operator $T : H \to H$ satisfying $\langle T y, x \rangle = B(x, y)$ for all $x, y \in H$. The modulus coercivity bound gives $c \|x\|^2 \le \lvert \langle T x, x \rangle \rvert$, which implies that $T$ is bijective; solving $T z = \sigma^{-1}(f)$ yields the unique $z \in H$.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 6, Section 6.2, Theorem 6.2.7, printed pp. 207–208.
- **Differences:** Friedman states linearity in the first argument, conjugate-linearity in the second, and boundedness $\lvert B(x, y) \rvert \le C \|x\| \|y\|$ separately; the Lean theorem bundles these into `B : H →L[𝕜] H →L⋆[𝕜] 𝕜`, which is equivalent. It also covers both $\mathbb{R}$ and $\mathbb{C}$ uniformly via `[RCLike 𝕜]`.
- **Vacuity check:** The hypotheses `0 < c` and `∀ x, c * ‖x‖ ^ 2 ≤ ‖B x x‖` are non-vacuous and standardly satisfied (for example by the inner product with `c = 1`); no `fderiv`, integral, or division appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SeparableHilbert`

**Lean:** `AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

```lean
AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram.{u_1, u_2} {𝕜 : Type u_1}
  [RCLike 𝕜] {H : Type u_2} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (B : H →L[𝕜] H →L⋆[𝕜] 𝕜) {c : ℝ} (hc : 0 < c) (hcoer : ∀ (x : H), c * ‖x‖ ^ 2 ≤ ‖(B x) x‖)
  (f : StrongDual 𝕜 H) : ∃! z, ∀ (x : H), f x = (B x) z
```

**Proof record:** [[Sesquilinear-Lax-Milgram.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
