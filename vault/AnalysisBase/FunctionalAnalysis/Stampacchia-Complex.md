---
type: "theorem"
title: "Complex Stampacchia theorem"
summary: "On a complex Hilbert space H, for any continuous coercive sesquilinear form a, nonempty closed real-convex K ⊆ H, and φ ∈ H*, there exists a unique u ∈ K such that Re⟨φ, v - u⟩ ≤ Re a(u, v - u) for all v ∈ K."
tags: ["analysis", "functional-analysis", "hilbert-space", "variational-inequalities", "complex"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.existsUnique_complex_stampacchia"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ComplexStampacchia"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a complex Hilbert space, let $a : H \times H \to \mathbb{C}$ be a continuous sesquilinear form (complex-linear in the first variable and conjugate-linear in the second), and suppose there exists $\alpha > 0$ such that
$$
\alpha \lVert u \rVert^2 \le \operatorname{Re} a(u, u)
$$
for all $u \in H$. Let $K \subseteq H$ be nonempty, closed, and convex over $\mathbb{R}$, and let $\varphi \in H^*$ be a continuous complex-linear functional on $H$. Then there exists a unique $u \in K$ such that
$$
\operatorname{Re}\langle \varphi, v - u \rangle \le \operatorname{Re} a(u, v - u) \qquad \text{for all } v \in K.
$$

## Why it matters

This is the complex-Hilbert-space version of Stampacchia's theorem (and, when $K = H$, the complex Lax–Milgram theorem), solving variational inequalities for coercive sesquilinear forms on real-convex closed sets. When $a$ is Hermitian, it characterizes the unique minimizer in [[Stampacchia-Complex-Hermitian-Minimization]].

## Proof idea

View $H$ as a real Hilbert space with inner product $\operatorname{Re}\langle \cdot, \cdot \rangle$ (`InnerProductSpace.rclikeToReal ℂ H`), define the continuous coercive real bilinear form $b(u, v) = \operatorname{Re} a(u, v)$ and the continuous real linear functional $\varphi_{\mathbb{R}}(v) = \operatorname{Re}\langle \varphi, v \rangle$, and apply the real Stampacchia theorem (`AnalysisBase.Monotone.existsUnique_stampacchia`).

## Fidelity

This formalizes Brezis (2011), Section 11.4, Proposition 11.28, equation (16), printed p. 365. Brezis's sesquilinearity and boundedness conditions (13)–(14) are bundled in Lean as `a : H →L[ℂ] H →L⋆[ℂ] ℂ`, and convexity of $K$ is real convexity `Convex ℝ K`.

Vacuity check: the hypotheses are satisfiable (e.g., $H = \mathbb{C}$, $a(u, v) = u \overline{v}$, $\alpha = 1$, $K = \{0\}$, $\varphi = 0$). No derivatives, integrals, or divisions appear in the signature, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

**Lean:** `AnalysisBase.FunctionalAnalysis.existsUnique_complex_stampacchia`, in `AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

```lean
AnalysisBase.FunctionalAnalysis.existsUnique_complex_stampacchia.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {a : H →L[ℂ] H →L⋆[ℂ] ℂ} {α : ℝ}
  (hα : 0 < α) (ha : ∀ (u : H), α * ‖u‖ ^ 2 ≤ ((a u) u).re) {K : Set H} (hne : K.Nonempty)
  (hK : IsClosed K) (hconv : Convex ℝ K) (φ : StrongDual ℂ H) :
  ∃! u, u ∈ K ∧ ∀ v ∈ K, (φ (v - u)).re ≤ ((a u) (v - u)).re
```

**Proof record:** [[Stampacchia-Complex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
