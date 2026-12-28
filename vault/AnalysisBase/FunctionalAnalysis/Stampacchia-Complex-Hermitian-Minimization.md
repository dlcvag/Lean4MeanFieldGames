---
type: "theorem"
title: "Hermitian minimization in the complex Stampacchia theorem"
summary: "If the continuous coercive sesquilinear form a in the complex Stampacchia theorem is Hermitian, then (1/2) Re a(v, v) - Re⟨φ, v⟩ attains its infimum over K at a unique u ∈ K, which coincides with the unique variational inequality solution."
tags: ["analysis", "functional-analysis", "hilbert-space", "variational-inequalities", "complex"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.complex_stampacchia_iff_eq_iInf"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ComplexStampacchia"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a complex Hilbert space, let $a : H \times H \to \mathbb{C}$ be a continuous sesquilinear form (complex-linear in the first variable and conjugate-linear in the second) that is Hermitian, meaning $a(v, w) = \overline{a(w, v)}$ for all $v, w \in H$, and suppose there exists $\alpha > 0$ such that $\alpha \lVert u \rVert^2 \le \operatorname{Re} a(u, u)$ for all $u \in H$. Let $K \subseteq H$ be nonempty, closed, and convex over $\mathbb{R}$, and let $\varphi \in H^*$. Then:
1. there exists a unique $u \in K$ attaining the infimum
   $$
   \frac{1}{2} \operatorname{Re} a(u, u) - \operatorname{Re}\langle \varphi, u \rangle
   = \inf_{v \in K} \left(\frac{1}{2} \operatorname{Re} a(v, v) - \operatorname{Re}\langle \varphi, v \rangle\right);
   $$
2. an element $u \in H$ satisfies $u \in K$ and $\operatorname{Re}\langle \varphi, v - u \rangle \le \operatorname{Re} a(u, v - u)$ for all $v \in K$ if and only if $u \in K$ attains the infimum above.

## Why it matters

This identifies the variational inequality solution of [[Stampacchia-Complex]] as the unique minimizer of the quadratic energy functional $\frac{1}{2} a(v, v) - \operatorname{Re}\langle \varphi, v \rangle$ whenever $a$ is Hermitian.

## Proof idea

Because $a(v, w) = \overline{a(w, v)}$, the real part $b(v, w) = \operatorname{Re} a(v, w)$ is a symmetric continuous coercive real bilinear form on $H$ viewed as a real Hilbert space. Expanding $J(v) - J(u) = (b(u, v - u) - \operatorname{Re}\langle \varphi, v - u \rangle) + \frac{1}{2} b(v - u, v - u)$ shows that the unique Stampacchia solution $u \in K$ is the unique minimizer of $J$ on $K$, and conversely any minimizer satisfies the first-order variational inequality along segments $(1 - t) u + t v \in K$.

## Fidelity

This formalizes the "Moreover" clause of Brezis (2011), Section 11.4, Proposition 11.28, printed p. 365. Under $a(v, w) = \overline{a(w, v)}$, $a(v, v)$ is real, so `(a v v).re` is the real value Brezis writes as $a(v, v)$. Existence and uniqueness of the infimum attainer are stated explicitly alongside the equivalence.

Vacuity check: the hypotheses are satisfiable (e.g., $H = \mathbb{C}$, $a(u, v) = u \overline{v}$, $\alpha = 1$, $K = \{0\}$, $\varphi = 0$). Because `K` is nonempty and $J(v) \ge \frac{\alpha}{2} \lVert v \rVert^2 - \lVert \varphi \rVert \lVert v \rVert$ is bounded below, the conditional infimum `⨅ v : K, ...` is genuine and attained. No derivatives, integrals, or variable divisions appear, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

**Lean:** `AnalysisBase.FunctionalAnalysis.complex_stampacchia_iff_eq_iInf`, in `AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

```lean
AnalysisBase.FunctionalAnalysis.complex_stampacchia_iff_eq_iInf.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {a : H →L[ℂ] H →L⋆[ℂ] ℂ} {α : ℝ}
  (hα : 0 < α) (ha : ∀ (u : H), α * ‖u‖ ^ 2 ≤ ((a u) u).re)
  (hsym : ∀ (v w : H), (a v) w = (starRingEnd ℂ) ((a w) v)) {K : Set H} (hne : K.Nonempty)
  (hK : IsClosed K) (hconv : Convex ℝ K) (φ : StrongDual ℂ H) :
  (∃! u, u ∈ K ∧ 1 / 2 * ((a u) u).re - (φ u).re = ⨅ v, 1 / 2 * ((a ↑v) ↑v).re - (φ ↑v).re) ∧
    ∀ (u : H),
      (u ∈ K ∧ ∀ v ∈ K, (φ (v - u)).re ≤ ((a u) (v - u)).re) ↔
        u ∈ K ∧ 1 / 2 * ((a u) u).re - (φ u).re = ⨅ v, 1 / 2 * ((a ↑v) ↑v).re - (φ ↑v).re
```

**Proof record:** [[Stampacchia-Complex-Hermitian-Minimization.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
