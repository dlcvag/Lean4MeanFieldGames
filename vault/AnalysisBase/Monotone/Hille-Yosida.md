---
type: "theorem"
title: "Hille–Yosida theorem for maximal monotone linear operators"
summary: "For a maximal monotone linear operator $A$ on a real Hilbert space and $u_0 \\in D(A)$, the problem $u' + Au = 0$, $u(0) = u_0$ has a unique solution $u \\in C^1([0,\\infty); H) \\cap C([0,\\infty); D(A))$, and $\\Vert u(t) \\Vert \\le \\Vert u_0 \\Vert$, $\\Vert Au(t) \\Vert \\le \\Vert Au_0 \\Vert$."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space", "evolution-equations"]
aliases: ["Hille-Yosida theorem", "Brezis Theorem 7.4"]
lean: ["AnalysisBase.Monotone.hilleYosida"]
challenge: "Challenges.AnalysisBase.Monotone.HilleYosida"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a real Hilbert space, let $A : D(A) \subseteq H \to H$ be a [[Maximal-Monotone-Linear-Operator|maximal monotone linear operator]], and let $u_0 \in D(A)$. Then there are functions $u, w : \mathbb{R} \to H$ such that:

1. $u(0) = u_0$;
2. $u(t) \in D(A)$ and $Au(t) = w(t)$ for every $t \ge 0$;
3. $u$ and $w$ are continuous on $[0, \infty)$;
4. for every $t \ge 0$, $u$ is differentiable at $t$ relative to $[0, \infty)$ (one-sided from the right at $t = 0$) with derivative $u'(t) = -w(t)$, that is, $u'(t) + Au(t) = 0$;
5. $\Vert u(t) \Vert \le \Vert u_0 \Vert$ and $\Vert Au(t) \Vert \le \Vert Au_0 \Vert$ for every $t \ge 0$;
6. (uniqueness) if $v : \mathbb{R} \to H$ satisfies $v(t) \in D(A)$ for every $t \ge 0$, $v(0) = u_0$, and $v$ is differentiable relative to $[0, \infty)$ at every $t \ge 0$ with $v'(t) + Av(t) = 0$, then $v(t) = u(t)$ for every $t \ge 0$.

Items 2–4 say exactly that $u \in C^1([0,\infty); H) \cap C([0,\infty); D(A))$, where $D(A)$ carries the graph norm, and that $u$ solves $u' + Au = 0$ on $[0, \infty)$. The values of $u$ and $w$ for $t < 0$ are not constrained.

## Why it matters

This is the generation theorem for contraction semigroups in the form used for evolution PDE: existence for the evolution problem $u' + Au = 0$ reduces to solving the stationary equation $u + Au = f$, which is usually done with Lax–Milgram or Stampacchia. Applied to the Laplacian with Dirichlet or periodic conditions it gives the heat equation, and to a first-order system it gives the wave equation (Brezis, Chapter 10). It complements the Hille–Yosida generation theory for [[Contraction-Semigroup|contraction semigroups]] in the time-spaces chapter.

## Proof idea

The proof follows Brezis's six steps and uses the [[Yosida-Approximation|Yosida approximation]] $A_\lambda = \lambda^{-1}(I - J_\lambda)$, where $J_\lambda = (I + \lambda A)^{-1}$ is the [[Monotone-Resolvent|resolvent]] given by [[Maximal-Monotone-Dense-Closed-Resolvent]].

1. **Uniqueness.** For two solutions, $\frac{d}{dt}\Vert u - \bar u \Vert^2 = -2\langle A(u - \bar u), u - \bar u \rangle \le 0$ by monotonicity, so $\Vert u(t) - \bar u(t) \Vert$ is nonincreasing and vanishes. The same computation gives $\Vert u(t) \Vert \le \Vert u_0 \Vert$. This uses only differentiability of the solutions, which is why item 6 needs no continuity hypothesis.
2. **Approximate problems.** $A_\lambda$ is a bounded monotone operator, so by [[Global-Cauchy-Lipschitz|Theorem 7.3]] or directly $u_\lambda(t) = e^{-tA_\lambda} u_0$ solves $u_\lambda' + A_\lambda u_\lambda = 0$; both $\Vert u_\lambda(t) \Vert$ and $\Vert A_\lambda u_\lambda(t) \Vert$ are nonincreasing (Lemma 7.1), and $\Vert A_\lambda u_0 \Vert \le \Vert A u_0 \Vert$ by [[Yosida-Approximation-Properties]].
3. **Convergence of $u_\lambda$.** Monotonicity of $A$ applied to $J_\lambda u_\lambda - J_\mu u_\mu$ gives $\Vert u_\lambda(t) - u_\mu(t) \Vert \le 2\sqrt{(\lambda + \mu) t}\, \Vert A u_0 \Vert$, so $u_\lambda \to u$ uniformly on bounded intervals.
4. **Convergence of derivatives** when $u_0 \in D(A^2)$, by the same argument applied to $u_\lambda'$, with $A^2 u_0$ in place of $A u_0$.
5. **The limit solves the problem** when $u_0 \in D(A^2)$: $J_\lambda u_\lambda \to u$, $A J_\lambda u_\lambda = A_\lambda u_\lambda$ converges, and $A$ has a closed graph, so $u(t) \in D(A)$ and $u' + Au = 0$.
6. **General $u_0 \in D(A)$.** $D(A^2)$ is dense in $D(A)$ for the graph norm (Lemma 7.2, with $u_{0,n} = J_{1/n} u_0$). By uniqueness and linearity, $\Vert u_n(t) - u_m(t) \Vert \le \Vert u_{0n} - u_{0m} \Vert$ and $\Vert Au_n(t) - Au_m(t) \Vert \le \Vert Au_{0n} - Au_{0m} \Vert$, so $u_n$ and $Au_n$ converge uniformly on $[0, \infty)$, and closedness of $A$ again passes to the limit.

The Lean proof follows the same route, with $\lambda = 1/(k+1)$ along a sequence. The pitfall is the passage from the approximate derivatives to the derivative of the limit: it is done with the fundamental theorem of calculus and uniform convergence on bounded intervals.

## Fidelity

Source: Brezis (2011), Section 7.2, Theorem 7.4 (Hille–Yosida), printed p. 185, proof on printed pp. 185–189. The setting of Chapter 7 is a Hilbert space with real scalars, as throughout the book, and an unbounded linear operator $A : D(A) \subseteq H \to H$; maximal monotone means monotone with $R(I + A) = H$ (printed p. 181). These are the project's [[Maximal-Monotone-Linear-Operator]] and [[Monotone-Linear-Operator]] definitions, with $A$ a Mathlib `LinearPMap` and $D(A)$ the submodule `A.domain`.

Differences between Brezis's statement and the note and Lean:

- **Real Hilbert space.** Lean has a real inner product space with `CompleteSpace H`. Brezis's Hilbert spaces are real, so nothing is lost. No density of $D(A)$ is assumed; Brezis also doesn't assume it, since it follows from maximality (Proposition 7.1).
- **Regularity.** Brezis asks for $u \in C^1([0,\infty); H) \cap C([0,\infty); D(A))$ with the graph norm on $D(A)$ (his footnote 2). Lean encodes this as a pair $(u, w)$: $u(t) \in D(A)$ and $w(t) = Au(t)$ for $t \ge 0$, $u$ and $w$ continuous on $[0, \infty)$, and `HasDerivWithinAt u (-w t) (Set.Ici 0) t` for every $t \ge 0$. For $t > 0$ the derivative within $[0, \infty)$ is the two-sided derivative, since $[0, \infty)$ is a neighbourhood of $t$; at $t = 0$ it is the right derivative, which is what $C^1([0,\infty); H)$ means. The derivative $-w$ is continuous, so $u \in C^1([0,\infty); H)$; and continuity of $u$ and $Au$ is continuity in the graph norm $\Vert v \Vert + \Vert Av \Vert$. So the existence part says exactly what Brezis says. Lean's $u$ and $w$ are functions on $\mathbb{R}$, and their values for $t < 0$ are unconstrained and irrelevant.
- **The equation.** Brezis writes $\frac{du}{dt} + Au = 0$ on $[0, \infty)$, $u(0) = u_0$. Lean has `u 0 = u₀` and derivative $-w(t) = -Au(t)$.
- **Norm bounds.** Brezis states $\Vert u(t) \Vert \le \Vert u_0 \Vert$ and $\Vert \frac{du}{dt}(t) \Vert = \Vert Au(t) \Vert \le \Vert Au_0 \Vert$ in the theorem. Lean states $\Vert u(t) \Vert \le \Vert u_0 \Vert$ and $\Vert w(t) \Vert \le \Vert Au_0 \Vert$. The equality $\Vert u'(t) \Vert = \Vert Au(t) \Vert$ isn't stated separately; it follows at once from the derivative being $-w(t)$.
- **Uniqueness.** Brezis asserts a unique $u$ in the class $C^1([0,\infty); H) \cap C([0,\infty); D(A))$. Lean's uniqueness clause compares $u$ with every $v : \mathbb{R} \to H$ such that $v(t) \in D(A)$ for $t \ge 0$, $v(0) = u_0$, and $v$ has derivative $-Av(t)$ within $[0, \infty)$ at every $t \ge 0$. It doesn't ask $v$ to be $C^1$ or $Av$ to be continuous. (Differentiability within $[0, \infty)$ already makes $v$ continuous on $[0, \infty)$.) So Lean's competitor class contains Brezis's, and Lean's uniqueness is **stronger** than Brezis's. It is still true, by Brezis's Step 1: $\varphi(t) = \Vert v(t) - u(t) \Vert^2$ has derivative $-2\langle A(v - u), v - u \rangle \le 0$ within $[0, \infty)$ at every $t \ge 0$, so $\varphi$ is nonincreasing on $[0, \infty)$ and $\varphi(0) = 0$; no continuity of the derivative is needed. Uniqueness is stated on $[0, \infty)$ only, as in Brezis.
- **Form of the conclusion.** Lean states existence of $u$ with the listed properties together with a uniqueness clause, rather than `∃!`, because $u$ is only determined on $[0, \infty)$. The witness $w$ is determined on $[0, \infty)$ by item 2.
- **Proof of membership.** The application `A ⟨u t, hu_dom ht⟩` applies $A$ to $u(t)$ packaged with the proof that $u(t) \in D(A)$; the value doesn't depend on the proof. `A u₀` is $A$ applied to $u_0 \in D(A)$.

**Junk values.** The statement mentions only `IsMaximalMonotoneLinear`, `LinearPMap`, its domain, norms, continuity and `HasDerivWithinAt`. The resolvent and the Yosida approximation, whose definitions take the junk value $0$ outside $\lambda > 0$, appear only in the proof. `LinearPMap` is applied only to elements of its domain, so it has no junk value here. `HasDerivWithinAt` is a relation, not a junk-valued derivative, so a nondifferentiable $u$ can't satisfy item 4 by default.

**Vacuity and an example.** The hypotheses are satisfiable for every real Hilbert space: the zero operator with $D(A) = H$ (in Lean, `(0 : H →ₗ[ℝ] H).toPMap ⊤`) is monotone, and $u + 0 = f$ is solved by $u = f$, so it is maximal monotone (checked in Lean, for this operator and for the identity below). Then the theorem gives the constant solution $u(t) = u_0$, $w = 0$, and the uniqueness clause says that every $v$ with $v(0) = u_0$ and right derivative $0$ on $[0, \infty)$ is constant there, which is true. With $A = I$ on $D(A) = H$ (also maximal monotone, as $2u = f$ is solvable) the solution is $u(t) = e^{-t} u_0$, with $\Vert u(t) \Vert \le \Vert u_0 \Vert$ and $\Vert Au(t) \Vert = e^{-t}\Vert u_0 \Vert \le \Vert Au_0 \Vert$. A genuinely unbounded example is $A = -\Delta$ on $L^2(0, 1)$ with $D(A) = H^2 \cap H^1_0$, which gives the heat equation (Brezis, Section 10.1). The conclusion is not trivially true: for $A = 0$ it forces $u$ to be constant on $[0, \infty)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.HilleYosida`

**Lean:** `AnalysisBase.Monotone.hilleYosida`, in `AnalysisBase.Monotone.HilleYosida`

```lean
AnalysisBase.Monotone.hilleYosida.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
  (hA : AnalysisBase.Monotone.IsMaximalMonotoneLinear A) (u₀ : ↥A.domain) :
  ∃ u w,
    ∃ (hu_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → u t ∈ A.domain),
      u 0 = ↑u₀ ∧
        (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t), ↑A ⟨u t, ⋯⟩ = w t) ∧
          ContinuousOn u (Set.Ici 0) ∧
            ContinuousOn w (Set.Ici 0) ∧
              (∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt u (-w t) (Set.Ici 0) t) ∧
                (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖u t‖ ≤ ‖↑u₀‖) ∧
                  (∀ ⦃t : ℝ⦄, 0 ≤ t → ‖w t‖ ≤ ‖↑A u₀‖) ∧
                    ∀ (v : ℝ → H) (hv_dom : ∀ ⦃t : ℝ⦄, 0 ≤ t → v t ∈ A.domain),
                      v 0 = ↑u₀ →
                        (∀ ⦃t : ℝ⦄ (ht : 0 ≤ t), HasDerivWithinAt v (-↑A ⟨v t, ⋯⟩) (Set.Ici 0) t) →
                          ∀ ⦃t : ℝ⦄, 0 ≤ t → v t = u t
```

**Proof record:** [[Hille-Yosida.proof]]

## Lean dependencies

- [[Maximal-Monotone-Linear-Operator]]
<!-- generated:end -->
