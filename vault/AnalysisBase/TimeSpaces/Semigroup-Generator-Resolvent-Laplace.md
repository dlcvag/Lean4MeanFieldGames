---
type: "theorem"
title: "Laplace transform representation of a generator's resolvent"
summary: "Every positive real number lies in the resolvent set of a contraction semigroup's generator, with resolvent given by the Laplace transform of the semigroup and operator norm bounded by 1/λ."
tags: ["semigroups", "functional-analysis", "time-spaces", "spectral-theory"]
aliases: ["semigroup generator resolvent Laplace transform"]
lean: ["AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real Banach space, let $S : \mathbb{R} \to \mathcal{L}(X, X)$ be a [[Contraction-Semigroup|contraction semigroup]] on $X$, and let $A$ be its [[Semigroup-Generator|infinitesimal generator]]. For every $\lambda > 0$:

1. $\lambda \in \rho(A)$, where $\rho(A)$ is the [[Unbounded-Resolvent-Set|resolvent set]] of $A$;
2. for every $u \in X$, the map $t \mapsto e^{-\lambda t} S(t) u$ is Bochner integrable on $(0, \infty)$;
3. for every $u \in X$, the [[Unbounded-Resolvent-Set|resolvent operator]] $R_\lambda$ satisfies
$$R_\lambda u = \int_0^\infty e^{-\lambda t} S(t) u \, dt;$$
4. $\|R_\lambda\|_{\mathcal{L}(X, X)} \le \lambda^{-1}$.

## Why it matters

This theorem supplies the necessity half of the Hille–Yosida theorem and explicitly represents the resolvent of a contraction semigroup's generator as the Laplace transform of the semigroup.

## Proof idea

Strong continuity and $\|S(t)\| \le 1$ show that $t \mapsto e^{-\lambda t} S(t) u$ is Bochner integrable on $(0, \infty)$ with integral norm bounded by $\lambda^{-1} \|u\|$, defining a bounded linear operator $\tilde{R}_\lambda$ with $\|\tilde{R}_\lambda\| \le \lambda^{-1}$. Shifting the integral by $h > 0$ gives $S(h) \tilde{R}_\lambda u = e^{\lambda h}\bigl(\tilde{R}_\lambda u - \int_0^h e^{-\lambda s} S(s) u \, ds\bigr)$, whose right-hand difference quotient at $h = 0$ shows $\tilde{R}_\lambda u \in D(A)$ and $(\lambda I - A) \tilde{R}_\lambda u = u$. Commutativity of $\tilde{R}_\lambda$ with $S(h)$ implies $\tilde{R}_\lambda$ commutes with $A$ on $D(A)$, giving $\tilde{R}_\lambda(\lambda u - A u) = u$. Thus $\lambda \in \rho(A)$ and $R_\lambda = \tilde{R}_\lambda$.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 3(ii), equation (14)). Bochner integrability on $(0, \infty)$ is stated explicitly alongside the Laplace integral formula so that the integral is never vacuously zero. The challenge `Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent`

**Lean:** `AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent`, in `AnalysisBase.TimeSpaces.SemigroupGenerator`

```lean
AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {S : ℝ → X →L[ℝ] X}
  (hS : AnalysisBase.TimeSpaces.IsContractionSemigroup S) {l : ℝ} (hl : 0 < l) :
  l ∈ AnalysisBase.TimeSpaces.unboundedResolventSet (AnalysisBase.TimeSpaces.semigroupGenerator S) ∧
    (∀ (u : X),
        MeasureTheory.IntegrableOn (fun t => Real.exp (-l * t) • (S t) u) (Set.Ioi 0)
          MeasureTheory.volume) ∧
      (∀ (u : X),
          (AnalysisBase.TimeSpaces.unboundedResolvent (AnalysisBase.TimeSpaces.semigroupGenerator S)
                l)
              u =
            ∫ (t : ℝ) in Set.Ioi 0, Real.exp (-l * t) • (S t) u) ∧
        ‖AnalysisBase.TimeSpaces.unboundedResolvent (AnalysisBase.TimeSpaces.semigroupGenerator S)
              l‖ ≤
          l⁻¹
```

**Proof record:** [[Semigroup-Generator-Resolvent-Laplace.proof]]

## Lean dependencies

- [[Contraction-Semigroup]]
- [[Semigroup-Generator]]
- [[Unbounded-Resolvent-Set]]
<!-- generated:end -->
