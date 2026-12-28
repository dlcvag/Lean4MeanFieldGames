---
type: "theorem"
title: "Compactness and lower semicontinuity of the action"
summary: "For a periodic Tonelli Lagrangian, paths ending at x1 with action at most C have a subsequence converging uniformly on [0, T] to a path with L^2 velocity ending at x1, whose action is at most the lower limit of the actions."
tags: ["pde", "calculus-of-variations", "optimal-control", "lagrangian"]
aliases: []
lean: ["PDEBase.Control.exists_subseq_lsc"]
challenge: "Challenges.PDEBase.Control.PeriodicActionMinimizers"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $L$ be a [[Periodic-Tonelli-Lagrangian]], $T > 0$, $C \in \mathbb{R}$ and $x_1 \in \mathbb{R}^n$. For each $k$ let $x_k \in \mathbb{R}^n$ and $\omega_k \in L^2(0, T)$ be such that the path $\gamma_k$ of $\omega_k$ from $x_k$ ([[Velocity-Path]]) has $\gamma_k(T) = x_1$ and action $A_T(x_k, \omega_k) \le C$ ([[Periodic-Lagrangian-Action]]). Then there are a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$, a point $x_0$ and $\omega_0 \in L^2(0, T)$ such that the path $\gamma$ of $\omega_0$ from $x_0$ has $\gamma(T) = x_1$, $\gamma_{\varphi(j)} \to \gamma$ uniformly on $[0, T]$, and
$$
A_T(x_0, \omega_0) \le \liminf_{k \to \infty} A_T(x_k, \omega_k).
$$

## Why it matters

It is the direct method of the calculus of variations for the action, and gives minimizers with fixed endpoints ([[Periodic-Action-Fixed-Endpoint-Minimizer]]) and the lower semicontinuity of the value ([[Fixed-Endpoint-Value-Lower-Semicontinuous]]).

## Proof idea

By [[Periodic-Action-Equi-Absolute-Continuity]] the paths have a common Hölder modulus and, ending at $x_1$, are bounded, so the Arzelà–Ascoli theorem and the weak compactness of bounded sets of $L^2$ give a subsequence with $\gamma_{\varphi(j)} \to \gamma$ uniformly and $\omega_{\varphi(j)} \rightharpoonup \omega_0$ weakly. Lower semicontinuity comes from convexity of $L$ in $v$: compare $L(\gamma_j, \omega_j)$ with its tangent at $\omega_0$; the zeroth-order term converges by dominated convergence and the first-order term tends to $0$, as a strongly convergent factor times a weakly convergent one. One first passes to a subsequence along which the actions tend to their lower limit.

## Fidelity

Tran (2021), Lemma D.3, `appendix-minimizers.tex`, lines 79–93, proof lines 181–203.

Differences:

- The conclusion bounds the limit action by the lower limit over the whole sequence, as the book states. The book's proof gives it only along the chosen subsequence; the Lean first passes to a subsequence realizing the lower limit of the whole sequence (misprint 25: a gap in the proof, not in the statement).
- Paths are in $\mathbb{R}^n$, lifts of the book's torus paths, with $L^2$ velocities and starting points $x_k$ (see [[Velocity-Path]]); the limit path is absolutely continuous with derivative $\omega_0$ almost everywhere.

Vacuity check: satisfiable ($L = \frac12|v|^2$, $x_k = x_1$, $\omega_k = 0$). The lower limit is of a sequence bounded above by $C$ and below by $-KT$, so it is not a junk value; the actions are true integrals under the Tonelli bounds.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.PeriodicActionMinimizers`

**Lean:** `PDEBase.Control.exists_subseq_lsc`, in `PDEBase.Control.PeriodicActionCompactness`

```lean
PDEBase.Control.exists_subseq_lsc {n : ℕ} {L : PDEBase.Control.Euc n → PDEBase.Control.Euc n → ℝ}
  {θ : ℝ} (hL : PDEBase.Control.IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {C : ℝ}
  {x : ℕ → PDEBase.Control.Euc n} {ω : ℕ → ℝ → PDEBase.Control.Euc n} {x₁ : PDEBase.Control.Euc n}
  (hω : ∀ (k : ℕ), PDEBase.Control.Admissible 2 T 0 (ω k))
  (hend : ∀ (k : ℕ), PDEBase.Control.path (x k) 0 (ω k) T = x₁)
  (hC : ∀ (k : ℕ), PDEBase.Control.lagAction L T (x k) (ω k) ≤ C) :
  ∃ φ x₀ ω₀,
    StrictMono φ ∧
      PDEBase.Control.Admissible 2 T 0 ω₀ ∧
        PDEBase.Control.path x₀ 0 ω₀ T = x₁ ∧
          TendstoUniformlyOn (fun j => PDEBase.Control.path (x (φ j)) 0 (ω (φ j)))
              (PDEBase.Control.path x₀ 0 ω₀) Filter.atTop (Set.Icc 0 T) ∧
            PDEBase.Control.lagAction L T x₀ ω₀ ≤
              Filter.liminf (fun k => PDEBase.Control.lagAction L T (x k) (ω k)) Filter.atTop
```

**Proof record:** [[Periodic-Action-Compactness.proof]]

## Lean dependencies

- [[Periodic-Lagrangian-Action]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Velocity-Path]]
<!-- generated:end -->
