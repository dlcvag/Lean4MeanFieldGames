---
type: "theorem"
title: "Periodic global maximum test for C2 functions"
summary: "Project lemma: every C2 periodic function on Euclidean space attains its global maximum in the unit cell at a point where the gradient vanishes and the Laplacian is nonpositive."
tags: ["mfg", "uniqueness", "maximum-principle", "periodic", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos"]
challenge: "Challenges.MFG.Uniqueness.StationaryValue"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number and let $w : \mathbb{R}^d \to \mathbb{R}$ be [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] with $w \in C^2(\mathbb{R}^d)$. Then there exists $x_0$ in the [[Torus-Measure|unit cell]] $(0, 1]^d$ such that:
- $w(x) \le w(x_0)$ for every $x \in \mathbb{R}^d$;
- $D w(x_0) = 0$, where $D w$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $w$;
- $\Delta w(x_0) \le 0$, where $\Delta w$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] of $w$.

## Why it matters

It is the classical elliptic maximum-principle calculus lemma underlying comparison and uniqueness for stationary discounted and ergodic Hamilton–Jacobi–Bellman equations on the torus.

## Proof idea

By continuity on the compact cube $[0, 1]^d$, $w$ attains a maximum at some point of $[0, 1]^d$; shifting any zero coordinates by $+1$ using periodicity moves it into $(0, 1]^d$ and periodicity makes it a global maximum on $\mathbb{R}^d$. First-order criticality gives $D w(x_0) = 0$, and restricting $w$ to each coordinate line $s \mapsto w(x_0 + s e_i)$ gives $\partial_i^2 w(x_0) \le 0$, hence $\Delta w(x_0) \le 0$.

## Fidelity

**Project lemma.** No source prints this statement. It is the calculus step at an extremum used in the proof of the comparison principle of Gomes, Pimentel, and Voskanyan (2016), Chapter 3, §3.1, Proposition 3.1, printed p. 19 (`literature/books/GomesPimentelVoskanyan2016.pdf`). That proposition compares a classical supersolution $u$ and subsolution $v$ of $-u_t + H(x, Du) - \varepsilon \Delta u = 0$ on $\mathbb{T}^d \times [0, T)$ with $u \ge v$ at $t = T$; its proof takes a minimum point of $u + \delta/t - v$ (printed p. 19; the proof prints the perturbation $\delta/t$, which is undefined at $t = 0$, row 6 of `paper_registry/misprints/GomesPimentelVoskanyan2016.md`) and uses that the gradients agree and the Laplacians are ordered there, without stating that step as a lemma. This note isolates the spatial part of that step, for a maximum of one periodic $C^2$ function, as used here for the stationary results [[Stationary-Discounted-HJB-Comparison]] and [[Stationary-Ergodic-HJB-Unique-Lambda]]. It is not Proposition 3.1 and does not count toward that book's coverage.

An earlier version also cited Evans (2010), §10.4, Problems 10–11, printed p. 605. Those problems concern the value function of an infinite-horizon discounted deterministic control problem and its viscosity Hamilton–Jacobi–Bellman equation; they do not state this lemma, so Evans is no longer cited. The docstring of the challenge target in `Challenges/MFG/Uniqueness/StationaryValue.lean` still gives both citations and was not changed here.

The torus is $\mathbb{R}^d / \mathbb{Z}^d$, as in the source (Chapter 1), represented by $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d$; the maximizer is taken in the half-open cell $(0, 1]^d$, one representative of each point of the torus. The upper bound holds at every $x \in \mathbb{R}^d$. The point $x_0$ depends on $w$ and need not be unique. The case $d = 0$ is included and trivial: the space is one point, the gradient is the empty vector and the Laplacian is an empty sum.

Vacuity check: `ContDiff ℝ 2 w` makes `spatialGrad w x₀` and `spatialLaplacian w x₀` genuine first and second derivatives, so Lean's convention that a derivative is $0$ where it does not exist plays no role; no integrals or divisions appear; the hypotheses are satisfied by any smooth periodic function, for example $w(x) = \cos(2\pi x_1)$, with maximizer $x_0 = (1, \ldots, 1)$. The gradient and Laplacian are defined in `lean/MFG/Spec/Uniqueness/Basic.lean`, and periodicity and the cell in `lean/AnalysisBase/Spec/Domains/Torus.lean`; the challenge target is in `Challenges/MFG/Uniqueness/StationaryValue.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryValue`

**Lean:** `MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos`, in `MFG.Uniqueness.StationaryValue`

```lean
MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ)
  (hw_per : AnalysisBase.Domains.IsPeriodic w) (hw_reg : ContDiff ℝ 2 w) :
  ∃ x₀ ∈ AnalysisBase.Domains.euclideanCell d,
    (∀ (x : EuclideanSpace ℝ (Fin d)), w x ≤ w x₀) ∧
      MFG.Uniqueness.spatialGrad w x₀ = 0 ∧ MFG.Uniqueness.spatialLaplacian w x₀ ≤ 0
```

**Proof record:** [[Periodic-Max-Grad-Zero-Laplacian-Nonpos.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
