---
type: "theorem"
title: "Weak maximum principle for harmonic functions"
summary: "A harmonic function on a bounded nonempty open set that is continuous on the closure attains its maximum on the boundary."
tags: ["pde", "elliptic", "harmonic-functions", "maximum-principles"]
aliases: []
lean: ["PDEBase.Elliptic.harmonic_weak_maximum_principle"]
challenge: "Challenges.PDEBase.Elliptic.HarmonicMaximum"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer and let $U \subseteq \mathbb{R}^n$ be bounded, nonempty and open.
Let $u : \mathbb{R}^n \to \mathbb{R}$ be harmonic in $U$, meaning that $u$ is twice continuously
differentiable on $U$ and satisfies $\Delta u = 0$ on $U$, and suppose $u$ is continuous on
$\overline{U}$. Then there exists $y \in \partial U$ such that $u(x) \le u(y)$ for every
$x \in \overline{U}$, and
$$
\sup_{x \in \overline{U}} u(x) = \sup_{x \in \partial U} u(x).
$$

## Why it matters

It bounds any classical harmonic function on a bounded open set by its values on the boundary
and immediately yields [[Harmonic-Dirichlet-Uniqueness]].

## Proof idea

Apply [[Elliptic-Weak-Maximum-Principle]] with $a^{ij} = \delta_{ij}$, $b^i = 0$ and $\theta = 1$,
after identifying Mathlib's Laplacian $\Delta u$ on $\mathbb{R}^n$ with the trace of the second
Fréchet derivative along the standard orthonormal basis.

## Fidelity

This is A. Friedman, *Foundations of Modern Analysis* (Dover Publications, 1982), §4.9,
Theorem 4.9.2, printed p. 156 (with standing definitions on printed p. 155). The bibliography key
`friedmanFoundationsModernAnalysis1982` is currently only in `bibliography/proposed.bib` and not
yet in the canonical bibliography, so `sources` is left empty.

Friedman states §4.9 on a bounded domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$ in the
coordinate Laplacian on p. 155 and $\Delta(\lvert x - y \rvert^2) = 2n > 0$ on p. 156). Lean
makes positive dimension (`0 < n`) and nonemptiness (`U.Nonempty`) explicit, and omits
connectedness of $U$ so that the result holds for every nonempty bounded open subset of
$\mathbb{R}^n$. Friedman's equality $\max_{\overline{\Omega}} u = \max_{\partial\Omega} u$ is
formalized as the conjunction of boundary maximum attainment and equality of the real suprema
over $\overline{U}$ and $\partial U$. Only the maximum principle is stated (not the minimum
principle, which follows by applying the result to $-u$).

Vacuity and representation checks:
- Harmonicity is expressed via Mathlib's `InnerProductSpace.HarmonicOnNhd u U`, which requires
  `ContDiffAt ℝ 2 u x` and `Δ u =ᶠ[𝓝 x] 0` for every $x \in U$. Because $U$ is open, this is
  equivalent to $u \in C^2(U)$ with $\Delta u = 0$ throughout $U$, and `ContDiffAt ℝ 2 u x`
  ensures that the second Fréchet derivatives defining $\Delta u(x)$ exist rather than taking
  a default value $0$. Since `HarmonicOnNhd u U` depends only on values of $u$ on $U$ and
  `ContinuousOn u (closure U)` depends only on $\overline{U}$, typing $u : \mathbb{R}^n \to \mathbb{R}$
  globally imposes no hypothesis outside $\overline{U}$.
- The hypotheses are satisfiable (for instance $n = 1$, $U = (-1, 1)$, and $u \equiv 0$).
- Both `0 < n` and `U.Nonempty` are necessary to avoid degeneracy: when $n = 0$ and
  $U = \mathrm{univ}$, $\partial U = \emptyset$ and $u \equiv 1$ falsifies both conclusions; when
  $U = \emptyset$, $\partial U = \emptyset$ and `sSup` evaluates to the real default $0$. With
  `0 < n`, `IsOpen U`, `Bornology.IsBounded U` and `U.Nonempty`, both $\overline{U}$ and
  $\partial U$ are nonempty compact sets, so continuity of $u$ on $\overline{U}$ guarantees that
  both `sSup` values are genuine maxima rather than default values.
- The signature uses only Mathlib definitions, so no project definition-note links are needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.HarmonicMaximum`

**Lean:** `PDEBase.Elliptic.harmonic_weak_maximum_principle`, in `PDEBase.Elliptic.HarmonicMaximum`

```lean
PDEBase.Elliptic.harmonic_weak_maximum_principle {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hUne : U.Nonempty) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u U)
  (huc : ContinuousOn u (closure U)) :
  (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧ sSup (u '' closure U) = sSup (u '' frontier U)
```

**Proof record:** [[Harmonic-Weak-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
