---
type: "theorem"
title: "Uniqueness for the classical harmonic Dirichlet problem"
summary: "Two harmonic functions on a bounded nonempty open set that are continuous on the closure and agree on the boundary agree on the entire closure."
tags: ["pde", "elliptic", "harmonic-functions", "dirichlet-problem"]
aliases: []
lean: ["PDEBase.Elliptic.harmonic_dirichlet_uniqueness"]
challenge: "Challenges.PDEBase.Elliptic.HarmonicMaximum"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer and let $U \subseteq \mathbb{R}^n$ be bounded, nonempty and open.
Let $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$ be harmonic in $U$, meaning that each is twice
continuously differentiable on $U$ and satisfies $\Delta u_i = 0$ on $U$, and suppose both $u_1$
and $u_2$ are continuous on $\overline{U}$. If $u_1(x) = u_2(x)$ for every $x \in \partial U$,
then $u_1(x) = u_2(x)$ for every $x \in \overline{U}$.

## Why it matters

It establishes that a classical harmonic function on a bounded open set is uniquely determined
by its boundary values, giving the uniqueness half of the classical harmonic Dirichlet problem.

## Proof idea

Apply [[Harmonic-Weak-Maximum-Principle]] to both $u_1 - u_2$ and $u_2 - u_1$. Both differences
are harmonic in $U$, continuous on $\overline{U}$ and vanish on $\partial U$, so each is
nonpositive throughout $\overline{U}$, yielding $u_1 = u_2$ on $\overline{U}$.

## Fidelity

This is A. Friedman, *Foundations of Modern Analysis* (Dover Publications, 1982), §4.9,
Theorem 4.9.1, printed p. 156 (with standing definitions on printed pp. 155–156). The
bibliography key `friedmanFoundationsModernAnalysis1982` is currently only in
`bibliography/proposed.bib` and not yet in the canonical bibliography, so `sources` is left
empty.

Friedman formulates the Dirichlet problem (4.9.1)–(4.9.2) for a prescribed continuous boundary
function $f$ on $\partial\Omega$ and asserts that it has at most one solution in
$C^2(\Omega) \cap C(\overline{\Omega})$. Lean directly equates $u_1 = u_2$ on $\partial U$
without introducing a separate boundary datum $f$. This is mathematically equivalent: if
$u_1 = f = u_2$ on $\partial U$ then $u_1 = u_2$ on $\partial U$, and conversely if
$u_1 = u_2$ on $\partial U$ with $u_1$ continuous on $\overline{U}$, then $f := u_1|_{\partial U}$
is continuous on $\partial U$ and both $u_1$ and $u_2$ solve the Dirichlet problem with boundary
datum $f$. As in [[Harmonic-Weak-Maximum-Principle]], positive dimension (`0 < n`) and
nonemptiness (`U.Nonempty`) are made explicit, connectedness of $U$ is omitted, and equality is
concluded on all of $\overline{U}$.

Vacuity and representation checks:
- Harmonicity is expressed via Mathlib's `InnerProductSpace.HarmonicOnNhd`, which on an open set
  $U$ is equivalent to $C^2(U)$ regularity together with $\Delta u_i = 0$ on $U$; `ContDiffAt ℝ 2`
  prevents the Laplacian from taking a junk value $0$ from non-differentiability. Since
  `HarmonicOnNhd` depends only on $U$ and `ContinuousOn` depends only on $\overline{U}$, typing
  $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$ globally imposes no constraint outside $\overline{U}$.
- The hypotheses are satisfiable (for instance $n = 1$, $U = (-1, 1)$, and $u_1 = u_2 \equiv 0$).
- Positive dimension `0 < n` prevents the $n = 0$, $U = \mathrm{univ}$ counterexample where
  $\partial U = \emptyset$ and distinct constants vacuously agree on $\partial U$; `U.Nonempty`
  ensures $\partial U$ is nonempty so the boundary hypothesis is non-vacuous.
- The signature uses only Mathlib definitions, so no project definition-note links are needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Elliptic.HarmonicMaximum`

**Lean:** `PDEBase.Elliptic.harmonic_dirichlet_uniqueness`, in `PDEBase.Elliptic.HarmonicMaximum`

```lean
PDEBase.Elliptic.harmonic_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hUne : U.Nonempty) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₁ : InnerProductSpace.HarmonicOnNhd u₁ U) (hu₂ : InnerProductSpace.HarmonicOnNhd u₂ U)
  (hu₁c : ContinuousOn u₁ (closure U)) (hu₂c : ContinuousOn u₂ (closure U))
  (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) (x : EuclideanSpace ℝ (Fin n)) : x ∈ closure U → u₁ x = u₂ x
```

**Proof record:** [[Harmonic-Dirichlet-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
