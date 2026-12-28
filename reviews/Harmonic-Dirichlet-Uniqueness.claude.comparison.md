# Fidelity comparison: Harmonic-Dirichlet-Uniqueness

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Friedman's Theorem 4.9.1 (at most one solution of the Dirichlet problem in `C^2(Ω) ∩ C(Ω̄)`), stated for two harmonic functions that agree on the boundary, on any nonempty bounded open subset of `ℝ^n`, `n ≥ 1`. Equating the two functions on `∂U` instead of naming a boundary datum `f` is equivalent, and dropping connectedness is a true generalization. No `excess` hypothesis.

## Source premises (read before the Lean)

A. Friedman, *Foundations of Modern Analysis*, Dover 1982, `literature/books/foundations/Friedman1982.pdf` (scan, PDF pp. 81–82), §4.9, printed pp. 155–156.

- Standing: `Ω` a bounded domain in `ℝ^n`; harmonic means `C^2(Ω)` with `Δu = 0`.
- Dirichlet problem: given continuous `f` on `∂Ω`, find `u ∈ C^2(Ω)`, continuous in `Ω̄`, with `Δu = 0` in `Ω` (4.9.1) and `u = f` on `∂Ω` (4.9.2).
- Theorem 4.9.1: the Dirichlet problem has at most one solution; it "follows immediately" from Theorem 4.9.2 applied to the difference and its negative.
- The bibliography key is only proposed, so `sources` is empty; the source was checked in `literature/`.

## Note against source

The note states uniqueness for two solutions agreeing on `∂U`, concluding agreement on `Ū`. It explains the equivalence with the boundary-datum form, and discloses `n ≥ 1`, nonemptiness and the omission of connectedness. Nothing lost.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.HarmonicMaximum` and `lean/PDEBase/Elliptic/HarmonicMaximum.lean` line 104 have identical signatures. `HarmonicOnNhd` and `frontier` are read as in the weak-maximum-principle comparison: `C^2` with vanishing Laplacian at each point of open `U`, and `∂U = closure U \ U`. The conclusion `∀ x ∈ closure U, u₁ x = u₂ x` is the source's uniqueness on `Ω̄`.

Equivalence of the boundary formulation: if `u₁, u₂` solve the problem with the same continuous `f`, then `u₁ = u₂` on `∂U`. Conversely `f := u₁|_{∂U}` is continuous, being the restriction of a function continuous on `Ū`, and both solve the problem with datum `f`. So the Lean and the source quantify over the same pairs.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, `hn : 0 < n` | standing | `ℝ^n`, `n ≥ 1` |
| `U`, `hU : IsOpen U` | source | domain is open |
| `hUb : Bornology.IsBounded U` | source | bounded domain |
| `hUne : U.Nonempty` | standing | a domain is nonempty |
| connectedness (omitted) | ruled | plan.md section 14 (most general version); sketch below |
| `u₁ u₂ : ℝ^n → ℝ` | source | two candidate solutions |
| `hu₁`, `hu₂ : HarmonicOnNhd _ U` | source | (4.9.1), `C^2(Ω)` |
| `hu₁c`, `hu₂c : ContinuousOn _ (closure U)` | source | continuous in `Ω̄` |
| `hbd : ∀ x ∈ frontier U, u₁ x = u₂ x` | source | (4.9.2) for a common `f`, equivalent as shown |

Sketch for the generalization: the weak maximum principle holds on any nonempty bounded open set (the perturbation proof in the companion comparison never uses connectedness). Applied to `u₁ − u₂` and `u₂ − u₁`, both harmonic, continuous on `Ū` and zero on `∂U`, it gives `u₁ − u₂ ≤ 0` and `≥ 0` on `Ū`.

## Constants and witnesses

None.

## Vacuity

Satisfiable (`n = 1`, `U = (−1,1)`, `u₁ = u₂ ≡ 0`, or `u₁ = u₂ = x₁`). `n ≥ 1` and `U` nonempty make `∂U` nonempty, so the boundary hypothesis is not vacuous. No division, no `Classical.choose`, no project definitions.
