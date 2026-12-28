# Fidelity comparison: Harmonic-Weak-Maximum-Principle

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Friedman's Theorem 4.9.2 on any nonempty bounded open subset of `ℝ^n`, `n ≥ 1`, with connectedness dropped (a true generalization: the source's proof never uses it), harmonicity as Mathlib's `HarmonicOnNhd`, and `max_{Ω̄} u = max_{∂Ω} u` as boundary attainment plus equality of suprema, both of genuine nonempty compact images. No `excess` hypothesis.

## Source premises (read before the Lean)

A. Friedman, *Foundations of Modern Analysis*, Dover 1982, `literature/books/foundations/Friedman1982.pdf` (scanned, two printed pages per PDF page; PDF pp. 81–82), §4.9, printed pp. 155–156.

- Standing (p. 155): `Ω` is a bounded domain in `ℝ^n` (open, connected, nonempty), `Δ = Σ ∂²/∂x_i²`. A harmonic function in `Ω` is any function in `C^2(Ω)` with `Δu = 0`.
- Theorem 4.9.2: let `u` be harmonic in `Ω`, continuous in `Ω̄`. Then `max_{Ω̄} u = max_{∂Ω} u`.
- Proof: perturbation `u + ε|x − y|^2`, uses only that `Ω` is bounded and open and `Δ|x − y|^2 = 2n > 0`, so `n ≥ 1`.
- The bibliography key is only proposed, so `sources` is empty; the source is nevertheless in `literature/` and was checked.

## Note against source

Same statement with `n ≥ 1` and nonemptiness explicit, connectedness omitted, and the max identity split into attainment on `∂U` and equality of suprema. All disclosed. Nothing lost: the minimum principle is not in the source's Theorem 4.9.2 either.

## Lean against note

Challenge `Challenges.PDEBase.Elliptic.HarmonicMaximum` and `lean/PDEBase/Elliptic/HarmonicMaximum.lean` line 68 have identical signatures.

- `HarmonicOnNhd u U` unfolds (Mathlib, `Analysis/InnerProductSpace/Harmonic/Basic.lean`) to `∀ x ∈ U, ContDiffAt ℝ 2 u x ∧ Δ u =ᶠ[𝓝 x] 0`. On open `U` this is exactly `u ∈ C^2(U)` with `Δu = 0` on `U`; `ContDiffAt` excludes the junk Laplacian of a non-differentiable function.
- `frontier U = closure U \ U` for open `U`, the source's `∂Ω`.
- With `n ≥ 1`, `U` nonempty, open and bounded, `U ≠ univ`, so `frontier U` is nonempty, and `closure U`, `frontier U` are compact; `u` continuous on `closure U` makes both `sSup`s genuine maxima, not the junk `0` of an empty or unbounded set.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ`, `hn : 0 < n` | standing | `ℝ^n` with `n ≥ 1` (the proof uses `2n > 0`) |
| `U : Set ℝ^n` | source | the domain `Ω` |
| `hU : IsOpen U` | source | a domain is open |
| `hUb : Bornology.IsBounded U` | source | bounded domain |
| `hUne : U.Nonempty` | standing | a domain is nonempty |
| connectedness of `U` (omitted) | ruled | plan.md section 14 (most general version); sketch below |
| `u : ℝ^n → ℝ` | source | the function |
| `hu : HarmonicOnNhd u U` | source | harmonic in `Ω` |
| `huc : ContinuousOn u (closure U)` | source | continuous in `Ω̄` |

Sketch that dropping connectedness is true: `closure U` is compact and `u` continuous, so `M = max_{Ω̄} u` is attained. If `u(y) > max_{∂U} u` for some `y ∈ U`, take `v = u + ε|x − y|^2` with `ε` small so `v(y) > max_{∂U} v`; then `v` attains its max over the compact `closure U` at some `z ∈ U` (open), where the Hessian is negative semidefinite, so `Δv(z) ≤ 0`, contradicting `Δv = 2nε > 0`. Nothing uses connectedness. Hence `max_{Ω̄} u ≤ max_{∂U} u`, giving both conjuncts.

## Constants and witnesses

The witness `y ∈ frontier U` depends on `u, U`, as the source's maximizer does. No constants.

## Vacuity

Satisfiable (`n = 1`, `U = (−1,1)`, `u ≡ 0`). No division, no `Classical.choose`, no project definitions.
