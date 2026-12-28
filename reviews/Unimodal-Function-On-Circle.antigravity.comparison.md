Verdict: PASS

## Source premises first

This note is tagged `project-lemma` with `sources: []`: no printed source states this definition in this form. From the note's design statement:

- Given a topological space $X$, a subset $S \subseteq X$, and a function $g : X \to \mathbb{R}$, $g$ is *unimodal on $S$* if:
  1. $g$ is nonconstant on $S$: there exist $p, q \in S$ with $g(p) \ne g(q)$; and
  2. there exist a homeomorphism $\gamma : \mathbb{S}^1 \to S$ and an angle $\theta_0 \in (0, 2\pi)$ such that $t \mapsto g(\gamma(e^{it}))$ is non-decreasing on $[0, \theta_0]$ and non-increasing on $[\theta_0, 2\pi]$.

## Comparison of note and Lean against specification

- **Note:** `vault/PDEBase/Elliptic/Unimodal-Function-On-Circle.md`
- **Definition:** `PDEBase.Elliptic.IsUnimodalOn` in `lean/PDEBase/Spec/Elliptic/Unimodal.lean`
- **Exact match:** The Lean body matches both clauses of the note verbatim, using Mathlib's `Circle` (the unit circle in `ℂ`), `Homeomorph` (`Circle ≃ₜ S`), `Circle.exp`, `MonotoneOn`, and `AntitoneOn`. Notice `S` carries the subspace topology; if `S` is not homeomorphic to `Circle`, the predicate is simply false (as intended). The existence of `θ₀ ∈ (0, 2π)` is equivalent to allowing arbitrary starting point and orientation since `γ` ranges over all homeomorphisms `Circle ≃ₜ S`.

### Separate verdicts for a definition

1. **Body:** PASS. Both conjuncts match the note verbatim (`(∃ p ∈ S, ∃ q ∈ S, g p ≠ g q)` and existence of `γ : Circle ≃ₜ S` and `θ₀ ∈ (0, 2π)` with `MonotoneOn` on `[0, θ₀]` and `AntitoneOn` on `[θ₀, 2π]`).
2. **Carrier or type:** PASS. `∀ {X : Type*} [TopologicalSpace X], (X → ℝ) → Set X → Prop`, matching an arbitrary topological space `X`, subset `S`, and real-valued function `g`.
3. **Well-definedness independently of representatives:** PASS. Defined directly on functions and sets (no quotient representatives); values of `g` outside `S` never enter either conjunct (`p, q ∈ S` and `γ (Circle.exp t) : S`).
4. **Characterization vs. mere consistency:** PASS. Characterizes unimodality on a topological circle cleanly: excludes constants via the first conjunct, allows weak monotonicity (plateaus), allows arbitrary orientation/basepoint via `γ`, and ensures strict super-/sublevel sets in `S` are preconnected.
5. **Dependence on arbitrary choices / junk values:** PASS. Pure `Prop` with no `Classical.choose`, no derivatives, no integrals, and no division.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | typing | Ambient space carrier. |
| `[TopologicalSpace X]` | source | Topological structure needed to define homeomorphisms `Circle ≃ₜ S`. |
| `(g : X → ℝ)` | source | Real-valued function tested for unimodality. |
| `(S : Set X)` | source | Subset homeomorphic to a circle on which `g` is evaluated. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
