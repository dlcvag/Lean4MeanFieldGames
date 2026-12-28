# Claude audit of Wave-Duhamel-Initial-Velocity-1D

## Premises (source first)
Evans, PDE (2nd ed.), §2.4.2, Theorem 4 (iii), second limit, with Example (i), p. 81, for n = 1: for f ∈ C^1(R × [0, ∞)) and every x⁰ ∈ R, lim u_t(x, t) = 0 as (x, t) → (x⁰, 0), x ∈ R, t > 0. Evans' u ∈ C^2(R × [0, ∞)) also has a one-sided time derivative at t = 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| f : ℝ → ℝ → ℝ | source | forcing term |
| hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (univ ×ˢ Ici 0) | source | f ∈ C^1(R × [0, ∞)) |
| x₀ : ℝ | source | every x⁰ ∈ R |

## Definition used
`waveDuhamel`, the printed formula; genuine integrals for t ≥ 0.

## Source against note
The note states that the right-hand time derivative at t = 0 is 0 and that u_t → 0 along t > 0. The second is Evans' second limit; the first is the matching boundary value (u_t(x, 0) = (1/2)·∫ over 0..0 = 0), true and in keeping with u being C^1 up to t = 0. Nothing lost.

## Note against Lean (and challenge)
Lean: `HasDerivWithinAt (fun r => waveDuhamel f x₀ r) 0 (Ici 0) 0 ∧ Tendsto (fun p => deriv (fun r => waveDuhamel f p.1 r) p.2) (𝓝[{p | 0 < p.2}] (x₀, 0)) (𝓝 0)`. Matches the note. The challenge states the same signature verbatim.

## Junk values
The first conjunct uses `HasDerivWithinAt`, so it asserts a genuine one-sided derivative, not a `deriv` default. In the second, `deriv` is evaluated only at points with p.2 > 0, interior points where r ↦ u(p.1, r) is differentiable (u is C^2 on the closed half space, Wave-Duhamel-Regularity-1D), so `deriv` is the true u_t. The restricted filter is nontrivial.

## Vacuity
Satisfiable: f = 0.

## Constants and witnesses
None.

Verdict: PASS
