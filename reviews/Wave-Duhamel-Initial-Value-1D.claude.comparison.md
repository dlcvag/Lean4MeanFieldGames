# Claude audit of Wave-Duhamel-Initial-Value-1D

## Premises (source first)
Evans, PDE (2nd ed.), §2.4.2, Theorem 4 (iii), first limit, with Example (i), p. 81, for n = 1: for f ∈ C^1(R × [0, ∞)) and every x⁰ ∈ R, the Duhamel function satisfies lim u(x, t) = 0 as (x, t) → (x⁰, 0), x ∈ R, t > 0. (Since Evans' u is C^2 up to t = 0, also u(x⁰, 0) = 0.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| f : ℝ → ℝ → ℝ | source | forcing term |
| hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (univ ×ˢ Ici 0) | source | f ∈ C^1(R × [0, ∞)) |
| x₀ : ℝ | source | every x⁰ ∈ R |

## Definition used
`waveDuhamel`, as in the printed formula (41)/Example (i); for t ≥ 0 its integrals are genuine since f is continuous on the closed half space.

## Source against note
The note states both u(x₀, 0) = 0 and the limit along t > 0; the first conjunct is an addition that is true (the outer integral over 0..0 vanishes) and harmless, the second is exactly Evans' first limit. Nothing lost.

## Note against Lean (and challenge)
Lean: `waveDuhamel f x₀ 0 = 0 ∧ Tendsto (fun p => waveDuhamel f p.1 p.2) (𝓝[{p | 0 < p.2}] (x₀, 0)) (𝓝 0)`. The filter is the neighbourhood filter of (x₀, 0) restricted to the open upper half plane, which is Evans' "(x, t) → (x⁰, 0), t > 0". The challenge states the same signature verbatim.

## Junk values
`waveDuhamel f x₀ 0 = 0` is not a junk value: it is the genuine integral over the empty interval 0..0. The limit concerns values at t > 0, where the integrals are genuine. The restricted filter is nontrivial because (x₀, 0) is in the closure of {t > 0}, so the Tendsto is not vacuous.

## Vacuity
Satisfiable: f = 0.

## Constants and witnesses
None.

Verdict: PASS
