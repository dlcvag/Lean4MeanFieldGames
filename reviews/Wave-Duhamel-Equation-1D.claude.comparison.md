# Claude audit of Wave-Duhamel-Equation-1D

## Premises (source first)
Evans, PDE (2nd ed.), §2.4.2, Theorem 4 (ii) with Example (i), p. 81, for n = 1: for f ∈ C^1(R × [0, ∞)) (⌊1/2⌋ + 1 = 1), the Duhamel function u(x, t) = (1/2) ∫_0^t ∫_{x-(t-s)}^{x+(t-s)} f(y, s) dy ds satisfies u_tt - u_xx = f in R × (0, ∞). Quantifiers: every x ∈ R, every t > 0; no constants or witnesses.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| f : ℝ → ℝ → ℝ | source | the forcing term f(y, s) |
| hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (univ ×ˢ Ici 0) | source | f ∈ C^1(R × [0, ∞)), the n = 1 regularity of Theorem 4 |
| x : ℝ | source | every x ∈ R |
| t : ℝ, ht : 0 < t | source | every t > 0 (the open half space) |

## Definition used
`waveDuhamel f x t = (∫ s in 0..t, ∫ y in (x-(t-s))..(x+(t-s)), f y s) / 2`, the printed formula. For t ≥ 0 only values of f on the closed half space enter, where f is continuous, so both interval integrals are genuine (no junk 0), and the division is by 2.

## Source against note
The note's Statement is the n = 1 case of Theorem 4 (ii): same hypothesis, same domain x ∈ R, t > 0, same equation. Nothing restricted beyond n = 1, which the title and Fidelity name.

## Note against Lean (and challenge)
Lean: `deriv (fun s => deriv (fun r => waveDuhamel f x r) s) t - deriv (fun y => deriv (fun z => waveDuhamel f z t) y) x = f x t`. The challenge `Challenges.PDEBase.Hyperbolic.WaveDuhamel` states the same signature verbatim.

## Junk values
The iterated `deriv` could be junk 0 where a function is not differentiable. Here t > 0, so (x, t) is interior to univ × Ici 0, where u is C^2 (Wave-Duhamel-Regularity-1D): r ↦ u(x, r) is differentiable on a neighbourhood of t inside (0, ∞), its derivative is differentiable at t, and similarly in x for fixed t. So both second derivatives are the genuine classical u_tt and u_xx, and the identity is the PDE, not 0 = f.

## Vacuity
Satisfiable: f = 0 gives u = 0 and 0 - 0 = 0. Nontrivial instances (f = 1, u = t^2/2) also satisfy it.

## Constants and witnesses
None: an identity at each point.

Verdict: PASS
