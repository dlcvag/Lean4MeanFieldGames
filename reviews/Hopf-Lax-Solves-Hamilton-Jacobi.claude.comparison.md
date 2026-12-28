# Hopf-Lax-Solves-Hamilton-Jacobi: Claude fidelity audit

Verdict: PASS. The Lean is Evans §3.3.2 Theorem 5. If the Hopf–Lax u is (Fréchet) differentiable at (x, t) with t > 0, with gradient p and time derivative u_t, then u_t + H(p) = 0. The hypotheses are Evans's standing (19)–(20) without smoothness of H, which the proof does not use. L is taken as the Fenchel conjugate of H, which is equivalent to Evans's H = L* by his Theorem 3. Nothing is excess, and differentiability is a hypothesis stated with `HasFDerivAt`, not a junk `fderiv`.

Auditor: Claude (Anthropic seat). Declaration: `PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi` (`lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean:406`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.2, printed pp. 120–128 (text extraction).

- Standing: (11)–(12) L is convex and superlinear. H = L*, and by Theorem 3, H is convex and superlinear and L = H*. (19) H is smooth, convex and superlinear. (20) g is Lipschitz. n ≥ 1.
- Theorem 5 (p. 127): suppose x ∈ ℝⁿ, t > 0, and u defined by (21) is differentiable at (x, t) ∈ ℝⁿ × (0, ∞). Then u_t(x, t) + H(Du(x, t)) = 0. The proof uses Lemma 1 (the functional identity), an exact minimizer z, and H = L*. It never uses smoothness of H.
- Quantifiers: for all H, g, all x, and all t > 0, differentiability at (x, t) implies the equation at (x, t).

## Source against note

The note matches, with H primitive and L = H*. By Theorem 3, this ranges over the same pairs as Evans's L primitive with H = L* (convex superlinear H ↔ convex superlinear L = H*, with H = L**). Dropping smoothness of H is a generalization that the proof idea, and the Lean proof, confirm. "Differentiable at (x, t)" is expressed as `HasFDerivAt` with derivative (v, τ) ↦ ⟪p, v⟫ + ut τ. Quantifying over p and ut is the same as saying u is differentiable with Du = p and u_t = ut, because the derivative is unique. Nothing is lost.

## Note against Lean

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | ℝⁿ. n = 0 is admitted and still true (u = g(0) − tH(0)) |
| `H g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Hamiltonian and initial datum |
| `K : NNReal` | typing | the Lipschitz constant in (20) |
| `hH : ConvexOn ℝ univ H` | standing | (19), and Theorem 3 (i) |
| `hs : Superlinear H` | standing | (19) |
| `hg : LipschitzWith K g` | standing | (20) |
| `x p : EuclideanSpace ℝ (Fin n)`, `t ut : ℝ` | source | the point (x, t), and the values Du(x, t) = p and u_t(x, t) = ut |
| `ht : 0 < t` | source | "t > 0" |
| `hdiff : HasFDerivAt (fun z => hopfLax L g z.1 z.2) ((innerSL ℝ p).coprod (ut • id)) (x, t)` | source | "u is differentiable at (x, t)", with the derivative named |
| L (inline) `= (conjugate (H : EReal) (innerSL q)).toReal` | standing | L = H* by (15). It is finite under hH and hs |

The conclusion `ut + H p = 0` is u_t + H(Du) = 0.

The definition `hopfLax` is (21) for t > 0, with the real `iInf` attained (so it is a genuine minimum), and g for t ≤ 0. Since t > 0 is interior to {t > 0}, `HasFDerivAt` at (x, t) depends only on the t > 0 branch, so the extension to t ≤ 0 does not matter.

## Constants and witnesses

There are none in the conclusion. It is a pointwise identity.

## Vacuity and junk values

`HasFDerivAt` is a hypothesis about real differentiability, so there is no bare `fderiv` that could be 0 by default. `EReal.toReal` is applied to a finite conjugate, and the `iInf` is bounded below. The hypotheses are satisfiable: with H = ½|p|² and g = 0, u = 0 is differentiable everywhere, with p = 0 and ut = 0. The theorem is the full Theorem 5, not a weaker substitute.
