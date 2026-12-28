# Report: `LAX-OLEINIK`

## Summary

Stated and proved both targets from Evans, *Partial Differential Equations*, second edition (2010):
1. Section 3.4.2, Theorem 1 (printed p. 145): the Lax–Oleinik formula for 1D scalar conservation laws `u_t + F(u)_x = 0` with `F` smooth (`C²`), uniformly convex (`F'' ≥ θ > 0`), `F(0) = 0`, and `g` bounded and measurable.
2. Section 3.4.3, Lemma (printed p. 148): Oleinik's one-sided jump estimate (entropy condition) `u(x + z, t) - u(x, t) ≤ (C / t) * z` for all `t > 0`, `x ∈ ℝ`, `z > 0`, with explicit constant `C = θ⁻¹`.

## Files Created

- `lean/PDEBase/Hyperbolic/LaxOleinik.lean` (namespace `PDEBase.Hyperbolic`)
- `lean/PDEBase/Hyperbolic/LaxOleinikEntropy.lean` (namespace `PDEBase.Hyperbolic`)
- `docs/proposals/LAX-OLEINIK.md`
- `delegated/LAX-OLEINIK/REPORT.md`

## What Was Stated and Proved

### `lean/PDEBase/Hyperbolic/LaxOleinik.lean`

Defined directly on `ℝ` (rather than `EuclideanSpace ℝ (Fin 1)` via `PDEBase.HamiltonJacobi.HopfLax`) so that monotonicity of the minimizer `x ↦ y(x, t)` and the 1D Legendre transform `L(v) = sup_p (v p - F(p))` use standard real order and `Monotone`:
- `PDEBase.Hyperbolic.legendreTransform1D`
- `PDEBase.Hyperbolic.hopfLax1D`
- `PDEBase.Hyperbolic.laxOleinikMinimizer`
- `PDEBase.Hyperbolic.laxOleinikSol`
- `PDEBase.Hyperbolic.laxOleinik_theorem`: proves for every `t > 0`:
  (i) `laxOleinikMinimizer F g x t` attains `hopfLax1D F g x t` for every `x ∈ ℝ`, and the set of `x` where the minimizer is not unique is countable;
  (ii) `Monotone (fun x => laxOleinikMinimizer F g x t)`;
  (iii) `∀ᵐ x : ℝ ∂volume, HasDerivAt (fun z => hopfLax1D F g z t) (laxOleinikSol F g x t) x` (proved directly at every continuity point of `y(·, t)` via the two-sided convexity bounds on `L` and the squeeze theorem).

### `lean/PDEBase/Hyperbolic/LaxOleinikEntropy.lean`

- `PDEBase.Hyperbolic.laxOleinik_one_sided_jump_estimate`: proves `∃ C > 0, ∀ t > 0, ∀ x, ∀ z > 0, laxOleinikSol F g (x + z) t - laxOleinikSol F g x t ≤ C / t * z`, using the monotonicity of `laxOleinikMinimizer` and global `θ⁻¹`-Lipschitz continuity of `Function.invFun (deriv F)` (giving `C = θ⁻¹` explicitly).

## What Mathlib or the Library Already Had

- Searched `.lake/packages/mathlib` and `lean/` for the Lax–Oleinik formula and Oleinik's one-sided jump estimate; neither was present.
- `lean/PDEBase/HamiltonJacobi/HopfLax.lean` and `HopfLaxSolution.lean` provide the multidimensional Hopf–Lax formula on `EuclideanSpace ℝ (Fin n)`. We defined the 1D version directly on `ℝ` for clean 1D order/monotonicity and self-contained proofs using Mathlib's `Monotone.countable_not_continuousAt`, `exists_hasDerivAt_eq_slope`, and `intervalIntegral`.

## New Definitions (Needing Owner Approval)

- `PDEBase.Hyperbolic.legendreTransform1D` in `lean/PDEBase/Hyperbolic/LaxOleinik.lean`
- `PDEBase.Hyperbolic.hopfLax1D` in `lean/PDEBase/Hyperbolic/LaxOleinik.lean`
- `PDEBase.Hyperbolic.laxOleinikMinimizer` in `lean/PDEBase/Hyperbolic/LaxOleinik.lean`
- `PDEBase.Hyperbolic.laxOleinikSol` in `lean/PDEBase/Hyperbolic/LaxOleinik.lean`

## What Is Left

Nothing. Both Theorem 1 (p. 145) and the Lemma of p. 148 are stated and proved without `sorry`.

## Verification

- `lake build PDEBase.Hyperbolic.LaxOleinik PDEBase.Hyperbolic.LaxOleinikEntropy check_axioms`: passed with no errors or warnings (other than the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.Hyperbolic.LaxOleinik PDEBase.Hyperbolic.LaxOleinikEntropy`: `check_axioms: OK (55 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11261 declarations in 471 modules)`, `check_axioms: OK (10422 declarations)`, `coherence: 462 notes, 0 problems`). Note that `status_edition` LaTeX build had a pre-existing failure in an unrelated file (`book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` Unicode `∞`).

## Uncertainties

None.
