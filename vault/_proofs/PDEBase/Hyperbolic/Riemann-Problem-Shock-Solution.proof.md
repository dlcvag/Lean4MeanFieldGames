---
note: "Riemann-Problem-Shock-Solution"
lean_digest: "sha256:9b79ea690de544b60822149ff00a80de9053e5d15e128e3bc7bc399ba41c081c"
---

<!-- generated:start -->
# Proof of Shock wave solution of Riemann's problem

The record of the Lean proof of [[Riemann-Problem-Shock-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.riemann_problem_shock`, in `PDEBase.Hyperbolic.RiemannProblem`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Riemann-Problem-Initial-Data]]
- [[Riemann-Problem-Shock-Wave]]
- [[Scalar-Conservation-Law-Entropy-Condition]]
- [[Scalar-Conservation-Law-Integral-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rankine-Hugoniot-Piecewise-Constant]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `div_lt_div_of_pos_right`, `div_lt_iff₀`, `div_mul_cancel₀`, `le_div_iff₀`, `mul_one`, `mul_pos`, `one_ne_zero`, `sub_ne_zero`, `sub_pos`, `two_ne_zero`, `zero_add`, `zero_div`
- Mathlib.Analysis (12): `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.iterate_deriv'`, `DifferentiableAt.hasDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.sub`, `exists_hasDerivAt_eq_slope`, `hasDerivAt_id`, `monotone_of_deriv_nonneg`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (7): `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `not_lt`
- Mathlib.Topology (1): `Continuous.continuousOn`

The proof also uses 192 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
