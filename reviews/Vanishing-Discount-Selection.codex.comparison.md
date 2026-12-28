# Fidelity comparison: Vanishing-Discount-Selection

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter-convextorus.tex:17–40,453–515`, theorem `thm: selection problem vanishing discount`. H is continuous on Tⁿ×Rⁿ, uniformly coercive in momentum, and convex in momentum at every spatial point. For every λ>0 take the unique periodic Lipschitz viscosity solution λvλ+H(y,Dvλ)=0. The whole family vλ+Hbar(0)/λ converges uniformly as λ→0+. The limit depends on H; no selected subsequence or assumed limit is input. Compact-control reduction is a proof step, not a restriction of this theorem.

## Comparison and verdict

Verdict: PASS

The note and `Challenges/PDEBase/HamiltonJacobi/VanishingDiscountSelection.lean:62` retain all the assumptions and the full conclusion of Theorem 6.9. The three fields of `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` are precisely joint continuity, integer periodicity and uniform coercivity. Convexity in momentum is a separate explicit hypothesis. No smoothness, strict convexity, superlinearity, compact-control representation or assumed convergence is added. On a compact spatial torus, the source’s minimum-over-y coercivity is equivalent to the quantified uniform bound in the structure.

Definition checks: body PASS, carrier PASS, representative independence PASS, characterization PASS, arbitrary-choice independence PASS under hH and positive λ. The effective Hamiltonian at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:74` is epsilon of existence of a continuous periodic solution at level c, with both viscosity inequalities. Existence and uniqueness of c and the equation for the selected value are proved at `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485–504`, matching Theorem 4.3 and Definition 4.4 in `chapter-periodic.tex:249–259`. `lean/PDEBase/Spec/HamiltonJacobi/DiscountedCell.lean:34` selects a continuous bounded solution of the actual discounted PDE for λ>0. `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean:416–478` proves existence, uniqueness and that the selected function satisfies that predicate. Periodicity follows by uniqueness after integer translation; coercivity gives Lipschitz regularity. These are consequences, not additional hidden bundle fields. The choice-body changes are documented in `docs/SPEC_CHANGES.md` under 11 and 12 December 2026.

The value 0 for λ≤0 in discountedCellSolution, and real division’s zero-denominator convention, are irrelevant on `𝓝[>] 0`. This is a nontrivial right-neighbourhood filter and eventually λ is positive. The sign is `+Hbar(0)/λ`, not its negative. `TendstoUniformly` ranges over all spatial points; uniform convergence of periodic lifts on ℝⁿ is equivalent to uniform convergence on the compact torus. Although the limit is only explicitly asserted continuous, it is automatically periodic, by taking limits at y and y+k. The claim is whole-family convergence, not subsequential convergence. No limit or convergence rate is assumed as input.

Dependence: v₀ may depend on H and dimension, but cannot depend on λ or on a subsequence. Its value is unique by the nontrivial filter. There are no unexplained conclusion constants. Nonvacuity is witnessed by H(y,p)=‖p‖²+c, for which Hbar(0)=c and vλ=−c/λ, so the normalized family is identically zero. More generally the source’s compactness/dual-cone argument identifies any two accumulation limits by testing minimizing measures against each other’s critical subsolutions; it then yields convergence of the entire family. The statement does not assume the difficult identification.

No integral or unguarded derivative occurs. Continuity of the viscosity solutions is built into the selected predicates. Riesz duality, where used in the source proof, concerns C(K), not (L∞)*; the measure compactness is for probabilities on a compact phase space, not merely L¹-bounded densities. The other known traps do not apply. In dimension zero the PDE is scalar λv+H(0,0)=0 and normalization gives zero, so the Lean endpoint is also sound.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous`: joint continuity | standing |
| `hH.periodic`: every integer vector k and points y,p, invariance of H in y | standing |
| `hH.coercive`: every real M, some R, all y,p beyond R | standing |
| `hconv`: every y, `ConvexOn ℝ univ (H y)` | source |
| Cell constant: continuous periodic witness v | source |
| Cell constant: both viscosity inequalities for H(y,p+Dv)−c | source |
| `IsPeriodic` of v: every integer translate and spatial point | standing |
| Viscosity components: every spatial point and Fréchet super/subgradient, with the appropriate sign | source |
| Fréchet differential tests: every positive error and eventual local inequality | source |
| Discounted solution predicate: continuous v | source |
| Discounted solution predicate: bounded range of v | standing |
| Discounted solution predicate: both viscosity inequalities for λv+H(y,p+Dv) | source |
| Positive λ guard of the chosen discounted solution | source |
| Conclusion witness `v₀ : ℝⁿ → ℝ` | source |
| `Continuous v₀` | source |
| All positive λ approaching zero through `nhdsWithin 0 (Ioi 0)` | source |
| Uniform-convergence spatial argument y over all ℝⁿ | source |

## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
