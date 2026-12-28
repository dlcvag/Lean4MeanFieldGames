# Fidelity comparison (Codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`, checked in the shared
literature copy because this worktree has no literature directory. Chapter standing
assumptions (lines 17–31): positive finite dimension n, unit periodic torus,
H in C²(Tⁿ × Rⁿ), and some θ > 0 with θI ≤ H_pp ≤ θ⁻¹I everywhere.
L is its Legendre dual, also C² and uniformly convex with two-sided bounds
(after decreasing θ if necessary). Spatial integrals use unit-cell Lebesgue
measure. Functions on the torus may equivalently be periodic lifts.

Lines 1179–1190: choose ρ in C_c^∞(Rⁿ,[0,∞)), a standard normalized mollifier; for every δ > 0 put ρ^δ(x)=δ^(−n)ρ(x/δ), and u^δ=ρ^δ*u for a periodic Lipschitz cell solution u. Convolution is over Rⁿ. The expression is defined for any locally integrable u, but this passage uses a bounded periodic Lipschitz u. The subsequent estimates have constants depending on u and ρ and not δ.

## Binder and hypothesis table

E denotes `EuclideanSpace ℝ (Fin n)`. Rows for predicates also cover their
occurrences in conclusions and all the listed internal test variables.

| Binder or hypothesis | Classification | Source or purpose |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, The setting) | Finite Euclidean dimension; zero-dimensional case checked below. |
| ρ : E→ℝ | source | Kernel parameter; meaningful mollification uses a standard mollifier. |
| δ : ℝ | source | Scale parameter, with intended scope δ>0 explicitly disclosed. |
| u : E→ℝ | source | Input; applications use continuous periodic u. |
| x : E | source | Arbitrary evaluation point. |
| y : E in the integral | source | Lebesgue integration variable. |

## Source versus note; note versus Lean

`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:86` is
∫(δ⁻¹)^n ρ(δ⁻¹y)u(x−y)dy. For δ>0 this is δ^(−n), with the correct
Jacobian and convolution order. The appendix formula ∫ρ^δ(x−y)u(y)dy
agrees by a change of variables. Chapter 7 uses δ=ε⁴>0.

Definition body: PASS on its explicitly declared intended domain.
Carrier/type: PASS as a total real-valued operation with disclosed conventions.
Representative independence: PASS; no quotient representative is selected,
and for periodic u an integer translation of x leaves the integral unchanged.
Characterization: PASS as scaled convolution, not an assertion that every
arbitrary real input is smoothed. Arbitrary choice: PASS; no `Classical.choose`.

For continuous u, a standard mollifier and δ>0, the y-integrand is continuous
and compactly supported, so its integral exists. For u=1 it equals 1, and
for u=0 it equals 0. At δ=0 in positive dimension it collapses to 0 by Lean's
inverse convention, and nonintegrable inputs also have totalized values.
Unlike an unstated junk-value assumption, the note's Fidelity paragraph
explicitly discloses these cases and says no theorem uses them. No assertion
of approximation or smoothness is made for those cases.

## Shared semantic checks

The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Hung Vinh
Tran's book in `bibliography/mfgv10_nn.bib:16365`; the checked source is the
author's LaTeX version registered in `paper_registry/Tran2021.toml`, not a
claim to have inspected the publisher's pagination. Some note line locators
are offset; the equation labels and named results locate the passages above.
No other system's comparison was read.

The dimension-zero extension permitted by `plan.md` section 14 is harmless:
E and its torus are singletons with volume one, spatial derivatives and their
finite sums vanish, the cell constant is H(0,0), stationary density and kernel
are 1, and for positive ε the Cauchy solution is g(0)−tH(0,0)/ε. A normalized
mollifier in dimension zero is the function 1. These observations verify the
extra case without an empty-space or empty-integral trick.

`mfg.py coherence` emitted no statement-specific mechanical warning, including
no argument-free Prop warning. It reported the existing generated ledger as
out of date and noted a project-wide backlog of 367 upstream declarations
without notes. Neither record was changed. The exported local closures and
source definitions were inspected; no fixed unproved proposition is hidden
as an assumption. Mathlib's carrier/measure structures are not new project
bundles. All project bundle fields relevant here are expanded in the table.

The usual compact-support-on-a-restricted-measure trap, L∞ duality trap,
L¹ weak compactness trap, and arbitrary Banach target trap do not arise:
these statements concern real scalars on explicit finite-dimensional
Euclidean periodic domains. Where support is used it is the global
`tsupport`, not support relative to a restricted measure. The open targets
are not proofs: their declarations occur in
`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean`, with `sorry` proofs;
there is no implemented `lean/PDEBase/HamiltonJacobi/ViscousAdjoint.lean` in
this tree. This comparison assesses the contracts, not proof completion.

Form validation: `mfg.py audit-form` accepted this comparison. The audit is
a source-and-signature review; no theorem proof or counterexample was newly
compiled, and no audit record or generated ledger was changed.

Verdict: PASS

The convolution and scaling match the source. The note explicitly confines its analytic meaning to positive scales and integrable data, and explains the totalized values elsewhere.
