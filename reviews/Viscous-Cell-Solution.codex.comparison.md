# Fidelity comparison (Codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`, checked in the shared
literature copy because this worktree has no literature directory. Chapter standing
assumptions (lines 17–31): positive finite dimension n, unit periodic torus,
H in C²(Tⁿ × Rⁿ), and some θ > 0 with θI ≤ H_pp ≤ θ⁻¹I everywhere.
L is its Legendre dual, also C² and uniformly convex with two-sided bounds
(after decreasing θ if necessary). Spatial integrals use unit-cell Lebesgue
measure. Functions on the torus may equivalently be periodic lifts.

Lines 941–951: for ε>0 the periodic equation is H(x,Du)=εΔu+c with real c. The statement initially calls u continuous and then asserts smoothness, thus implicitly involving viscosity solutions before classical regularity is obtained. A classical formulation requires u at least C²; it is a restricted solution notion unless justified by regularity. There is no normalization of u: adding any constant gives another solution.

## Binder and hypothesis table

E denotes `EuclideanSpace ℝ (Fin n)`. Rows for predicates also cover their
occurrences in conclusions and all the listed internal test variables.

| Binder or hypothesis | Classification | Source or purpose |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, The setting) | Finite Euclidean dimension; zero-dimensional case checked below. |
| H : E→E→ℝ | source | Hamiltonian parameter; only its values, not its derivatives, occur. |
| ε : ℝ | source | Viscosity parameter; the equation remains meaningful at zero or negative values. |
| c : ℝ | source | Unnormalized level. |
| u : E→ℝ | source | Candidate solution. |
| IsViscousCellSolution: ContDiff ℝ 2 u | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 7) | The recorded classical solution restriction. |
| IsViscousCellSolution: IsPeriodic u | standing | Unit spatial periodicity. |
| IsViscousCellSolution: ∀ x, H(x,Du)=ε∑ᵢD²u[eᵢ,eᵢ]+c | source | Every spatial point; i : Fin n is the trace index. |
| Each IsPeriodic f: ∀ k : Fin n → ℤ, ∀ x : E, f(x+k)=f(x) | standing | An actual periodic lift, not a choice of torus representative. |

## Source versus note; note versus Lean

`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:53` is precisely the
three conjuncts in the Statement. The ε factor, trace and +c sign agree
with `eq: cell 0 ep`. The note names classical solutions and expressly
acknowledges the loss of viscosity-solution uniqueness. Owner decision 7 in
`docs/proposals/TRAN-CH7-STATEMENTS.md:889` records that restriction.

Definition body: PASS. Carrier/type: PASS, real-valued periodic C² functions
on E; extending the equation to real ε does not alter its algebra and the
existence theorem separately assumes positivity. Representative independence:
PASS, periodic lifts are literal functions and integer shifts preserve their
derivatives; with periodic H the equation descends to the torus.
Characterization: PASS for the explicitly stated classical notion, not a
claim to characterize all continuous viscosity solutions. Arbitrary choice:
PASS, no choice, quotient representative, integral or division enters.

For H(x,p)=‖p‖² and u=0, c=0 the predicate is inhabited for every ε.
C² is essential: it prevents both first and second derivatives becoming
Lean's nondifferentiability fallback. The definition has no hidden weak
target, boundary condition or normalization.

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

The body is the classical periodic equation, with genuine derivatives. Its explicit classical restriction is covered by owner decision 7; no existence or uniqueness claim is smuggled into the definition.
