# Fidelity comparison: ABGU-Theorem-Example-Stationary

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`.
The standing domain is Ω=(0,T)×(0,1), with T>0, and classical functions
extend smoothly to its closure. Assumption 1 (lines 412–421) requires
H and H_p to be C¹ on [0,1]×ℝ, H_pp(x,p)>0 everywhere there, and
H(x,p)/|p|→+∞ as |p|→∞ for each x. Assumption 2 (465–468)
requires m₀,m_T∈C¹([0,1]), strictly positive everywhere, with each
integral over [0,1] equal to one. These data are universally quantified.
L(x,v)=sup_p(-vp-H(x,p)), and F(x,j,m)=mL(x,j/m) for m>0.
The reference φ⁰ is the affine-in-time interpolation of the two CDFs
(lines 318–329). The PDE conventions are -u_t+H(x,u_x)=∫₀ˣm,
m_t-(mH_p(x,u_x))_x=0, no lateral flux, prescribed endpoint densities;
the associated PDE is ∂t F_j-∂x F_m-φ_x=0, with φ=φ⁰ on the boundary.

Example 2.5, lines 677–808, fixes T=1. Its autonomous stationary
instance takes Φ(x)=(8-3x)x/5, m=(8-6x)/5, u=0 and
H(x,p)=p²/2+Φ(x), with both endpoint densities m. It asserts that these
are smooth solutions, with φ=Φ solving the associated problem and the
reconstruction giving u=0, m=Φ′. No arbitrary Hamiltonian or input
solution is assumed for this instance. The surrounding example also
constructs time-dependent solutions, which is a separate, larger claim.

## Citation and comparison procedure

The citekey `almadehRankingMeanFieldPlanning2026` in
`bibliography/mfgv10_nn.bib` names the authors and title of the local source.
The source SHA-256 is
`f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`,
matching `paper_registry/AlmadehBakaryanGomesUcer2026.toml`.
The numbered statements and their labels were checked in this source, not
in an online version. The source-first section above was saved before
opening either the note or the Lean. No other system's comparison was read.

The shared modeling decisions are in
`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Questions 1–8 and
Decisions (19 November 2026). They explicitly settle closed-rectangle
positivity, derivatives within the rectangle, the target split and the
trace representation. These are recorded decisions used as evidence,
not instructions to the auditor. No unstated generalization under
plan.md section 14 is being used.

The target is in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Example.lean:298`; its independent challenge is
`examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean:293`.

## Binder and hypothesis table

Every row for a structure field includes its internal quantifiers and domain
conditions. Structure parameters are the corresponding theorem data or the
explicit output functions identified below; there are no additional implicit
project bundles or typeclass assumptions. Existential derivative witnesses
are local to their point, not constants uniform over the rectangle.

| Binder or hypothesis | Classification | Source correspondence / scope |
|---|---|---|
| `No theorem input binders` | source | A closed proposition about the explicitly fixed example, not an implication. |
| `T=1, H=exampleH, DpH(x,p)=p, m₀=mT=exampleDensity, φ(t,x)=(8-3x)x/5` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 5) | The selected stationary instance of Example 2.5, expressly identified in the title and Statement. |
| `Conclusion HypothesisH exampleH (fun _ p => p)` | source | Assertions about the example, not assumed hypotheses. |
| `Conclusion HypothesisData exampleDensity exampleDensity` | source | Assertions about the example, not assumed hypotheses. |
| `Conclusion IsClassicalPotential 1 exampleH exampleDensity exampleDensity φ` | source | The associated classical solution in the stationary construction. |
| `conclusion.HypothesisH.contDiffOn_H` | source | Joint C¹ regularity of H on [0,1]×ℝ. |
| `conclusion.HypothesisH.hasDerivAt_p` | source | For every x∈[0,1] and every p∈ℝ, H_p(x,p)=DpH(x,p), with derivative existence. |
| `conclusion.HypothesisH.contDiffOn_DpH` | source | Joint C¹ regularity of H_p on the same strip. |
| `conclusion.HypothesisH.superlinear` | source | For each x∈[0,1], H(x,p)/abs(p) tends to +∞ along the cocompact filter in p. |
| `conclusion.HypothesisH.DppH_pos` | source | For every x∈[0,1], p∈ℝ, the momentum derivative of DpH is positive. |
| `conclusion.HypothesisData.contDiffOn_initial` | source | m₀∈C¹([0,1]). |
| `conclusion.HypothesisData.contDiffOn_terminal` | source | mT∈C¹([0,1]). |
| `conclusion.HypothesisData.initial_pos` | source | For every x∈[0,1], m₀(x)>0. |
| `conclusion.HypothesisData.terminal_pos` | source | For every x∈[0,1], mT(x)>0. |
| `conclusion.HypothesisData.initial_mass` | source | Integral of m₀ over [0,1] is one. |
| `conclusion.HypothesisData.terminal_mass` | source | Integral of mT over [0,1] is one. |
| `conclusion.IsClassicalPotential.contDiffOn` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | φ∈C² on the closed rectangle, using derivatives within it. |
| `conclusion.IsClassicalPotential.partialX_pos` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 1) | For every z∈closedRect T, φ_x(z)>0; the closed-set reading of the source. |
| `conclusion.IsClassicalPotential.equation` | source | For every z∈openRect T, ∃a∈ℝ, ∃b∈ℝ: a=∂t FjAlong, b=∂x FmAlong, and a-b-φ_x=0; both equalities use HasDerivAt. |
| `conclusion.IsClassicalPotential.boundary` | source | For every z∈boundaryRect T, φ(z)=φ⁰(z), including the corners. |

## Source → note → Lean

The note's title and Statement explicitly select the stationary instance,
and assert exactly the three conjuncts of the challenge. They do not
claim the entire time-dependent construction. Its Fidelity section says
it proves less than the full example; this is the permitted restricted
case under plan.md section 7. No assumptions have been substituted for
any of the three conclusions.

A bibliographic wording correction is warranted but does not invalidate
the Statement: the Fidelity sentence “The explicit instance is ours” and
“is not a statement of the paper” is inaccurate. The exact polynomial
Φ=(8-3x)x/5, density and autonomous H are already printed at source lines
791–808. This is a directly printed subcase, not an invented example.
The citation therefore supports the mathematical Statement more directly
than that prose suggests.

## Independent check, strength and dependencies

Let Φ=(8x-3x²)/5. Then Φ′=(8-6x)/5≥2/5 on [0,1],
Φ(0)=0, Φ(1)=1, and ∫₀¹Φ′=1. H_p=p, H_pp=1,
and H/abs(p) tends to infinity. Completing the square gives
L(x,v)=v²/2-Φ(x), hence Fj=0 and Fm=-Φ along φ(t,x)=Φ(x).
The associated equation is 0-(-Φ′)-Φ′=0. Identical endpoint densities
make φ⁰=Φ. These computations verify all conclusion fields and supply
a nonvacuous witness for the classical assumptions.

There is no existential constant whose dependence could be wrong. The
density and potential are fixed explicit functions. The target does not
itself assert the reconstructed MFP pair, but its expressly selected
associated-problem assertion is true and the forward linking theorem
supplies that pair (here u=0). This is not represented as coverage of
the omitted time-dependent example.

## Definitions, junk values and representatives

**Bodies: PASS in the theorem's stated setting.** `closedRect`, `openRect`
and `boundaryRect` represent the rectangle, its interior and its boundary.
The sign in L=sup_p(-vp-H), j=-φ_t, Fj=L_v and Fm=L-vL_v matches the
source; in particular the associated PDE has minus the spatial derivative
of Fm. `phi0` has exactly the two CDF weights (T-t)/T and t/T.
`HypothesisH` ties DpH to the actual derivative, and does not merely name
an unrelated function. All five Hamiltonian and all six data fields have
been inspected, not inferred from their names.

**Carrier/type: PASS.** The source has one spatial dimension and real
scalars. Total real functions are representatives whose values outside
the specified strip or rectangle are unused. The theorem does not claim
equality outside the domain. C¹/C² within the rectangle implements the
recorded interpretation of C¹/C² on its closure. For T>0 the rectangle
has unique derivatives even on its sides: its inward directions span ℝ².
Thus `fderivWithin` is not selecting an arbitrary boundary derivative.

**Representative independence: PASS.** Changing functions outside the
closed rectangle does not change their within-derivatives on it, the
interior derivative assertions, or the interval integrals used here.
Changing H outside x∈[0,1] cannot affect the Legendre transforms used.
For classical functions this is equality on the rectangle, not arbitrary
almost-everywhere substitution.

**Characterization: PASS.** Superlinearity makes p↦-vp-H(x,p) tend to
-∞; continuity supplies a finite attained supremum. H_pp>0 gives a
unique maximizer p with H_p(x,p)=-v, L_v=-p, and the local inverse
function theorem gives the required regularity in (x,v). Consequently
the formulas for Fj and Fm are the actual derivatives for m>0, rather
than an unrelated surrogate. This also appears in the inspected
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Lagrangian.lean` results `lagrangian_attainment_unique`,
`lagrangian_hasDerivAt`, `contDiffOn_lagrangian`, `contDiffOn_DvL`, and
in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Perspective.lean`. These are proved results, not theorem premises.

**Arbitrary choice / junk: PASS in scope.** There is no chosen default
solution or `Classical.choose` in the statement definitions. The real
supremum is bounded and nonempty in every use. DvL is differentiable;
positive H_pp cannot be a default zero derivative. The quotient H/abs(p)
at p=0 is harmless in a limit at infinity. T≠0, and every density used
as a denominator is positive. A continuous positive spatial derivative
on the compact rectangle is bounded away from zero. Derivative witnesses
in the PDEs explicitly require existence. Classical CDF and reconstruction
integrands are continuous on compact intervals, so their integrals do not
use Lean's nonintegrable-zero convention. No claim is made that these
total definitions have the paper's meaning at invalid input data.

## Mechanical warnings, readability and known traps

`mfg.py coherence` completed with `1587 notes, 0 problems`. It emitted
no warning for this statement and no argument-free Prop warning. Its only
aggregate notice was that 371 upstream declarations lack notes; that is
a documentation backlog, not an additional hypothesis here. Direct
inspection of the statement closure found no fixed proposition assumed
in place of a theorem. The challenge's definition block and the solution
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean` block are textually identical. The actual solution
target signature agrees with the challenge and the note's generated signature;
this audit did not rerun a build or the kernel/challenge checker.

The hypotheses translate directly into standard PDE language. There is
no scalar-dual identification, no vector-valued generalization, and no
claim that a bounded L¹ sequence alone has a weakly convergent subsequence.
No compact-support-on-a-restricted-measure shortcut is used. The classical
boundary assertions include the specified endpoints; positivity excludes
the degenerate m=0 regime that the source itself excludes. The time
horizon is positive, so neither equality on an empty set nor T=0 can
vacuously establish a result.

The note's old prose “Not proved here yet” is inconsistent with its current
generated proof status; this is stale proof-status prose, not a change to
the mathematical Statement being audited. It should be cleaned up in a
separate authorized edit. Only this requested comparison is written here.

Verdict: PASS

The stated target faithfully expresses the cited result (or the expressly
selected stationary subcase) under the recorded domain conventions. All
binders and bundle fields have a source, standing, typing or recorded
ruling justification; none is excess. No mathematical counterexample
or hidden weakening was found.

Form validation: `mfg.py audit-form` accepted this comparison, including
the verdict and binder table. No audit record, approval or git write was
performed. Only the six requested comparison files were changed by this audit.
