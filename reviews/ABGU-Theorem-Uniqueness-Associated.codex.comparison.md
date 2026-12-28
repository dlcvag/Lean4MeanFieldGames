# Fidelity comparison: ABGU-Theorem-Uniqueness-Associated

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

Theorem 1.2, lines 358–360, assumes only Assumptions 1–2 and the
standing setting. For every pair of classical associated solutions
φ₁,φ₂ with strictly positive spatial derivatives, φ₁=φ₂ on the domain
(and hence its closure). This is at-most-one, not an existence claim;
there is no assumed monotonicity conclusion or equality of derivatives.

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

The target is in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/UniquenessAssociated.lean:300`; its independent challenge is
`examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean:250`.

## Binder and hypothesis table

Every row for a structure field includes its internal quantifiers and domain
conditions. Structure parameters are the corresponding theorem data or the
explicit output functions identified below; there are no additional implicit
project bundles or typeclass assumptions. Existential derivative witnesses
are local to their point, not constants uniform over the rectangle.

| Binder or hypothesis | Classification | Source correspondence / scope |
|---|---|---|
| `T : ℝ, universally quantified final time` | standing | Problem 1 fixes a time horizon. |
| `hT : 0 < T` | standing | Nondegenerate time interval; rules out an empty rectangle and division by zero. |
| `H : ℝ → ℝ → ℝ` | source | Arbitrary autonomous Hamiltonian; only x∈[0,1] is used. |
| `DpH : ℝ → ℝ → ℝ` | typing | Explicit name for H_p; hasDerivAt_p below determines it on the strip. |
| `m₀ : ℝ → ℝ` | source | Initial probability density. |
| `mT : ℝ → ℝ` | source | Terminal probability density. |
| `hH : HypothesisH H DpH` | source | Assumption 1, expanded below; no hidden theorem. |
| `hdata : HypothesisData m₀ mT` | source | Assumption 2, expanded below. |
| `hH.contDiffOn_H` | source | Joint C¹ regularity of H on [0,1]×ℝ. |
| `hH.hasDerivAt_p` | source | For every x∈[0,1] and every p∈ℝ, H_p(x,p)=DpH(x,p), with derivative existence. |
| `hH.contDiffOn_DpH` | source | Joint C¹ regularity of H_p on the same strip. |
| `hH.superlinear` | source | For each x∈[0,1], H(x,p)/abs(p) tends to +∞ along the cocompact filter in p. |
| `hH.DppH_pos` | source | For every x∈[0,1], p∈ℝ, the momentum derivative of DpH is positive. |
| `hdata.contDiffOn_initial` | source | m₀∈C¹([0,1]). |
| `hdata.contDiffOn_terminal` | source | mT∈C¹([0,1]). |
| `hdata.initial_pos` | source | For every x∈[0,1], m₀(x)>0. |
| `hdata.terminal_pos` | source | For every x∈[0,1], mT(x)>0. |
| `hdata.initial_mass` | source | Integral of m₀ over [0,1] is one. |
| `hdata.terminal_mass` | source | Integral of mT over [0,1] is one. |
| `φ₁ : SpaceTime → ℝ` | source | First arbitrary classical potential. |
| `φ₂ : SpaceTime → ℝ` | source | Second arbitrary classical potential for the same data. |
| `h₁ : IsClassicalPotential T H m₀ mT φ₁` | source | First solution assumption. |
| `h₂ : IsClassicalPotential T H m₀ mT φ₂` | source | Second solution assumption. |
| `h₁.contDiffOn` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | φ∈C² on the closed rectangle, using derivatives within it. |
| `h₁.partialX_pos` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 1) | For every z∈closedRect T, φ_x(z)>0; the closed-set reading of the source. |
| `h₁.equation` | source | For every z∈openRect T, ∃a∈ℝ, ∃b∈ℝ: a=∂t FjAlong, b=∂x FmAlong, and a-b-φ_x=0; both equalities use HasDerivAt. |
| `h₁.boundary` | source | For every z∈boundaryRect T, φ(z)=φ⁰(z), including the corners. |
| `h₂.contDiffOn` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | φ∈C² on the closed rectangle, using derivatives within it. |
| `h₂.partialX_pos` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 1) | For every z∈closedRect T, φ_x(z)>0; the closed-set reading of the source. |
| `h₂.equation` | source | For every z∈openRect T, ∃a∈ℝ, ∃b∈ℝ: a=∂t FjAlong, b=∂x FmAlong, and a-b-φ_x=0; both equalities use HasDerivAt. |
| `h₂.boundary` | source | For every z∈boundaryRect T, φ(z)=φ⁰(z), including the corners. |
| `Conclusion EqOn φ₁ φ₂ (closedRect T): ∀ z∈closedRect T, φ₁(z)=φ₂(z)` | source | At most one, with domain-restricted rather than global equality. |

## Source → note → Lean

The source's “at most one” becomes equality of any two given solutions
for the same H, T and endpoint densities. Both the note and Lean retain
the positivity regime. No existence assumption beyond the two solutions,
no equality of their gradients, and no monotonicity conclusion is hidden
in their solution bundles. Equality is on the closed rectangle; continuity
extends equality in Ω to its closure. Arbitrary values outside that
rectangle are correctly excluded from the conclusion.

## Independent check, strength and dependencies

Subtract the two associated equations and test against w=φ₂-φ₁, which
vanishes on the boundary. Integration by parts gives the integral of the
perspective monotonicity pairing equal to zero: the additional ranking
term integrates as ∫w w_x and vanishes. Set mᵢ=(φᵢ)_x>0 and
vᵢ=-(φᵢ)_t/mᵢ. The pairing is
m₁[L(v₁)-L(v₂)-L_v(v₂)(v₁-v₂)]
+m₂[L(v₂)-L(v₁)-L_v(v₁)(v₂-v₁)].
Strict convexity makes it nonnegative and zero precisely if v₁=v₂.
Continuity upgrades zero integral to pointwise zero. Equal velocities
give identical Fj and Fm; subtracting the PDEs then gives m₁=m₂,
and hence equal time derivatives too. A zero gradient on the connected
rectangle gives a constant difference, removed by boundary equality.

This proves equality of the potentials themselves, not merely velocities.
There is no conclusion constant or witness with a dependence restriction.
The stationary example makes the solution class nonempty, and hence
rules out a vacuous uniqueness argument based on contradictory premises.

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
