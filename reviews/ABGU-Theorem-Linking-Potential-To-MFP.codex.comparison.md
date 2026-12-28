# Fidelity comparison: ABGU-Theorem-Linking-Potential-To-MFP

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

Lemma 2.4(1), lines 494–507, universally takes φ∈C²(closure Ω),
a classical associated solution with φ_x>0, under Assumptions 1–2.
The SPECIFIC pair m=φ_x,
u(t,x)=-∫₀ˣF_j(y,-φ_t,φ_x)dy-∫₀ᵗF_m(0,-φ_t,φ_x)ds
is a classical MFP solution. There is no hypothesis that the reconstructed
pair already solves an equation, and no free witness or integration
constant in this direction. All output functions depend on the given φ,H.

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

The target is in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/LinkingForward.lean:397`; its independent challenge is
`examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean:271`.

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
| `φ : SpaceTime → ℝ` | source | Arbitrary potential as in Lemma 2.4(i). |
| `hφ : IsClassicalPotential T H m₀ mT φ` | source | Given associated solution with positive spatial derivative. |
| `hφ.contDiffOn` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | φ∈C² on the closed rectangle, using derivatives within it. |
| `hφ.partialX_pos` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 1) | For every z∈closedRect T, φ_x(z)>0; the closed-set reading of the source. |
| `hφ.equation` | source | For every z∈openRect T, ∃a∈ℝ, ∃b∈ℝ: a=∂t FjAlong, b=∂x FmAlong, and a-b-φ_x=0; both equalities use HasDerivAt. |
| `hφ.boundary` | source | For every z∈boundaryRect T, φ(z)=φ⁰(z), including the corners. |
| `Conclusion IsClassicalMFP for u=reconstructU T H φ and m=partialX T φ` | source | The specific reconstructed pair, not an existentially arbitrary pair. |
| `conclusion.IsClassicalMFP.contDiffOn_u` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | u∈C² on the closed rectangle. |
| `conclusion.IsClassicalMFP.contDiffOn_m` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | m∈C¹ on the closed rectangle. |
| `conclusion.IsClassicalMFP.nonneg` | source | For every z∈closedRect T, m(z)≥0; follows on the closure from continuity if stated inside. |
| `conclusion.IsClassicalMFP.hamilton_jacobi` | source | For every z∈openRect T, -u_t+H(x,u_x)=∫₀ˣm(t,y)dy. |
| `conclusion.IsClassicalMFP.transport` | source | For every z∈openRect T, ∃b∈ℝ, HasDerivAt of the spatial flux with value b and m_t-b=0. |
| `conclusion.IsClassicalMFP.initial` | source | For every x∈[0,1], m(0,x)=m₀(x). |
| `conclusion.IsClassicalMFP.terminal` | source | For every x∈[0,1], m(T,x)=mT(x). |
| `conclusion.IsClassicalMFP.zero_flux` | source | For every t∈(0,T), both m(t,0)DpH(0,u_x)=0 and m(t,1)DpH(1,u_x)=0. |

## Source → note → Lean

The note states Lemma 2.4(i), including the exact reconstruction and
positive density. The Lean target has the same universal data and no
additional premise. Unfolding its conclusion gives C² regularity of u,
C¹ regularity of m, both PDEs, both planning conditions and both zero-flux
conditions. Thus it does not merely prove a derivative identity or the
transport equation in place of the source's solution claim.

## Independent check and witness dependence

Set g=FjAlong and k=FmAlong. Both are C¹ on the closure. Differentiation
of u=-∫₀ˣg(t,y)dy-∫₀ᵗk(s,0)ds gives u_x=-g. The associated
PDE is g_t=k_x+φ_x, so u_t=-k-∫₀ˣφ_x. Legendre duality yields
H(x,u_x)=-k and φ_x H_p(x,u_x)=φ_t, hence both MFP equations;
the transport equation is equality of mixed derivatives of φ.
The displayed first derivatives of u are C¹, giving the required C²
regularity, with no assumption of a third derivative of φ. Differentiating
φ=φ⁰ along time faces gives the two densities, and along spatial faces
gives φ_t=0 because φ⁰ is 0 or 1 there. This gives zero flux.

The output is the specified function of H and φ, with no arbitrary
constant or hidden dependence on a point. It is normalized at (0,0) by
the two zero-length integrals. The stationary example with positive
density verifies that the premises can all hold together. The global
function extensions do not alter reconstruction at points in the rectangle.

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
