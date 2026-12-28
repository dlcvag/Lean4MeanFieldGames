# Fidelity comparison: ABGU-Theorem-Existence-Weak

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

Theorem 1.6, lines 400–402, assumes Assumptions 1–4. Assumption 3
(lines 959–965) supplies c>0 and ℓ>1, uniformly for x∈[0,1], v∈ℝ,
with |L_v|≤c|v|^(ℓ-1)+c. Assumption 4 (972–978) supplies possibly
different c>0 and κ>1 with L≥|v|^κ/c-c. There exists φ∈BV(Ω)
with nonnegative distributional D_xφ, endpoint-time traces equal to
φ⁰, lateral traces φ(t,0)≥0 and φ(t,1)≤1, satisfying the full Minty
inequality of Definition 1.4 (370–384) for EVERY C¹ test η on the
closure with η_x>0 and η=φ⁰ on the boundary. Its terms are
∫[-F_j η_t+F_m η_x+ηη_x] minus
[∫-F_j dD_tφ+∫F_m dD_xφ+∫η dD_xφ
+L(0,0)∫φ(t,0)+(L(1,0)+1)∫(1-φ(t,1))], and must be ≥0.
The witness may depend on all the input data and growth assumptions;
there is no prescribed q, approximation sequence, or assumed solution.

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

The target is in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Existence/Main.lean:510`; the independent
challenge is `examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean:301`.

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
| `hgrowth : HypothesisLGrowth H` | source | Assumption 3; independent of the constant in Assumption 4. |
| `hgrowth.c : ℝ` | source | A supplied upper-growth constant. |
| `hgrowth.l : ℝ` | source | A supplied finite real upper-growth exponent ℓ. |
| `hgrowth.c_pos : 0 < hgrowth.c` | source | Strictly positive constant. |
| `hgrowth.one_lt_l : 1 < hgrowth.l` | source | Superlinear exponent; no endpoint ℓ=1 claimed by the source. |
| `hgrowth.bound` | source | For every x∈[0,1] and v∈ℝ, abs(L_v(x,v))≤c abs(v)^(ℓ-1)+c. |
| `hlower : HypothesisLLowerBound H` | source | Assumption 4, with its own witnesses. |
| `hlower.c : ℝ` | source | A separate lower-growth constant. |
| `hlower.κ : ℝ` | source | A supplied finite real coercivity exponent. |
| `hlower.c_pos : 0 < hlower.c` | source | Positive divisor in the lower bound. |
| `hlower.one_lt_κ : 1 < hlower.κ` | source | Strictly superlinear lower growth. |
| `hlower.bound` | source | For every x∈[0,1] and v∈ℝ, abs(v)^κ/c-c≤L(x,v). |
| `∃ φ : SpaceTime → ℝ` | source | One weak solution for all admissible tests. |
| `∃ μt : SignedMeasure SpaceTime` | source | Finite signed derivative measure D_tφ, extended by zero off Ω. |
| `∃ μx : SignedMeasure SpaceTime` | source | Finite signed derivative measure D_xφ, extended by zero off Ω. |
| `∃ φL : ℝ → ℝ` | source | A representative of the left trace. |
| `∃ φR : ℝ → ℝ` | source | A representative of the right trace. |
| `IsBVRect T φ μt μx (φ⁰(0,·)) (φ⁰(T,·)) φL φR` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 7) | Encoding of BV and all four traces by Gauss–Green; fields expanded below. |
| `IsBVRect.integrable` | source | φ∈L¹(Ω), part of Definition 3.4. |
| `IsBVRect.carried_t` | typing | For every measurable A disjoint from Ω, μt(A)=0: expresses extension by zero of the source measure on Ω. |
| `IsBVRect.carried_x` | typing | For every measurable A disjoint from Ω, μx(A)=0; forbids boundary atoms masquerading as interior derivatives. |
| `IsBVRect.integrable_initial` | source | φ⁰(0,·) is L¹ on (0,1), as required of the temporal trace. |
| `IsBVRect.integrable_terminal` | source | φ⁰(T,·) is L¹ on (0,1). |
| `IsBVRect.integrable_left` | source | φL is L¹ on (0,T). |
| `IsBVRect.integrable_right` | source | φR is L¹ on (0,T). |
| `IsBVRect.green_t` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 7) | For every ζ:ℝ²→ℝ with ContDiff ℝ 1 ζ, ∫Ωφ ζ_t=-∫ζ dμt+∫φ⁰(T,x)ζ(T,x)-∫φ⁰(0,x)ζ(0,x). |
| `IsBVRect.green_x` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 7) | For every ζ:ℝ²→ℝ with ContDiff ℝ 1 ζ, ∫Ωφ ζ_x=-∫ζ dμx+∫φR(t)ζ(t,1)-∫φL(t)ζ(t,0). |
| `∀ A : Set SpaceTime, MeasurableSet A → 0≤μx(A)` | source | Nonnegative distributional spatial derivative as a measure. |
| `∀ᵐ t with volume restricted to (0,T), 0≤φL(t)` | source | Left trace inequality in Definition 1.4. |
| `∀ᵐ t with volume restricted to (0,T), φR(t)≤1` | source | Right trace inequality, deliberately not equality. |
| `∀ η : SpaceTime → ℝ` | source | Every admissible test, after choosing the same solution and derivative measures. |
| `IsTestPotential T m₀ mT η → Minty inequality` | source | Universal implication, not an assumed solution to the test equation. |
| `IsTestPotential.contDiffOn` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 2) | η∈C¹ on the closed rectangle, with derivatives within it. |
| `IsTestPotential.partialX_pos` | ruled (docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions of 19 November 2026, question 1) | For every z∈closedRect T, η_x(z)>0; also supported by the source at lines 1047–1050. |
| `IsTestPotential.boundary` | source | For every z∈boundaryRect T, η(z)=φ⁰(z). |
| `Minty inequality for every such η` | source | Full volume, signed-derivative and lateral-trace terms, with signs checked below. |

## Source → note → Lean

The note states the existence conclusion of Theorem 1.6 under precisely
Assumptions 1–4. Its linked weak-solution definition has all of Definition
1.4: BV, nonnegative D_xφ, equal temporal traces, one-sided lateral traces
and the universally quantified Minty inequality. The Lean existential is
outside the test quantifier, and the derivative measures and lateral
traces are also chosen once for all tests. It is not an existence claim
for a regularized problem, for selected tests, or for an assumed limit.

Term by term, Lean's volume integral is
∫Ω[-FjAlong·η_t+FmAlong·η_x+η·η_x]. It subtracts
integralSigned μt (-FjAlong), integralSigned μx FmAlong,
integralSigned μx η, L(0,0)∫φL and (L(1,0)+1)∫(1-φR).
These are exactly the five terms in the source's bracket. In particular
the spatial derivative sign, the outer subtraction, and the +1 at the
right boundary are present. The inequality is ≥0, not ≤0. Temporal trace
equalities are imposed by using the prescribed CDFs as the BV witnesses;
this is equality as traces, not pointwise equality of an arbitrary BV
representative on its boundary. Lateral equalities have not been imposed.

The two growth bundles have independent constants, as the source's
separate existential assumptions require. Neither an approximation
sequence nor q is a hypothesis. The proof locally chooses q≥ℓ+1;
this must not, and does not, restrict the theorem's input data. The
real-power exponents are applied to absolute values, including v=0,
and the lower-bound divisor is strictly positive. The source does not
assert an ℓ=1 or κ=1 endpoint; those exclusions are substantive, not
omitted valid endpoints of this theorem.

## BV definition: separate checks

**Body: PASS.** The signs of both Gauss–Green formulas agree with the
outward normals: upper-time/right faces positive, lower-time/left faces
negative. They match the source's Definition 3.4 and Theorem 3.5 at
`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:901` and
`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex:910`.
Testing with smooth functions compactly supported strictly inside Ω
removes every boundary term and identifies μt and μx as the distributional
derivatives. Conversely, a BV function on this Lipschitz rectangle has
L¹ traces satisfying these formulas, by the stated Gauss–Green theorem.

**Carrier/type: PASS.** Two finite signed Borel measures on ℝ² carried by
Ω represent the two components of the finite vector derivative measure
on Ω. Finite Borel measures on Euclidean space are Radon; extending by
zero loses no source datum. Componentwise finiteness is equivalent to
finiteness of vector total variation in dimension two. The four scalar
L¹ side functions represent the trace with respect to arclength; corners
are null sets. There is no demand for a pointwise trace at corners.

**Representative independence: PASS.** Changing φ on a Lebesgue null set
in Ω preserves every Gauss–Green integral. The identified distributional
measures remain the same. Changes to traces on side-null sets preserve
all identities and inequalities. Values of φ outside Ω are irrelevant.
Crucially, the Minty integrands paired with the possibly singular μt,μx
are continuous test functions, not arbitrarily chosen a.e. versions.
Their values on singular sets are therefore fixed by their continuous
representatives and have the correct source meaning.

**Characterization: PASS, not merely consistency.** Interior smooth
tests determine the two measures uniquely. Requiring vanishing on EVERY
measurable set disjoint from Ω excludes cancellation between positive
and negative boundary mass and forces both Jordan parts off the boundary.
Once the derivative measures are fixed, subtracting two Gauss–Green
formulas gives boundary distributions equal to zero. Choose a smooth
test supported near the interior of a single side, with arbitrary smooth
compactly supported trace along that side. This separates the sides and
determines each L¹ trace almost everywhere. Thus arbitrary fake temporal
or lateral traces cannot satisfy the definition. No assertion that
HasCompactSupport relative to a restricted measure means support inside
Ω is needed: the separating interior tests really have support in Ω.

**Arbitrary choice: PASS.** Witnesses are existential representations
of unique derivative measures and a.e.-unique traces. There is no
Classical.choose or default trace in these definitions. A real choice
of representative does not alter the solution property. T>0 is essential
to separate the two time faces and is present.

## Integrability and vacuity checks

For an admissible η, the unique within-derivative on the rectangle is
continuous; η_x is continuous and positive on a compact set, hence has
a strictly positive minimum. The velocity -η_t/η_x is bounded and
continuous. Assumption 1 makes L and L_v jointly continuous, so FjAlong,
FmAlong and all volume-integrand factors are continuous and bounded on
the rectangle. Its volume is finite. The same continuous factors are
integrable against each finite Jordan part, since each part is carried
by Ω. Every signed integral is consequently the genuine difference of
two finite integrals, not zero through failed integrability. The inspected
solution has corresponding lemmas in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Existence/Main.lean:79` and the
explicit integrability arguments at lines 394–422 and 485–487.

The Gauss–Green volume terms multiply φ∈L¹ by bounded derivatives of a
globally C¹ ζ, and its boundary terms multiply L¹ traces by bounded ζ.
The correction terms use L¹ φL and 1-φR on a finite interval. Switching
from open side intervals to interval integrals changes only endpoints,
which are Lebesgue null sets. The weak-solution docstring's phrase
“every integrand is continuous” is too broad if it includes these trace
products: their integrability follows from the explicitly imposed L¹
conditions, not continuity of traces. This does not weaken the definition.

The linked weak-solution note explicitly discusses the total-integral
fallback for invalid Hamiltonians. Its W(x)=1/x example does not satisfy
Assumption 1 and is not a counterexample to this theorem. Here the
Hamiltonian assumptions exclude that failure. The source's distinction
between relaxed lateral traces and exact temporal traces is preserved.

The hypothesis bundles are simultaneously inhabited by the stationary
quadratic example: 0≤Φ≤1, L=v²/2-Φ, L_v=v. Assumption 3 works with
c=1, ℓ=2; Assumption 4 with c=2, κ=2. The test class is nonempty for
EVERY admissible data set: η=φ⁰ is C², has η_x equal to a convex
combination of m₀,mT and hence positive, and has its own boundary values.
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/ReferencePotential.lean:329` states this witness explicitly.

The solution property is not automatic for φ=φ⁰. For example take
T=1, H=p²/2, m₀=mT=1 and φ⁰=x. Choose a nonzero nonnegative smooth
bump f compactly supported in Ω and η=x+εf. For small ε>0, η is an
admissible test. For the candidate φ=x, μt=0, μx=Lebesgue measure on Ω,
and lateral traces 0,1. Writing n=1+εf_x, its Minty left side reduces to
∫Ω ε² f_t²(n+1)/(2n²) - ε∫Ω f.
The first term is O(ε²) and the second strictly negative of order ε,
so the inequality fails. This is a concrete check against the tempting
but false default-reference-potential shortcut, not a counterexample
to the actual existential theorem.

## Witness dependence and proof-shape check

The output φ may depend on T,H,m₀,mT and on the supplied upper/lower
growth witnesses. The source promises no canonical choice or quantitative
constant independent of these data. DpH is fixed by H on the strip.
Once φ is chosen, its measures and traces are fixed as just explained,
independently of η. No prescribed epsilon or q appears in the output.

The source's last proof (lines 1474–1499) obtains ψ from regularized
solutions and sets φ=ψ+φ⁰. Its BV compactness uses bounded total
variation together with L¹ control, yielding strong L¹ convergence and
weak-* convergence of derivative measures; it is not the false claim
that L¹ boundedness alone gives weak compactness. The temporal traces
need the separate time estimate, and the lateral inequalities and boundary
corrections survive the limit. Substitution of η-φ⁰ into the Minty limit
cancels the reference derivative terms and leaves exactly the tested
inequality. The inspected final Lean proof follows this shape and returns
all witnesses, not an assumed weak solution. The source's problematic
secondary citation for its abstract existence theorem, already noted in
`paper_registry/misprints/AlmadehBakaryanGomesUcer2026.md` row 6, does
not add a premise to this target. This audit checks fidelity of Theorem
1.6 and does not certify that secondary book citation.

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
No compact-support-on-a-restricted-measure shortcut is used. The test-function boundary assertions include the specified endpoints.
Positivity excludes the degenerate test-density denominator, but does NOT
require the weak solution's D_xφ to be a strictly positive function: it
may be a nonnegative measure with singular parts. The time
horizon is positive, so neither equality on an empty set nor T=0 can
vacuously establish a result.

The note's old prose “Not proved here yet” is inconsistent with its current
generated proof status; this is stale proof-status prose, not a change to
the mathematical Statement being audited. It should be cleaned up in a
separate authorized edit. Only this requested comparison is written here.

Verdict: PASS

The theorem retains all four source assumptions and asserts the full weak
solution of Definition 1.4. The bundle fields have been expanded, the
Gauss–Green representation characterizes the intended BV measures and
traces, all relevant integrals are honest under the hypotheses, and the
quantifier order fixes the same solution for every test. No excess premise,
hidden weak target or mathematical counterexample was found.

Form validation: `mfg.py audit-form` accepted this comparison, including
the verdict and binder table. No audit record, approval or git write was
performed. Only the six requested comparison files were changed by this audit.
