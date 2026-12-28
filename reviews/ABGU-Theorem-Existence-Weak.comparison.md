# Codex fidelity comparison — ABGU-Theorem-Existence-Weak

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Theorem 1.6, `Existence theorem`, lines 400–402, universally quantifies the positive horizon, Hamiltonian and boundary densities satisfying Assumptions 1–4. Assumption 3 (`assump:L-growth`, lines 959–965) existentially supplies c>0,l>1 with |DvL(x,v)|≤c|v|^(l−1)+c for all x∈[0,1],v∈ℝ. Assumption 4 (`assump:low_bnd_L`, lines 972–978) supplies a separate c>0,κ>1 with L(x,v)≥|v|^κ/c−c uniformly on the same strip. The conclusion is existence of φ∈BV(Ω), whose distributional Dxφ is a nonnegative Radon measure, whose temporal traces equal φ⁰ and whose lateral traces satisfy φ(t,0)≥0 and φ(t,1)≤1. For every η∈C¹(Ω̄) with ηx>0 and η=φ⁰ on the boundary, Definition 1.4 (`def:weak_solution`, lines 370–385) requires the full Minty inequality with the Lebesgue integral of −Fjηt+Fmηx+ηηx minus the Dtφ/Dxφ pairings and the boundary costs L(0,0)φ(t,0), (L(1,0)+1)(1−φ(t,1)). All measures and traces must be the derivatives and traces of that same φ, not free witnesses. φ may depend on all input data and growth constants; the theorem claims no uniqueness or uniform constant.

This source-first record was written before opening the note, its Lean declarations, or the challenge. Comparison and binder classification follow after that inspection.

## Binder and hypothesis table

Each structure field is expanded below; its parameter values are the theorem inputs or the fixed example data. Existential derivative values are listed separately from the equations that fix them. `ruled` rows cite the particular recorded decision.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| T : ℝ | standing | Positive horizon of Ω. |
| hT : 0 < T | standing | Nondegenerate time interval; excludes division by zero and empty domain. |
| H : ℝ → ℝ → ℝ | source | Hamiltonian, restricted to x∈[0,1]; exterior extension is only a carrier convention. |
| DpH : ℝ → ℝ → ℝ | typing | Separate name for the actual momentum derivative; hasDerivAt_p ties it to H. |
| m₀ : ℝ → ℝ | source | Initial density, restricted to [0,1]. |
| mT : ℝ → ℝ | source | Terminal density, restricted to [0,1]. |
| hH : HypothesisH H DpH | source | Assumption 1, expanded below. |
| hdata : HypothesisData m₀ mT | source | Assumption 2, expanded below. |
| HypothesisH.contDiffOn_H | source | H is jointly C¹ on [0,1]×ℝ. |
| HypothesisH.hasDerivAt_p | source | For each x∈[0,1] and p∈ℝ, DpH x p is the actual derivative of H x. |
| HypothesisH.hasDerivAt_p: x : ℝ | source | Universally quantified space coordinate. |
| HypothesisH.hasDerivAt_p: x∈[0,1] | source | Spatial restriction in Assumption 1. |
| HypothesisH.hasDerivAt_p: p : ℝ | source | Every momentum, with no boundedness restriction. |
| HypothesisH.contDiffOn_DpH | source | DpH is jointly C¹ on [0,1]×ℝ. |
| HypothesisH.superlinear | source | For each x∈[0,1], H(x,p)/abs(p)→+∞ along the cocompact filter. |
| HypothesisH.superlinear: x : ℝ | source | Universally quantified space coordinate. |
| HypothesisH.superlinear: x∈[0,1] | source | Spatial restriction in Assumption 1. |
| HypothesisH.DppH_pos | source | For each x∈[0,1], p∈ℝ, the derivative of DpH(x,·) is positive. |
| HypothesisH.DppH_pos: x : ℝ | source | Universally quantified space coordinate. |
| HypothesisH.DppH_pos: x∈[0,1] | source | Spatial restriction in Assumption 1. |
| HypothesisH.DppH_pos: p : ℝ | source | Every momentum, with no boundedness restriction. |
| HypothesisData.contDiffOn_initial | source | m₀∈C¹([0,1]). |
| HypothesisData.contDiffOn_terminal | source | mT∈C¹([0,1]). |
| HypothesisData.initial_pos | source | m₀(x)>0 for every x∈[0,1]. |
| HypothesisData.initial_pos: x : ℝ | source | Every spatial coordinate. |
| HypothesisData.initial_pos: x∈[0,1] | source | Includes both endpoints. |
| HypothesisData.terminal_pos | source | mT(x)>0 for every x∈[0,1]. |
| HypothesisData.terminal_pos: x : ℝ | source | Every spatial coordinate. |
| HypothesisData.terminal_pos: x∈[0,1] | source | Includes both endpoints. |
| HypothesisData.initial_mass | source | ∫₀¹m₀=1. |
| HypothesisData.terminal_mass | source | ∫₀¹mT=1. |
| hgrowth | source | Assumption 3 as a bundle; universally accepting any witnesses is equivalent to assuming their existence. |
| hgrowth.c : ℝ | source | Witness constant for upper derivative growth; independent of x and v. |
| hgrowth.l : ℝ | source | Witness exponent for upper derivative growth. |
| hgrowth.c_pos | source | c>0. |
| hgrowth.one_lt_l | source | l>1. |
| hgrowth.bound | source | Exact printed bound with real powers and this bundle’s own c. |
| hgrowth.bound: x : ℝ | source | Every spatial coordinate. |
| hgrowth.bound: x∈[0,1] | source | Uniform spatial range. |
| hgrowth.bound: v : ℝ | source | Every velocity. |
| hlower | source | Assumption 4 as a bundle; universally accepting any witnesses is equivalent to assuming their existence. |
| hlower.c : ℝ | source | Witness constant for superlinear lower bound; independent of x and v. |
| hlower.κ : ℝ | source | Witness exponent for superlinear lower bound. |
| hlower.c_pos | source | c>0. |
| hlower.one_lt_κ | source | κ>1. |
| hlower.bound | source | Exact printed bound with real powers and this bundle’s own c. |
| hlower.bound: x : ℝ | source | Every spatial coordinate. |
| hlower.bound: x∈[0,1] | source | Uniform spatial range. |
| hlower.bound: v : ℝ | source | Every velocity. |
| φ : SpaceTime → ℝ (existential) | source | The weak solution; no regularity silently assumed beyond the conclusion. |
| IsWeakSolution.μt : SignedMeasure SpaceTime | typing | Finite signed Radon derivative measure represented on ambient space. |
| IsWeakSolution.μx : SignedMeasure SpaceTime | typing | Finite signed Radon derivative measure represented on ambient space. |
| IsWeakSolution.φL : ℝ → ℝ | typing | A representative of the left trace. |
| IsWeakSolution.φR : ℝ → ℝ | typing | A representative of the right trace. |
| IsWeakSolution.IsBVRect | ruled | BV membership with derivative and trace witnesses, fixed by Green identities. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 7. |
| IsBVRect.integrable | source | φ∈L¹(Ω). |
| IsBVRect.carried_t | typing | Zero extension of the derivative measure from Ω. |
| IsBVRect.carried_t: A : Set SpaceTime | typing | Every measurable ambient set tested for support. |
| IsBVRect.carried_t: MeasurableSet A | typing | Measure evaluation. |
| IsBVRect.carried_t: Disjoint A Ω | typing | The set is outside the open domain. |
| IsBVRect.carried_x | typing | Zero extension of the derivative measure from Ω. |
| IsBVRect.carried_x: A : Set SpaceTime | typing | Every measurable ambient set tested for support. |
| IsBVRect.carried_x: MeasurableSet A | typing | Measure evaluation. |
| IsBVRect.carried_x: Disjoint A Ω | typing | The set is outside the open domain. |
| IsBVRect.integrable_initial | source | L¹ trace on the corresponding bounded side, as in the source trace theorem. |
| IsBVRect.integrable_terminal | source | L¹ trace on the corresponding bounded side, as in the source trace theorem. |
| IsBVRect.integrable_left | source | L¹ trace on the corresponding bounded side, as in the source trace theorem. |
| IsBVRect.integrable_right | source | L¹ trace on the corresponding bounded side, as in the source trace theorem. |
| IsBVRect.green_t | ruled | Gauss–Green identity with correct outward signs. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 7; source Theorem 3.5. |
| IsBVRect.green_t: ζ : SpaceTime → ℝ | source | Arbitrary smooth ambient test function in Theorem 3.5. |
| IsBVRect.green_t: ContDiff ℝ 1 ζ | source | Theorem 3.5 uses C¹ ambient tests. |
| IsBVRect.green_x | ruled | Gauss–Green identity with correct outward signs. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 7; source Theorem 3.5. |
| IsBVRect.green_x: ζ : SpaceTime → ℝ | source | Arbitrary smooth ambient test function in Theorem 3.5. |
| IsBVRect.green_x: ContDiff ℝ 1 ζ | source | Theorem 3.5 uses C¹ ambient tests. |
| IsBVRect temporal trace argument φ0(x)=phi0(T,m₀,mT,(0,x)) | source | Temporal equality fixed by passing the prescribed trace itself. |
| IsBVRect temporal trace argument φT(x)=phi0(T,m₀,mT,(T,x)) | source | Terminal equality fixed by passing the prescribed trace itself. |
| IsWeakSolution: ∀ measurable A, 0≤μx A | source | Nonnegative Dxφ as a measure. |
| IsWeakSolution positivity: A : Set SpaceTime | typing | Every measurable set. |
| IsWeakSolution positivity: MeasurableSet A | typing | The signed measure order is tested on measurable sets. |
| IsWeakSolution: φL≥0 almost everywhere | source | Relaxed left trace inequality. |
| IsWeakSolution left inequality: t∈(0,T), almost everywhere | source | Lebesgue almost every lateral time. |
| IsWeakSolution: φR≤1 almost everywhere | source | Relaxed right trace inequality. |
| IsWeakSolution right inequality: t∈(0,T), almost everywhere | source | Lebesgue almost every lateral time. |
| η : SpaceTime → ℝ (universal) | source | Every Minty test potential. |
| IsTestPotential T m₀ mT η | source | Exactly the test class of Definition 1.4, expanded below. |
| IsTestPotential.contDiffOn | ruled | η∈C¹(Ω̄), within-rectangle convention. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2. |
| IsTestPotential.partialX_pos | ruled | ηx>0 on Ω̄. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| IsTestPotential.partialX_pos: z : SpaceTime | source | Every evaluation point. |
| IsTestPotential.partialX_pos: z∈closedRect T | ruled | Positivity includes sides. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| IsTestPotential.boundary | source | η=φ⁰ on the whole boundary. |
| IsTestPotential.boundary: z : SpaceTime | source | Every boundary evaluation point. |
| IsTestPotential.boundary: z∈boundaryRect T | source | All four sides. |
| IsWeakSolution Minty inequality | source | Full volume, signed-measure and lateral-cost terms of Definition 1.4. |

### Bound coordinates in the formulas

For completeness, these rows also cover the dummy integral, derivative and lambda binders inside the project-defined formulas; they introduce no new premises.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| HypothesisH.hasDerivAt_p: bound q : ℝ | source | Dummy momentum coordinate of the derivative or limit; no extra hypothesis. |
| HypothesisH.superlinear: bound p : ℝ | source | Dummy momentum coordinate of the derivative or limit; no extra hypothesis. |
| HypothesisH.DppH_pos: bound q : ℝ | source | Dummy momentum coordinate of the derivative or limit; no extra hypothesis. |
| HypothesisData.initial_mass: bound x : ℝ | source | Integration coordinate on [0,1], not an additional parameter. |
| HypothesisData.terminal_mass: bound x : ℝ | source | Integration coordinate on [0,1], not an additional parameter. |
| phi0: bound y in each cumulative interval integral | source | Dummy spatial integration coordinate in the source formula; range is [0,x]. |
| lagrangian: supremum binder p : ℝ | source | All real momenta, as in Legendre trans. |
| DvL: derivative-function binder w : ℝ | source | Dummy velocity coordinate for differentiation. |
| IsBVRect.green_t: bound z : SpaceTime | source | Volume-integral coordinate on Ω. |
| IsBVRect.green_t: terminal integral coordinate | source | Dummy boundary coordinate, x∈[0,1] or t∈[0,T] respectively. |
| IsBVRect.green_t: initial integral coordinate | source | Dummy boundary coordinate, x∈[0,1] or t∈[0,T] respectively. |
| IsBVRect.green_x: bound z : SpaceTime | source | Volume-integral coordinate on Ω. |
| IsBVRect.green_x: right integral coordinate | source | Dummy boundary coordinate, x∈[0,1] or t∈[0,T] respectively. |
| IsBVRect.green_x: left integral coordinate | source | Dummy boundary coordinate, x∈[0,1] or t∈[0,T] respectively. |
| IsWeakSolution initial prescribed-trace lambda: x : ℝ | source | Evaluates φ⁰ at (0,x) or (T,x). |
| IsWeakSolution terminal prescribed-trace lambda: x : ℝ | source | Evaluates φ⁰ at (0,x) or (T,x). |
| Minty volume term: bound z : SpaceTime | source | Integral over Ω, with all coefficients evaluated at η. |
| Minty μt pairing: lambda z : SpaceTime | source | Integrand −FjAlong(T,H,η,z). |
| Minty μx Fm pairing: lambda z : SpaceTime | source | Integrand FmAlong(T,H,η,z). |
| Minty left boundary cost: bound t : ℝ | source | Integral of φL on [0,T]. |
| Minty right boundary cost: bound t : ℝ | source | Integral of 1−φR on [0,T]. |
| integralSigned positive-part integral: bound z : SpaceTime | typing | Jordan decomposition representation of the source signed pairing. |
| integralSigned negative-part integral: bound z : SpaceTime | typing | Jordan decomposition representation of the source signed pairing. |

## Comparison and verdict

Verdict: PASS

The source Theorem 1.6, Statement and challenge all assume precisely the four printed structural/data/growth assumptions and a positive horizon, and conclude existence of a weak solution with the full Definition 1.4. The production package has no declared proof of this headline existence target in the inspected files; the note correctly points to the challenge and labels it stated. This audit is of the statement, not certification of a completed existence proof.

The conclusion witness φ may depend on all data and on the supplied growth witnesses. No uniform constant is asserted. Taking growth bundles as arguments is logically equivalent to taking existence of constants: for each admissible choice the conclusion is the same proposition, and it does not require the produced φ to depend only on a restricted subset. The two constants c are independent, as in the source. The derivative measures and lateral trace witnesses in IsWeakSolution may depend on φ, but the Gauss–Green identities force them to be its derivatives and traces (up to the appropriate null sets). They cannot be chosen independently to make the inequality true. The test potential η is quantified after all these witnesses, so none of the witnesses may vary with η.

The weak conclusion preserves nonnegative Dxφ, both temporal equalities, both relaxed lateral inequalities, all three measure pairings, and both lateral cost terms. Signs match the source: the Dtφ integrand is −Fj, and the full bracket is subtracted from the volume integral. Jordan decomposition gives the genuine signed integral. A C¹ test on the compact closed rectangle has continuous derivatives; its strictly positive space derivative has a positive minimum. Under HypothesisH the Lagrangian coefficients are continuous and bounded there. Signed measures are finite and carried by Ω, so these pairings are integrable. The traces are expressly L¹; the boundary cost integrals are therefore genuine too.

Characterization check for the BV bundle: compactly supported smooth interior tests are permitted global C¹ tests, forcing μt,μx to be the distributional derivatives. With those fixed, the full Green identities determine each side trace; tests supported near one side separate the sides, and corners have zero side measure. Changing φ on a Lebesgue null set changes none of these assertions. Positivity on every measurable set is precisely nonnegativity of Dxφ. No trace is replaced by a point value of an arbitrary representative.

Vacuity check: H=p²/2, DpH=p and m₀=mT=1 meet Assumptions 1–4 for every T>0, with upper-growth c=1,l=2 and lower-growth c=2,κ=2. The admissible test class is nonempty because φ⁰=x is a test; this is a test-class witness, not a claim that x solves the Minty inequality. A proof route uses the source’s q-Laplacian regularizations, uniform BV bounds, BV compactness yielding strong L¹ convergence and weak-* convergence of derivative measures, trace estimates, and Minty passage. Mere boundedness in L¹ would not justify such a compactness step; the stated BV conclusion and source argument use the stronger bounds. No reflexivity of L¹ or false identification of (L∞)* with L¹ is asserted.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
