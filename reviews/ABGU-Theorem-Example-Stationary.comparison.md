# Codex fidelity comparison — ABGU-Theorem-Example-Stationary

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Example 2.5, `ex:smooth_construction`, lines 677–809, fixes the stationary choice Φ(x)=(8−3x)x/5, m(x)=(8−6x)/5, u=0, and H(x,p)=p²/2+Φ(x). The construction uses final time 1 initially, but the displayed stationary solution is independent of time and remains a solution for every positive horizon T. Its initial and terminal densities both equal m. The assertions are the Hamilton–Jacobi and transport equations, positivity, prescribed equal endpoint densities, and zero lateral flux; no parameters or auxiliary constants are existentially chosen.

This source-first record was written before opening the note, its Lean declarations, or the challenge. Comparison and binder classification follow after that inspection.

## Binder and hypothesis table

Each structure field is expanded below; its parameter values are the theorem inputs or the fixed example data. Existential derivative values are listed separately from the equations that fix them. `ruled` rows cite the particular recorded decision.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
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
| Top-level binders and premises: none | source | Closed explicit example; the three conjuncts are conclusions, not assumed facts. |
| Fixed T=1, H=exampleH, DpH(x,p)=p, m₀=mT=exampleDensity | ruled | Explicit stationary instance in Example 2.5, accepted as a target. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 5. |
| Fixed φ(t,x)=(8−3x)x/5 | source | The displayed stationary potential in the source. |
| conclusion.IsClassicalPotential.contDiffOn | ruled | φ∈C²(Ω̄), interpreted by within-rectangle ContDiffOn. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2. |
| conclusion.IsClassicalPotential.partialX_pos | ruled | φx>0 on the closed rectangle. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| conclusion.IsClassicalPotential.partialX_pos: z : SpaceTime | source | Universal evaluation point. |
| conclusion.IsClassicalPotential.partialX_pos: z∈closedRect T | ruled | Includes the sides. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| conclusion.IsClassicalPotential.equation | source | The associated PDE, with actual derivatives. |
| conclusion.IsClassicalPotential.equation: z : SpaceTime | source | Every PDE point. |
| conclusion.IsClassicalPotential.equation: z∈openRect T | source | Equation is imposed only in Ω. |
| conclusion.IsClassicalPotential.equation: a : ℝ | typing | Existential value of ∂tFj; tied by HasDerivAt. |
| conclusion.IsClassicalPotential.equation: b : ℝ | typing | Existential value of ∂xFm; tied by HasDerivAt. |
| conclusion.IsClassicalPotential.equation: HasDerivAt FjAlong a | source | Existence and value of the first displayed derivative. |
| conclusion.IsClassicalPotential.equation: HasDerivAt FmAlong b | source | Existence and value of the second displayed derivative. |
| conclusion.IsClassicalPotential.equation: a−b−φx=0 | source | Exact sign and density term of Problem 2. |
| conclusion.IsClassicalPotential.boundary | source | φ equals φ⁰ on the boundary. |
| conclusion.IsClassicalPotential.boundary: z : SpaceTime | source | Every boundary evaluation point. |
| conclusion.IsClassicalPotential.boundary: z∈boundaryRect T | source | All four sides, including corners. |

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
| Fixed DpH lambda: x : ℝ | source | Ignored spatial argument of DpH(x,p)=p. |
| Fixed DpH lambda: p : ℝ | source | Momentum argument of DpH(x,p)=p. |
| Fixed potential lambda: z : SpaceTime | source | φ(z)=(8−3z.2)z.2/5. |
| conclusion.IsClassicalPotential.equation: bound s : ℝ | source | Time coordinate of the function differentiated in HasDerivAt. |
| conclusion.IsClassicalPotential.equation: bound y : ℝ | source | Spatial coordinate of the function differentiated in HasDerivAt. |

## Comparison and verdict

Verdict: PASS

The displayed stationary instance is faithful. The Statement states three concrete conclusions and does not assume a no-argument proposition containing the result. The source example explicitly displays Φ, m, u=0 and this autonomous H; the note plainly labels its restriction to T=1. Its Fidelity text calls it an explicit instance rather than the whole construction, and the owner accepted that target in DESIGN.md question 5. No claim of covering the time-dependent construction is made.

Proof sketch independently checking the instance: write W(x)=(8−3x)x/5. Then DpH=p and DppH=1; H/abs(p)→∞. The density W′=(8−6x)/5 is at least 2/5 on [0,1] and integrates to W(1)−W(0)=1. Completing the square gives L(x,v)=v²/2−W(x), DvL=v. Along φ=W, φt=0, φx=W′>0, Fj=0, Fm=−W. The PDE is 0−(−W′)−W′=0. Since m₀=mT=W′, φ⁰=W on every side. This also verifies all five Hamiltonian and six boundary-data fields.

The production theorem in `Example.lean` (line 298) and the independent challenge have the identical signature. No existential parameters or hidden constants occur. Equation witnesses may depend on z and are necessarily a=0, b=−W′(x). Positivity keeps division away from zero; all relevant functions are polynomial, the Legendre supremum is attained, and all integrals are ordinary integrals. This is a substantive non-vacuity witness, not a replacement for any paper existence theorem.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
