# Codex fidelity comparison — ABGU-Theorem-Uniqueness-Associated

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Theorem 1.2, `uniq. assoc. prob.`, lines 358–360, assumes Assumptions 1–2. For every pair of classical potentials φ₁,φ₂ solving the same Problem 2 with φ₁x,φ₂x>0, they coincide on Ω̄. Problem 2 has the full PDE ∂tFj(x,−φt,φx)−∂xFm(x,−φt,φx)−φx=0 and common boundary value φ⁰. There are no existential constants or solution-dependent extra hypotheses.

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
| φ₁ : SpaceTime → ℝ | source | First potential. |
| φ₂ : SpaceTime → ℝ | source | Second potential. |
| h₁ : IsClassicalPotential … φ₁ | source | First classical solution. |
| h₂ : IsClassicalPotential … φ₂ | source | Second classical solution. |
| h₁.contDiffOn | ruled | φ∈C²(Ω̄), interpreted by within-rectangle ContDiffOn. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2. |
| h₁.partialX_pos | ruled | φx>0 on the closed rectangle. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| h₁.partialX_pos: z : SpaceTime | source | Universal evaluation point. |
| h₁.partialX_pos: z∈closedRect T | ruled | Includes the sides. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| h₁.equation | source | The associated PDE, with actual derivatives. |
| h₁.equation: z : SpaceTime | source | Every PDE point. |
| h₁.equation: z∈openRect T | source | Equation is imposed only in Ω. |
| h₁.equation: a : ℝ | typing | Existential value of ∂tFj; tied by HasDerivAt. |
| h₁.equation: b : ℝ | typing | Existential value of ∂xFm; tied by HasDerivAt. |
| h₁.equation: HasDerivAt FjAlong a | source | Existence and value of the first displayed derivative. |
| h₁.equation: HasDerivAt FmAlong b | source | Existence and value of the second displayed derivative. |
| h₁.equation: a−b−φx=0 | source | Exact sign and density term of Problem 2. |
| h₁.boundary | source | φ equals φ⁰ on the boundary. |
| h₁.boundary: z : SpaceTime | source | Every boundary evaluation point. |
| h₁.boundary: z∈boundaryRect T | source | All four sides, including corners. |
| h₂.contDiffOn | ruled | φ∈C²(Ω̄), interpreted by within-rectangle ContDiffOn. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2. |
| h₂.partialX_pos | ruled | φx>0 on the closed rectangle. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| h₂.partialX_pos: z : SpaceTime | source | Universal evaluation point. |
| h₂.partialX_pos: z∈closedRect T | ruled | Includes the sides. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| h₂.equation | source | The associated PDE, with actual derivatives. |
| h₂.equation: z : SpaceTime | source | Every PDE point. |
| h₂.equation: z∈openRect T | source | Equation is imposed only in Ω. |
| h₂.equation: a : ℝ | typing | Existential value of ∂tFj; tied by HasDerivAt. |
| h₂.equation: b : ℝ | typing | Existential value of ∂xFm; tied by HasDerivAt. |
| h₂.equation: HasDerivAt FjAlong a | source | Existence and value of the first displayed derivative. |
| h₂.equation: HasDerivAt FmAlong b | source | Existence and value of the second displayed derivative. |
| h₂.equation: a−b−φx=0 | source | Exact sign and density term of Problem 2. |
| h₂.boundary | source | φ equals φ⁰ on the boundary. |
| h₂.boundary: z : SpaceTime | source | Every boundary evaluation point. |
| h₂.boundary: z∈boundaryRect T | source | All four sides, including corners. |
| EqOn conclusion: z : SpaceTime | source | Universal evaluation point. |
| EqOn conclusion: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |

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
| h₁.equation: bound s : ℝ | source | Time coordinate of the function differentiated in HasDerivAt. |
| h₁.equation: bound y : ℝ | source | Spatial coordinate of the function differentiated in HasDerivAt. |
| h₂.equation: bound s : ℝ | source | Time coordinate of the function differentiated in HasDerivAt. |
| h₂.equation: bound y : ℝ | source | Spatial coordinate of the function differentiated in HasDerivAt. |

## Comparison and verdict

Verdict: PASS

The source, Statement, production declaration in `UniquenessAssociated.lean` (line 300), and challenge all assert equality on the closed rectangle of any two positive classical potentials for the same data. EqOn correctly ignores arbitrary values of their ambient extensions. No solution is assumed unique in a hidden field. The closed-rectangle positivity and within-domain differentiability are explicit recorded interpretations, not silently added restrictions.

An independent proof sketch checks that the hypotheses do not conceal the conclusion. Subtract the equations and test against w=φ₂−φ₁. Its boundary value is zero; integration by parts kills the ranking term ∫w wx. The remaining integral is the sum of two nonnegative convexity gaps of L, weighted by the positive densities. Strict convexity gives equal velocities −φt/φx. Hence both Fj and Fm agree. The PDE then gives equal φx, the velocities give equal φt, and connectedness with the common boundary value gives equality. Compactness and C¹ coefficient regularity justify the integrals; no additional integrability hypothesis is needed.

No constants or existential solution witnesses occur in the conclusion. The derivative witnesses a,b in the hypotheses may depend on the input potential and z, and HasDerivAt uniquely fixes them. The stationary example W(x)=(8−3x)x/5 with H=p²/2+W, m₀=mT=W′, T=1 satisfies all assumptions, so this is not vacuous. Both potentials may equal W; the premise does not falsely require them distinct.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
