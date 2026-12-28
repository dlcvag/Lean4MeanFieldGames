# Codex fidelity comparison — ABGU-Theorem-Linking-MFP-To-Potential

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Lemma 2.4(ii), `Linking Lemma`, lines 494–511, assumes Assumptions 1–2 and universally quantifies any classical pair (u,m)∈C²(Ω̄)×C¹(Ω̄) solving Problem 1, with m>0 and normalization u(0,0)=0. Problem 1 requires −ut+H(x,ux)=∫₀ˣm(t,y)dy, mt−∂x(mDpH(x,ux))=0 in Ω, initial and terminal densities m₀,mT, and zero flux on (0,T)×{0,1}. It concludes that a potential φ solves Problem 2, with m=φx and u equal to the explicit reconstruction −∫₀ˣFj(y,−φt,φx)dy−∫₀ᵗFm(0,−φt(s,0),φx(s,0))ds. The potential must have φx>0 and boundary data φ⁰. It may depend on H,T,m₀,mT,u,m; the normalization fixes the additive constant.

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
| u : SpaceTime → ℝ | source | Given value function. |
| m : SpaceTime → ℝ | source | Given density. |
| h : IsClassicalMFP … u m | source | Given classical solution. |
| hpos | ruled | m>0 on Ω̄. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| hpos: z : SpaceTime | source | Universal evaluation point. |
| hpos: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |
| hnorm : u(0,0)=0 | source | Explicit source normalization. |
| h.contDiffOn_u | ruled | u∈C²(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h.contDiffOn_m | ruled | m∈C¹(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h.nonneg | source | m≥0 on Ω̄. |
| h.nonneg: z : SpaceTime | source | Every density evaluation point. |
| h.nonneg: z∈closedRect T | standing | Nonnegativity extends from the interior by continuity. |
| h.hamilton_jacobi | source | −ut+H(x,ux)=∫₀ˣm(t,y)dy. |
| h.hamilton_jacobi: z : SpaceTime | source | Every equation point. |
| h.hamilton_jacobi: z∈openRect T | source | PDE holds in Ω. |
| h.transport | source | mt−∂x(mDpH(x,ux))=0. |
| h.transport: z : SpaceTime | source | Every transport equation point. |
| h.transport: z∈openRect T | source | PDE holds in Ω. |
| h.transport: b : ℝ | typing | Existential derivative value, not an extra free coefficient. |
| h.transport: HasDerivAt flux b | source | Actual spatial flux derivative exists. |
| h.transport: mt−b=0 | source | Transport equation with the source minus sign. |
| h.initial | source | m(0,x)=m₀(x). |
| h.initial: x : ℝ | source | Every density coordinate. |
| h.initial: x∈[0,1] | source | Includes spatial endpoints. |
| h.terminal | source | m(T,x)=mT(x). |
| h.terminal: x : ℝ | source | Every density coordinate. |
| h.terminal: x∈[0,1] | source | Includes spatial endpoints. |
| h.zero_flux | source | Both mDpH=0 conditions; removing a leading minus sign preserves equality to zero. |
| h.zero_flux: t : ℝ | source | Every lateral time. |
| h.zero_flux: t∈(0,T) | source | Exactly the source open time interval. |
| h.zero_flux: x=0 conjunct | source | Left no-flux condition. |
| h.zero_flux: x=1 conjunct | source | Right no-flux condition. |
| φ : SpaceTime → ℝ (existential) | source | The potential produced by the linking lemma. |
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
| m=φx conclusion: z : SpaceTime | source | Universal evaluation point. |
| m=φx conclusion: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |
| u=reconstructU conclusion: z : SpaceTime | source | Universal evaluation point. |
| u=reconstructU conclusion: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |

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
| h.hamilton_jacobi: bound y : ℝ | source | Spatial integration coordinate between 0 and z.2. |
| h.transport: bound y : ℝ | source | Spatial coordinate of the flux differentiated in HasDerivAt. |
| conclusion.IsClassicalPotential.equation: bound s : ℝ | source | Time coordinate of the function differentiated in HasDerivAt. |
| conclusion.IsClassicalPotential.equation: bound y : ℝ | source | Spatial coordinate of the function differentiated in HasDerivAt. |
| reconstructU: bound y : ℝ | source | Spatial interval integral from 0 to x. |
| reconstructU: bound s : ℝ | source | Temporal interval integral from 0 to t. |

## Comparison and verdict

Verdict: PASS

The source, Statement, production declaration in `LinkingConverse.lean` (line 410), and challenge all require the normalized classical pair and conclude existence of a classical potential with both reconstruction identities on Ω̄. The equality for u is retained, so the theorem does not weaken the linking result to the existence of an unrelated potential.

The existential φ may depend on T,H,DpH,m₀,mT,u,m. Its values outside Ω̄ are irrelevant; the potential inside is fixed by φ(t,0)=0 and φx=m. The normalization u(0,0)=0 eliminates the only additive constant in the recovered value function. Derivative witnesses in the solution bundles depend on the point and input solution and are forced by HasDerivAt.

Independent proof sketch: take φ(t,x)=∫₀ˣm(t,y)dy. Integrating the transport equation and using zero left flux yields φt=mDpH(x,ux); φx=m. Both right-hand sides are C¹ because m∈C¹,u∈C²,DpH∈C¹, so φ∈C². The endpoint densities and conservation of mass give all four boundary values φ⁰. Legendre duality gives Fj=−ux and Fm=−H(x,ux), and differentiating the Hamilton–Jacobi equation gives the associated PDE. Integrating ux and using the Hamilton–Jacobi equation at x=0 recovers the second integral; the origin normalization fixes its constant. Extending the boundary identities by continuity is legitimate. The stationary pair u=0,m=W′,H=p²/2+W,T=1 is a non-vacuity witness.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
