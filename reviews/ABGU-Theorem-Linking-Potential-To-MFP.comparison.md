# Codex fidelity comparison — ABGU-Theorem-Linking-Potential-To-MFP

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Lemma 2.4(i), `Linking Lemma`, lines 494–507, assumes Assumptions 1–2 and any φ∈C²(Ω̄) solving Problem 2 with φx>0. Problem 2 requires ∂tFj(x,−φt,φx)−∂xFm(x,−φt,φx)−φx=0 on Ω and φ=φ⁰ on ∂Ω. It concludes the explicitly defined m=φx and u=−∫₀ˣFj(y,−φt,φx)dy−∫₀ᵗFm(0,−φt(s,0),φx(s,0))ds form a classical solution to Problem 1. Neither u nor m is an independently chosen existential witness; their dependence is precisely H and φ (and the coordinate integration limits).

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
| φ : SpaceTime → ℝ | source | Given potential. |
| hφ : IsClassicalPotential … φ | source | Classical potential solving Problem 2. |
| hφ.contDiffOn | ruled | φ∈C²(Ω̄), interpreted by within-rectangle ContDiffOn. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2. |
| hφ.partialX_pos | ruled | φx>0 on the closed rectangle. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| hφ.partialX_pos: z : SpaceTime | source | Universal evaluation point. |
| hφ.partialX_pos: z∈closedRect T | ruled | Includes the sides. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| hφ.equation | source | The associated PDE, with actual derivatives. |
| hφ.equation: z : SpaceTime | source | Every PDE point. |
| hφ.equation: z∈openRect T | source | Equation is imposed only in Ω. |
| hφ.equation: a : ℝ | typing | Existential value of ∂tFj; tied by HasDerivAt. |
| hφ.equation: b : ℝ | typing | Existential value of ∂xFm; tied by HasDerivAt. |
| hφ.equation: HasDerivAt FjAlong a | source | Existence and value of the first displayed derivative. |
| hφ.equation: HasDerivAt FmAlong b | source | Existence and value of the second displayed derivative. |
| hφ.equation: a−b−φx=0 | source | Exact sign and density term of Problem 2. |
| hφ.boundary | source | φ equals φ⁰ on the boundary. |
| hφ.boundary: z : SpaceTime | source | Every boundary evaluation point. |
| hφ.boundary: z∈boundaryRect T | source | All four sides, including corners. |
| conclusion.IsClassicalMFP.contDiffOn_u | ruled | u∈C²(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| conclusion.IsClassicalMFP.contDiffOn_m | ruled | m∈C¹(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| conclusion.IsClassicalMFP.nonneg | source | m≥0 on Ω̄. |
| conclusion.IsClassicalMFP.nonneg: z : SpaceTime | source | Every density evaluation point. |
| conclusion.IsClassicalMFP.nonneg: z∈closedRect T | standing | Nonnegativity extends from the interior by continuity. |
| conclusion.IsClassicalMFP.hamilton_jacobi | source | −ut+H(x,ux)=∫₀ˣm(t,y)dy. |
| conclusion.IsClassicalMFP.hamilton_jacobi: z : SpaceTime | source | Every equation point. |
| conclusion.IsClassicalMFP.hamilton_jacobi: z∈openRect T | source | PDE holds in Ω. |
| conclusion.IsClassicalMFP.transport | source | mt−∂x(mDpH(x,ux))=0. |
| conclusion.IsClassicalMFP.transport: z : SpaceTime | source | Every transport equation point. |
| conclusion.IsClassicalMFP.transport: z∈openRect T | source | PDE holds in Ω. |
| conclusion.IsClassicalMFP.transport: b : ℝ | typing | Existential derivative value, not an extra free coefficient. |
| conclusion.IsClassicalMFP.transport: HasDerivAt flux b | source | Actual spatial flux derivative exists. |
| conclusion.IsClassicalMFP.transport: mt−b=0 | source | Transport equation with the source minus sign. |
| conclusion.IsClassicalMFP.initial | source | m(0,x)=m₀(x). |
| conclusion.IsClassicalMFP.initial: x : ℝ | source | Every density coordinate. |
| conclusion.IsClassicalMFP.initial: x∈[0,1] | source | Includes spatial endpoints. |
| conclusion.IsClassicalMFP.terminal | source | m(T,x)=mT(x). |
| conclusion.IsClassicalMFP.terminal: x : ℝ | source | Every density coordinate. |
| conclusion.IsClassicalMFP.terminal: x∈[0,1] | source | Includes spatial endpoints. |
| conclusion.IsClassicalMFP.zero_flux | source | Both mDpH=0 conditions; removing a leading minus sign preserves equality to zero. |
| conclusion.IsClassicalMFP.zero_flux: t : ℝ | source | Every lateral time. |
| conclusion.IsClassicalMFP.zero_flux: t∈(0,T) | source | Exactly the source open time interval. |
| conclusion.IsClassicalMFP.zero_flux: x=0 conjunct | source | Left no-flux condition. |
| conclusion.IsClassicalMFP.zero_flux: x=1 conjunct | source | Right no-flux condition. |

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
| hφ.equation: bound s : ℝ | source | Time coordinate of the function differentiated in HasDerivAt. |
| hφ.equation: bound y : ℝ | source | Spatial coordinate of the function differentiated in HasDerivAt. |
| conclusion.IsClassicalMFP.hamilton_jacobi: bound y : ℝ | source | Spatial integration coordinate between 0 and z.2. |
| conclusion.IsClassicalMFP.transport: bound y : ℝ | source | Spatial coordinate of the flux differentiated in HasDerivAt. |
| reconstructU: bound y : ℝ | source | Spatial interval integral from 0 to x. |
| reconstructU: bound s : ℝ | source | Temporal interval integral from 0 to t. |

## Comparison and verdict

Verdict: PASS

The mathematical Statement and its Lean contract faithfully give the whole classical MFP system, for exactly the reconstructed u and m=φx. The production declaration in `LinkingForward.lean` (line 397) agrees with the independent challenge. In particular the conclusion includes C² regularity of u, C¹ regularity of m, both PDEs, both temporal conditions, nonnegativity and both lateral flux conditions; none has been dropped.

The witnesses are fixed definitions: m=φx and u=reconstructU(T,H,φ), not arbitrary existential solutions. There is no extra dependence on unknown constants. In the conclusion, the spatial flux derivative witness may depend on z and is uniquely determined by HasDerivAt.

Proof sketch and regularity check: put j=−φt,m=φx. Then ux=−Fj and Legendre duality gives DpH(x,ux)=−j/m=φt/φx, so mDpH=φt. The associated equation and the boundary identity φ(t,0)=0 give ut=−Fm−φ. Therefore −ut+H(x,ux)=φ=∫₀ˣm, and equality of mixed derivatives gives transport. The boundary potential yields the planning conditions and φt=0 at x=0,1. Since φ∈C² and L,DvL∈C¹ jointly, FjAlong,FmAlong are C¹ on Ω̄; ux=−Fj and ut=−Fm−φ are C¹, proving the required C² regularity of u. Thus no third derivative of φ was hidden in the statement. The stationary W example supplies a genuine input and reconstructs u=0.

**Non-statement prose finding.** The note’s Proof idea writes DpH(x,ux)=−φt/φx. That sign is wrong: since v=j/m=−φt/φx and DpH(x,−DvL(x,v))=−v, the result is +φt/φx. For example the algebraic data φt=1,φx=2 give +1/2, not −1/2. The note’s Statement, `reconstructU`, the source formula and the Lean target all have the correct signs. This PASS concerns the requested statement/contract; the proof-idea sentence needs a prose correction, and was not edited under the write restriction.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
