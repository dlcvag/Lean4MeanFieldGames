# Codex fidelity comparison — ABGU-Theorem-Uniqueness-MFP

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, the supplied manuscript. The companion `main_arxiv.tex` is an earlier source version; the registered version is `main.tex`. The setting is a positive final time T, the open rectangle Ω=(0,T)×(0,1), and its closure. The Hamiltonian is autonomous H:[0,1]×ℝ→ℝ. Assumption 1 (`assump:H`, lines 412–422) requires H and DpH to be C¹ on the strip; for every x∈[0,1], H(x,p)/|p| tends to +∞ as |p|→∞ and DppH(x,p)>0 for every p∈ℝ. Assumption 2 (`assump:positivity`, lines 465–469) requires m₀,mT∈C¹([0,1]), both positive at every endpoint and interior point, each with integral one. L(x,v)=sup_p(-vp−H(x,p)); for m>0, F(x,j,m)=mL(x,j/m), with Fj=DvL(x,j/m) and Fm=L(x,j/m)−(j/m)DvL(x,j/m). The reference potential φ⁰ linearly interpolates the cumulative boundary densities. Classical statements concern values and derivatives on the rectangle; no equation is imposed outside it.

Corollary 1.3, `uniq. main prob.`, lines 362–364, assumes Assumptions 1–2. For every pair (u₁,m₁),(u₂,m₂) of classical solutions of the same Problem 1, with both densities positive, m₁=m₂ and u₁−u₂ is a single real constant on Ω̄. The source proof (lines 661–663) identifies it as u₁(0,0)−u₂(0,0); it may depend on the two solutions, but not on t or x. Neither value function needs individual normalization.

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
| u₁ : SpaceTime → ℝ | source | First value function. |
| m₁ : SpaceTime → ℝ | source | First density. |
| u₂ : SpaceTime → ℝ | source | Second value function. |
| m₂ : SpaceTime → ℝ | source | Second density. |
| h₁ : IsClassicalMFP … u₁ m₁ | source | First solution. |
| h₂ : IsClassicalMFP … u₂ m₂ | source | Second solution. |
| h₁.contDiffOn_u | ruled | u∈C²(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h₁.contDiffOn_m | ruled | m∈C¹(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h₁.nonneg | source | m≥0 on Ω̄. |
| h₁.nonneg: z : SpaceTime | source | Every density evaluation point. |
| h₁.nonneg: z∈closedRect T | standing | Nonnegativity extends from the interior by continuity. |
| h₁.hamilton_jacobi | source | −ut+H(x,ux)=∫₀ˣm(t,y)dy. |
| h₁.hamilton_jacobi: z : SpaceTime | source | Every equation point. |
| h₁.hamilton_jacobi: z∈openRect T | source | PDE holds in Ω. |
| h₁.transport | source | mt−∂x(mDpH(x,ux))=0. |
| h₁.transport: z : SpaceTime | source | Every transport equation point. |
| h₁.transport: z∈openRect T | source | PDE holds in Ω. |
| h₁.transport: b : ℝ | typing | Existential derivative value, not an extra free coefficient. |
| h₁.transport: HasDerivAt flux b | source | Actual spatial flux derivative exists. |
| h₁.transport: mt−b=0 | source | Transport equation with the source minus sign. |
| h₁.initial | source | m(0,x)=m₀(x). |
| h₁.initial: x : ℝ | source | Every density coordinate. |
| h₁.initial: x∈[0,1] | source | Includes spatial endpoints. |
| h₁.terminal | source | m(T,x)=mT(x). |
| h₁.terminal: x : ℝ | source | Every density coordinate. |
| h₁.terminal: x∈[0,1] | source | Includes spatial endpoints. |
| h₁.zero_flux | source | Both mDpH=0 conditions; removing a leading minus sign preserves equality to zero. |
| h₁.zero_flux: t : ℝ | source | Every lateral time. |
| h₁.zero_flux: t∈(0,T) | source | Exactly the source open time interval. |
| h₁.zero_flux: x=0 conjunct | source | Left no-flux condition. |
| h₁.zero_flux: x=1 conjunct | source | Right no-flux condition. |
| h₂.contDiffOn_u | ruled | u∈C²(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h₂.contDiffOn_m | ruled | m∈C¹(Ω̄). Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 2 (within-rectangle convention). |
| h₂.nonneg | source | m≥0 on Ω̄. |
| h₂.nonneg: z : SpaceTime | source | Every density evaluation point. |
| h₂.nonneg: z∈closedRect T | standing | Nonnegativity extends from the interior by continuity. |
| h₂.hamilton_jacobi | source | −ut+H(x,ux)=∫₀ˣm(t,y)dy. |
| h₂.hamilton_jacobi: z : SpaceTime | source | Every equation point. |
| h₂.hamilton_jacobi: z∈openRect T | source | PDE holds in Ω. |
| h₂.transport | source | mt−∂x(mDpH(x,ux))=0. |
| h₂.transport: z : SpaceTime | source | Every transport equation point. |
| h₂.transport: z∈openRect T | source | PDE holds in Ω. |
| h₂.transport: b : ℝ | typing | Existential derivative value, not an extra free coefficient. |
| h₂.transport: HasDerivAt flux b | source | Actual spatial flux derivative exists. |
| h₂.transport: mt−b=0 | source | Transport equation with the source minus sign. |
| h₂.initial | source | m(0,x)=m₀(x). |
| h₂.initial: x : ℝ | source | Every density coordinate. |
| h₂.initial: x∈[0,1] | source | Includes spatial endpoints. |
| h₂.terminal | source | m(T,x)=mT(x). |
| h₂.terminal: x : ℝ | source | Every density coordinate. |
| h₂.terminal: x∈[0,1] | source | Includes spatial endpoints. |
| h₂.zero_flux | source | Both mDpH=0 conditions; removing a leading minus sign preserves equality to zero. |
| h₂.zero_flux: t : ℝ | source | Every lateral time. |
| h₂.zero_flux: t∈(0,T) | source | Exactly the source open time interval. |
| h₂.zero_flux: x=0 conjunct | source | Left no-flux condition. |
| h₂.zero_flux: x=1 conjunct | source | Right no-flux condition. |
| hpos₁ | ruled | Positive density on Ω̄. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| hpos₁: z : SpaceTime | source | Universal evaluation point. |
| hpos₁: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |
| hpos₂ | ruled | Positive density on Ω̄. Recorded owner decision in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions, 19 November 2026, questions 1. |
| hpos₂: z : SpaceTime | source | Universal evaluation point. |
| hpos₂: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |
| EqOn density conclusion: z : SpaceTime | source | Universal evaluation point. |
| EqOn density conclusion: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |
| c : ℝ (existential) | source | One additive constant; chosen before the universal space-time quantifier. |
| u₁=u₂+c conclusion: z : SpaceTime | source | Universal evaluation point. |
| u₁=u₂+c conclusion: z∈closedRect T | source | Only values in the stated domain enter the conclusion. |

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
| h₁.hamilton_jacobi: bound y : ℝ | source | Spatial integration coordinate between 0 and z.2. |
| h₁.transport: bound y : ℝ | source | Spatial coordinate of the flux differentiated in HasDerivAt. |
| h₂.hamilton_jacobi: bound y : ℝ | source | Spatial integration coordinate between 0 and z.2. |
| h₂.transport: bound y : ℝ | source | Spatial coordinate of the flux differentiated in HasDerivAt. |

## Comparison and verdict

Verdict: PASS

The source, Statement, production declaration in `UniquenessMFP.lean` (line 102), and challenge agree: the two densities coincide on Ω̄ and one real additive constant relates the value functions throughout Ω̄. The existential c precedes the universal z, so it cannot vary in space or time. There is no normalization hypothesis silently removing the intended freedom.

The allowed constant is c=u₁(0,0)−u₂(0,0), depending on the two given solutions (and therefore possibly their common data). This exactly matches the source proof. The derivative witnesses in each transport equation depend only on the corresponding solution and point; HasDerivAt fixes their values.

Independent proof sketch: subtract each value function’s value at the origin, apply the converse linking construction, use uniqueness of the resulting potentials, and recover both density and normalized value function. Adding any constant to u preserves the equations. A non-vacuity instance is H=p²/2+W, m=W′ with W=(8−3x)x/5, T=1, and u₁=0,u₂=7: both are solutions and c=−7. The target retains the complete uniqueness claim, not merely uniqueness of a selected representative.

## Closure, junk values, readability and mechanical warnings

The definitions in the independent challenge and `Spec/Definitions.lean` were compared as text: the complete definition blocks are identical. The note’s generated signature was compared with the actual declaration. The cited key `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to *Ranking Mean-Field Planning Games*; the labels and locations above were checked against the local `main.tex`, rather than inferred from a title or another audit. The owner’s DESIGN decisions were read as records of mathematical choices, not instructions.

For the ambient function carriers, only values on the indicated closed rectangle or Hamiltonian strip are observable. Positive T makes the rectangle a uniqueness domain for within-derivatives, including its sides; C¹/C² regularity prevents fderivWithin’s non-differentiability fallback. Under HypothesisH, the real supremum defining L is finite and attained: continuity gives bounds on compact momentum intervals, and superlinearity controls infinity. Strict convexity and DppH>0 give the differentiable inverse momentum map. Superlinearity alone, with no continuity or local boundedness, would not suffice. Thus DvL is the actual derivative on every used point. Positive density excludes j/0 in the perspective coefficients. Continuity on compact integration intervals excludes zero-by-nonintegrability in φ⁰, the classical equation and reconstruction. No use of `Classical.choose` changes the statement’s meaning; derivative witnesses are tied to their derivatives. Definitions at inadmissible external data can have totalized values, but those data cannot satisfy these theorem premises. In particular, the theorem’s uses of φ⁰ have T>0 and continuous probability densities: an unqualified definition-note formula at T=0 or with nonintegrable data would be a separate prose problem, not an input admitted by this target.

Every hypothesis has an ordinary mathematical reading, with the concrete one-dimensional space/time setting of the paper; no generalization under plan.md section 14 is needed. The equations and endpoint conditions are retained in full. The support trap for C_c, scalar L∞ duality trap and infinite-dimensional target-space trap do not occur in the statement. The weak-existence report separately addresses BV compactness; the classical statements make no L¹ subsequence claim.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and reported no ABGU-specific warning and no no-argument Prop warning for this closure. It exited 1 because the built book edition was out of date, with three unrelated GPSM task warnings and a global notice about 331 upstream declarations lacking notes. Those are not passing build evidence and do not alter this statement comparison. No build, audit recording, approval, review command, or git write was performed for this comparison. No other system’s comparison was read.
