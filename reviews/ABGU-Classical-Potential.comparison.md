# Fidelity comparison: ABGU-Classical-Potential

Auditor: codex (OpenAI), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

I read `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex` and checked the corresponding text in `main_arxiv.tex` first. The registered source is `main.tex`; the relevant formulas agree in the older file. The source setting is a real one-dimensional spatial interval, a positive finite time horizon T, Ω=(0,T)×(0,1), and its closed rectangle. The Hamiltonian H is C¹ on [0,1]×ℝ, DpH is C¹ there, H(x,p)/|p| tends to +∞ as |p| tends to infinity for each x, and DppH>0. Initial and terminal densities m₀,mT are C¹ on [0,1], everywhere strictly positive there, each of integral one. These are standing assumptions for the paper's solution definitions, not arbitrary additional hypotheses.

Source `main.tex:333-343,495-509`, Problem `associated problem` and Linking Lemma: a classical potential φ is C² on the closed rectangle, solves ∂tFj(x,−φt,φx)−∂xFm(x,−φt,φx)−φx=0 at every point in Ω, and equals φ⁰ on the entire boundary. The initial problem allows φx≥0; the classical equivalence/uniqueness results explicitly restrict to φx>0. Derivatives are derivatives of the function on its domain, including their continuous one-sided extension to the boundary, not derivatives of an arbitrary discontinuous extension beyond the rectangle.

The source-premises section above was written before opening this note or its Lean.

Verdict: PASS

## Binder and hypothesis inventory

This lists every parameter and field of `IsClassicalPotential.mk`, including the witnesses and conjuncts hidden in its PDE field. Scalar auxiliary definitions introduce no project-structure assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| T : ℝ | standing | Source time horizon, positive in source applications. |
| H : ℝ → ℝ → ℝ | source | Source Hamiltonian represented as a total curried function. |
| m₀ : ℝ → ℝ | source | Initial density. |
| mT : ℝ → ℝ | source | Terminal density. |
| φ : SpaceTime → ℝ | source | Potential, represented by its restriction to the rectangle. |
| contDiffOn | ruled | C²(Ω̄) as ContDiffOn; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 2. |
| partialX_pos | ruled | Strict positivity on the closed rectangle; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 1. The Statement explicitly names this positive-gradient restriction. |
| partialX_pos.z : SpaceTime | source | Every space-time point. |
| partialX_pos.hz : z ∈ closedRect T | ruled | Closed-domain positivity; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 1. |
| equation | source | Associated scalar PDE. |
| equation.z : SpaceTime | source | Every point in the PDE domain. |
| equation.hz : z ∈ openRect T | source | PDE is imposed on Ω only. |
| equation.a : ℝ | typing | Existential value of ∂t Fj; no extra assumption. |
| equation.b : ℝ | typing | Existential value of ∂x Fm; no extra assumption. |
| equation.HasDerivAt FjAlong a | source | The source requires an actual time derivative of Fj. |
| equation.HasDerivAt FmAlong b | source | The source requires an actual space derivative of Fm. |
| equation.a − b − partialX T φ z = 0 | source | Exactly (Fj)t − (Fm)x − φx=0. |
| boundary | source | Dirichlet equality with φ⁰. |
| boundary.z : SpaceTime | source | Every boundary point. |
| boundary.hz : z ∈ boundaryRect T | source | Entire boundary, including corners. |
| s and y in the derivative functions | typing | Bound real variables defining the one-variable derivative problems. |

## Source against note and note against Lean

The note expressly states “with φx>0” and explains the difference from Problem 2's nonnegative-gradient formulation. This is exactly the class used in the source's classical equivalence and uniqueness results. The recorded decision resolves positivity on Ω̄, while `ContDiffOn` encodes C² up to the boundary. Within-derivatives are essential: exterior changes to a total function cannot change its derivatives on the positive-width rectangle. The PDE uses two actual `HasDerivAt` witnesses and the correct signs. It never silently turns a nonexistent differentiated coefficient into zero. Equality with φ⁰ is imposed at every boundary point, not merely a.e. or on three sides.

Definition-body verdict: PASS in the source's standing Hamiltonian/data setting. Carrier/type verdict: PASS: the source scalar concrete rectangle, with total representatives restricted to it. Representative-independence verdict: PASS under equality on Ω̄ for T>0; unique within-derivatives and interior neighborhoods remove dependence on the exterior extension. This pointwise classical predicate is not intended as an a.e. quotient. Characterization verdict: PASS for the positive-gradient classical class named in the Statement, including genuine differentiability of both coefficient functions. Arbitrary-choice verdict: PASS: derivative values are unique and `HasDerivAt` witnesses are proof data; the source Hamiltonian assumptions make the supremum and DvL genuine, and positivity prevents zero division.

The source assumptions are not duplicated inside this predicate. It encodes the displayed solution conditions for given H and boundary data; the theorems supply the standing assumptions. There is no asserted existence for arbitrary such parameters or nonpositive T. Under those assumptions C² regularity and the positive derivative give the continuous finite Fj/Fm values required by the PDE.

For nonvacuity let T=1, W(x)=(8x−3x²)/5, H(x,p)=p²/2+W(x), m₀=mT=W′(x), and φ(t,x)=W(x). Then φx=(8−6x)/5≥2/5, Fj=0 and Fm=−W. Thus the PDE is 0−(−W′)−W′=0, and φ⁰=W. This is a direct mathematical witness, not reliance on an unproved target. There is no compact-support, duality, target-space, or L¹ compactness trap. The definition covers the intended classical problem rather than replacing it with a lemma.

## Evidence and mechanical checks

The citation `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to the four-author preprint; `main.tex` is the registered local source. The relevant formulas agree with `main_arxiv.tex`. The checked misprint register contains no item changing this definition. I did not read any prior comparison or seeded expected verdicts. Lean was read from `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`; no separate challenge target is assigned to this definition.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and printed no ABGU warning, including no argument-free `Prop` warning. Its exit failure concerns the out-of-date built book edition. Three task warnings concern another paper; 331 upstream declarations lack notes globally. No compilation, audit recording, approval, or Git write is claimed.
