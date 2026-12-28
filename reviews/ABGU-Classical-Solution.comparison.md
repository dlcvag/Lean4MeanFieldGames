# Fidelity comparison: ABGU-Classical-Solution

Auditor: codex (OpenAI), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

I read `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex` and checked the corresponding text in `main_arxiv.tex` first. The registered source is `main.tex`; the relevant formulas agree in the older file. The source setting is a real one-dimensional spatial interval, a positive finite time horizon T, Ω=(0,T)×(0,1), and its closed rectangle. The Hamiltonian H is C¹ on [0,1]×ℝ, DpH is C¹ there, H(x,p)/|p| tends to +∞ as |p| tends to infinity for each x, and DppH>0. Initial and terminal densities m₀,mT are C¹ on [0,1], everywhere strictly positive there, each of integral one. These are standing assumptions for the paper's solution definitions, not arbitrary additional hypotheses.

Source `main.tex:280-299,495-509`, Ranking MFP Problem and Linking Lemma: u∈C²(Ω̄), m∈C¹(Ω̄); for every (t,x)∈Ω, −ut+H(x,ux)=∫₀ˣm(t,y)dy and mt−∂x(m DpH(x,ux))=0. Densities satisfy m≥0 in the general problem and m>0 in the classical linking/uniqueness results. For every x∈[0,1], m(0,x)=m₀(x), m(T,x)=mT(x). For every t∈(0,T), mDpH vanishes at x=0,1. Smoothness makes the endpoint extension in time equivalent. No normalization of u is part of the solution predicate; u(0,0)=0 is a separate hypothesis only for the inverse reconstruction.

The source-premises section above was written before opening this note or its Lean.

Verdict: PASS

## Binder and hypothesis inventory

Every input and field of `IsClassicalMFP.mk` is listed, with the flux-derivative witness and both no-flux conjuncts expanded. No HypothesisH or HypothesisData bundle is hidden inside this predicate: they are separate assumptions of its intended theorem uses.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| T : ℝ | standing | Source time horizon, positive in source applications. |
| H : ℝ → ℝ → ℝ | source | Source Hamiltonian represented as a total curried function. |
| DpH : ℝ → ℝ → ℝ | ruled | Separate derivative datum, tied to H by HypothesisH in source applications; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 3 and the approved draft’s derivative-data convention. |
| m₀ : ℝ → ℝ | source | Initial density. |
| mT : ℝ → ℝ | source | Terminal density. |
| u : SpaceTime → ℝ | source | Classical value function. |
| m : SpaceTime → ℝ | source | Classical density. |
| contDiffOn_u | ruled | C²(Ω̄) encoded by ContDiffOn; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 2. |
| contDiffOn_m | ruled | C¹(Ω̄) encoded by ContDiffOn; person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 2. |
| nonneg | source | The problem allows nonnegative density. |
| nonneg.z : SpaceTime | source | Every space-time point. |
| nonneg.hz : z ∈ closedRect T | source | Nonnegativity extends to the closure by continuity. |
| hamilton_jacobi | source | Source Hamilton–Jacobi equation with cumulative-density coupling. |
| hamilton_jacobi.z : SpaceTime | source | Every PDE point. |
| hamilton_jacobi.hz : z ∈ openRect T | source | Source open PDE domain. |
| y in the coupling integral | typing | Bound spatial integration variable from 0 to x. |
| transport | source | Source continuity/transport equation. |
| transport.z : SpaceTime | source | Every PDE point. |
| transport.hz : z ∈ openRect T | source | Source open PDE domain. |
| transport.b : ℝ | typing | Witness of the flux derivative. |
| transport.HasDerivAt flux b | source | Actual differentiability of the flux, as required by a classical PDE. |
| transport.partialT T m z − b = 0 | source | mt − (m DpH)x=0. |
| y in the flux derivative | typing | Bound real spatial variable. |
| initial | source | Initial planning equality. |
| initial.x : ℝ | source | Every initial point. |
| initial.hx : x ∈ Icc 0 1 | source | Closed unit spatial interval. |
| terminal | source | Terminal planning equality. |
| terminal.x : ℝ | source | Every terminal point. |
| terminal.hx : x ∈ Icc 0 1 | source | Closed unit spatial interval. |
| zero_flux | source | Both lateral zero-flux equalities; dropping an overall minus sign is equivalent. |
| zero_flux.t : ℝ | source | Every lateral time. |
| zero_flux.ht : t ∈ Ioo 0 T | source | Open time interval exactly as printed. |
| zero_flux.left conjunct | source | m(t,0) DpH(0,ux(t,0))=0. |
| zero_flux.right conjunct | source | m(t,1) DpH(1,ux(t,1))=0. |

## Source against note and note against Lean

The Statement follows Problem 1 and the Linking Lemma's stated C²×C¹ classical regularity. It imposes nonnegative m, retaining positive m as a separate premise of the linking and uniqueness theorems. The HJ sign, the spatial cumulative integral and the transport minus sign agree. The flux derivative exists by an explicit `HasDerivAt` witness, so a nonexistent derivative cannot satisfy the equation through a zero default. The two endpoint density conditions include x=0 and x=1; the lateral flux conditions use t∈(0,T), exactly as printed. The predicate neither adds a normalization u(0,0)=0 nor silently demands strictly positive density.

Definition-body verdict: PASS. Carrier/type verdict: PASS as the explicitly parameterized source system, using a supplied DpH whose relationship to H is imposed by the separate Hamiltonian hypothesis. Representative-independence verdict: PASS under equality of u,m on Ω̄ and of H,DpH on [0,1]×ℝ, for T>0. Both the within derivatives and the interior flux derivative are local; arbitrary exterior extensions cannot change the predicate. This is not an a.e. equivalence class of classical functions. Characterization verdict: PASS in the declared derivative-data convention and source standing setting. Arbitrary-choice verdict: PASS: derivative witnesses are unique; no `Classical.choose` value or zero derivative can substitute for the flux derivative. Supplying an unrelated function as DpH is outside that standing convention and is expressly excluded by HypothesisH in the theorems.

The HJ integral is honest whenever it is evaluated: m is continuous on Ω̄, and the segment {t}×[0,x] lies in Ω̄. At source T>0 unique within-derivatives justify partialT and partialX. The definition does not assert existence for arbitrary data or negative time; that totality does not weaken the theorem uses.

A direct nonvacuity witness is T=1, H(x,p)=p²/2+W(x), DpH=p, u=0 and m=W′(x), with W=(8x−3x²)/5 and both endpoint densities W′. Then H(x,0)=W(x)=∫₀ˣm, the transport equation and flux vanish, and m≥2/5. Thus the predicate is neither empty nor a hidden theorem assumption. None of the compact-support, scalar-duality, target-space or weak-L¹ compactness traps occurs.

## Evidence and mechanical checks

The citation `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to the four-author preprint; `main.tex` is the registered local source. The relevant formulas agree with `main_arxiv.tex`. The checked misprint register contains no item changing this definition. I did not read any prior comparison or seeded expected verdicts. Lean was read from `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`; no separate challenge target is assigned to this definition.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes and printed no ABGU warning, including no argument-free `Prop` warning. Its exit failure concerns the out-of-date built book edition. Three task warnings concern another paper; 331 upstream declarations lack notes globally. No compilation, audit recording, approval, or Git write is claimed.
