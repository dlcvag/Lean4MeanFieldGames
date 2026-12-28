# Fidelity comparison: ABGU-Test-Potential

Auditor: codex (OpenAI), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

I read `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex` and checked the corresponding text in `main_arxiv.tex` first. The registered source is `main.tex`; the relevant formulas agree in the older file. The source setting is a real one-dimensional spatial interval, a positive finite time horizon T, Ω=(0,T)×(0,1), and its closed rectangle. The Hamiltonian H is C¹ on [0,1]×ℝ, DpH is C¹ there, H(x,p)/|p| tends to +∞ as |p| tends to infinity for each x, and DppH>0. Initial and terminal densities m₀,mT are C¹ on [0,1], everywhere strictly positive there, each of integral one. These are standing assumptions for the paper's solution definitions, not arbitrary additional hypotheses.

Source `main.tex:370-380`, Definition `def:weak_solution`: every η∈C¹(Ω̄) with ηx>0 on Ω̄ and η=φ⁰ on ∂Ω is an admissible test potential in the Minty inequality. All such η are universally quantified, not a chosen subset. Positivity is needed for the finite perspective derivative formulas; compactness supplies a positive lower bound. Boundary derivatives use the intrinsic C¹-up-to-boundary meaning.

The source-premises section above was written before opening this note or its Lean.

Verdict: PASS

## Binder and hypothesis inventory

The table lists all inputs of `IsTestPotential.mk`. Its other local definitions are scalar functions, not structures hiding additional assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| T : ℝ | standing | Source positive time horizon, with formal totalization outside it. |
| m₀ : ℝ → ℝ | source | Initial boundary density determining φ⁰. |
| mT : ℝ → ℝ | source | Terminal boundary density determining φ⁰. |
| η : SpaceTime → ℝ | source | Universally chosen scalar test potential. |
| contDiffOn | ruled | C¹ up to the boundary encoded by ContDiffOn: person’s recorded decision in docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 2. |
| partialX_pos | ruled | Positivity on the closed rectangle: same recorded Decisions, question 1, in docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md. |
| partialX_pos.z : SpaceTime | source | Every space-time point. |
| partialX_pos.hz : z ∈ closedRect T | ruled | Closed-domain positivity, same recorded Decisions, question 1, in docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md. |
| boundary | source | η equals the reference potential on the whole boundary. |
| boundary.z : SpaceTime | source | Every boundary point, corners included. |
| boundary.hz : z ∈ boundaryRect T | source | Source boundary restriction. |

## Source against note and note against Lean

The three fields exactly give Definition 1.4's test class. The decision recorded on 19 November resolves the source's otherwise implicit location of strict positivity as the closed rectangle. This matters: ηx is bounded away from zero there by continuity and compactness, so all perspective coefficients in the intended source setting are finite and continuous.

Definition-body verdict: PASS. Carrier/type verdict: PASS on the source rectangle: C¹ scalar functions, represented as total functions with `ContDiffOn` and derivatives taken within the rectangle. Representative-independence verdict: PASS under equality on the closed rectangle when T>0: it has unique within-derivatives, so arbitrary exterior values cannot change ηx. The predicate is pointwise, not a quotient by a.e. equality. Characterization verdict: PASS: every source test yields the three fields and they impose no extra equation or test selection. Arbitrary-choice verdict: PASS in the source setting: unique derivatives remove the internal derivative witness choice.

The predicate itself takes bare boundary data. Source uses supply Assumption 2 and T>0; without them nonemptiness is not claimed. Under these assumptions φ⁰ is an admissible test: it is C¹, matches its own boundary values, and its spatial derivative is the convex combination ((T−t)/T)m₀+(t/T)mT>0. For the elementary witness m₀=mT=1, η(t,x)=x works. This rules out an empty universal test class in the existence theorem. The note explicitly identifies both assumptions in its nonemptiness discussion. No compact-support shortcut, L∞ dual identification, arbitrary target space, or L¹ weak compactness claim occurs.

## Evidence and mechanical checks

The citation `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to the four-author preprint, and the registered local source is the `main.tex` read above. The checked source labels and lines agree with the note. I checked the misprint register; none of its five entries changes this definition. I did not read another system's comparison or the seeded expected verdicts. The authoritative Lean is `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`; this item has no separate target challenge.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes. It reported no warning for these ABGU declarations, including no argument-free `Prop` warning. Its failure was an out-of-date built book edition; three task warnings concern a different paper and 331 upstream declarations lack notes globally. No build, proof certification, audit recording, approval, or Git write is claimed.
