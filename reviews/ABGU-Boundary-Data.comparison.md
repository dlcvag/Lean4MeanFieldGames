# Fidelity comparison: ABGU-Boundary-Data

Auditor: codex (OpenAI), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

I read `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex` and checked the corresponding text in `main_arxiv.tex` first. The registered source is `main.tex`; the relevant formulas agree in the older file. The source setting is a real one-dimensional spatial interval, a positive finite time horizon T, Ω=(0,T)×(0,1), and its closed rectangle. The Hamiltonian H is C¹ on [0,1]×ℝ, DpH is C¹ there, H(x,p)/|p| tends to +∞ as |p| tends to infinity for each x, and DppH>0. Initial and terminal densities m₀,mT are C¹ on [0,1], everywhere strictly positive there, each of integral one. These are standing assumptions for the paper's solution definitions, not arbitrary additional hypotheses.

Source `main.tex:463-491`, Assumption `assump:positivity`: universally chosen m₀,mT:[0,1]→ℝ must each be C¹, strictly positive at every x∈[0,1], and have integral one over [0,1]. No uniform bound is an independent premise: compactness yields a positive lower bound. Time T does not occur in this assumption.

The source-premises section above was written before opening this note or its Lean.

Verdict: PASS

## Binder and hypothesis inventory

This inventories the parameters and every field supplied to `HypothesisData.mk`; there are no inherited project structures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| m₀ : ℝ → ℝ | source | Initial density; restriction to [0,1] is the source datum. |
| mT : ℝ → ℝ | source | Terminal density; restriction to [0,1] is the source datum. |
| contDiffOn_initial | source | C¹ regularity of the initial density on the closed interval. |
| contDiffOn_terminal | source | C¹ regularity of the terminal density on the closed interval. |
| initial_pos | source | Pointwise strict positivity of m₀. |
| initial_pos.x : ℝ | source | Universally quantified spatial point. |
| initial_pos.hx : x ∈ Icc 0 1 | source | Source domain, endpoints included. |
| terminal_pos | source | Pointwise strict positivity of mT. |
| terminal_pos.x : ℝ | source | Universally quantified spatial point. |
| terminal_pos.hx : x ∈ Icc 0 1 | source | Source domain, endpoints included. |
| initial_mass | source | Initial integral is one. |
| terminal_mass | source | Terminal integral is one. |
| x in the two interval integrals | typing | Bound integration variable; Lebesgue measure and orientation 0 to 1. |

## Source against note and note against Lean

The note reproduces all six requirements of Assumption 2. `ContDiffOn ℝ 1` on `Icc 0 1`, both strict inequalities and both oriented interval integrals match exactly. The total-function encoding constrains only [0,1]; changing the densities outside it changes neither the predicate nor its intended data. No uniform lower bound or extra regularity is hidden in the constructor.

Definition-body verdict: PASS. Carrier/type verdict: PASS: real scalar densities on the closed unit interval, represented by total functions. Representative-independence verdict: PASS for the intended pointwise C¹ densities: equal restrictions give the same predicate; this is not an L¹ quotient. Characterization verdict: PASS in both directions, with no lost field. Arbitrary-choice verdict: PASS: no choice, derivative fallback, or nonintegrable integral enters. Continuity implies integrability on the compact interval, so the two equations do not exploit a junk integral.

For nonvacuity take m₀=mT=1, which is C∞, strictly positive, and has integral one. The resulting reference potential is x for positive T. There is no scalar-duality identification, infinite-dimensional target, compact-support shortcut, or L¹ compactness inference. The six assumptions are readable standard mathematics, and this is a definition of the entire boundary hypothesis, not a weaker substitute.

## Evidence and mechanical checks

The citation `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to the four-author preprint, and the registered local source is the `main.tex` read above. The checked source labels and lines agree with the note. I checked the misprint register; none of its five entries changes this definition. I did not read another system's comparison or the seeded expected verdicts. The authoritative Lean is `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`; this item has no separate target challenge.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes. It reported no warning for these ABGU declarations, including no argument-free `Prop` warning. Its failure was an out-of-date built book edition; three task warnings concern a different paper and 331 upstream declarations lack notes globally. No build, proof certification, audit recording, approval, or Git write is claimed.
