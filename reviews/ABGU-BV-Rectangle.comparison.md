# Fidelity comparison: ABGU-BV-Rectangle

Auditor: codex (OpenAI), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

I read `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex` and checked the corresponding text in `main_arxiv.tex` first. The registered source is `main.tex`; the relevant formulas agree in the older file. The source setting is a real one-dimensional spatial interval, a positive finite time horizon T, Ω=(0,T)×(0,1), and its closed rectangle. The Hamiltonian H is C¹ on [0,1]×ℝ, DpH is C¹ there, H(x,p)/|p| tends to +∞ as |p| tends to infinity for each x, and DppH>0. Initial and terminal densities m₀,mT are C¹ on [0,1], everywhere strictly positive there, each of integral one. These are standing assumptions for the paper's solution definitions, not arbitrary additional hypotheses.

Source `main.tex:898-927`, Definition `BV_functions` and trace theorem: on an arbitrary bounded open U⊂ℝⁿ, f is in L¹(U); it is BV exactly when each distributional derivative Di f is a finite signed Radon measure, meaning ∫U f ∂iξ=−∫U ξ dDi f for every smooth test function compactly supported inside U. Here n=2 and U=Ω. The derivative measure is a measure on Ω, and is intrinsic to the a.e. equivalence class. On this Lipschitz rectangle a unique integrable boundary trace is characterized by the Gauss–Green formula for every C¹ test function, with outward signs − at t=0,x=0 and + at t=T,x=1. A boundary trace is not an arbitrarily assigned boundary value.

The source-premises section above was written before opening this note or its Lean.

Verdict: PASS

## Binder and hypothesis inventory

Every parameter and field of `IsBVRect.mk` is included; `SignedMeasure` is an upstream finite signed measure, not an unchecked project bundle.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| T : ℝ | standing | Time horizon; source interpretation is T>0. The note explicitly describes its totalized degenerate domain. |
| φ : SpaceTime → ℝ | source | A representative of the scalar L¹ function on Ω. |
| μt : SignedMeasure SpaceTime | source | Time derivative witness, extended by zero from Ω. |
| μx : SignedMeasure SpaceTime | source | Space derivative witness, extended by zero from Ω. |
| φ0 : ℝ → ℝ | source | Trace on t=0, up to a.e. equality. |
| φT : ℝ → ℝ | source | Trace on t=T, up to a.e. equality. |
| φL : ℝ → ℝ | source | Trace on x=0, up to a.e. equality. |
| φR : ℝ → ℝ | source | Trace on x=1, up to a.e. equality. |
| integrable | source | φ belongs to L¹(Ω). |
| carried_t | typing | Zero extension of a measure on Ω; prevents boundary/exterior mass. |
| carried_t.A : Set SpaceTime | typing | Arbitrary set in the zero-extension condition. |
| carried_t.MeasurableSet A | typing | Signed measures are compared on measurable sets. |
| carried_t.Disjoint A (openRect T) | typing | Restricts the condition to sets outside Ω. |
| carried_x | typing | Zero extension of the spatial derivative measure. |
| carried_x.A : Set SpaceTime | typing | Arbitrary set in the zero-extension condition. |
| carried_x.MeasurableSet A | typing | Measurable-set restriction. |
| carried_x.Disjoint A (openRect T) | typing | Exterior and boundary sets only. |
| integrable_initial | source | L¹ trace on the bottom side. |
| integrable_terminal | source | L¹ trace on the top side. |
| integrable_left | source | L¹ trace on the left side. |
| integrable_right | source | L¹ trace on the right side. |
| green_t | ruled | Gauss–Green used as the definition: person’s recorded decision, docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, 19 November 2026, question 7. |
| green_t.ζ : SpaceTime → ℝ | source | All global C¹ scalar test functions, as source Theorem 3.5. |
| green_t.ContDiff ℝ 1 ζ | source | Exactly the test-function regularity in that theorem. |
| green_x | ruled | Same recorded decision in docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md, Decisions, question 7. |
| green_x.ζ : SpaceTime → ℝ | source | All global C¹ scalar test functions. |
| green_x.ContDiff ℝ 1 ζ | source | Source regularity of these test functions. |
| z, x, t in the Gauss–Green integrals | typing | Bound integration variables in Ω or on its four sides. |

## Source against note and note against Lean

The source defines BV using distributional derivatives and then characterizes its traces by Gauss–Green. The note openly uses that equivalent characterization as the definition. For T>0, taking tests compactly supported inside Ω kills every boundary term, recovering the distributional derivative equations. Conversely, a source BV function has the finite derivative measures and integrable traces provided by the source trace theorem. Extending both measures by zero to the plane gives the two Lean identities for every C¹ test. These observations prove the equivalence, rather than only consistency in examples. No restriction to a smaller test class loses the distributional characterization: smooth compactly supported tests are included.

The time signs are + at T and − at 0; the spatial signs are + at 1 and − at 0, exactly as the outward normals require. `IntegrableOn` is explicit for φ and all four traces. The carried conditions quantify over every measurable exterior subset, so cancellation of positive and negative masses cannot hide boundary mass. Hence the Jordan positive and negative measures are carried by Ω too. Global C¹ functions and their first derivatives are bounded on the compact closure, making every displayed integral integrable. A finite Borel signed measure on Euclidean space is Radon, so the carrier does not omit the source's regularity of measures.

Definition-body verdict: PASS. Carrier/type verdict: PASS, including the explicitly stated extension to T≤0 as a syntactic predicate with no BV/trace uniqueness claim there. Representative-independence verdict: PASS for T>0: changing φ on a Lebesgue-null subset of Ω, or a trace on a side-null subset, preserves every identity. The derivative measures are uniquely determined by interior tests. Subtracting two Gauss–Green formulas and choosing boundary-localized tests determines the four traces a.e.; corners have zero side measure. Characterization verdict: PASS by the two directions above. Arbitrary-choice verdict: PASS: witnesses are explicit arguments, but the identities and support conditions prevent arbitrary derivatives or traces in the source regime.

Nonvacuity: φ=0 with zero measures and zero traces satisfies every field. For a nonzero example φ(t,x)=x has μt=0, μx=Lebesgue measure restricted to Ω, bottom/top traces x, left trace 0 and right trace 1. The note correctly warns that at T=0 bottom/top terms can cancel for arbitrary equal constants; it does not assert trace uniqueness on that degenerate domain. This is not a `HasCompactSupport` substitute, a claim of weak L¹ compactness, or a duality theorem. The definition faithfully packages the whole BV datum.

## Evidence and mechanical checks

The citation `almadehRankingMeanFieldPlanning2026` resolves in `bibliography/mfgv10_nn.bib` to the four-author preprint, and the registered local source is the `main.tex` read above. The checked source labels and lines agree with the note. I checked the misprint register; none of its five entries changes this definition. I did not read another system's comparison or the seeded expected verdicts. The authoritative Lean is `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`; this item has no separate target challenge.

The read-only `python3 tools/mfg.py coherence` run checked 686 notes. It reported no warning for these ABGU declarations, including no argument-free `Prop` warning. Its failure was an out-of-date built book edition; three task warnings concern a different paper and 331 upstream declarations lack notes globally. No build, proof certification, audit recording, approval, or Git write is claimed.
