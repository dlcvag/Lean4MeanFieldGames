# Fidelity comparison: Lagrangian lower bound

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction, written before reading the note or Lean

Source inspected directly: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`
and `main_arxiv.tex`. These two files agree on the definitions and assumptions
listed below. The model is autonomous and one dimensional: x belongs to [0,1],
momentum and velocity are real, and the space-time domain, when used, is
(0,T) × (0,1), T > 0. There is no arbitrary choice of a maximizer in these
source definitions.

Assumption `assump:low_bnd_L` (main.tex lines 972–978) says there exist c>0 and
κ>1, fixed for H, such that for every x∈[0,1] and every v∈R,
L(x,v)≥(1/c)|v|^κ−c. These witnesses do not depend on x or v, and need not be
the same constants as those in `assump:L-growth`. Standing H satisfies
`assump:H`, and L(x,v)=sup_p(-vp-H(x,p)); real powers here have nonnegative
base |v|. This is an additional superlinear coercivity condition on L.

## Binder and hypothesis table

These are every field and constructor argument; `c` and `κ` are the requested
projections, not new hypotheses.

| Binder or hypothesis | Classification |
|---|---|
| structure parameter `H : ℝ → ℝ → ℝ` | source |
| constructor `.mk` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| projection `.c` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| projection `.κ` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| field `c : ℝ` | source |
| field `κ : ℝ` | source |
| field `c_pos : 0 < c` | source |
| field `one_lt_κ : 1 < κ` | source |
| field `bound : ∀ x∈[0,1], ∀ v, abs(v)^κ/c−c ≤ lagrangian H x v` | source |
| `bound.x : ℝ` | source |
| `bound` membership hypothesis `x ∈ [0,1]` | source |
| `bound.v : ℝ` | source |
| `HypothesisLLowerBound.c` bundle argument | typing |
| `HypothesisLLowerBound.κ` bundle argument | typing |
| unfolded `lagrangian` supremum variable `p : ℝ` | source |

## Comparison and definition components

Verdict: PASS

Source against note: Assumption 4 has independent witnesses c>0,κ>1 and a
bound uniform in x,v; the note says exactly this. Note against Lean:
|v|^κ/c−c≤L is the same as the printed (1/c)|v|^κ−c≤L. The strict
c>0 field excludes division by zero. Real powers have nonnegative base |v|;
κ>1 includes all real exponents the source allows, and gives 0^κ=0.
The constructor adds no field, and the projections merely return c and κ.

- **Body: PASS.** The displayed bound and all five fields match the source.
- **Carrier/type: PASS.** The structure stores admissible witnesses; inhabitation
  is equivalent to the source existential assertion. The note explicitly describes
  this and cites the accepted DESIGN.md question 8 (Decisions, 19 November 2026).
- **Representative independence: PASS.** Only the pointwise strip restriction
  of H is used by the transform. No quotient representation is involved.
- **Characterization: PASS.** In the standing Hamiltonian setting each inhabitant
  is exactly a valid lower-bound pair, and conversely every source pair supplies
  the five fields. The linked Lagrangian convention is explicit on other inputs.
- **Arbitrary choice/junk: PASS.** No constant is selected internally. The
  projections depend on the supplied bundle as the source existential witnesses
  permit. In the source setting, L is a finite supremum by superlinearity. The
  positive denominator prevents a fallback that would weaken the coercive term.

Witness dependence: c and κ can depend on H and are chosen before x and v.
They cannot vary with x or v. No equality with the growth assumption's c is imposed.
Vacuity check: H=p²/2 gives L=v²/2, and c=2,κ=2 satisfies the bound for every v.
With these witnesses the source's upper- and lower-growth assumptions hold
together. In contrast H=0 gives the totalized L=0 and cannot satisfy this bound:
|v|^κ/c−c grows without bound for any c>0,κ>1. Thus the lower-bound requirement
cannot be made vacuous by a globally zero Legendre fallback.

## Evidence and checks

The citekey `almadehRankingMeanFieldPlanning2026` resolves in
`bibliography/mfgv10_nn.bib` to the four named authors and this title (2026).
The registry designates the local `main.tex` as the source; the relevant formulas
also agree with `main_arxiv.tex`. The existing misprint list contains no change
to these formulas. The corresponding bodies in
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`
and the independent `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`
were read and agree for the declarations audited here. No proof challenge is
claimed for this definition note.

Read-only `python3 tools/mfg.py coherence` returned exit 1 because the built book
edition is out of date. Its three task warnings concern the unrelated GPSM paper,
and it reports 331 upstream declarations without notes. It emitted no ABGU warning
and no argument-free `Prop` warning for this statement. The definitions inspected
contain no hidden fixed proposition. This is a fidelity review, not a new compilation
or kernel verification. No existing comparison or audit fixture was read.

The compact-support/density, scalar duality, vector-valued target-space and
L¹ weak-compactness traps do not occur in this definition. There is no weak
replacement theorem or conclusion witness to audit. All mathematical objects are
scalar and the hypothesis language is standard.
