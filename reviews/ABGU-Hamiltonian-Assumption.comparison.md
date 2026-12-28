# Fidelity comparison: Hamiltonian assumption

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction, written before reading the note or Lean

Source inspected directly: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`
and `main_arxiv.tex`. These two files agree on the definitions and assumptions
listed below. The model is autonomous and one dimensional: x belongs to [0,1],
momentum and velocity are real, and the space-time domain, when used, is
(0,T) × (0,1), T > 0. There is no arbitrary choice of a maximizer in these
source definitions.

Assumption `assump:H` (main.tex lines 412–421) assumes H:[0,1]×R→R,
H and its momentum derivative D_p H are C¹ on the closed strip. For every
x∈[0,1], H(x,p)/|p| tends to +∞ as |p| tends to infinity, and for every real
p, D_pp H(x,p)>0. The limit is pointwise in x; no uniform-in-x coercivity
constant is printed. The source permits x-dependent H but no time dependence
in this version.

## Binder and hypothesis table

Constructor `HypothesisH.mk` has exactly the two parameters and five fields
listed below; its fields contain the quantifiers shown separately. There is no
extra packaged premise.

| Binder or hypothesis | Classification |
|---|---|
| `H : ℝ → ℝ → ℝ` | source |
| `DpH : ℝ → ℝ → ℝ`, represented explicitly rather than derivative notation | typing |
| `contDiffOn_H : ContDiffOn ℝ 1 (uncurry H) ([0,1] × ℝ)` | source |
| `hasDerivAt_p`, identifying `DpH` with the actual momentum derivative | source |
| `hasDerivAt_p.x : ℝ` | source |
| `hasDerivAt_p` membership hypothesis `x ∈ [0,1]` | source |
| `hasDerivAt_p.p : ℝ` | source |
| `hasDerivAt_p` lambda variable `q : ℝ` | typing |
| `contDiffOn_DpH : ContDiffOn ℝ 1 (uncurry DpH) ([0,1] × ℝ)` | source |
| `superlinear` limit hypothesis | source |
| `superlinear.x : ℝ` | source |
| `superlinear` membership hypothesis `x ∈ [0,1]` | source |
| `superlinear` limit variable `p : ℝ` | source |
| `DppH_pos` strict positivity hypothesis | source |
| `DppH_pos.x : ℝ` | source |
| `DppH_pos` membership hypothesis `x ∈ [0,1]` | source |
| `DppH_pos.p : ℝ` | source |
| `DppH_pos` lambda variable `q : ℝ` | typing |

## Comparison and definition components

Verdict: PASS

Source against note: the five clauses reproduce Assumption 1, including pointwise
rather than uniform superlinearity. Taking `DpH` as data introduces no freedom on
the strip, because `HasDerivAt` uniquely identifies it. The source domain is a
closed strip; the total-function convention changes no values used by the source.
The explicit derivative certificate is the meaning of the source notation, not
an additional regularity requirement.

Note against Lean: `cocompact ℝ` is precisely escape from every compact interval,
so its limit is the two-sided condition as |p|→∞, with x quantified outside the
limit. Both regularities are joint `ContDiffOn`, not merely separate continuity.
The momentum line at fixed x stays inside the strip even at x=0 or x=1. All p
are included in the derivative and strict-positivity fields.

- **Body: PASS.** The five fields match the five mathematical clauses. The
  constructor simply assembles them; no hidden conclusion is assumed.
- **Carrier/type: PASS.** A proposition on two total scalar functions represents
  the source predicate. Only x∈[0,1] is inspected, so extending H in x is immaterial.
- **Representative independence: PASS.** These are pointwise C¹ functions, not
  a.e. equivalence classes. Equal strip restrictions give the same predicate;
  momentum derivatives do not consult H outside the strip.
- **Characterization: PASS.** A source H determines DpH on the strip; any pair
  satisfying the structure has that genuine derivative and precisely the source
  conditions. Unconstrained extensions outside the strip are harmless.
- **Arbitrary choice/junk: PASS.** There is no choice of a derivative. Positive
  `deriv` excludes its zero fallback; the C¹ condition already gives the derivative.
  H(x,p)/|p| at p=0 is irrelevant to the cocompact limit.

Vacuity check: H(x,p)=p²/2, DpH(x,p)=p satisfies all five conditions. Its ratio
is |p|/2 away from zero and DppH=1. Thus the assumptions do not exclude the
paper's basic quadratic model. The recorded owner decision in
`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Decisions (19 November 2026),
also confirms the closed-set regularity interpretation; no extra generalization
from plan.md section 14 is being used.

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
