# Fidelity comparison: Lagrangian growth

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction, written before reading the note or Lean

Source inspected directly: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`
and `main_arxiv.tex`. These two files agree on the definitions and assumptions
listed below. The model is autonomous and one dimensional: x belongs to [0,1],
momentum and velocity are real, and the space-time domain, when used, is
(0,T) × (0,1), T > 0. There is no arbitrary choice of a maximizer in these
source definitions.

Assumption `assump:L-growth` (main.tex lines 957–965) says there exist c>0 and
l>1, fixed for the chosen H, such that for every x∈[0,1] and every v∈R,
|D_v L(x,v)|≤c|v|^(l−1)+c. Both witnesses are independent of x and v. The
standing L is the negative-sign Legendre transform of H satisfying
`assump:H`; smoothness and superlinearity make its derivative meaningful.
The following remark derives an upper bound on L with a possibly enlarged c;
it is not a separate hypothesis of this assumption.

## Binder and hypothesis table

These are all fields of `HypothesisLGrowth` and all arguments of its constructor;
the two requested projections read their named fields from the last row.

| Binder or hypothesis | Classification |
|---|---|
| structure parameter `H : ℝ → ℝ → ℝ` | source |
| constructor `.mk` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| projection `.c` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| projection `.l` implicit parameter `H : ℝ → ℝ → ℝ` | source |
| field `c : ℝ` | source |
| field `l : ℝ` | source |
| field `c_pos : 0 < c` | source |
| field `one_lt_l : 1 < l` | source |
| field `bound : ∀ x∈[0,1], ∀ v, abs(DvL H x v) ≤ c*abs(v)^(l−1)+c` | source |
| `bound.x : ℝ` | source |
| `bound` membership hypothesis `x ∈ [0,1]` | source |
| `bound.v : ℝ` | source |
| `HypothesisLGrowth.c` bundle argument | typing |
| `HypothesisLGrowth.l` bundle argument | typing |
| unfolded `DvL` derivative variable `w : ℝ` | typing |
| unfolded `lagrangian` supremum variable `p : ℝ` | source |

## Comparison and definition components

Verdict: PASS

Source against note: Assumption 3 is exactly the derivative growth bound, with
one pair c,l uniform in x,v. There is no added bound on L, nor replacement by a
bound on H. Note against Lean: the structure has exactly these witnesses,
positivity restrictions and universal bound. The exponent is l−1; it is neither
integer-truncated nor l. At v=0, real exponentiation gives 0^(l−1)=0 because
l>1, matching the ordinary real power. The constructor has no hidden field.

- **Body: PASS.** The five fields reproduce the existence of admissible constants.
- **Carrier/type: PASS.** `Type` stores one choice of witnesses, with
  `Nonempty (HypothesisLGrowth H)` equivalent to the source existential assertion.
  This is explicitly stated as data in the note and accepted in DESIGN.md,
  question 8 and Decisions (19 November 2026).
- **Representative independence: PASS.** The function inputs are pointwise and
  equality of H on the strip fixes L and DvL there. There is no a.e. quotient.
- **Characterization: PASS.** Every inhabitant supplies the source pair of
  constants, and every source pair builds an inhabitant. The actual derivative
  interpretation is under the standing Hamiltonian assumption and the linked
  Lagrangian note's disclosed totalization.
- **Arbitrary choice/junk: PASS.** The caller supplies c,l; the definition does
  not use `Classical.choose` or claim unique constants. Projections return the
  supplied witnesses. Under Assumption 1, DvL is a genuine derivative.

Witness dependence: c and l may depend on H, but not on x or v. The bundle stores
them before either universal quantifier. Different valid bundles can have different
c and l, just as the source existential statement permits. The constants in the
lower-bound assumption are independent.

Vacuity check: H=p²/2 gives DvL=v and allows c=1,l=2, since |v|≤|v|+1.
Outside the Hamiltonian setting, H=0 gives a junk-totalized L=0 and DvL=0,
so the standalone growth predicate can hold without a meaningful Legendre
transform. This does not introduce a hidden assumption or change this factored
numeric predicate: the note links to the definition with its explicit fallback,
and the existence theorem assumes Assumption 1 separately. It would be wrong
to treat this bundle alone as regularity of L; neither the note nor its fields
does that. No integral or denominator occurs in the bound.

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
