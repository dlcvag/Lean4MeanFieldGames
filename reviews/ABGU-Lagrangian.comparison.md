# Fidelity comparison: Lagrangian and velocity derivative

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction, written before reading the note or Lean

Source inspected directly: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`
and `main_arxiv.tex`. These two files agree on the definitions and assumptions
listed below. The model is autonomous and one dimensional: x belongs to [0,1],
momentum and velocity are real, and the space-time domain, when used, is
(0,T) × (0,1), T > 0. There is no arbitrary choice of a maximizer in these
source definitions.

Equation `Legendre trans` (main.tex lines 262–265) defines, for every x∈[0,1]
and v∈R, L(x,v)=sup_{p∈R}(-vp-H(x,p)). The sign is negative vp. Under standing
Assumption `assump:H`, H and D_p H are C¹, H is superlinear in p at each x,
and D_pp H>0. These imply finite, uniquely attained supremum and the C¹
regularity of L and D_v L stated in Remark `rem:Lagrangian` (lines 424–447).
D_v L means the ordinary derivative in the unrestricted real velocity variable.
The supremum is not a selection of a maximizer; its value is unique.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| `lagrangian.H : ℝ → ℝ → ℝ` | source |
| `lagrangian.x : ℝ`, total extension of source x∈[0,1] | typing |
| `lagrangian.v : ℝ` | source |
| `lagrangian` supremum variable `p : ℝ` | source |
| `DvL.H : ℝ → ℝ → ℝ` | source |
| `DvL.x : ℝ`, total extension of source x∈[0,1] | typing |
| `DvL.v : ℝ` | source |
| `DvL` derivative variable `w : ℝ` | typing |

Neither declaration has a hypothesis argument or structure field. Assumption 1
is the source's standing domain of mathematical interpretation, not an omitted
field of either Lean definition. The note explicitly states its conventions on
all other inputs.

## Comparison and definition components

Verdict: PASS

Source against note: the negative sign in −vp−H is correct. The Statement
explicitly identifies the supremum's zero fallback and the derivative's zero
fallback; the Fidelity section confines their source interpretation to Assumption 1
and x∈[0,1]. It therefore does not silently claim an extended-real Legendre
transform for arbitrary H. Computing these functions from H is expressly accepted
in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 3 and Decisions
(19 November 2026).

Note against Lean: real `iSup` takes the supremum of the nonempty range over p,
with the documented unbounded-range convention, and `deriv` is taken in velocity,
not in x. In the pinned Mathlib, `ciSup_of_not_bddAbove` reduces an unbounded
indexed supremum to `sSup ∅`, which is zero for reals. This verifies the stated
convention directly rather than assuming it from the prose.

- **Body: PASS.** The two bodies are exactly the stated supremum and velocity
  derivative, including both explicit totalization conventions.
- **Carrier/type: PASS.** A real-valued total extension is adequate on the stated
  finite, smooth source domain; no positive-infinity value is asserted there.
- **Representative independence: PASS.** L at x depends only on the function
  p↦H(x,p), and DvL on the resulting function v↦L(x,v). Equal pointwise strip
  restrictions give equal outputs there. No quotient representative is involved.
- **Characterization: PASS.** Under Assumption 1 the supremum is a genuine finite
  Legendre value and the derivative exists. Outside that setting the note explicitly
  describes a formal extension, not the paper's analytic transform.
- **Arbitrary choice/junk: PASS on the stated source domain.** No maximizer is
  selected. The explicitly documented fallback is arbitrary analytically but cannot
  occur under the source assumptions, as the argument below shows.

Independent analytic check: for fixed x and v, superlinearity makes
−vp−H(x,p) tend to −∞ at both ends. Continuity gives a maximum on a compact
interval; DppH>0 makes the maximizer unique. It solves DpH(x,p)=−v. The
positive derivative and C¹ regularity give a C¹ local inverse in (x,v), and the
envelope calculation gives DvL=−p. This proves that neither fallback operates
in the source setting. For H=p²/2, the maximizer is p=−v, L=v²/2, and DvL=v.

Adversarial boundary check: for H=0 and v≠0 the ordinary supremum is +∞,
whereas this Lean L is zero. This is not a counterexample to the note because its
Statement expressly says so; H=0 also violates the source's standing Assumption 1.
There is no integral or division in these bodies. The note is readable about the
restriction and does not claim this extension equals the source outside it.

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
