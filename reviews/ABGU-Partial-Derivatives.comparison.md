# ABGU-Partial-Derivatives — Codex fidelity comparison

## Source premises recorded before opening the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, Problem 1
(lines 280–300), Problem 2 (334–343), Linking Lemma (494–511), and Definition
of BV (901–908). On Ω=(0,T)×(0,1), T>0, subscripts t and x denote ordinary
partial derivatives of scalar functions with the other coordinate fixed.
Classical potential/value functions have C² regularity on the closure and the
density has C¹ regularity. Weak derivatives of BV functions are instead measures
D_tφ,D_xφ; these must not be confused with classical partial derivatives.
For every differentiability point (t,x), f_t is the derivative at t of s↦f(s,x)
and f_x the derivative at x of y↦f(t,y). The paper does not prescribe a value at
nondifferentiability points or for arbitrary extensions beyond the rectangle.

## Binder table

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `partialT.T : ℝ` | typing | Specifies the rectangle for differentiation; source fixes the horizon. |
| `partialT.f : SpaceTime → ℝ` | source | The scalar function being differentiated, represented by a total extension. |
| `partialT.z : SpaceTime` | source | Evaluation point (t,x). |
| `partialX.T : ℝ` | typing | Specifies the same rectangle. |
| `partialX.f : SpaceTime → ℝ` | source | Scalar function. |
| `partialX.z : SpaceTime` | source | Evaluation point. |
| T>0 in the Statement's classical interpretation | standing | Positive planning horizon. |
| f∈C¹(Ω̄) in that interpretation | ruled | Owner's recorded decision of 19 November 2026 in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2 and Decisions: use ContDiffOn on the closed rectangle. |
| z∈Ω̄ in that interpretation | source | Source evaluations are on the rectangle and its sides. |

`SpaceTime`, `closedRect` and these definitions contain no project structures
with additional fields. The fixed coordinate directions (1,0), (0,1) are
notation, not quantified hypotheses.

## Source against note; note against Lean

Spec/Definitions.lean, lines 40–50, applies the within Fréchet derivative to
(1,0) and (0,1), exactly as in the Statement. This supplies the source's ordinary
partials in the interior and the within derivatives on the boundary, including
corners. On a positive rectangle the tangent directions span ℝ² at every point,
so the within derivative is unique. For C¹ functions its restriction to each
coordinate line gives the expected one-sided boundary derivative. Thus this
encoding has the ordinary mathematical meaning in the recorded source regime.
It is distinct from the measure derivatives of BV functions.

The pinned Mathlib `Analysis/Calculus/FDeriv/Defs.lean`, lines 148–156, defines
`fderivWithin` by choosing zero if zero is a derivative, otherwise choosing a
witness if a derivative exists, and using zero if none exists. This verifies
the note's specific T=0 example: f(t,x)=t restricts to zero on the segment,
so zero is a within derivative and both components returned are zero.

## Separate definition checks

- Body: PASS. Correct coordinate directions and correct domain dependence.
- Carrier/type: PASS. Real scalar functions on the plane represent functions
  on the rectangle; the valid interpretation explicitly requires a positive
  horizon and an evaluation point in that rectangle.
- Independence of representatives: PASS in the stated classical regime.
  Extensions equal on Ω̄ have the same unique within derivative at its points.
  This is not invariance under mere almost-everywhere equality of arbitrary
  functions; the note does not claim that.
- Characterization: PASS. The Statement explicitly states the zero fallback
  and makes its ordinary partial-derivative interpretation conditional. There
  is no claim that two arbitrary classical directional derivatives suffice
  for total differentiability, nor that this is a weak derivative.
- Arbitrary choice: PASS for the claimed interpretation. Mathlib internally
  uses `Classical.choose` when a nonzero derivative exists, but uniqueness on
  the positive rectangle makes the result independent of that choice. At
  T=0 a nonconstant restriction, such as f(t,x)=x, does not determine the
  time component of a derivative; the note explicitly disclaims a classical
  interpretation there. These values must not be used as physical derivatives.

For T=1 and f(t,x)=3t+2x the definitions give 3 and 2 everywhere on the closed
rectangle, including corners. At an interior nondifferentiability point of
f(t,x)=|t−1/2| the zero fallback is real and explicitly disclosed; no audited
source claim relies on it. No integrals or division appear. This concrete
notation is readable, and none of the compact-support, scalar-duality,
vector-target or L¹-weak-compactness traps is used.

Verdict: PASS — The within-derivative convention is recorded, uniquely represents the source derivatives in its stated regime, and the Statement discloses the fallback and degenerate-domain limitations.

## Mechanical checks and audit scope

`python3 tools/mfg.py coherence` was run without `--write` on 23 November 2026.
It emitted no warning for this statement and no nullary-Prop warning. Its exit
status was 1 because the built book edition is stale; the three task warnings
concern GPSM15/GPSM16, and its 331 missing upstream notes are a global notice.
These are not a passing repository-wide check. No build or audit-recording
command was run. The source hash is
`f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`.
The citekey `almadehRankingMeanFieldPlanning2026` resolves in
`bibliography/mfgv10_nn.bib` to this paper; the local registered source, not an
unverified arXiv version, is the comparison authority. The existing misprints
list contains no change to this definition. No other system's comparison or
seeded-test answer was read.
