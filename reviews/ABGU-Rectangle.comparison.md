# ABGU-Rectangle — Codex fidelity comparison

## Source premises recorded before opening the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, lines 280–300,
Problem 1, and lines 334–343, Problem 2. The time horizon is fixed and positive,
the state lies in the interval [0,1], and Ω=(0,T)×(0,1), with coordinates ordered
(time,state). Its closure is [0,T]×[0,1]; its boundary comprises the two temporal
and two lateral edges, including corners. T>0 is a standing horizon convention,
not a universal assertion about degenerate rectangles. Every occurrence of
"in Ω" quantifies over open-rectangle points; the Dirichlet condition quantifies
over boundary points. These sets have no Hamiltonian or density dependence.

## Binder table

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `SpaceTime` has no explicit arguments; its two real coordinates | typing | Concrete realization of the paper's ordered pair (t,x). |
| `closedRect.T : ℝ` | source | Time horizon; total definition extends to T≤0 with the behavior explicitly described in the Statement. |
| `openRect.T : ℝ` | source | The same time horizon. |
| `boundaryRect.T : ℝ` | source | The same time horizon. |
| T>0, in the Statement's closure/frontier assertion | standing | Positive planning horizon. |

There are no project structure fields or further hypotheses hidden in these
four definitions. Set membership has its usual product, interval and difference
meaning; it is not an extra assumption.

## Source against note; note against Lean

The Statement matches `SpaceTime := ℝ × ℝ`, `Icc 0 T ×ˢ Icc 0 1`,
`Ioo 0 T ×ˢ Ioo 0 1`, and their difference in Spec/Definitions.lean,
lines 27–39. The challenge has the same definition bodies. Both coordinate
order and all endpoints agree. For T>0, closure of each nonempty open interval
is the closed interval, and closure commutes with this finite product; the
frontier is therefore exactly the stated difference. At T=0 the open set is
empty and the closed set is a segment; for T<0 both sets are empty. The note
expressly distinguishes these from the source's positive-horizon geometry.

## Separate definition checks

- Body: PASS. The four formulas are exact.
- Carrier/type: PASS. Real coordinate pairs and sets of them match the concrete
  geometry. Extending a set definition to all real T is explicitly disclosed.
- Independence of representatives: PASS. These are ordinary points and sets,
  with no quotient representatives. Functions used on a rectangle are compared
  by restriction to that rectangle.
- Characterization: PASS. In the source regime T>0 these are precisely Ω,
  its closure and its boundary, not merely sets that satisfy some boundary
  properties. The note does not identify the degenerate segment with the
  closure of the empty open set.
- Arbitrary choice: PASS. No choice operation, derivative, integral or division
  occurs in these bodies.

Vacuity is controlled at theorem level by T>0; for T=1 the open rectangle contains
(1/2,1/2). Readability is standard Cartesian geometry. This is a definition, not
an omitted PDE target. Compact-support, scalar-duality, vector-target and
L¹-weak-compactness traps are not invoked.

Verdict: PASS — The definitions and their explicitly stated degenerate cases agree with Lean and with the paper on its positive-horizon domain.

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
