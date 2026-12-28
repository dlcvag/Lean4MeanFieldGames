# ABGU-Stationary-Example-Data — Codex fidelity comparison

## Source premises recorded before opening the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, Example
`ex:smooth_construction`, lines 677–808, specifically 790–808. Fix T=1 and
Φ(x)=(8−3x)x/5 on [0,1]. Set φ(t,x)=Φ(x), m(t,x)=8/5−6x/5, v=0, u=0,
and W(x)=Φ(x). The autonomous Hamiltonian is H(x,p)=p²/2+(8−3x)x/5 for
each x∈[0,1] and p∈ℝ. Initial and terminal densities both equal this m.
It is smooth, at least 2/5 on [0,1], and has integral one. There are no free
example parameters, arbitrary choices, or a time-dependent Hamiltonian in
this stationary instance. The subsequent sinusoidal example is a different
example and is not part of these data.

## Binder table

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `exampleH.x : ℝ` | source | Spatial argument; the source uses x∈[0,1], with the same polynomial defining a total extension. |
| `exampleH.p : ℝ` | source | Momentum, quantified over all real values. |
| `exampleDensity.x : ℝ` | source | Spatial density argument; positivity is only asserted on [0,1]. |

There are no additional parameters, structure fields, or hypotheses. T=1
belongs to the example's theorem, not these time-independent functions.

## Source against note; note against Lean

Spec/Definitions.lean, lines 237–241, gives precisely p²/2+(8−3x)x/5 and
8/5−(6/5)x. The denominators and precedence agree with the source display.
The source's stationary potential is Φ(x)=(8−3x)x/5, hence differentiating gives
Φ′=8/5−6x/5. Integrating on [0,1] gives 8/5−3/5=1, and the minimum density is
2/5 at x=1. `exampleH` has momentum derivative p and second derivative 1.
These calculations also supply a nonvacuous data set for the classical setup.

There is a minor provenance error outside the Statement: the Fidelity section
asks whether the explicit instance, described as "ours", is acceptable. The
registered `main.tex` actually prints this exact instance at lines 790–808.
It is not an invented specialization of an unspecified example. This stale
question does not alter either mathematical definition, and this comparison
records the correct source attribution. DESIGN.md question 5 and Decisions
also record the owner's selection of the stationary example as a target.

## Separate definition checks

- Body: PASS. Both explicit formulas agree term by term.
- Carrier/type: PASS. Real-valued polynomial functions; their total extensions
  introduce no singularity. The density need not be positive outside [0,1],
  and no such claim appears in the Statement.
- Independence of representatives: PASS. Explicit functions, with no quotient
  or chosen representative.
- Characterization: PASS. These are exactly the source's stationary data, not
  merely some data compatible with an existence claim.
- Arbitrary choice: PASS. Fixed coefficients and division by the nonzero
  numerals 2 and 5; no supremum, derivative default, integral default or choose.

The formulas are readable and have no free constants or witnesses whose
allowed dependence could drift. This data definition does not purport to be
the time-dependent example or an existence theorem. The four known traps in
plan.md §7 are not used.

Verdict: PASS — The mathematical data match the printed stationary instance exactly; the Fidelity section's attribution of the instance to the project is stale prose.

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
