# Fidelity comparison by codex

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
SHA-256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`,
the registered authors' version. Section 2, lines 360–419, fixes the
Euclidean plane, its Lebesgue measure, boundary Gamma = boundary(Omega),
arclength ds, and the outward unit normal nu, defined arclength almost
everywhere on a Lipschitz boundary. The tangent is (-nu_2, nu_1).
Assumption A2 (lines 611–620) makes Omega a bounded simply connected
Lipschitz domain and takes an integrable signed boundary flux j with
integral zero. Its boundary primitive is fixed up to a chosen additive
constant. A3 (lines 726–740) fixes a W^{1,1} lifting psi_b of that primitive
with distributional TD² psi_b in L¹, where TD² psi = (2 psi_xy,
psi_xx - psi_yy). Zero trace means W^{1,1}_0, and M denotes finite
vector-valued Radon measures. These are source assumptions, not conclusions
inferred from the formalization.

The definition under review is the boundary measure ds (Section 2,
line 364), independent of parametrization, orientation and charts. In the
Euclidean plane it is one-dimensional Hausdorff measure restricted to
Gamma, with the normalization giving a line segment its Euclidean length.
The circle convention at lines 387–391 and 459 is ds = r dtheta. The
source's boundary almost-everywhere statements use this measure.

## Source against note; note against Lean

Verdict: PASS

The source uses ds on Gamma. The note defines its ambient measure H¹ and
explains that it is restricted to the boundary in applications. This is
an exact representation of the source's arclength, not a replacement by
planar Lebesgue measure. Both `IsOutwardNormal` and `smooth_optimality`
actually use `arclength.restrict (frontier (toPlane '' Omega))`.

Checked `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:389`:
`arclength : Measure Plane := Measure.hausdorffMeasure 1`.
`Plane` at line 285 is `EuclideanSpace ℝ (Fin 2)`, not `ℝ × ℝ` with its
supremum metric. Its challenge copy is textually identical.

Mathlib's normalization was checked in
`.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Hausdorff.lean:1103`
and `:1112`: `hausdorffMeasure_affineSegment` and
`hausdorffMeasure_segment` give the distance between the endpoints.
The library's `surfaceHausdorff 1` multiplies H¹ by the volume of the
one-dimensional unit ball divided by 2, hence by 2/2 = 1
(`lean/AnalysisBase/Spec/Sobolev/LipschitzTrace.lean:38`). There is no
missing normalization factor. In particular a diagonal segment from
(0,0) to (1,1) has measure sqrt(2), not 1; a Euclidean circle of radius
r has length 2*pi*r, matching the source's ds = r dtheta convention.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| No explicit binders or hypotheses in `arclength` | typing | It is a fixed measure, not a Prop or a hidden hypothesis. |
| `Plane = EuclideanSpace ℝ (Fin 2)` | standing | The source's Euclidean two-dimensional ambient space. |
| Hausdorff dimension parameter `1` | standing | Length of the one-dimensional boundary. |
| Borel measurable-space instance on `Plane` | typing | Supplies the measure's canonical measurable carrier. |

There are no fields of a project-defined structure in this closure and
no domain or rectifiability hypothesis secretly bundled into the measure.
Rectifiability belongs to its stated geometric interpretation, not to
existence of the ambient measure.

## Definition verdicts

- **Body: PASS.** One-dimensional Hausdorff measure with the correct
  length normalization is exactly arclength on rectifiable curves.
- **Carrier/type: PASS.** It is a measure on the Euclidean plane; restriction
  to Gamma is explicit at each boundary use. A global ambient measure
  need not be finite. Bounded Lipschitz boundaries have finite length by
  a finite graph cover of their compact boundary.
- **Representative independence: PASS.** No parameterization is selected.
  Hausdorff measure is intrinsic to the metric and invariant under rigid
  motions; orientation and overlaps in a chart cover do not change it.
- **Characterization: PASS.** On an injective Lipschitz curve, the length
  area formula identifies H¹ with the usual speed-weighted arclength.
  A Lipschitz boundary has local injective graph parametrizations, so this
  determines ds, not merely a measure consistent with some examples.
- **Arbitrary choice/junk: PASS.** No choice, derivative, integral, division
  or `toReal` occurs in the definition. Zero on lower-dimensional sets and
  infinity on sets of dimension greater than one are legitimate measure
  values, explicitly described in the note. They are not fallback values.

## Vacuity, readability, warnings and traps

The segment and circle checks above give nonzero finite examples. Empty
sets have measure zero, as required; nonrectifiable sets do not create
an asserted arclength formula outside the note's stated scope. There is
no weak target or added regularity hypothesis. The metric choice avoids
the relevant vector-space trap: a product sup norm would change lengths.
Compact support, scalar duality and weak compactness of L¹ do not enter.

`mfg.py coherence` returned `coherence: 1165 notes, 0 problems` and no
statement-specific or argument-free Prop warning. Its informational notice
about 447 upstream declarations without notes is project-wide. In
particular this argument-free declaration is measure-valued, not a Prop
standing for an unproved theorem. No other system's comparison was read.
The source citation and registered version hash were checked against
`paper_registry/AshrafyanGomes2026.toml` and
`bibliography/mfgv10_nn.bib:16356`.

## Form and scope verification

Validated this comparison with `mfg.py audit-form`. Only the three requested
comparison files were written. No audit record, approval record, source,
note, Lean file or git metadata was changed.
