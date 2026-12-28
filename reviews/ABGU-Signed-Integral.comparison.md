# ABGU-Signed-Integral — Codex fidelity comparison

## Source premises recorded before opening the note or Lean

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, Definition
1.4 (370–381), Definition of BV (901–908), and Gauss–Green formula (910–920).
The derivative components D_tφ,D_xφ of φ∈BV(Ω) are finite signed Radon
measures on Ω. Integration of a real test coefficient f against μ means its
ordinary signed-measure integral: ∫f dμ⁺−∫f dμ⁻, requiring integrability
against the total variation. In the weak-solution formula the coefficients
come from C¹ tests on the compact closure with positive spatial derivative;
the Hamiltonian assumptions make those coefficients continuous and bounded.
No integral is asserted to exist for arbitrary nonintegrable coefficients.
Changing f on a |μ|-null set must not change the integral; a Lebesgue-null
change alone need not preserve a singular-measure integral.

## Binder table

| Binder or hypothesis | Classification | Source correspondence |
|---|---|---|
| `ν : SignedMeasure SpaceTime` | source | Finite signed derivative measures of the source; this helper accepts any finite signed measure. |
| `f : SpaceTime → ℝ` | source | Real integrand. |
| `z : SpaceTime` in the positive-part integral | typing | Bound integration variable. |
| `z : SpaceTime` in the negative-part integral | typing | Bound integration variable. |
| Integrability for ν⁺ and ν⁻, in the Statement's ordinary-integral interpretation | source | Exactly integrability against total variation. |

No project-defined bundle is used beyond the coordinate alias `SpaceTime`.
The finiteness of Mathlib SignedMeasure and its Jordan parts is part of the
upstream carrier, not an extra user-supplied hypothesis.

## Source against note; note against Lean

Spec/Definitions.lean, lines 159–162, integrates against the positive Jordan
part and subtracts the integral against the negative part. These are measures
on all space-time. In the BV formulation their carrying condition makes these
whole-space integrals equal the paper's integrals on Ω. The sign and ordering
agree. Finiteness of the Jordan parts is encoded in Mathlib's
`MeasureTheory/VectorMeasure/Decomposition/Jordan.lean`.

The Statement explicitly distinguishes the true integral, for integrable f,
from its separate Bochner defaults outside that domain. It even gives the
counterexample of 1/x on the unit open square, for which the positive integral
is infinite while the helper returns zero. This warning is in the Statement
itself, satisfying the Review rules of plan.md §7.

## Separate definition checks

- Body: PASS. Correct Jordan positive-minus-negative expression.
- Carrier/type: PASS. Signed measures are finite; the scalar codomain is real,
  with the nonintegrability totalization expressly stated.
- Independence of representatives: PASS. Jordan decomposition is unique as a
  pair of measures. If f=g almost everywhere for |ν|, the two integrals agree
  individually, including integrability status. Lebesgue-a.e. equality alone
  would not suffice for singular ν; none is claimed.
- Characterization: PASS. When ∫|f|d|ν|<∞, both Jordan-part integrals exist and
  this is exactly integration against ν. Bounded continuous coefficients on
  Ω̄ are integrable against finite measures carried by Ω, as used by the paper.
- Arbitrary choice: PASS within the explicit convention. Jordan decomposition
  may be selected using existence internally, but uniqueness removes arbitrary
  mathematical dependence. Zero for a nonintegrable part is a disclosed default,
  not represented as the source's genuine integral.

For ν=δ_(1/2,1/2) and f=1, the result is 1; for −ν it is −1; for ν=0 it is 0.
These nonzero controls check orientation and rule out an identically-zero
helper. No source theorem is replaced by a weak target. This is scalar
integration against a given measure, not a claim that (L∞)*=L¹. Neither
compact support on a restricted measure nor L¹ weak sequential compactness is
assumed, and no vector-target issue arises.

Verdict: PASS — The helper is exactly signed integration on its stated integrability domain and explicitly identifies the values elsewhere as conventions.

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
