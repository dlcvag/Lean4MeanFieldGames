# Fidelity comparison: Mathlib-Lp

## Source premises reconstructed first

The source is the pinned Mathlib upstream documentation, specifically the module
docstring of `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean` (paths to Mathlib
below are relative to `.lake/packages/mathlib/`). This upstream-definition note
has no bibliography sources (`sources: []`); there is no cited literature theorem
to reconstruct. The local `literature/` directory is absent; the shared literature
collection was located, but is not a source cited by this note.

Before reading the definition body or the full note: for a measure space
`(α, μ)`, target `E`, and exponent `p`, take equivalence classes modulo equality
almost everywhere of measurable functions into `E`, retaining exactly those with
finite extended Lp seminorm. The measure and functions are arbitrary; neither a
finite measure nor probability normalization is stipulated. The module describes
an additive subgroup, so the target must support addition, negation and a norm.
The normed-space assertion is restricted to `1 ≤ p`; completeness of the target
must be checked before interpreting the introductory completeness claim.
The source's pointwise coercion is a representative, and identities involving
that coercion are asserted only almost everywhere. No extremizer or duality
theorem is part of this definition.

This reconstruction was written before opening the full note and declaration.
A preliminary citation search also exposed the note's endpoint remarks; these
were not used as independent evidence for the source's meaning.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| Universe levels of α and E | typing | No mathematical size restriction. |
| α | source | Arbitrary domain. |
| E | source | Arbitrary target. |
| m : MeasurableSpace α | source | Measurable sets of the measure space. |
| NormedAddCommGroup E | source | Target has a genuine norm and additive group structure. |
| p : ENNReal | source | Every exponent from zero through infinity. |
| μ : Measure α | source | Arbitrary measure; the default argument is notation, not a restriction. |
| f : α →ₘ[μ] E | source | A class represented by an a.e. strongly measurable function. |
| eLpNorm f p μ < ∞ | source | Exact membership condition. |
| Fact (1 ≤ p), for the normed-group assertion | source | Includes infinity and excludes the subunit range. |
| CompleteSpace E, for completeness | source | Required only for the conditional completeness assertion. |
| 𝕂 : Type and NormedField 𝕂, for scalar structure | source | The additional scalar field in the note. |
| NormedSpace 𝕂 E, for scalar structure | source | Compatible action on E. |
| AddSubgroup.carrier | source | The displayed set of finite-seminorm classes. |
| AddSubgroup.zero_mem' | source | Zero has finite seminorm. |
| AddSubgroup.add_mem' (all f, g satisfying membership) | source | Sum of two finite-seminorm classes has finite seminorm. |
| AddSubgroup.neg_mem' (all f satisfying membership) | source | Negation preserves membership. |

There are no project-defined structures in this declaration. The subgroup fields
above are upstream, but are included to expose all bundled closure obligations.
The ambient AEEqFun quotient requires a.e. strong measurability and identifies
representatives exactly by a.e. equality; these are not extra hypotheses on μ.

## Source against note; note against Lean

The body at `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:89` is exactly
`carrier := { f | eLpNorm f p μ < ∞ }`. Its closure proofs use zero, addition,
negation and a.e. invariance of eLpNorm. The note's domain, target, measure and
exponent match every binder. Its linked AEEqFun carrier and final Fidelity
paragraph make the strong measurability convention explicit; this is not a
space of all pointwise functions.

`Lp.instNorm`, `instDist` and `instEDist` are unconditional
(`Basic.lean:221`–229). `instNormedAddCommGroup` requires `Fact (1 ≤ p)`
(`Basic.lean:402`), as does `instNormedSpace` (`Basic.lean:477`). The note's
subunit remark describes these raw Lean structures, not a claim that the
usual triangle inequality holds for p below one. No canonical topology is
provided there for subunit p. It does not deny the mathematical possibility
of equipping the space with a quasi-norm topology.

`Mathlib/MeasureTheory/Function/LpSpace/Complete.lean:387` supplies completeness
under precisely `CompleteSpace E` and `Fact (1 ≤ p)`. There is no finite-measure,
sigma-finiteness or completeness-of-the-scalar-field hypothesis hidden here.
The Banach assertion is read with the note's preceding p ≥ 1 condition.

## Separate definition verdicts

- Body: PASS. Exact finite-eLpNorm membership, including both endpoints.
- Carrier/type: PASS. An AddSubgroup of AEEqFun, used as its subtype of elements;
  the note explicitly distinguishes the subgroup construction from its normed
  structures. NormedAddCommGroup is sufficient without a vector-space structure.
- Independence of representatives: PASS. `AEEqFun.mk_eq_mk`, `coeFn_mk` and
  `eLpNorm_congr_ae` identify equal classes and give the same extended seminorm.
- Characterization: PASS. Every eligible class belongs, and membership implies
  finite seminorm; there is no smaller chosen family or one-way surrogate.
- Arbitrary choice: PASS. `AEEqFun` chooses a strongly measurable representative
  (`Mathlib/MeasureTheory/Function/AEEqFun.lean:135`), but both membership and norm
  are invariant under replacing it by an a.e. equal representative. No pointwise
  representative is claimed canonical.

## Vacuity, junk values, readability and traps

Zero supplies an element for every μ and p. On a one-point probability space
with E = ℝ, constant one supplies a nonzero element for every positive p,
including infinity. Thus this is not an empty carrier or an impossible premise.
For μ = 0 the collapse of all classes is the intended a.e. quotient.

`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92` first tests a.e. strong
measurability and gives infinity otherwise; inside AEEqFun that test always
passes. Only there does p = 0 give zero for every class, exactly as stated.
At infinity the definition uses essential supremum, not `p.toReal = 0` as an
ordinary exponent. For positive finite p it uses the extended integral power
formula. Taking `ENNReal.toReal` does not discard infinity on this carrier,
since membership excludes infinity. There is no junk Bochner integral,
derivative or division-by-zero argument. The p = 0 zero norm is a raw Norm
structure, not a separating normed-group structure.

All assumptions have standard mathematical readings, and general measures and
normed targets serve the cited Lp uses under plan.md section 14. This is a full
upstream definition, not a weak substitute for a duality or compactness theorem.
It asserts neither (L∞)* = L1, weak sequential compactness of bounded L1 sets,
nor any compact-support density claim. Completeness is appropriately conditional
on the target. There are no existential constants or witnesses with restricted
dependence to audit.

## Mechanical checks and verdict

`mfg.py coherence` completed with 1443 notes and zero problems, and printed no
warnings (including no argument-free Prop warning for this declaration). Its
364 uncovered upstream declarations are a project-wide informational count,
not a warning attached to either audited note. No challenge is associated with
this definition. This was a source inspection, not a new Lean build.

Verdict: PASS

The prose, carrier and endpoint conventions agree with the pinned upstream
implementation, with the normed and complete structures correctly qualified.
The comparison's form was checked with `mfg.py audit-form`.
