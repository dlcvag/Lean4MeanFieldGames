# Fidelity comparison: Cube-Torus-Extended-Lp-Norm

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

Brezis (2011), local `literature/books/foundations/Brezis2011.pdf`, Chapter 4, supplies Lp background (classical exponents 1 through infinity), not this exact project lemma. For a measure-preserving bijection between the torus and a half-open unit cube, the integral of the pth power of the norm, for every finite p>0, and the essential supremum must agree. Measurable functions into a normed target suffice, without completeness or finite dimension. The p=0 convention must be distinguished from a support-measure functional. This is an independently reconstructed measure-transport statement, not an attributed Brezis theorem.

Sequence caveat: the initial citation-location search also displayed the note's Fidelity sentence about p=0 before this source reconstruction was written. No Lean definition or proof had been opened at that point; the later comparison checked that sentence against the pinned upstream definition rather than treating it as a source premise.

Verdict: FAIL — the note omits Mathlib's measurability-first infinity branch and gives a false universal p=0 convention. Preserve the Lean equality and correct the human description of all exponent branches.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| target universe | typing | Universe polymorphism. |
| d : Nat | ruled | D1, `docs/SPEC_CHANGES.md`, 3 November 2026. |
| E : Type | typing | Carrier for the normed group. |
| NormedAddCommGroup E | ruled | `plan.md` section 14: norm estimates need only normed targets; proof sketch below. |
| f : (Fin d → real) → E | source | Arbitrary function in the advertised project bridge. |
| p : ENNReal | ruled | `plan.md` section 14: shared measure/Lp transport, including low exponents; proof below covers all p. |
| i : Fin d in the cube | typing | Product coordinate. |
| Cell.val : Fin d → real | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| Cell.property : ∀ i, val i ∈ (0,1] | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| i : Fin d in Cell.property | typing | Coordinate index. |

No measurability hypothesis is present. That omission matters to the note's claimed formula, not to the truth of the Lean equality.

## Comparison and counterexample

The transport equality in `lean/AnalysisBase/Domains/CubeTorus.lean` is sound. However, the note's Statement and Fidelity both assert `eLpNorm f 0 μ = 0` **for every f**. The pinned definition in `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean`, lines 89-100, first tests `AEStronglyMeasurable f μ`. If false, it returns infinity at **every** p. Only inside the measurable branch does p=0 return zero. `Basic.lean`, lines 79-80, correspondingly requires an `AEStronglyMeasurable` hypothesis for `eLpNorm_exponent_zero`.

**Counterexample to the note.** Let d=1, E=real, and choose a Vitali non-Lebesgue-measurable set A in [0,1). Set f(x)=1_A(x_0), extended to coordinate space. It is not a.e. strongly measurable for Lebesgue measure restricted to the cube: such measurability would make A measurable in the Lebesgue completion by taking the inverse image of (1/2,infinity). Therefore the pinned `eLpNorm_of_not_aestronglyMeasurable` gives `eLpNorm f 0 μ = infinity`, not zero. The section is a measurable isomorphism modulo null boundary faces, so its transfer has the same failure of strong measurability. The actual equality is infinity=infinity. At positive finite p the note's unqualified power-integral formula is likewise missing the measurability branch; at p=infinity the raw essential supremum of this indicator is bounded by 1, whereas `eLpNorm` is infinity.

This is a counterexample to the human specification, not a claimed refutation of the compiled theorem. The note's constant-function example is correct but does not establish its universal assertion.

## Generality, dependence and other checks

**Independent proof sketch.** The canonical section is a measurable embedding with pushforward equal to the cube measure. It transfers a.e. strong measurability in both directions. If that fails, both norms are infinity. Otherwise the p=0 values are zero, the finite positive p values agree by change of variables for the nonnegative norm power, and the infinity values agree by transport of a.e. upper bounds. This argument needs neither completeness nor a scalar action, and establishes the section-14 generality. The adopted Ioc section and Ico integration cube differ on null faces only. No constant or witness can depend on extra data: this is an exact equality for each d,E,f,p.

For f=1 and p>0 both norms equal one, and for measurable f and p=0 they equal zero. Thus ordinary cases are meaningful and endpoints were not excluded. No duality, compact-support, weak L1 subsequence or vector-reflexivity assertion occurs. The source is background only, as stated; the failure is the note-to-pinned-Lean convention. The target is a transport lemma, not a replacement for a PDE theorem.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
