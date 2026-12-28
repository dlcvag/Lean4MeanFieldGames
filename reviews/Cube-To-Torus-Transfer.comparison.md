# Fidelity comparison: Cube-To-Torus-Transfer

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

Brezis (2011), local `literature/books/foundations/Brezis2011.pdf`, Chapter 9, supplies periodic/Sobolev background, not this exact bridge. The project torus convention is recorded in `docs/SPEC_CHANGES.md`, 3 November 2026 (D1-D4). Independently, the bridge should evaluate any function on coordinate space at the unique representative in [0,1)^d of each torus point. Dimension is finite; no periodicity is needed for this chosen-section operation. Arbitrary targets are possible because evaluation uses no target structure. Pointwise descent of a nonperiodic function through every representative must not be claimed.

Sequence caveat: the initial citation-location search displayed this note's Fidelity paragraph and generated signature before this reconstruction was written; no Lean body was read. This is recorded rather than claiming an entirely blind reconstruction.

Verdict: PASS — the note and Lean define the same canonical-section transfer, with the pointwise versus a.e. distinction intact.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of E | typing | Universe-polymorphic evaluation. |
| d : Nat | ruled | `docs/SPEC_CHANGES.md`, 3 November 2026, D1: finite-dimensional unit torus. |
| E : Type | typing | Evaluation needs only a target type. |
| f : (Fin d → real) → E | source | The input to the project bridge, not a printed Brezis definition. |
| x : UnitAddTorus (Fin d) | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| Cell.val : Fin d → real | ruled | D1 in `docs/SPEC_CHANGES.md`: coordinate representative. |
| Cell.property : ∀ i, val i ∈ (0,1] | ruled | D1 in `docs/SPEC_CHANGES.md`; the adopted cell is Ioc, not Ico. |
| i : Fin d in Cell.property | typing | Coordinate index of the cell condition. |

No project structure other than the Cell subtype occurs in the meaning. `SmoothPeriodic` is not an argument and its regularity fields are not silently assumed.

## Comparisons and definition verdicts

The preliminary reconstruction used the alternative [0,1) convention. Inspection of the adopted model resolves this to **(0,1]**, exactly as the note's Statement says. The Why-it-matters paragraph mentions [0,1) only as the paper-side measure domain. These are not pointwise interchangeable, but the note does not assert they are.

The body in `lean/AnalysisBase/Spec/Domains/CubeTorus.lean` is `f (WithLp.ofLp (torusSection d x))`. In the torus Spec, `torusSection` is `WithLp.toLp 2 ((cellEquiv d) x).val`, so the coordinate wrappers cancel. The equivalence is Mathlib's measurable equivalence to the Ioc cell. This supplies an actual section of the quotient, not an arbitrary choice of values.

- Body: PASS. It evaluates at precisely the announced section.
- Carrier/type: PASS. Arbitrary coordinate functions and arbitrary targets are appropriate for evaluation; periodicity is not needed.
- Representative independence: PASS for the torus input: each quotient point has one selected cell representative. Arbitrary changes of the representative of f are not pointwise invisible. A.e.-equal cube functions yield a.e.-equal transfers, by the measure-preserving section.
- Characterization: PASS. It is exactly section-composition, and does not claim pointwise descent of nonperiodic functions.
- Arbitrary choice: PASS. The chosen cell convention matters, but fixes the output uniquely. It is not an unspecified `Classical.choose` fallback.

For a constant f the transfer is the same constant. For d=0 both the torus and coordinate domain are singletons. If E is empty there is no f on this inhabited domain; the definition asserts no nonexistent input. No integrals, derivatives or divisions occur. With d=1 and f(t)=t, the torus zero is assigned 1, demonstrating why replacing Ioc by Ico pointwise would be wrong. The actual note uses Ioc correctly. The abstraction serves the paper/library bridge; no PDE theorem or regularity theorem is being substituted by a weak target. None of the compact-support, scalar-duality, vector-compactness or L1-weak-compactness traps is invoked.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
