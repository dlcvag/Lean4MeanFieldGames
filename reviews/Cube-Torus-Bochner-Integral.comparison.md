# Fidelity comparison: Cube-Torus-Bochner-Integral

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

Brezis (2011), local `literature/books/foundations/Brezis2011.pdf`, Chapter 4, comments §4.5 item 4 (pp. 116-117), treats measurable integrable functions into a Banach space. It does not state this project bridge lemma. Independently, with normalized Haar measure on the unit torus and Lebesgue measure on a fundamental unit cube, a canonical section should preserve the Bochner integral of every integrable function. Closed versus half-open faces differ on a null set. A classical integral must have an integrability guard; arbitrary nonintegrable inputs must not acquire an asserted classical integral via Lean's zero convention.

Verdict: PASS — the equality and its totalization conventions match Lean, and its non-vacuous classical regime is explicitly delimited.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| target universe | typing | Universe polymorphism. |
| d : Nat | ruled | Unit-torus convention D1, `docs/SPEC_CHANGES.md`, 3 November 2026. |
| E : Type | typing | Carrier of the normed target. |
| NormedAddCommGroup E | ruled | `plan.md` section 14, normed targets for shared integration; proof sketch below covers this generality. |
| NormedSpace real E | ruled | `plan.md` section 14, real vector-valued integration. |
| f : (Fin d → real) → E | source | Arbitrary input of the explicitly totalized project lemma. |
| x : UnitAddTorus (Fin d), left integral binder | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| x : Fin d → real, right integral binder | standing | Coordinate-space Lebesgue measure. |
| i : Fin d in the cube definition | typing | Product-cell coordinate. |
| Cell.val : Fin d → real | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| Cell.property : ∀ i, val i ∈ (0,1] | ruled | D1 in `docs/SPEC_CHANGES.md`. |
| i : Fin d in Cell.property | typing | Coordinate index. |

There is no Completeness, Integrable, periodicity or measurability hypothesis in the statement. None is smuggled into a bundle.

## Source against note; note against Lean

This is correctly identified as a project transport lemma, not a Brezis theorem. Its mathematical content is usual Bochner change of variables on the Banach/integrable regime. The note's Statement **expressly describes** both zero fallbacks, including incomplete targets. Thus the missing hypotheses do not silently turn a claimed genuine integral into a junk identity: the broader operation itself is the object stated. The earlier source reconstruction's integrability requirement applies when calling the integrals classical, and the note makes exactly that distinction.

The Lean theorem in `lean/AnalysisBase/Domains/CubeTorus.lean` has precisely the displayed quantifiers and measures. The section lands in (0,1]^d; the equality with [0,1)^d is an equality of restricted measures, not a pointwise identification of boundary values. `torusMeasure` is normalized product Haar measure. There is no unmentioned scale or Jacobian.

**Independent proof sketch for the section-14 generality.** The section is a measurable embedding whose pushforward is restricted Lebesgue measure on the Ioc cube. The symmetric difference with the Ico cube is null, also when d=0 (then both are the singleton). Hence strong measurability and integrability transfer in both directions. For Banach E and integrable f, simple-function approximation and change of variables give equality of Bochner integrals. If f is not integrable, both sides are zero by the same transfer equivalence. If E is incomplete, the pinned `Integral/Bochner/Basic.lean` definition makes both integrals zero before the integrability branch. This proves the announced totalized statement for every real normed space.

## Dependence, vacuity and traps

There are no existential constants or witnesses: both sides depend only on d, E and f, with the fixed normalized measure convention. Constant f=c in E=real gives c on both sides, so the theorem is not identically vacuous. The note's example 1/x on (0,1), extended by zero, gives zero on both sides only by nonintegrability; this is explicitly not a classical integral. Its incomplete-target example is also correct in the pinned Mathlib version.

The referenced `cubeToTorus_integrable_iff` supplies the needed guard for applications. This result by itself proves neither integrability nor a weak PDE identity. The normed-space assumptions are readable and used; no reflexivity, duality or compactness is claimed. Boundary support and L1 weak sequential compactness are irrelevant. The bridge target is complete at its advertised scope; absence of an independent challenge is disclosed and is not a claim of challenge checking.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
