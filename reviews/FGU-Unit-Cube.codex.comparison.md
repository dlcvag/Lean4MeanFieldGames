# Fidelity comparison: FGU-Unit-Cube

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source: literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Problem prob.smfg and Notation (lines 244–252, 365–367). The spatial domain is the d-dimensional flat torus; real functions and R^d-valued gradients are integrated against its Lebesgue measure. Unit-period representatives can be integrated over [0,1)^d; its volume is one. L^q membership includes measurability and finite q-norm (essential boundedness at infinity). A fundamental-cell representative need not have constrained values off the cell. The source does not literally introduce project names for these standard coordinate types.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| d : ℕ in Point, Field, UnitCube, cubeMeasure, MemLpPer | standing | Finite spatial dimension. |
| x : Point d in UnitCube membership | source | Spatial point. |
| i : Fin d in the product set | typing | Index of each coordinate constraint 0 <= x_i < 1. |
| E : Type* in MemLpPer | ruled | plan.md section 14, measure theory and target-space policy; general normed targets use the same norm-based definition, as justified below. |
| [NormedAddCommGroup E] | typing | Supplies the topology and norm needed by Mathlib MemLp. |
| p : ℝ≥0∞ | ruled | docs/SPEC_CHANGES.md, 11 November 2026: adopted MemLpPer accepts the whole extended nonnegative range; the note explicitly states it. |
| f : Point d → E | source | A measurable representative on the cell; no periodicity inferred. |

## Comparison and checks

Source → note: the torus measure is implemented by Lebesgue measure restricted to a fundamental domain. The note correctly separates the sup norm from Euclidean geometry and warns that MemLpPer does not assert periodicity. Note → Lean: `Point`, `Field`, `UnitCube`, `cubeMeasure`, and `MemLpPer` at `Spec/Definitions.lean:40–63` unfold respectively to coordinates, scalar functions, the product of [0,1), restricted volume, and Mathlib MemLp.

Definition verdicts: body PASS for all five declarations; carrier PASS (including normed targets for MemLpPer); representative independence PASS for the Lp predicate and all cell integrals; characterization PASS; arbitrary-choice check PASS. A coordinate vector or bare function is not itself an a.e. quotient, and no such invariance is claimed for point evaluation. Periodizing a measurable representative on the half-open cell yields exactly the corresponding torus a.e. class; values off the cell are ignored. A different choice on cell boundaries affects a null set in positive dimension. In dimension zero the cell is the singleton and volume is one.

Generalization proof sketch under plan.md section 14: MemLp consists of a.e. strong measurability and a finite norm integral (essential supremum at infinity). These definitions work for a normed additive group without completeness. Restriction and a.e. replacement preserve both clauses. For finite-dimensional vector fields, norm equivalence multiplies norms by fixed dimension-dependent constants and therefore preserves membership; it does not identify numerical growth constants. At p=0 the pinned Mathlib convention gives zero seminorm for a.e. strongly measurable functions, and no positive integrability follows. The paper only uses the stated positive exponents and infinity.

Nonvacuity: zero functions belong at every exponent; constants belong on this finite-measure cell. No fderiv, division or Bochner integral is evaluated by these definitions. The note's warning about totalized integrals does not license their misuse elsewhere. There is no identification of the dual of L∞ with L1, and no weak compactness conclusion.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the definitions faithfully implement the explicitly documented fundamental-cell model.
