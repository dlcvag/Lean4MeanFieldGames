# Fidelity comparison — Finite-Dimensional-Dual-Iff

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Brezis2011.pdf, printed pp. 349–350, Proposition 11.3 and preceding paragraph. Local sources were inspected directly; no other comparison was read.

For every real Banach space X, finite dimensionality of its continuous dual implies finite dimensionality of X and equality of dimensions. The preceding paragraph supplies the converse for any finite-dimensional normed space: all linear coordinate functionals are continuous and form a dual basis. No finite-rank value for an infinite-dimensional space is asserted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u | typing |
| [NormedAddCommGroup E], without completeness: plan.md section 14 | ruled |
| [NormedSpace ℝ E] | standing |

## Comparison

Verdict: PASS

Ruling for the normed-space generalization: plan.md section 14, “The setting”, permits normed/Banach functional analysis with only the needed structure. Its identified use here is duality and the annihilator quotient arguments. Independent proof sketch: finite-dimensional normed spaces have continuous coordinate functionals forming a dual basis. Conversely, Hahn–Banach separates points in any real normed E, giving an injective linear map E→E″. If E′ is finite-dimensional, so is E″, hence E. No completeness of E is needed in either argument. This validates the ruled row rather than merely trusting the implementation.

Source against note: Proposition 11.3 plus its preceding paragraph supply exactly the equivalence and finite-case dimension equality. The Statement explicitly discloses that infinite-dimensional finrank is zero. It therefore does not mistake 0=0 for an assertion about infinite cardinal dimensions.

Note against Lean: `FiniteCodimension.lean:41` agrees with challenge line 20. The typeclasses do not assume finite dimensionality; it is a genuine conclusion on either side of an iff. StrongDual is the continuous real dual. No project-defined bundles appear. There are no output constants or selected witnesses.

Non-vacuity and definitions: E=R and finite coordinate spaces exercise the finite case; an infinite-dimensional Hilbert space exercises the infinite case. The latter is not called zero-dimensional by the prose. No derivatives, division or integrals occur. No improper L∞ dual representation or weak L¹ compactness is inferred. Readability is ordinary real normed-space language, and the complete equivalence is present, not just one easy implication.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed (exit 1): the built book and status editions are stale. It emitted five unrelated task-status warnings and an aggregate notice about 392 undocumented upstream declarations. It emitted no warning for this note or its target closure, in particular no zero-argument Prop warning. No generated file was rewritten. This is a source/signature/definition audit, not a new compilation or kernel replay. No other auditor's comparison or seeded-test fixture was read.
