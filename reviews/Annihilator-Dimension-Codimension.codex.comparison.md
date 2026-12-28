# Fidelity comparison — Annihilator-Dimension-Codimension

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Brezis2011.pdf, printed pp. 355–356, Proposition 11.13. Local sources were inspected directly; no other comparison was read.

For every real Banach space E and every closed linear subspace M of E, define M⊥ as all continuous real linear functionals vanishing on every x∈M. Then dim M is finite iff codim M⊥ is finite, with equality in that case; codim M is finite iff dim M⊥ is finite, with equality in that case. Codimension means dimension of the quotient. No reflexivity assumption.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u (universe u is bookkeeping) | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| [CompleteSpace E] | source |
| M : Submodule ℝ E | source |
| hM : IsClosed M | source |
| Mperp : Submodule ℝ (StrongDual ℝ E) | source |
| hMperp : membership iff vanishing on M | source |
| f : StrongDual ℝ E in hMperp | source |
| x : E in hMperp | source |
| x ∈ M in hMperp | source |

## Comparison

Verdict: PASS

Source against note: both parts of Proposition 11.13 are present, with the Banach and closed-subspace assumptions and the continuous, rather than algebraic, dual. The source gives dimension equalities in the finite cases. The note explicitly explains its unconditional finrank equalities: both sides are infinite-dimensional together and Lean returns zero on both. It does not claim equality of infinite Hamel dimensions.

Note against Lean: the implementation in `SequenceDuals.lean:147` and the independent challenge at line 22 have the same binders and conjunctions. Both directions of both equivalences are required. `hMperp` is an exact characterization, not a one-sided containment or a disguised result. Quotients are by the correct subspaces; the first quotient is in E′, the second in E. There are no project-defined structures in the statement closure. The upstream Submodule bundles its carrier and closure under zero, addition and real scaling; these are exactly the source's linear-subspace requirement.

Proof check: restriction E′→M′ is onto by Hahn–Banach and has kernel M⊥, so E′/M⊥≅M′. Pullback along E→E/M identifies (E/M)′ with M⊥; closedness ensures the quotient norm is separated. Dual finite dimensionality gives both results. These arguments also verify that an arbitrary submodule satisfying hMperp gives the same object.

Vacuity and traps: E=R, M={0}, Mperp=E′ and E=R, M=E, Mperp={0} give nonempty endpoint examples. The theorem asks for no integrals, derivatives or divisions. Finrank's zero convention is disclosed, and finite dimensionality is independently asserted, so no fake dimension conclusion substitutes for it. No assertion about (L∞)′=L¹, weak L¹ compactness, compact supports or vector-valued dual representation occurs. Standard Banach-space language is readable. This is the full substantive finite-dimensional/codimensional result, not a weak target. There are no existential output constants or witnesses whose dependence could be wrong.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed (exit 1): the built book and status editions are stale. It emitted five unrelated task-status warnings and an aggregate notice about 392 undocumented upstream declarations. It emitted no warning for this note or its target closure, in particular no zero-argument Prop warning. No generated file was rewritten. This is a source/signature/definition audit, not a new compilation or kernel replay. No other auditor's comparison or seeded-test fixture was read.
