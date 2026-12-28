# Fidelity comparison: Reflexive-Separable-Iff-Dual-Separable

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis (2011), §3.6, Corollary 3.27, pp.73–74. For every real Banach space E, (E is reflexive and separable) if and only if (the norm dual E′ is reflexive and separable). Separability concerns the norm topology and means existence of a countable dense subset. Reflexivity means surjectivity of the canonical evaluation embedding. The dual countable dense set may depend on E and the witnesses establishing the left-hand properties; no uniform enumeration is asserted. This is not the false assertion that separability alone passes to the dual: the preceding remark gives L¹ versus L∞ as the obstruction. The source proof applies dual-separable ⇒ separable to E and to E′, and uses E≅E′′ when E is reflexive.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Lean universe bookkeeping. |
| `{E : Type*}` | source | Arbitrary E of Corollary 3.27. |
| `[NormedAddCommGroup E]` | standing | Normed additive structure. |
| `[NormedSpace ℝ E]` | standing | Source's real scalar convention. |
| `[CompleteSpace E]` | source | The source explicitly says Banach. |
| `ξ : E′′` in left reflexivity | source | Every bidual functional. |
| `x : E` representing ξ | source | Canonical-reflexivity witness depending on ξ. |
| `s : Set E` in left separability | source | A countable norm-dense subset, expanded from `SeparableSpace`. |
| `s.Countable` | source | Countability in the definition of separable. |
| `Dense s` | source | Density in the norm topology. |
| `Φ : E′′′` in right reflexivity | source | Every triple-dual functional. |
| `f : E′` representing Φ | source | Canonical-reflexivity witness depending on Φ. |
| `t : Set E′` in right separability | source | A countable norm-dense subset of the dual. |
| `t.Countable` | source | Countability. |
| `Dense t` | source | Density in the operator-norm topology. |

The four properties displayed in the iff are its two pairs of equivalent conditions, not extra global assumptions. There are no project-defined structures in the statement. Mathlib's `SeparableSpace.exists_countable_dense` is exactly the countable-dense-set condition listed above, not a zero-argument project claim.

## Source, note, and Lean

The note correctly cites Corollary 3.27, printed p.73, whose proof continues on p.74. It retains both reflexivity and separability on both sides. The theorem in `lean/AnalysisBase/FunctionalAnalysis/Separability.lean:112` and the challenge in `Challenges/AnalysisBase/FunctionalAnalysis/Separability.lean:30` match the note exactly: a real Banach space, canonical-surjectivity reflexivity, and `TopologicalSpace.SeparableSpace` on E and its strong dual. The dual uses its operator-norm topology, not a weak or weak-* topology.

Independent proof: by Corollary 3.21, E and E′ have equivalent reflexivity. If E is reflexive and separable, its canonical continuous surjection onto E′′ makes E′′ separable. Apply the dual-separable-implies-separable theorem to E′ to obtain separability of E′. Conversely, separability of E′ directly implies that of E, and reflexivity passes back by Corollary 3.21. This proves both conjunctions and both directions with no extra hypotheses.

Each countable dense set is existentially attached to its own space; no single enumeration or common dense subset for different E is required. The reflexivity representative may depend on the bidual functional. No constants or uniformity constraints appear. The full source equivalence is present, not only the easy dual-to-primal direction.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. `SeparableSpace` means an existing countable dense set; `inclusionInDoubleDual` evaluates f at x. Carrier/type check: PASS. The strong dual is the full continuous scalar dual with norm topology. Representative independence: PASS; neither space is being represented by arbitrary quotient representatives here. Characterization check: PASS, these definitions are exactly source separability and canonical reflexivity. Arbitrary-choice check: PASS; witnesses are existential and no choice-dependent map or junk fallback enters the statement.

E=ℝ supplies a concrete non-vacuous model, with the rationals dense and the canonical bidual map onto. The zero space and separable Hilbert space ℓ² also satisfy both sides. The essential diagnostic is E=ℓ¹: it is separable but not reflexive and its dual ℓ∞ is nonseparable, so both conjunctions are false. The statement therefore does not make the false claim that separability alone passes to duals. It likewise says nothing about weak convergence of arbitrary L¹-bounded sequences. No integrals, derivatives, division, or infima occur. No compact-support or vector-target regularity trap is implicated. The abstract Banach formulation is the source's natural registered-book setting and is readable.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — Both directions of Corollary 3.27 and the norm-topological meanings of reflexivity and separability agree across source, note, Lean, and challenge.
