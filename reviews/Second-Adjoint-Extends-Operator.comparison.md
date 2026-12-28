# Fidelity comparison: Second-Adjoint-Extends-Operator

Auditor: codex. Source-premise reconstruction recorded before opening the target Lean or challenge. Only source locators/front matter were consulted to locate these passages; no other auditor comparison was read.

## Source premises and quantifiers (first pass)

Friedman, literature/books/foundations/Friedman1982.pdf, §4.13, Theorem 4.13.3, printed pp.172–173 (PDF page 90, rotated spread). X,Y are normed linear spaces over the common real or complex scalar field, and T is any bounded linear map X→Y. With the natural embeddings κX:X→X** and κY:Y→Y**, T** extends T, meaning T**κX=κY T. If X is reflexive, this identifies all of T** with T on the canonically identified domain; there is no assumption that Y is reflexive or either space complete for the first assertion. Adjoint is the Banach dual transpose, not the Hilbert-space adjoint.

## Comparison and verdict

Verdict: PASS — The commutation identity and the reflexive-domain clause exactly express Friedman’s extension statement without incorrectly identifying distinct Lean types.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Source correspondence / justification |
|---|---|---|
| universe u_1 | typing | Universe level of a carrier type; no mathematical restriction. |
| universe u_2 | typing | Universe level of a carrier type; no mathematical restriction. |
| universe u_3 | typing | Universe level of a carrier type; no mathematical restriction. |
| 𝕜 : Type* | standing | Common real or complex scalar field. |
| X : Type* | source | Domain normed space. |
| Y : Type* | source | Codomain normed space. |
| [RCLike 𝕜] | standing | Uniform Lean treatment of real and complex scalars. |
| [NormedAddCommGroup X] | standing | Domain normed additive structure. |
| [NormedSpace 𝕜 X] | standing | Domain scalar action. |
| [NormedAddCommGroup Y] | standing | Codomain normed additive structure. |
| [NormedSpace 𝕜 Y] | standing | Codomain scalar action. |
| T : X →L[𝕜] Y | source | Bounded/continuous linear operator. |
| Surjective κX in the second conjunct | source | Reflexivity of X; not an assumption on the first identity. |
| Φ : X** | source | Every bidual input in the reflexive case. |
| x in ∃! | source | The unique preimage of Φ under the canonical embedding. |

## Source against note; note against Lean

The local scan was read directly at printed pp.172–173, including the preceding paragraph defining what Friedman means by an extension and by equality after canonical identification. The bibliography's proposed key identifies this book, although the note's front-matter `sources` list is empty; the Fidelity paragraph supplies an unambiguous correct citation. This metadata omission does not obscure the mathematical source.

lean/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean:93 and Challenges/AnalysisBase/FunctionalAnalysis/AdjointComplements.lean:20 agree. `T.precomp 𝕜` sends a continuous functional y′ to y′∘T. Applying precomposition again gives the second Banach transpose. `NormedSpace.inclusionInDoubleDual` evaluates a functional at its input; its Mathlib definition was checked. No complex conjugation or Hilbert-space adjoint is substituted. The normed spaces have no completeness hypothesis, exactly as in the source.

## Independent mathematical check

At x∈X and y′∈Y′, (T**κX(x))(y′)=κX(x)(y′∘T)=y′(Tx)=(κY(Tx))(y′). Extensionality proves the map identity. If κX is onto, each Φ has a preimage x; its uniqueness follows from the isometry/injectivity of κX. The identity gives the additional equality at Φ. Every T** image is thus κY(Tx), and each such element is T**κX(x), proving the range equality. Surjectivity of κY is never required.

The existential x depends only on Φ and the space's canonical embedding, not on an arbitrary inverse or choice of T. There are no project-defined bundles to unpack; ContinuousLinearMap supplies linearity and continuity exactly as the source does. X=Y=R with T the identity is a nonvacuous example; T=0 and zero-dimensional spaces also behave correctly. No derivative, integral, division, finite-rank default, or real infimum occurs. All duals are continuous scalar duals; there is no claim that (L∞)*=L¹ or that a vector-valued representation needs no target assumptions. The whole extension theorem, including its reflexive clause, is represented readably.

## Mechanical warnings and audit boundary

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because `docs/ledger.csv` is out of date. It printed unrelated proved/open-task warnings for FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice that 388 upstream declarations have no note. It printed no warning for this target and no zero-argument Prop warning in this run. The source-level definition closure was independently inspected above; absence of a warning is not being substituted for that inspection, especially where exported formal status is stale.

This is a fidelity audit, not a fresh build or a new proof-check receipt. No build, audit/approve/review command, source edit, ledger rewrite, or git mutation was performed. No other auditor comparison or seeded-test answer was read. Only the requested comparison files were edited; the audit recorder owns version fingerprints and recording.
