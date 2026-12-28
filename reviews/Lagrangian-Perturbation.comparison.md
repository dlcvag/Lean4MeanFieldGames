# Fidelity comparison: Lagrangian-Perturbation

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Source: literature/books/foundations/EkelandTemam1999.pdf, printed p.166 (PDF p.181) and VI §4.1, printed p.182 (PDF p.197), visually inspected. Fix locally convex real spaces in duality V,V* and Y,Y*, arbitrary A subset V and B subset Y*, and a real-valued L on A×B. For every u in V and p in Y, Phi(u,p)=+infinity outside A; inside A it is sup_{p* in B}( <p,p*>+L(u,p*) ). No convexity or closedness is needed for this definition (those occur in subsequent lemmas). The displayed supremum in (4.2) omits its domain, supplied by context. An empty B gives -infinity inside A under extended-real supremum conventions.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. Citation-containing Fidelity lines were also extracted during source location; those excerpts included implementation descriptions. Thus source-before-Lean order was preserved, but the stricter source-before-any-note-prose order was not fully preserved. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows include quantified variables inside the body; repeated uses of the same binder have the same classification. Standard Mathlib bundles are not project-defined structures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V : Type* | ruled | plan.md section 14: no vector structure on the primal indexing set is used; proof below. |
| Y : Type* | ruled | plan.md section 14: real normed-space instance of the source duality setting; proof below. |
| [NormedAddCommGroup Y] | ruled | plan.md section 14: readable normed-space setting for the continuous dual. |
| [NormedSpace ℝ Y] | ruled | plan.md section 14: real scalars and continuous linear dual. |
| A : Set V | source | Arbitrary primal domain. |
| B : Set (StrongDual ℝ Y) | source | Dual domain. |
| L : V → StrongDual ℝ Y → ℝ | source | Real Lagrangian, values outside A×B ignored. |
| u : V | source | Every primal parameter. |
| p : Y | source | Every perturbation. |
| pStar : StrongDual ℝ Y | source | Supremum variable. |
| pStar ∈ B | source | Domain of that supremum. |

## Comparison and verdict

Verdict: PASS

The definition at `lean/AnalysisBase/Spec/Convex/Lagrangian.lean:44` agrees with the source and Statement, including the plus sign, order of dual evaluation, and +infinity outside A. The supremum is in EReal; it is not a real conditional supremum that defaults to zero on an unbounded set. The empty B case inside A is -infinity, while outside A it remains +infinity. This exactly follows the displayed case split.

Independent check of the section 14 setting: for any indexing set V and any real normed Y, each continuous linear functional pStar has a real value on p. Hence each summand is a real number, its supremum exists in the complete extended-real order, and nothing uses addition or topology on V. This gives a well-defined perturbation for precisely the subsequent normed-space duality applications named by the note. No general topological duality theorem is silently claimed.

Definition checks: **body PASS**; **carrier/type PASS** under the section 14 setting; **representatives PASS** (there are no equivalence-class representatives; altering L outside A×B has no effect); **characterization PASS** (the exact case split, rather than a property merely compatible with it); **arbitrary choice PASS** (Classical supplies decidable membership only, not a selected numerical value). Singleton B={0}, nonempty A and L=0 give Phi=0 on A. Unbounded suprema are genuine infinities, not junk values. No regularity or convexity is being assumed invisibly; those are later theorem hypotheses.

Citation checked visually at printed pp.166 and 182. The note explicitly identifies the omitted domain under the supremum in (4.2). The existing `paper_registry/misprints/EkelandTemam1999.md` does not contain that particular omission (it records a different VI.4.3 reference issue). This is a source-registry maintenance finding, not a mathematical discrepancy or counterexample to this definition; no registry edit was authorized. No integral, derivative, weak-compactness or scalar-duality trap occurs here.

## Mechanical check

`python3 tools/mfg.py coherence` completed on 2026-11-28: no warning specific to this statement or an argument-free Prop in its closure. The command exited 1 for two stale generated book editions; its five task-status warnings concerned other papers. Those failures do not verify or refute this statement. This was a source/code fidelity audit, not a new compilation; no audit-recording command was run.
