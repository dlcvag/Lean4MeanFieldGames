# Fidelity comparison: Lp-Norm-Rpow-Integral

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For any measure space and normed additive group E, any finite real r > 0, an L^r function has seminorm equal to the 1/r power of the integral of its norm to power r. For an L^r equivalence class the r power of its seminorm equals that integral. Conversely a.e. strong measurability plus integrability of the norm power implies L^r membership. No finite measure or target completeness is necessary.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| α : Type* (X in the third theorem) | typing |
| E : Type* | typing |
| MeasurableSpace α | typing |
| μ : Measure α | ruled (plan.md section 7, project lemmas and definitions) |
| NormedAddCommGroup E | ruled (plan.md section 7, project lemmas and definitions) |
| r : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| hr : 0 < r | ruled (plan.md section 7, project lemmas and definitions) |
| First and third theorems: f : α → E | ruled (plan.md section 7, project lemmas and definitions) |
| First theorem hf : MemLp f (ofReal r) μ | ruled (plan.md section 7, project lemmas and definitions) |
| Second theorem f : Lp E (ofReal r) μ | ruled (plan.md section 7, project lemmas and definitions) |
| Third theorem hf : AEStronglyMeasurable f μ | ruled (plan.md section 7, project lemmas and definitions) |
| Third theorem hint : Integrable (norm(f)^r) μ | ruled (plan.md section 7, project lemmas and definitions) |
| Integral variable a : α | ruled (plan.md section 7, project lemmas and definitions) |
| MemLp semantic measurability: AEStronglyMeasurable | ruled (plan.md section 7, project lemmas and definitions) |
| MemLp semantic finiteness: eLpNorm < ⊤ | ruled (plan.md section 7, project lemmas and definitions) |
| Lp carrier: a.e. equivalence class with finite eLpNorm | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

All three signatures in `lean/AnalysisBase/Lp/NormRpowIntegral.lean:26`, `:43`, `:54` agree with `Challenges/AnalysisBase/Lp/NormRpowIntegral.lean` and the three prose items. No project-defined bundle is involved: MemLp and Lp are Mathlib's measurable finite-seminorm predicate and a.e. classes. The target has exactly the normed additive group structure advertised. Neither vector integration nor completeness of E is needed: the integrand is real-valued.

For r>0, eLpNorm is the 1/r power of the lower integral of the nonnegative norm power. MemLp makes that lower integral finite and f a.e. strongly measurable; thus the real norm power is genuinely integrable. Conversion from the lower integral to the Bochner integral and from ENNReal to real values gives item 1. For item 2, the Lp representative has MemLp, and raising the nonnegative value to r cancels the exponent 1/r. Conversely the integrable norm power gives a finite lower integral and a finite eLpNorm, while the explicit measurability hypothesis supplies the other half of MemLp.

The proof uses precisely these conversions. The first equality's toReal operation cannot collapse infinity to zero because hf supplies finiteness. The integral cannot be a junk zero for nonintegrability. The second theorem inherits the same safety from Lp.memLp. The third assumes integrability explicitly. r>0 excludes zero or negative exponent accidents and ofReal truncation; it also excludes division by zero. No infinity endpoint of this power-integral formula exists: the essential-supremum formula is a different statement. For 0<r<1, the notation is the standard Lr quasi-seminorm, not a claim of the triangle inequality; the note explicitly says so.

Zero functions on any measure space and constant one on a probability space give examples. Null measure spaces also behave correctly. The integrals and norms are invariant under a.e. changes of representatives, and there are no output constants or chosen witnesses. The general measure setting is allowed by `plan.md` section 14 and the above proof works without finite-measure assumptions. No scalar-dual representation, compact support, weak L1 compactness or inappropriate target-space completeness is asserted.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. The book fragment differs from this note, and task `LP-NORM-RPOW-INTEGRAL` remains open. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
