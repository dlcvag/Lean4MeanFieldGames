# Fidelity audit: Box-C1-Slice-Holder-Top

Auditor: codex (OpenAI). This comparison was drafted independently before any prior comparison was inspected. Another process replaced this output during the audit; this file restores the independently drafted version.

## Source reconstruction (written before opening the note body or Lean)

The local Evans2010.pdf, section 5.5, pp.271–273, gives a trace operator for bounded C1 domains and finite p, with norm depending on p and the domain. Brezis2011.pdf, chapter 9 comment 7, Lemma 9.9, p.315, gives the half-space estimate for every compactly supported C1 function on R^N and 1≤p<infinity. Neither prints the proposed infinity coordinate-slice estimate. Independently, for a nondegenerate finite coordinate box Q, a coordinate j, a C1 function on a neighborhood of its closure, and any s,t in the closed j interval, the fundamental theorem of calculus on each line gives |f(y,s)-f(y,t)|≤|s-t| sup_Q |partial_j f|. Continuity identifies this supremum with the essential supremum on the open box. All slices, including endpoints, and s=t are allowed; the exact constant is one, independent of f, dimension and other side lengths. This is a project consequence, not the source's general Sobolev trace theorem.

Bibliography keys checked in `bibliography/mfgv10_nn.bib`; `brezisFunctionalAnalysisSobolev2010` denotes the 2011 book, and `evansPartialDifferentialEquations2010` the second edition. Files are under `literature/books/foundations/`.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | typing | Finite coordinate indexing, including n=0 |
| a : Fin (n+1) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| b : Fin (n+1) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| hab : a ≤ b | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; allows collapsed sides |
| i : Fin (n+1) | typing | Selects an existing coordinate |
| u : (Fin (n+1) → ℝ) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; scalar C1 project estimate |
| hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; ambient regularity, including boundary |
| x in hu | typing | Point where regularity is tested |
| x ∈ Icc a b in hu | typing | Restriction of the regularity clause to Q |
| s : ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| t : ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| hs : s ∈ Icc (a i) (b i) | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| ht : t ∈ Icc (a i) (b i) | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| y in the slice function | typing | Transverse coordinate evaluation |

Verdict: PASS

The source comparison is explicitly a project consequence, not a claimed construction of the general trace operator. The cited Brezis Theorem 8.8, proof of (6), printed p.213, was additionally checked: it gives |u(x)-u(y)|≤||u'||_p |x-y|^(1/p') for 1<p≤infinity. The note accurately extracts its endpoint and records that the box statement is local. Its Statement and the challenge agree on every parameter, absolute value, endpoint, and measure. `ENNReal.ofReal |s-t|` embeds a nonnegative number exactly.

Independent proof, including degeneracies: if a transverse side collapses, the transverse measure is zero. If s=t, the slice difference is identically zero. In the remaining case every transverse length is positive and the i length is positive because it contains distinct s,t. Every relative neighborhood of a point in the closed box has positive ambient volume. A continuous function there is therefore bounded pointwise by its bulk essential supremum. Apply this to partial_i u and integrate along the segment from t to s. Taking transverse essential suprema gives precisely the target. When n=0 the same argument is the ordinary one-dimensional mean value bound. The constant is exactly one; only |s-t| varies, with no dependence on u or hidden witnesses.

The inspected signature is the target in the named challenge; no production declaration with this endpoint name was found under `lean/AnalysisBase/Sobolev`. This is a fidelity verdict on a stated contract, not a claim that its proof has been implemented or checked. Only upstream Mathlib definitions occur; there are no project structures or hidden fields in the signature. `Icc` on the function space means coordinatewise closed intervals; `i.succAbove` deletes coordinate i and `i.insertNth` restores it. The Pi norm does not change the scalar directional derivative or Lebesgue product measure.

Ambient C1 at every point supplies actual differentiability, so `fderiv` does not use its zero fallback anywhere in Q. Local C1 neighborhoods have an open union covering Q, which justifies the note's neighborhood language. Compactness gives bounded, continuous u and partial_i u on Q, so the ENNReal norms are finite. There is no integral or division fallback. Zero-measure boxes have zero essential supremum by the usual measure-theoretic convention, expressly stated in the note. The zero-dimensional transverse space has volume one, not zero. Constant and affine functions on ordinary boxes provide nonempty examples. No duality, weak compactness, vector completeness, or compact-support density trap is used.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
