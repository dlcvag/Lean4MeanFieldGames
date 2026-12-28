# Fidelity audit: Box-C1-Poincare-Face-Top

Auditor: codex (OpenAI). This comparison was written independently before any prior comparison was inspected.

## Source reconstruction (written before opening the note body or Lean)

Brezis2011.pdf, Proposition 8.13, p.218, assumes a bounded interval and u in W0^{1,p}(I), with 1≤p<infinity by section 8.3's standing definition. Its proof uses u(a)=0 and the fundamental theorem of calculus, giving |u(x)|≤integral |u'|. The stated norm bound has a constant depending on interval length. It is not a coordinate-box face theorem. Independently, on a nondegenerate box, if a C1 function near its closure vanishes on a lower j face, integrating partial_j f from that face gives sup_Q |f|≤(b_j-a_j) sup_Q |partial_j f|. The other faces need no condition. All dimensions with an available coordinate are allowed; the coefficient is exactly the j side length.

Bibliography key checked in `bibliography/mfgv10_nn.bib`: `brezisFunctionalAnalysisSobolev2010` denotes the 2011 book in `literature/books/foundations/Brezis2011.pdf`.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : ℕ | typing | Finite coordinate indexing, including n=0 |
| a : Fin (n+1) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| b : Fin (n+1) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below |
| hle : a ≤ b | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; allows collapsed sides |
| i : Fin (n+1) | typing | Selects an existing coordinate |
| u : (Fin (n+1) → ℝ) → ℝ | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; scalar C1 project estimate |
| hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; ambient regularity, including boundary |
| x in hu | typing | Point at which regularity is tested |
| x ∈ Icc a b in hu | typing | Restriction of the pointwise regularity clause to Q |
| hu_face : u (i.insertNth (a i) x)=0 on the transverse box | ruled | plan.md section 7, owner decision of 22 November 2026 on Restricted statements and project lemmas; independently proved below; only the lower i face |
| x in hu_face | typing | Transverse coordinate on the face |
| x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) | typing | Quantifies precisely the entire face |

Verdict: PASS

Brezis Proposition 8.13 uses the finite-p W0^{1,p} space defined at the start of section 8.3. The note correctly identifies the box endpoint as a local FTC consequence, rather than that full source theorem. Zero conditions on every face are neither claimed nor hidden. The one-based mathematical indexing and Lean's zero-based `Fin` indexing describe the same coordinates. The note and challenge agree.

Independent proof: if any length is zero, ambient volume of Q is zero, so both norms vanish. Otherwise continuity bounds partial_i u pointwise on Q by its essential supremum. For x in Q replace x_i by a_i to obtain the lower-face point, where u=0. The fundamental theorem on this segment yields |u(x)|≤(x_i-a_i)||partial_i u||_infinity,Q≤(b_i-a_i)||partial_i u||_infinity,Q. Taking the essential supremum proves the result. There is no division by a possibly zero length. The exact coefficient depends only on the selected side length, not on u. For example u(x)=x_i-a_i satisfies the face condition and saturates the estimate on any nondegenerate box, demonstrating that the contract is meaningful.

The inspected signature is the target in the named challenge; no production declaration with this endpoint name was found under `lean/AnalysisBase/Sobolev`. This is a fidelity verdict on a stated contract, not a claim that its proof has been implemented or checked. Only upstream Mathlib definitions occur; there are no project structures or hidden fields in the signature. `Icc` on the function space means coordinatewise closed intervals; `i.succAbove` deletes coordinate i and `i.insertNth` restores it. The Pi norm does not change the scalar directional derivative or Lebesgue product measure.

Ambient C1 at every point supplies actual differentiability, so `fderiv` does not use its zero fallback anywhere in Q. Local C1 neighborhoods have an open union covering Q, which justifies the note's neighborhood language. Compactness gives bounded, continuous u and partial_i u on Q, so the ENNReal norms are finite. There is no integral or division fallback. Zero-measure boxes have zero essential supremum by the usual measure-theoretic convention, expressly stated in the note. The zero-dimensional transverse space has volume one, not zero. Constant and affine functions on ordinary boxes provide nonempty examples. No duality, weak compactness, vector completeness, or compact-support density trap is used.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
