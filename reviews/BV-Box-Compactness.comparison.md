# Fidelity comparison: BV-Box-Compactness

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was only that the Lean covers open coordinate boxes where Evans-Gariepy has bounded Lipschitz domains; the title now says "on an open box", the Fidelity section says the source proves it for bounded open sets with Lipschitz boundary and the formal result restricts that geometry to boxes, and the ruling of 22 November 2026 exists. The earlier objection no longer stands.

## Source premises (reconstructed before reading the Lean)

Evans and Gariepy, revised edition. Offset PDF = printed + 16 confirmed (PDF 69 = printed 53). Theorem 5.5 (Compactness for BV functions), printed p. 203 (PDF 219, read): U open, bounded, with Lipschitz boundary; (f_k) in BV(U) with sup of the BV norms finite (norm = L^1 norm + norm of Df on U); then there is a subsequence and f in BV(U) with f_k_j -> f in L^1(U). Lower semicontinuity of the variation under L^1_loc convergence is Theorem 5.2, printed p. 199 (PDF 215, read in the earlier audit); it is not part of Theorem 5.5.

## How the project encodes BV (lean/AnalysisBase/Spec/BoundedVariation/Basic.lean)

MemBV Omega u = Integrable u on Omega and variation Omega u < top, variation being the supremum over C^1 compactly supported unit-norm fields in Omega of the positive part of the integral of u times divergence (Definition 5.1, printed p. 194); this equals the mass of Du. No other hidden hypothesis.

## Binder table (bv_box_compactness)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | typing | Dimension; d = 0 is a harmless extra case (Q is a point of mass 1 and the variation is 0). |
| a b : E d (the open coordinate box Q) | ruled | A box is a bounded open set with Lipschitz boundary (when nonempty), a restricted class. Named in the title and Statement, the Fidelity section says the source is for bounded Lipschitz domains, the Statement is true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| u : N -> E d -> R, hu : MemBV Q (u k) for all k | source | f_k in BV(U). |
| hbound: the supremum over k of eLpNorm (u k) 1 on Q plus variation Q (u k) is finite | source | sup of the BV norms finite, with the mass of Df replaced by the supremum, which equals it. |
| conclusion: StrictMono phi and MemBV Q v | source | A subsequence and a limit in BV(U). |
| conclusion: eLpNorm (u (phi k) - v) 1 on Q -> 0 | source | L^1(U) convergence. |
| conclusion: variation Q v <= liminf of variation Q (u (phi k)) | source | Lower semicontinuity, Theorem 5.2 (p. 199), along the subsequence; true because L^1(Q) convergence implies L^1_loc convergence. |

Constants and witnesses: v and phi depend on the sequence, as in the source.

## Traps

- Junk values: MemBV makes u_k and v integrable, so eLpNorm at exponent 1 is a genuine L^1 norm; the divergence pairings have compactly supported bounded integrands; liminf in ENNReal is the true liminf. None.
- Vacuity: an empty box (some a_i >= b_i) gives zero measure and MemBV on the empty set; conclusion holds with v = 0. No.
- The Statement is true as mathematics (a nonempty box is a bounded Lipschitz domain; lower semicontinuity from Theorem 5.2).
- Mathlib restatement: no.

Verdict: PASS

Reasons: all stepping-stone conditions hold (restriction named in title and Statement; Statement true; Fidelity says what the source states, cites Theorem 5.5 and Theorem 5.2 correctly, and says the formal result restricts the geometry). The inventory row of Theorem 5.5 stays open per the ruling. Finding: the challenge file's docstring says "specializes", consistent with the note.
