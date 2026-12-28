# Fidelity comparison: Arrow-Hurwicz-Contraction-Step

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter VII, Section 1.2, hypotheses (1.33)-(1.36) on printed p. 191 and the proof of Proposition 1.2 on printed p. 192 (PDF pp. 206-207; PDF = printed + 15, confirmed on the page headed "191"). The result is not a numbered statement: it is the sentence in the proof "For rho_1 sufficiently small, |I - rho_1 S^{-1}A|_{L(V)} <= beta < 1" (just before (1.49)).

Premises: V is a Hilbert space; A in L(V,V') is symmetric, A = A* (1.34), and coercive, <Av,v> >= alpha |v|^2 with alpha > 0 (1.35); S is the Riesz isomorphism V onto V' (1.42), so S^{-1}A is a symmetric coercive operator on V. rho_1 > 0 is to be "stated precisely later" and is "sufficiently small". Conclusion: some beta < 1 bounds the operator norm of I - rho_1 S^{-1}A. The book gives no explicit threshold.

## Note Statement and Lean compared with this

The Statement and `Challenges/AnalysisBase/Convex/Uzawa.lean` (`norm_id_sub_smul_lt_one_of_symmetric_coercive`; solution in `lean/AnalysisBase/Convex/Uzawa.lean`) agree: for symmetric coercive A and 0 < rho_1 with rho_1 ‖A‖ < 2, the norm of I - rho_1 A is < 1. The Statement says "real inner product space" where the book has Hilbert, and gives the sharp explicit threshold instead of "sufficiently small". The note's Fidelity section says that the explicit form avoids division by ‖A‖.

My own proof sketch for the two differences (an auditor's check, not taken from the Lean): put T = I - rho_1 A, symmetric. For every v, <Tv,v> = |v|^2 - rho_1 <Av,v> lies in [(1 - rho_1 ‖A‖)|v|^2, (1 - rho_1 alpha)|v|^2], and alpha <= ‖A‖ (take any v != 0; if V = {0} the claim is trivial), so with 0 < rho_1 alpha <= rho_1 ‖A‖ < 2 we get |<Tv,v>| <= beta |v|^2 with beta = max(|1 - rho_1 alpha|, |1 - rho_1 ‖A‖|) < 1. For a symmetric operator on a real inner product space ‖T‖ = sup_{|v|=1} |<Tv,v>| (polarisation <Tu,w> = (<T(u+w),u+w> - <T(u-w),u-w>)/4, then the parallelogram law); neither completeness nor the Riesz theorem is used. Hence the statement holds on any real inner product space and the stated threshold is correct (as a result: it covers every rho_1 the book's "sufficiently small" could mean up to the threshold).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V (Type) | typing | Carrier. |
| [NormedAddCommGroup V] [InnerProductSpace ℝ V] | ruled | plan.md section 14 (inner product space where its geometry is used; the weakest hypothesis, "Target spaces"): the book has a Hilbert space; completeness is not used, proof sketch above. |
| A : V →L[ℝ] V | source | S^{-1}A of the book, Riesz-identified. |
| α : ℝ | source | The coercivity constant alpha of (1.35). |
| hα : 0 < α | source | alpha > 0 (1.35). |
| hA_symm | source | A = A* (1.34). |
| hA_coer : ∀ v, α‖v‖² ≤ ⟨Av,v⟩ | source | (1.35). |
| ρ₁ : ℝ | source | The step size rho_1. |
| hρ₁ : 0 < ρ₁ | source | rho_1 > 0 (1.41). |
| hρ₁_max : ρ₁‖A‖ < 2 | source | The precise meaning of "rho_1 sufficiently small" in the proof; sharp threshold, derived in the sketch above. |

## Constants and witnesses

The conclusion ‖I - rho_1 A‖ < 1 contains no constant; the book's beta is the norm itself. No witness. It is a pure bound, which is what the book uses (beta < 1).

## Traps

- Junk values: none. The operator norm of a bounded operator; on V = {0}, ‖A‖ = 0 and the left side is 0 < 1, harmless and consistent with the book. No division.
- Vacuity: satisfiable (V = R, A = 1, alpha = 1, rho_1 = 1 gives ‖I - A‖ = 0 < 1). The conclusion is not trivial: it fails if rho_1 ‖A‖ >= 2 (e.g. A = 1, rho_1 = 2 gives norm 1).
- Whether the Statement stands alone: yes; coercive and symmetric are defined in it; only LaTeX.
- Mathlib restatement: no; the proof (Rayleigh-quotient bound for a symmetric operator, about 60 lines in `lean/AnalysisBase/Convex/Uzawa.lean`) is not one or two Mathlib lemmas.
- Citation: the note cites "Proposition 1.2, equations (1.34)-(1.35)" on pp. 191-192. It is accurate as a pointer into the proof of Proposition 1.2, but the result is an intermediate step, not a displayed statement; this is a presentation remark, not an error.

Verdict: PASS

Reasons: the Lean statement is the book's intermediate claim with its "sufficiently small" turned into a correct explicit threshold, and with Hilbert relaxed to inner product space, which I checked by hand above.
