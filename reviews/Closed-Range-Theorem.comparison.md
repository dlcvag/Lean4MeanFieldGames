# Fidelity comparison: Closed-Range-Theorem

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier audit passed it with a flagged judgment call (bounded instead of closed densely defined operators) and it was then held. The title now says "for Bounded Linear Operators", the Statement says "continuous linear operator", and the Fidelity section says the source is for densely defined closed unbounded operators and that the note specializes. So the stepping-stone conditions of the ruling of 22 November hold and the earlier reservation is met.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Theorem 2.19 on printed p. 46 (PDF 61, text layer; PDF = printed + 15), with Remark 17 (p. 46) and the proof via Theorem 2.16. Assumptions: E, F Banach spaces (real); A : D(A) in E → F unbounded linear, densely defined and closed. Conclusion: equivalent are (i) R(A) closed in F; (ii) R(A*) closed in E' (strong topology); (iii) R(A) = N(A*)-perp, the pre-annihilator in F of the kernel of A* in F'; (iv) R(A*) = N(A)-perp, the annihilator in E' of N(A). Remark 17: N(A)-perp is the weak-star closure of R(A*), and N(A)-perp = R(A*) can fail without the closed range hypothesis. A bounded operator is the case D(A) = E, closed by Theorem 2.9.

## Statement and Lean

The Statement: E, F real Banach spaces, A continuous linear with Banach adjoint (A* v)(x) = v(Ax); the four conditions are equivalent. The Lean `closed_range_theorem` gives three iffs anchored at `IsClosed A.range`: with `IsClosed (A.precomp ℝ).range`, with `A.range = (ker (A.precomp ℝ)).orthogonalBilin (topDualPairing ℝ F)`, and with `(A.precomp ℝ).range = A.ker.orthogonalBilin (topDualPairing ℝ E).flip`. I opened `Submodule.orthogonalBilin`: it is the set of y with B x y = 0 for all x in the submodule, so the first is the pre-annihilator N(A*)-perp in F, the second the annihilator N(A)-perp in E'. Ranges are closed in the norm topologies. The three iffs from (i) give the equivalence of all four.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E | typing | The Banach space E. |
| NormedSpace ℝ E | standing | Preface: real vector spaces. |
| CompleteSpace E | source | Banach. |
| F, NormedAddCommGroup F | typing | The Banach space F. |
| NormedSpace ℝ F | standing | Real scalars. |
| CompleteSpace F | source | Banach. |
| A : E →L[ℝ] F | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): bounded operators, the case D(A) = E of the source's densely defined closed operators. |
| Conjunct 1: A.range closed iff the range of the adjoint is closed | source | (i) iff (ii). |
| Conjunct 2: A.range closed iff A.range equals the pre-annihilator of ker of the adjoint | source | (i) iff (iii). |
| Conjunct 3: A.range closed iff the range of the adjoint equals the annihilator of ker A | source | (i) iff (iv). |

## Constants and witnesses

None; a pure equivalence.

## Traps

- Topology: both ranges are closed in the norm topologies as in the book; the weak-star closedness of the annihilator is a separate, unclaimed fact.
- The order of arguments of `orthogonalBilin` was checked so that the pre-annihilator lands in F and the annihilator in E'.
- Vacuity and junk: none (no finrank, integral or division). Falsifiable: for the l^2 operator with entries 1/n (Remark 20) the kernel of A* is trivial, so N(A*)-perp is all of l^2 while R(A) is dense and not closed; (i) and (iii) fail together as required.
- Mathlib restatement: no; the proof assembles project lemmas on ranges and kernels of precomp.
- Readability: the Statement uses R(A), N(A), N(A*)-perp, N(A)-perp without defining them (kernel, range, pre-annihilator in F, annihilator in E'); a readability finding, not a failure.
- Per the ruling the restricted case does not count as the source's Theorem 2.19 for coverage. The Fidelity section's opening words "This is Brezis Theorem 2.19" would be better as "This proves the case D(A) = E of", a wording finding.

Verdict: PASS

Reasons: stepping stone: the restriction to bounded operators is named in the title, the Statement and the Fidelity section, which says the source treats densely defined closed unbounded operators; the Statement is true as written; all four conditions and their topologies match the source.
