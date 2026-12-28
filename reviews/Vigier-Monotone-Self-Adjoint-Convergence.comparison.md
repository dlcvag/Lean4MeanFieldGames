# Fidelity comparison: Vigier-Monotone-Self-Adjoint-Convergence

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

Friedman, Foundations of Modern Analysis (Dover 1982), chapter 6 §6.6, Corollary 6.6.3, printed p. 223, visually checked in literature/books/foundations/Friedman1982.pdf, PDF p. 115 (two printed pages). On a Hilbert space H, let A_n be a monotone increasing sequence of bounded self-adjoint operators, A_n A_m=A_m A_n for all n,m. There is a bounded self-adjoint B commuting with every A_n and A_n≤B for all n. Then there exists a self-adjoint A such that for every x∈H, A_n x→Ax in norm. The order is positivity of the difference, not pointwise coordinate order. The convergence is strong operator convergence, not operator-norm convergence. A depends on the whole sequence and is unique by its pointwise limits. Source proof sets T_n=B−A_n and proves T_n x is Cauchy.

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| 𝕜 | standing | Real or complex Hilbert scalar field. |
| H | source | Hilbert space. |
| [RCLike 𝕜] | typing | Uniform real/complex presentation. |
| [NormedAddCommGroup H] | typing | Normed additive structure. |
| [InnerProductSpace 𝕜 H] | standing | Hilbert geometry. |
| [CompleteSpace H] | standing | Completeness of the Hilbert space. |
| A | source | Sequence of bounded linear operators. |
| B | source | Bounded self-adjoint upper operator. |
| hA | source | Every Aₙ is self-adjoint. |
| hmono | source | Aₘ≤Aₙ for m≤n. |
| hAA | source | Pairwise commutation. |
| hB | source | B self-adjoint. |
| hBA | source | B commutes with all Aₙ. |
| hAB | source | Aₙ≤B for all n. |
| n in hA | source | Every sequence index. |
| n in hBA | source | Every sequence index. |
| n in hAB | source | Every sequence index. |
| m in hmono | source | Every ordered pair of indices. |
| n in hmono | source | Every ordered pair of indices. |
| m≤n in hmono | source | Every ordered pair of indices. |
| m in hAA | source | Every pair, not just adjacent terms. |
| n in hAA | source | Every pair, not just adjacent terms. |
| L in conclusion | source | Existential bounded linear limit operator. |
| IsSelfAdjoint L | source | Self-adjointness of the limit. |
| x in conclusion | source | Every Hilbert vector; convergence is in its norm. |

## Comparison and adversarial checks

The actual theorem at FunctionalAnalysis/PositiveOperators.lean:260 and challenge :39 have the same signature. The source explicitly asks for hAA and hBA, so these are not excess assumptions even though stronger versions of Vigier's theorem exist without them. The source also states both self-adjointness conditions, correctly kept separately from the order. The Loewner order is positivity of B−A, and Commute is equality of the two compositions. No project structure appears in the statement closure. The note reproduces exactly the existential bounded self-adjoint L and ∀x norm limit, without accidentally claiming operator-norm convergence.

Independent proof: put Tₙ=B−Aₙ. It is positive, decreasing and pairwise commuting. Positivity of products of commuting positive operators gives ‖(Tₘ−Tₙ)x‖²≤‖Tₘx‖²−‖Tₙx‖² for m≤n. The scalar norms squared decrease to a finite limit, hence Tₙx is Cauchy. Completeness gives pointwise limits; uniform boundedness yields a continuous linear limit, and the self-adjoint inner-product identity passes to the limit. The same real-part computation applies over ℝ and ℂ. The witness L depends only on the sequence, not on x or on an arbitrary subsequence; uniqueness follows pointwise, so changing a valid upper bound B cannot change L.

Vacuity/weak-target check: Aₙ=(1−1/(n+1))Id and B=Id satisfy the assumptions in any Hilbert space. On ℓ², projections onto the first n coordinates converge strongly to Id but stay distance one from Id in operator norm, confirming that the conclusion has the correct topology. No integral or differentiation fallback occurs; the limit uses completeness, not an unsupported L¹ weak-compactness principle. The empty/zero Hilbert space is harmless.

Bibliography metadata: sources is empty, but the Fidelity section gives Friedman, edition, chapter, corollary and page, and the source PDF was inspected directly. The mathematical citation is checkable; a canonical bibliography entry is a separate metadata task and no key was invented.

Verdict: PASS — all commuting and self-adjointness assumptions are present in the cited corollary, and the conclusion is strong convergence.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concerned other notes; the aggregate notice of 388 undocumented upstream declarations was not a statement-specific warning. No nullary-Prop warning was printed for this statement. This is a fidelity audit, not a fresh compilation or kernel replay.

Known traps: no assertion here identifies the dual of L∞ with L¹, extracts weak subsequences from mere L¹ boundedness, or mistakes support on a restricted measure for compact support inside an open domain. Target-space and derivative/integral issues are addressed above.
