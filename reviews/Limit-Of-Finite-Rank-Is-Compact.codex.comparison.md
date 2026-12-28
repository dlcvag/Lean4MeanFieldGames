# Fidelity comparison: Limit-Of-Finite-Rank-Is-Compact

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Corollary 6.2, printed p. 157, with Chapter 6 standing assumptions and definitions on that page. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: E and F are real Banach spaces; (Tₙ)ₙ∈ℕ is any sequence of bounded linear maps E→F; for each n the range R(Tₙ) is finite dimensional; T:E→F is bounded linear; ‖Tₙ−T‖→0 in operator norm. Then T is compact, meaning that the image of the closed unit ball of E has compact closure in the norm topology of F. This is uniform convergence on the unit ball, not pointwise convergence. There is no uniform rank bound. No converse approximation property is asserted and no numerical witness is returned. The source proof of closure of compact operators uses total boundedness of images and completeness of F, but not completeness of E.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Domain carrier universe only. |
| Universe level `u_2` | typing | Target carrier universe only. |
| `E : Type u_1` | ruled | `plan.md` section 14 permits dropping unneeded completeness of the domain; independent proof below. |
| `F : Type u_2` | source | Arbitrary target Banach space. |
| `[NormedAddCommGroup E]` | ruled | `plan.md` section 14: normed domain is sufficient; proof below. |
| `[NormedSpace ℝ E]` | standing | Real normed-space scalars in the source chapter. |
| `[NormedAddCommGroup F]` | standing | Normed additive structure of the target Banach space. |
| `[NormedSpace ℝ F]` | standing | Real scalars. |
| `[CompleteSpace F]` | standing | Chapter 6 assumes F Banach; this completeness is needed. |
| `Tn : ℕ → E →L[ℝ] F` | source | Sequence of bounded real-linear operators. |
| `T : E →L[ℝ] F` | source | Bounded real-linear limit operator. |
| `hfin : ∀ n, FiniteDimensional ℝ (LinearMap.range (Tn n))` | source | Every operator has genuinely finite-dimensional range. |
| `n : ℕ` in `hfin` | source | All sequence indices, without a uniform rank bound. |
| `hlim : Tendsto (fun n => ‖Tn n - T‖) atTop (nhds 0)` | source | Operator-norm convergence to zero of the difference. |
| `n : ℕ` in the convergence function | source | Sequence index tending to infinity. |
| `x : E` in `T '' Metric.closedBall 0 1` | source | Every vector of norm at most one, in the whole domain. |

No project-defined structure or hypothesis bundle occurs. `FiniteDimensional` is a genuine upstream finiteness proposition, not an inequality involving `finrank`.

## Source, note, and Lean

The note accurately reproduces Corollary 6.2's convergence mode and compactness conclusion. It states E is normed, F is Banach, and explicitly identifies in Fidelity the omission of the source's unnecessary completeness of E. The production target at `lean/AnalysisBase/FunctionalAnalysis/CompactOperatorBasics.lean:47` and its challenge agree in all binders, finite-rank conditions and conclusion. Relative compactness is expressed as compactness of the closure of T of the closed unit ball, exactly the source's definition. There is no substitution of pointwise convergence, no fixed uniform rank, and no converse approximation-property claim.

Independent proof of the section 14 generalization: for each n, Tₙ maps the unit ball to a bounded subset of its finite-dimensional range, hence to a totally bounded subset of F. Given ε>0, choose n with ‖Tₙ−T‖<ε/3 and choose a finite ε/3-net for Tₙ of the unit ball. For every x with ‖x‖≤1, ‖Tx−Tₙx‖<ε/3, so the same centers form a finite ε-net for T of the unit ball. Thus that image and its closure are totally bounded. The closure is complete because F is complete, so it is compact. The completeness of E is never used. This is the ordinary operator approximation argument and applies directly to the cited book result.

## Definitions, vacuity, and dependencies

Definition body: PASS for finite-dimensional range and norm-topology compact closure. Carrier: PASS; the range is a real subspace of F and compactness is in F's norm topology. Representative independence: PASS; no quotient representatives are selected. Characterization: PASS; finite rank is genuine finiteness of the range, and compactness is Brezis's defining condition. Choice: PASS; the public statement does not pick bases, finite nets or a fallback dimension. `FiniteDimensional` cannot become true merely because `finrank` defaults to zero in infinite dimension.

There is no existential constant in the conclusion. In the proof the index n and finite net may depend on ε and the entire approximating sequence; this matches compactness and does not require a rate or a rank bound absent from the source. The hypotheses are satisfiable, for example with Tₙ=T any fixed finite-rank operator, including a nonzero operator on ℝ. A genuinely infinite-rank example is diagonal T on real ℓ² with coefficients 1/(k+1), approximated in operator norm by its finite-rank coordinate truncations. No integral, derivative or division appears in the target. General vector spaces have precisely the needed completeness on the target F. The support, L∞ duality, and weak-L¹-subsequence traps do not occur; the compactness is strong norm compactness of the closure.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.
