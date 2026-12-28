# Fidelity audit: Lp-Reflexive

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Theorem 4.10, pp. 95–97: every real Lp is reflexive when 1 < p < infinity. The source permits sigma-finite, not just finite-total, measure. Canonical evaluation into the bidual is onto: every bidual element has one representative x working for all dual functionals. Endpoints generally fail.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | standing | Underlying measure space |
| MeasurableSpace α | standing | Source sigma-algebra |
| μ : Measure α | standing | Source measure |
| [IsFiniteMeasure μ] | ruled | plan.md section 7 restricted-statement decision of 22 November 2026; restriction explicit in Statement and Fidelity |
| p : ℝ≥0∞ | source | Lp exponent |
| [Fact (1 ≤ p)] / Fact.out | typing | Provides normed-space instances; follows from hp |
| hp : 1 < p | source | Strict lower endpoint |
| hp_top : p ≠ ⊤ | source | Finite exponent |
| Φ in Function.Surjective | source | Every element of the continuous bidual |
| ∃ x : Lp ℝ p μ in surjectivity | source | Representative of the bidual element |
| inclusionInDoubleDual x = Φ | source | Equality as continuous functionals on the dual |
| ∀ ψ : StrongDual ℝ (Lp ℝ p μ), ψ x = Φ ψ | source | Unfolded meaning of that equality, not an additional hypothesis |

## Source → note → Lean

Verdict: PASS

The definition of reflexivity in the Statement matches precisely the conclusion at `lean/AnalysisBase/Lp/Reflexive.lean:42` and its challenge. This is a restricted finite-measure case. The Statement says finite measure, and Fidelity explicitly says the source has sigma-finite measure and that the present result covers only the finite-measure case. Thus it satisfies all three conditions of the plan.md section 7 restricted-statement decision; it should not count as full coverage of Brezis 4.10. The reference to infinite measure as a later target is historical prose, since the separate sigma-finite target now exists.

I unfolded `NormedSpace.inclusionInDoubleDual`: it is `ContinuousLinearMap.apply`, with evaluation J(x)(ψ)=ψ(x). Surjectivity therefore asserts ∀Φ ∃x ∀ψ, Φ(ψ)=ψ(x), the canonical bidual property, not an arbitrary abstract isomorphism and not merely injectivity. The witness x may depend on Φ, μ and p, but not on ψ. The Lp carrier is the a.e. quotient of real functions with finite norm. The dual and bidual are continuous strong duals; no algebraic dual, fake topology or assumed reflexivity class appears. No project-defined structure occurs in the statement closure.

Independent proof sketch: let q be conjugate to p, so 1<q<infinity as well. Identify (Lp)* with Lq by integral pairing, compose any Φ in (Lp)** with this pairing, and apply duality for q to obtain x in Lp. Applying the first duality again to an arbitrary ψ in (Lp)* gives J(x)(ψ)=Φ(ψ). Both uses of Hölder have nonzero finite conjugate exponents, and no integral can be a nonintegrable zero. This proof works in the finite setting in the Statement. Equivalently, Clarkson and Milman–Pettis give reflexivity.

Nonvacuity: on a one-point probability space and p=2, Lp=R and the canonical evaluation map is onto. On [0,1] it is the familiar infinite-dimensional reflexivity result. Zero measure is harmless. Neither endpoint is wrongly included: L1([0,1]) is not reflexive, and L-infinity([0,1]) is not reflexive either, since reflexivity of a continuous dual implies reflexivity of its predual. For the sigma-finite target, counting measure on N supplies the standard ℓ1/ℓ-infinity endpoint examples too. No unconditional assertion about arbitrary Banach-valued Lp is made. Division by zero, differentiation and C_c conventions are absent. This is full reflexivity for the stated setting, not only weak compactness with an assumed compactness premise.

Citation precision: the discussion of L-infinity nonreflexivity is in §4.3 C, pp. 101–102; Remark 5 alone describes L1 duality. 

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed with no warning for this statement and no nullary-Prop warning in its closure. Its three task warnings concern unrelated paper results; its sole failure is the stale built book edition. No regeneration or new Lean compilation was performed. The production signature agrees with the named challenge. No other auditor comparison or seeded-test expectation was read.

