# Fidelity audit: Lp-Duality-Sigma-Finite

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Theorem 4.11, p. 97: for every 1 < p < infinity and every continuous real linear functional phi on Lp, there exists a unique u in Lq, q conjugate to p, such that phi(f)=integral u f for EVERY f in Lp, and ||u||q=||phi||. Theorem 4.14, p. 99, supplies exactly the p=1, q=infinity endpoint. Uniqueness is as an equivalence class modulo null sets; u depends on phi and the ambient space, never on f. p=infinity is excluded, since (L-infinity)* is larger than L1.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | standing | Underlying measure space |
| MeasurableSpace α | standing | Source sigma-algebra |
| μ : Measure α | standing | Source measure |
| [SigmaFinite μ] | standing | Chapter 4 convention, needed at p=1 |
| p : ℝ≥0∞ | source | Domain exponent |
| q : ℝ≥0∞ | source | Conjugate exponent |
| [Fact (1 ≤ p)] / Fact.out | source | p≥1, including the endpoint |
| [Fact (1 ≤ q)] / Fact.out | typing | Follows from conjugacy and supplies norm instances |
| [ENNReal.HolderConjugate p q] | source | Conjugate exponents |
| HolderTriple.inv_add_inv_eq_inv at r=1 | source | Exactly p⁻¹+q⁻¹=1, not a hidden analytic hypothesis |
| hp_top : p ≠ ⊤ | source | Excludes the false L-infinity dual representation |
| φ : Lp ℝ p μ →L[ℝ] ℝ | source | Arbitrary continuous real linear functional |
| ∃ g : Lp ℝ q μ | source | One representer depending on φ |
| ‖g‖ = ‖φ‖ | source | Isometry, not merely a norm bound |
| ∀ f : Lp ℝ p μ, φ f = ∫ g*f | source | Same g represents φ on every test |
| x : α in integrals | typing | Integration variable |
| ∀ g′ : Lp ℝ q μ | source | Arbitrary competing representer |
| ∀ f : Lp ℝ p μ, φ f = ∫ g′*f | source | Representation condition for the competitor |
| g′ = g | source | Uniqueness as an Lq equivalence class |

## Source → note → Lean

Verdict: PASS

The note combines Theorem 4.11 with its p=1 endpoint Theorem 4.14 and retains all parts: existence, universal testing, uniqueness and norm equality. The signature at `lean/AnalysisBase/Lp/DualitySigmaFinite.lean:331` and the challenge agrees. There is no suppressed separability or finite-total-measure hypothesis. In particular, q=infinity is allowed when p=1. Inspecting the upstream `HolderConjugate` abbreviation shows its only field is the reciprocal equality, so no representation theorem has been hidden in a bundle.

The conclusion chooses g once for φ, before all f. It quantifies over every competitor g′ satisfying the representation identity, without requiring that competitor to satisfy the norm equality first. This is genuine uniqueness. The dependence of g on the ambient measure, exponents and φ matches the source, and the norm constant is exactly one. An isometric equivalence is not explicitly packaged, but uniqueness immediately forces linearity of the inverse representation, and Hölder provides the map in the other direction; nothing substantive from the source is lost.

All products are integrable by Hölder, including L-infinity times L1. Lp membership is on equivalence classes with finite eLpNorm, so selected function representatives agree a.e., their products agree a.e., and the displayed integrals are independent of selection. `Lp.norm` does not turn a divergent eLpNorm into a misleading zero because membership excludes divergence. No local project-defined predicate is used; upstream Lp, continuous linear maps and conjugacy have their standard meanings. There is no fderiv, zero denominator or compact-support convention in this target.

Independent consistency/proof check: at p>1, scalar Lp duality identifies φ with an Lq function using the usual Radon–Nikodym representation (or the reflexivity proof in Brezis). For p=1, localize to a finite-measure exhaustion, represent the signed integrals of characteristic functions, and test on level sets to bound the density by ||φ||. Local densities agree on overlaps and give a global essentially bounded density; simple functions and continuity extend the identity to all L1. For finite q the same dual norm test gives ||g||q=||φ||, and testing differences on finite-measure sets proves uniqueness. A one-point probability space makes this ordinary scalar multiplication and is a nonzero example; μ=0 gives zero spaces and the unique zero representer.

The bad endpoint p=infinity is expressly excluded. On [-1,1], extend point evaluation on continuous functions to L-infinity by Hahn–Banach. If represented by any L1 function, testing continuous tent functions of height one shrinking to 0 would yield both value one and integrals tending to zero, a contradiction. Thus this is not the known false assertion (L-infinity)*=L1. The note's endpoint example is sound, though Brezis's explicit discussion of the reverse dual occurs in part C, printed p. 102, rather than wholly in Remark 5 on pp. 99–100.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed with no warning for this statement and no nullary-Prop warning in its closure. Its three task warnings concern unrelated paper results; its sole failure is the stale built book edition. No regeneration or new Lean compilation was performed. The production signature agrees with the named challenge. No other auditor comparison or seeded-test expectation was read.

