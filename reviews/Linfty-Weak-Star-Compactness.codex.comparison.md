# Fidelity audit: Linfty-Weak-Star-Compactness

Auditor: codex (OpenAI); 2026-11-27. Independent comparison; no other auditor comparison consulted.

## Source premises recorded before reading Lean

Source inspected: `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies the 2011 book (ISBN 978-0-387-70914-7); the key suffix is not the publication year. Chapter 4, pp. 89–90, fixes a sigma-finite measure space, real scalar functions, and identification modulo equality almost everywhere.

Section 4.3 C(ii), pp. 101–102: every bounded sequence in L-infinity(Omega), Omega a measurable subset of R^N, has one subsequence converging against ALL L1 tests to one L-infinity element. Corollary 3.30, p. 76, gives this for the dual of any separable Banach space; Theorem 4.13, p. 98, gives separability of finite-exponent Lp on a countably generated sigma-algebra; Theorem 4.14, p. 99, identifies (L1)* with L-infinity in the sigma-finite setting. Proposition 3.13(iii), p. 63, preserves any common nonnegative norm bound in the limit. Subsequence and limit depend on the sequence and measure, not on the subsequently chosen test.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| α : Type* | ruled | plan.md section 14 general measure setting; separable-predual proof below |
| MeasurableSpace α | standing | Sigma-algebra |
| [MeasurableSpace.CountablyGenerated α] | source | Brezis p. 98 definition, enabling Theorem 4.13 |
| μ : Measure α | standing | Measure |
| [SigmaFinite μ] | standing | Chapter 4 assumption and L1 duality |
| f : ℕ → α → ℝ | source | Bounded real sequence in L-infinity |
| hf : ∀ n, AEStronglyMeasurable (f n) μ | standing | Measurable representatives modulo null sets |
| n : ℕ in hf and hC | source | Every term of the sequence |
| C : ℝ | source | Arbitrary common essential bound |
| hC : ∀ n, ∀ᵐ x, abs (f n x) ≤ C | source | Bound uniform in n |
| x : α in a.e. assertions and integrals | typing | Point/integration variable |
| ∃ φ : ℕ → ℕ | source | One subsequence |
| ∃ g : α → ℝ | source | One limit representative |
| StrictMono φ | source | Genuine increasing subsequence |
| AEStronglyMeasurable g μ | standing | Limit represents an L-infinity element |
| ∀ᵐ x, abs (g x) ≤ C | source | Proposition 3.13(iii) preserves the bound |
| ∀ h : α → ℝ | source | All predual tests, after φ and g are chosen |
| Integrable h μ | source | h in L1 |
| k : ℕ in convergence | source | Subsequence index |
| Tendsto (∫ f (φ k) * h) to ∫ g*h | source | Weak-star topology sigma(L-infinity,L1) |

## Source → note → Lean

Verdict: PASS

The theorem at `lean/AnalysisBase/Lp/LinftyWeakStar.lean:31` matches its challenge. The Statement explicitly gives the sigma-finite, countably generated setting. Its generalization from the Euclidean case is justified by precisely the separability and duality results identified in Fidelity, within plan.md section 14: L1 is separable, its continuous dual is L-infinity, and the bounded dual ball is compact metrizable in the weak-star topology. A sequence therefore has one convergent subsequence. Weak-star closedness of the radius-C ball supplies the limit bound. This proves the claimed generalization for restricted Borel measures, periodic cells and other countably generated spaces used by the project.

For nonzero μ, hC forces C≥0, and the real-valued hf/hC pair is exactly uniform L-infinity membership. If C<0, hC forces μ=0; choose φ=id and g=0, with the bound holding a.e. vacuously and all pairings zero. Thus omitting a separate C≥0 hypothesis is harmless, including the zero-measure boundary case. No assumption says the sequence is already compact. Constant zero with C=0 is a concrete nonvacuous example on every ordinary sigma-finite countably generated space.

Both products with each integrable h are integrable, since their absolute values are bounded a.e. by max(C,0)*|h|. The integrals cannot encode convergence through a nonintegrable zero fallback. The conclusion gives a.e. measurable representatives of L-infinity classes, invariant under null-set changes; a measurable version can always be chosen. Neither an arbitrary chosen representative nor an arbitrary choice of subsequence affects the meaning: the same φ and g must work for every h. No project-defined bundles occur. This uses (L1)*=L-infinity, never the false reverse assertion (L-infinity)*=L1. Weak-star compactness is not promoted to weak compactness.

Citation/convention qualification: “includes his” in Fidelity must be understood using Borel measure models or replacing completed-measurable functions by Borel representatives. The completed Lebesgue sigma-algebra itself need not be countably generated, so there is no literal class-instance inclusion for that presentation. The Statement is explicit about countable generation, and Brezis's Theorem 4.13 supplies exactly that case; no completion claim appears in the mathematical Statement. The generalization proof above does not rely on the inaccurate literal reading of that phrase.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` completed: no warning names this statement or a nullary Prop in its closure. The only warnings concern three unrelated open paper tasks; the sole failure is the already stale built book edition. No files were regenerated. This is a fidelity audit by source and definition inspection, not a new kernel/build certification. The production and challenge signatures agree; no additional section hypotheses were found. Other comparison files and the seeded-test expectations were not read.

