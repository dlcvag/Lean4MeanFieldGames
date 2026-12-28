# Fidelity comparison: Linear-Coarea-Formula-Polar

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Source: literature/books/foundations/EvansGariepy2015.pdf, Lemma 3.4 pp.126–127 and polar decomposition Theorem 3.5/Definition 3.4 pp.109–111. Fix n>=m and linear L:R^n→R^m. Given any symmetric S:R^m→R^m and isometric embedding O:R^m→R^n with L=S O*, and any Lebesgue-measurable A, the fiber integral of H^{n-m} equals |det S|*Lebesgue(A). There is no invertibility assumption on S; the proof splits singular and nonsingular cases. The absolute determinant is independent of the factorization, because its square is det(L L*).

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows for common parameters cover every occurrence in the listed declarations and nested predicates.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E : Type* | ruled | plan.md section 14: finite-dimensional inner-product coordinates; independent transport proof below. |
| [NormedAddCommGroup E] | typing | Normed structure underlying the inner product. |
| [InnerProductSpace ℝ E] | standing | Euclidean metric and adjoint. |
| [FiniteDimensional ℝ E] | standing | Source finite Euclidean dimension; rules out finrank junk. |
| [MeasurableSpace E] | typing | Measure-theoretic type structure. |
| [BorelSpace E] | standing | Borel sigma-algebra compatible with Euclidean volume. |
| F : Type* | ruled | plan.md section 14: finite-dimensional inner-product coordinates; independent transport proof below. |
| [NormedAddCommGroup F] | typing | Normed structure underlying the inner product. |
| [InnerProductSpace ℝ F] | standing | Euclidean metric and adjoint. |
| [FiniteDimensional ℝ F] | standing | Source finite Euclidean dimension; rules out finrank junk. |
| [MeasurableSpace F] | typing | Measure-theoretic type structure. |
| [BorelSpace F] | standing | Borel sigma-algebra compatible with Euclidean volume. |
| L | source | Arbitrary linear map. |
| A | source | Arbitrary source set. |
| hA : NullMeasurableSet A volume | source | Lebesgue measurability, not just Borel measurability. |
| y : F | source | Fiber integration variable. |
| O : F →ₗ[ℝ] E | source | Polar isometric embedding. |
| S : F →ₗ[ℝ] F | source | Symmetric polar factor. |
| hO : adjoint O ∘ O = id | source | Exactly the isometry condition. |
| _hS : S.IsSymmetric | source | Symmetry from the source factorization. |
| hL : L = S ∘ adjoint O | source | Given factorization. |

## Comparison and verdict

Verdict: PASS

The signature in `lean/AnalysisBase/Lp/LinearCoarea.lean` agrees with the corresponding target in `Challenges/AnalysisBase/Lp/LinearCoarea.lean` and with the note, including NullMeasurableSet, normalized Euclidean Hausdorff measure, and the ENNReal lower integral. The source reference is specifically Lemma 3.4(ii), so the separately recorded measurability part (i) is not silently substituted for or omitted from the named target.

Independent section 14 generalization proof: choose orthonormal coordinate isometries for E and F. They preserve canonical volume, normalized Hausdorff measure, fibers, adjoints and determinant, so the Euclidean formula transports unchanged. More directly, for a full-rank polar factor use the orthogonal decomposition E=range(O)⊕ker(O*); Tonelli integrates the Hausdorff measure on the complementary factor and gives volume(A). The change of variables S contributes |det S|. If det S=0, all nonempty fibers lie over a proper subspace of F, a volume-null set, hence the nonnegative integral is zero and agrees with 0*volume(A), even when volume(A)=infinity. Completion from Borel to Lebesgue-measurable sets follows by sandwiching A between Borel sets whose difference is null and applying this same formula to that null difference. This is useful reusable inner-product measure geometry, not an infinite-dimensional generalization.

hO implies O is injective and dim F<=dim E, so omission of a separate dimension inequality is legitimate and natural subtraction does not hide a negative dimension. Symmetry is unused by the proof but belongs to the source's polar description, not an excess assumption. The theorem quantifies over every supplied factorization; it does not select a convenient S or assume S invertible. Taking O to be a coordinate inclusion and S=identity yields a nontrivial projection example. Taking S=0 tests the singular case.

Both zero-dimensional spaces are included consistently: when F={0}, the fiber integral is the full-dimensional measure of A and the empty determinant is 1. When E=F={0}, the formula reduces to counting the single point. The integral is nonnegative extended-valued and never uses the Bochner nonintegrability fallback. Infinite fibers on a codomain-null set are allowed. No unspecified constant or theorem witness occurs: the factor is determined by L (and in polar form equals |det S| independently of the allowed factorization).

All structures in the signature are standard Mathlib structures, with no project-defined bundle hiding hypotheses. The theorem is the full linear coarea identity, not just the injective, invertible, finite-volume, or smooth-set case. No classical-derivative, scalar-duality, vector-valued, compact-support, or weak-L1 trap is relevant. The source's nearby Theorem 3.4(vi) prints a false second identity O O*=I for a nonsurjective embedding; this audit uses only O*O=I, as does the target, so that source misprint does not enter the argument.

## Mechanical check

`python3 tools/mfg.py coherence` reported no statement-specific warning and no argument-free Prop warning for this closure. It exited 1 because the generated book and status editions are stale, and printed five unrelated paper task-status warnings. No build or recording command was run. No other comparison or audit fixture was read.
