# Report: `FRIEDMAN-HILBERT-SEPARABLE`

## Summary

From Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982; PDF page $n$ holds printed
pages $2n - 8$ and $2n - 7$), three of the four requested results were stated and proved in
`lean/AnalysisBase/FunctionalAnalysis/SeparableHilbert.lean` (with exact matching signatures and
proposed notes in `docs/proposals/FRIEDMAN-HILBERT-SEPARABLE.md`), and one result (Theorem 6.4.8)
was dropped because it is already proved in the library.

All three implemented theorems are stated uniformly over `{𝕜 : Type*} [RCLike 𝕜]`, covering both
complex Hilbert spaces (Friedman's Definition 6.1.1, printed p. 201) and real Hilbert spaces
(Friedman's remark at the bottom of printed p. 201).

## Stated and Proved

In `lean/AnalysisBase/FunctionalAnalysis/SeparableHilbert.lean` (namespace
`AnalysisBase.FunctionalAnalysis`):

1. **Corollary 6.2.6 (printed p. 207)** — `hilbert_reflexive_and_weakly_seqCompact_iff`
   (proposed note `Hilbert-Reflexive-Weakly-SeqCompact`):
   - Every Hilbert space $H$ over $\mathbb{K}$ (`[RCLike 𝕜]`) is reflexive
     (`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H)`), proved directly from the
     Fréchet–Riesz isomorphism `InnerProductSpace.toDual 𝕜 H` as in Friedman's proof.
   - $H$ is weakly sequentially complete: every weak Cauchy sequence `(u n)` in $H$ converges
     weakly to an element of $H$, proved via Banach–Steinhaus on $H^\star$ and reflexivity.
   - A subset $K \subseteq H$ is weakly sequentially compact if and only if $K$ is norm-bounded and
     weakly sequentially closed, proved without any separability assumption on $H$ by combining
     Banach–Steinhaus, Riesz point separation, and `exists_subseq_weakly_tendsto_of_reflexive`
     on the underlying real Hilbert space `InnerProductSpace.rclikeToReal 𝕜 H` lifted to $\mathbb{K}$
     via `RCLike.reCLM` and `RCLike.imCLM`.
2. **Theorem 6.2.7 (printed pp. 207–208, Lax–Milgram)** — `existsUnique_sesquilinear_lax_milgram`
   (proposed note `Sesquilinear-Lax-Milgram`):
   - For a continuous sesquilinear form `B : H →L[𝕜] H →L⋆[𝕜] 𝕜` (linear in the first slot and
     conjugate-linear in the second) satisfying Friedman's modulus coercivity condition (6.2.3),
     `c * ‖x‖ ^ 2 ≤ ‖B x x‖` ($c > 0$), and any `f : StrongDual 𝕜 H`, there exists a unique `z : H`
     such that `∀ x : H, f x = B x z`.
   - Proved by constructing the continuous $\mathbb{K}$-linear Riesz operator `T : H →L[𝕜] H`
     characterized by `⟪T y, x⟫_𝕜 = B x y` and applying
     `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`.
3. **Corollary 6.4.9 (printed p. 216)** — `nonempty_linearIsometryEquiv_L2_Ioo`
   (proposed note `Separable-Hilbert-Isometric-L2-Ioo`):
   - Any infinite-dimensional (`¬ FiniteDimensional 𝕜 H`) separable Hilbert space $H$ over
     $\mathbb{K}$ (in any universe) is isometrically isomorphic (`≃ₗᵢ[𝕜]`) to
     `MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))`.
   - Proved by constructing $\mathbb{N}$-indexed Hilbert bases on both $H$ and $L^2((0, 1); \mathbb{K})$
     (using `MeasureTheory.Lp.SecondCountableTopology` for separability of $L^2(0, 1)$ and the
     disjoint subinterval indicators of $(\frac{1}{n+2}, \frac{1}{n+1}) \subset (0, 1)$ for
     infinite-dimensionality) and composing their `HilbertBasis.repr` isometries with
     $\ell^2(\mathbb{N}, \mathbb{K})$.

## Already in Mathlib or the Library (Dropped / Reused)

- **Dropped — Friedman, Theorem 6.4.8 (printed p. 216):** Already proved in
  `lean/AnalysisBase/FunctionalAnalysis/FourierBestApproximation.lean` as
  `AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_of_separable` (proposed as note
  `SeparableHilbertSpacesIsometric` in `docs/proposals/EASY-7.md`). Note that the existing theorem
  places `E` and `F` in a single universe `Type u`; to allow `H : Type*` in Corollary 6.4.9 to live
  in an arbitrary universe independent of `Lp 𝕜 2 ...`, `SeparableHilbert.lean` proves a `private`
  helper `exists_nat_hilbertBasis` without duplicating the public theorem or proposed note.
- **Comparison with `HilbertBasisCountable.lean`, `HilbertProjection.lean`, `ComplexHilbert.lean`,
  `ComplexStampacchia.lean`, `Stampacchia.lean`, and Mathlib:**
  - `HilbertBasisCountable.lean` proves `countable_of_orthonormal_set` and Brezis Theorem 5.11
    (`exists_countable_orthonormal_basis`), reused here for Corollary 6.4.9.
  - `HilbertProjection.lean` proves `hilbert_uniformConvexSpace_and_reflexive` (uniform convexity
    and reflexivity over $\mathbb{R}$ only, without $\mathbb{C}$/`[RCLike 𝕜]`, weak sequential
    completeness, or the subset weak sequential compactness equivalence of Corollary 6.2.6) and
    symmetric real `lax_milgram_energy_minimizer`.
  - Mathlib's `IsCoercive.continuousLinearEquivOfBilin` and `Stampacchia.lean` cover real bilinear
    forms; `ComplexStampacchia.lean` assumes real-part coercivity `Re a(u, u) ≥ α ‖u‖²` (strictly
    stronger over $\mathbb{C}$ than Friedman's modulus coercivity `‖B x x‖ ≥ c ‖x‖²`); and
    `ComplexHilbert.lean` proves operator bijectivity `bijective_of_norm_inner_ge` over $\mathbb{C}$
    rather than sesquilinear functional representation over `[RCLike 𝕜]`.

## Left Out

None (other than Theorem 6.4.8, dropped as already implemented in `FourierBestApproximation.lean`).

## New Public Definitions

None (`0` new public definitions; only `private` helper theorems). No owner approval for new
definitions is needed.

## Points of Interpretation / Notes for the Owner

1. **Sequential formulation in Corollary 6.2.6:** In Friedman's Section 4.10 (Definition 4.10.2,
   printed p. 161), "weakly complete" means weak sequential completeness and "weakly closed" is
   explicitly defined as sequential weak closedness (closure under weak limits of weakly convergent
   sequences); the "Thus, in particular" clause in Corollary 6.2.6 invokes Theorems 4.10.8 and
   4.10.9 (printed pp. 162–163), where compactness of subsets is weak sequential compactness (this
   also matches the inventory entry in `paper_registry/inventory/Friedman1982-classified.csv`).
2. **Bundled sesquilinear map in Theorem 6.2.7:** Following `ComplexStampacchia.lean`, Friedman's
   linearity in $x$, conjugate-linearity in $y$, and bound $|B(x, y)| \le C \|x\| \|y\|$ ($C > 0$)
   are bundled as Mathlib's `B : H →L[𝕜] H →L⋆[𝕜] 𝕜`.
3. **Universe polymorphism in `FourierBestApproximation.lean`:** When turning `EASY-7.md` into a
   challenge, the owner may optionally wish to relax `(E F : Type u)` to `{E : Type*} {F : Type*}`
   in `FourierBestApproximation.nonempty_linearIsometryEquiv_of_separable`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.SeparableHilbert check_axioms` passed with zero
  errors and zero linter warnings on `SeparableHilbert.lean`.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SeparableHilbert` reported
  `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check` passed.
