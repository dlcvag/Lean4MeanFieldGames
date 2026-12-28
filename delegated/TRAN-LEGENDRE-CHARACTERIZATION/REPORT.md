# Report: `TRAN-LEGENDRE-CHARACTERIZATION`

## Summary

Formalized Appendix C (`appendix-L-characterization.tex`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* — the Artstein-Avidan–Milman characterization of the Legendre transform as the unique (up to symmetric invertible linear changes and affine shifts) order-reversing involution on $\mathrm{Cvx}(\mathbb{R}^n)$:

- `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas.lean` (namespace `AnalysisBase.Convex`):
  - **Lemma C.2** (`appendix-L-characterization.tex`, lines 61–68): `orderReversingInvolution_convexEnvelopeInf`, `orderReversingInvolution_iSup`.
  - **Lemma C.6** (`appendix-L-characterization.tex`, lines 186–188): `orderReversingInvolution_deltaFn_exists_affineFn`, `orderReversingInvolution_affineFn_exists_deltaFn` (plus Remark C.7 helpers).
  - **Lemma C.8** (`appendix-L-characterization.tex`, lines 254–256): `orderReversingInvolution_deltaToAffineMap_image_segment`, `orderReversingInvolution_affineToDeltaMap_image_segment`.
  - **Proposition C.5** (`appendix-L-characterization.tex`, lines 179–182, with `1 ≤ n`): `orderReversingInvolution_deltaFn_affine_rep`.
  - **Lemma C.3** (`appendix-L-characterization.tex`, lines 104–114): `orderReversingInvolution_of_deltaFn_rep`.
  - **Lemma C.4** (`appendix-L-characterization.tex`, lines 133–143): `orderReversingInvolution_symm_of_deltaFn_rep`.
- `lean/AnalysisBase/Convex/LegendreCharacterization.lean` (namespace `AnalysisBase.Convex`):
  - **Theorem C.1** (`appendix-L-characterization.tex`, lines 37–47, with `1 ≤ n`): `orderReversingInvolution_eq_legendre_transform`.
- `docs/proposals/TRAN-LEGENDRE-CHARACTERIZATION.md`: dependency order, proposed note names, readable statements, and exact Lean signatures.

Nothing was left unproved.

## Reuse of Existing Library & Mathlib Results

- `AnalysisBase.Convex.AffineCollineation` (`exists_affineEquiv_of_injective_image_line`, Lemma C.9) was present in the clone and used directly in Proposition C.5 on `EuclideanSpace ℝ (Fin n) × ℝ` (`finrank = n + 1 ≥ 2`).
- `AnalysisBase.Spec.Convex.Basic` (`IsProper`, `conjugate`), bridged to `EuclideanSpace ℝ (Fin n)` via `InnerProductSpace.toDual`.
- `AnalysisBase.Convex.ExtendedRealConvexity` (`ERealConvex`, `erealConvex_iff_convex_realEpigraph`, `erealConvex_iSup`, `lowerSemicontinuous_iff_isClosed_realEpigraph`).
- `AnalysisBase.Convex.Biconjugation` (`exists_affine_minorant`, `affine_minorant_representation`).
- Mathlib's `geometric_hahn_banach_closed_point`, `segment`, `affineSpan`, `Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`.

## Findings & Misprints

1. **Class $\mathrm{Cvx}(\mathbb{R}^n)$ (`appendix-L-characterization.tex`, lines 20–21):** The book states that the only lower semicontinuous convex function $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ attaining $-\infty$ is the constant $-\infty$ function. This is **false** for unrestricted extended-real lsc convex functions: $\phi(0) = -\infty$ and $\phi(x) = +\infty$ for $x \ne 0$ has closed convex real epigraph $\{0\} \times \mathbb{R}$, hence is convex and lsc, yet $(\phi^*)^* \equiv -\infty \ne \phi$. We therefore define `CvxClass n` as the intended Artstein-Avidan–Milman class: `ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)`, which includes both constant $\pm\infty$ and all proper lsc convex functions, forms a complete lattice, and satisfies $(\phi^*)^* = \phi$.
2. **Missing dimension hypothesis $n \ge 1$ in Proposition C.5 and Theorem C.1:** For $n = 0$, $\mathrm{Cvx}(\mathbb{R}^0) \cong \mathrm{EReal}$, and the map $T(\bot) = \top$, $T(\top) = \bot$, $T(c) = -c/2$ for $c \ge 0$, $T(c) = -2c$ for $c \le 0$ is an order-reversing involution on $\mathrm{Cvx}(\mathbb{R}^0)$ that is not of the form $\phi^*(0) + c_0 = -c + c_0$. Also Lemma C.9 requires $m = n + 1 \ge 2$. Accordingly, `orderReversingInvolution_deltaFn_affine_rep` and `orderReversingInvolution_eq_legendre_transform` take `(hn : 1 ≤ n)`.
3. **Proof misprints in `appendix-L-characterization.tex`:**
   - Line 167 (proof of Lemma C.4): prints `(T φ)(x) = φ^*(B x + v₀) + ...` where `φ^*(Bᵀ x + v₀)` is meant (symmetry `B = Bᵀ` is not proved until line 169).
   - Line 125 (proof of Lemma C.3): duplicates line 124 verbatim.
   - Line 240 (Remark C.7): already recorded in `paper_registry/misprints/Tran2021.md` (row 19).

## New Public Definitions (for owner approval)

All in `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas.lean`, namespace `AnalysisBase.Convex`:

- `CvxClass`
- `IsOrderReversingInvolution`
- `convexEnvelopeInf`
- `deltaFn`
- `affineFn`
- `euclideanLegendre`
- `matMulVec`
- `deltaToAffineMap`
- `affineToDeltaMap`

## Adherence to Book's Proof

Every result follows the book's argument step by step. In Lemma C.8 (`appendix-L-characterization.tex`, lines 280–284), the book asserts without spelling out the separation step that an affine minorant `l_a + s ≤ max(l_{a₁} + s₁, l_{a₂} + s₂)` satisfies `a ∈ [a₁, a₂]`; we supply that step via `geometric_hahn_banach_closed_point`, and handle both `G₁` and `G₂` symmetrically to obtain exact equality of segment images.

## Verification

- `lake build AnalysisBase.Convex.LegendreCharacterizationLemmas AnalysisBase.Convex.LegendreCharacterization check_axioms`: succeeded (`Build completed successfully (9059 jobs)`), zero errors and zero style warnings.
- `lake exe check_axioms AnalysisBase.Convex.LegendreCharacterizationLemmas`: `check_axioms: OK (202 declarations)`.
- `lake exe check_axioms AnalysisBase.Convex.LegendreCharacterization`: `check_axioms: OK (203 declarations)`.
- `python3 tools/mfg.py check`: exited with code `0` (`check_replay: OK (17176 declarations in 727 modules), in 150 s`, `check_axioms: OK (13575 declarations)`, `coherence: 986 notes, 0 problems`).
- Only allowed files created/modified:
  - `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas.lean`
  - `lean/AnalysisBase/Convex/LegendreCharacterization.lean`
  - `docs/proposals/TRAN-LEGENDRE-CHARACTERIZATION.md`
  - `delegated/TRAN-LEGENDRE-CHARACTERIZATION/REPORT.md`
