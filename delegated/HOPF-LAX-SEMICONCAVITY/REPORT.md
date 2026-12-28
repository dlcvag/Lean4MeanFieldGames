# Task Report: `HOPF-LAX-SEMICONCAVITY`

## 1. What Was Stated and Proved

Both target results from L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §3.3.3, were stated in `docs/proposals/HOPF-LAX-SEMICONCAVITY.md` and proved in `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean` with exact character-for-character matching signatures:

1. **Evans §3.3.3, Lemma 3 (Semiconcavity, printed p. 129)** — `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial` (proposed note: `Hopf-Lax-Semiconcavity-Initial-Data`):
   - Under the standing §3.3.2 hypotheses (`ConvexOn ℝ Set.univ L`, `Superlinear L`, and `LipschitzWith K g`) and the initial semiconcavity bound `∀ x z, g (x + z) - 2 * g x + g (x - z) ≤ C * ‖z‖ ^ 2`, proves that for all `t > 0` and `x, z : EuclideanSpace ℝ (Fin n)`,
     ```lean
     hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤ C * ‖z‖ ^ 2
     ```
   - **Non-vacuity / false-statement check**: Omitting the standing §3.3.2 growth and Lipschitz hypotheses makes the naive statement false in Lean (e.g., for $n = 1$, $L(q) = \frac{1}{2}|q|^2$, $g(x) = -|x|^2$, $C = -2$, $t = 1$, $g$ satisfies $g(x + z) - 2g(x) + g(x - z) = -2|z|^2 \le C|z|^2$, while $y \mapsto \frac{1}{2}|x - y|^2 - |y|^2$ is unbounded below so `hopfLax L g x 1` evaluates to Mathlib's junk `sInf` value `0`, violating $0 \le -2|z|^2$). Making `ConvexOn ℝ Set.univ L`, `Superlinear L`, and `LipschitzWith K g` explicit matches `HopfLax.lean` and ensures the `iInf` in `hopfLax` is always bounded below.

2. **Evans §3.3.3, Lemma 4 (Semiconcavity again, printed p. 130)** — `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex` (proposed note: `Hopf-Lax-Semiconcavity-Uniformly-Convex`):
   - For `H : EuclideanSpace ℝ (Fin n) → ℝ` of class `C²` (`ContDiff ℝ 2 H`), uniformly convex with constant `0 < θ` (`∀ p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ`), Lagrangian `L` given by the Legendre transform `∀ q, L q = ⨆ p, inner ℝ p q - H p`, and `LipschitzWith K g` (with no semiconcavity assumption on `g`), proves that for all `t > 0` and `x, z : EuclideanSpace ℝ (Fin n)`,
     ```lean
     hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤
       1 / (θ * t) * ‖z‖ ^ 2
     ```
   - Supporting private lemmas establish one-dimensional quadratic-shifted line convexity (`convexOn_line_sub_quad`), the global quadratic lower bound `H 0 + fderiv ℝ H 0 p + θ / 2 * ‖p‖ ^ 2 ≤ H p` (`quad_lower_bound_of_hessian`), Evans's midpoint strong convexity inequality (36) (`midpoint_le_of_hessian`), boundedness above and linear lower growth of the Legendre transform `L = H*` (`bddAbove_legendre_term`, `legendre_exists_linear_lower_bound`), and Evans's dual midpoint smoothness estimate (37) `(1/2) L(v₁) + (1/2) L(v₂) ≤ L((v₁ + v₂)/2) + (1/(8θ)) ‖v₁ - v₂‖²` (`legendre_midpoint_smooth`).

## 2. What Mathlib and the Library Already Had

- **`lean/PDEBase/HamiltonJacobi/HopfLax.lean`**: Provided `hopfLaxInf`, `hopfLax`, `Superlinear`, `Superlinear.exists_bound`, and `hopfLax_of_pos`. (Its `bddBelow_term`, `hopfLaxInf_le`, and `exists_term_lt` helpers are `private` to `HopfLax.lean`, so `HopfLaxSemiconcavity.lean` includes thin `private` counterparts.)
- **`lean/AnalysisBase/Convex/`**: Has general Banach-space extended-real Fenchel conjugacy (`AnalysisBase.Convex.conjugate` on `StrongDual ℝ E → EReal`) and biconjugation/optimizer theory, but no Hopf–Lax semiconcavity or dual midpoint smoothness estimate for real-valued Euclidean Legendre transforms.
- **Mathlib**: Provided `convexOn_univ_of_deriv2_nonneg` and `ConvexOn.le_slope_of_hasDerivAt` (`Mathlib.Analysis.Convex.Deriv`), `StrongConvexOn` / `UniformConvexOn` (`Mathlib.Analysis.Convex.Strong`, which lacks second-derivative criteria and Legendre-dual smoothness), `ContDiff.fderiv_right`, `isCompact_closedBall`, and `ciInf`/`ciSup` order lemmas. Neither Lemma 3 nor Lemma 4 existed in Mathlib or `lean/`.

## 3. What Was Left Out

Nothing was left out; both Lemma 3 and Lemma 4 are proved completely without `sorry` or extra axioms.

## 4. New Definitions Needing Owner Approval

None. Both theorem signatures use only existing Mathlib declarations plus `PDEBase.HamiltonJacobi.hopfLax` and `PDEBase.HamiltonJacobi.Superlinear` from `lean/PDEBase/HamiltonJacobi/HopfLax.lean`. (Note that `hopfLax` and `Superlinear` themselves currently live in `lean/PDEBase/HamiltonJacobi/HopfLax.lean` rather than under `lean/PDEBase/Spec/`, which will be relevant when challenges for `HamiltonJacobi` are created.)

## 5. Uncertainties and Design Choices

- **Time domain `0 < t` in Lemma 3**: Stated with `0 < t` matching Evans's printed Lemma 3 (`x, z ∈ ℝⁿ, t > 0`, p. 129) and Lemma 4 (`t > 0`, p. 130). Since `hopfLax L g x 0 = g x`, the Lemma 3 inequality also holds trivially at `t = 0` directly from `hg_sc`.
- **Coordinate-free Hessian in Lemma 4**: Evans writes uniform convexity (35) in coordinates as `∑_{i,j=1}^n H_{p_i p_j}(p) ξ_i ξ_j ≥ θ |ξ|^2`; we state this on `EuclideanSpace ℝ (Fin n)` as `θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ`, matching the coordinate-free vector style of `HopfLax.lean`. Under `ContDiff ℝ 2 H`, `fderiv ℝ (fderiv ℝ H) p` is a genuine continuous bilinear map everywhere and equals the coordinate sum by bilinearity.
- **Deduction of convexity and superlinearity in Lemma 4**: `ConvexOn ℝ Set.univ H` and `Superlinear H` follow automatically from `ContDiff ℝ 2 H`, `0 < θ`, and `θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ`, so they are omitted as redundant hypotheses in `hopfLax_semiconcave_of_uniformConvex`.

## 6. Verification Run Summary

- `lake build PDEBase.HamiltonJacobi.HopfLaxSemiconcavity check_axioms`: passed (`Build completed successfully`).
- `lake exe check_axioms PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`: `check_axioms: OK (60 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6859 declarations in 273 modules)`, `check_axioms: OK (6859 declarations)`, `coherence: 430 notes, 0 problems`).
