# Report: `TORUS-SOBOLEV-CONSTANTS-LIPSCHITZ`

## Summary of Work

1. **Proposals (`docs/proposals/TORUS-SOBOLEV-CONSTANTS-LIPSCHITZ.md`):**
   - Wrote proposed target statements, mathematical prose descriptions, printed-page citations
     (`brezisFunctionalAnalysisSobolev2010`, `evansgariepy2015`,
     `evansPartialDifferentialEquations2010`), and exact Lean signatures in namespace
     `AnalysisBase.Sobolev` for all four requested notes:
     - `Torus-Sobolev-Zero-Gradient-Constant` (`torus_sobolev_zero_gradient_constant`)
     - `Torus-Sobolev-Exponent-Inclusion` (`torus_sobolev_exponent_inclusion`)
     - `Torus-Lipschitz-W1-Infty` (`torus_lipschitz_w1_infty`)
     - `Torus-W1-Infty-Lipschitz-Representative` (`torus_w1_infty_lipschitz_representative`)
   - No new public `Spec/` definitions were needed: every signature uses only `Mathlib` and the
     reviewed specifications in `lean/AnalysisBase/Spec/Domains/Torus.lean` and
     `lean/AnalysisBase/Spec/Sobolev/Torus.lean`.

2. **Proofs (`lean/AnalysisBase/Sobolev/TorusLipschitz.lean`):**
   - Proved all four theorems cleanly (601 lines, zero `sorry`, only standard axioms
     `propext`, `Classical.choice`, `Quot.sound`, all helper declarations `private`):
     - `torus_sobolev_zero_gradient_constant`: forward direction from `TorusPoincare.poincare`
       together with `TorusPoincare.centeredValue_ae_eq`; converse direction from
       `Torus.value_injective`, `Torus.value_const`, and `Torus.gradient_const`.
     - `torus_sobolev_exponent_inclusion`: componentwise `MemLp.mono_exponent` and
       `eLpNorm_le_eLpNorm_of_exponent_le` on the probability measure `torusMeasure d`, lifted via
       `Torus.ofWeakGradient` and bounded in the maximum graph norm `Torus.norm_eq`.
     - `torus_lipschitz_w1_infty`: proved `torusSection_measurePreserving` to transport
       Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) from `euclideanCell d` to
       `torusMeasure d`, and proved `HasWeakDeriv` + strong measurability of
       `fun x => partialDeriv i f (torusSection d x)` by discrete difference quotients along
       `((n : ℝ) + 1)⁻¹`, translation invariance of `torusMeasure d`, and dominated convergence.
     - `torus_w1_infty_lipschitz_representative`: mollified `u : Torus.W1p d ⊤` embedded into
       `Torus.W1p d 1` via `TorusDensity.smoothMollify`, proved uniform `L^∞` value bounds
       $\|\varphi_n\|_\infty \le \|u\|_{L^\infty}$ and coordinate derivative bounds
       $\|\partial_i \varphi_n\|_\infty \le \|\partial_i u\|_{L^\infty}$ via Young's inequality /
       measure-preserving reflection, deduced uniform Lipschitz constant
       $\sum_{i : \mathrm{Fin}\,d} \|\partial_i u\|_{L^\infty}$ for the mollified lifts, extracted a
       uniformly convergent subsequence on the compact torus by Arzelà–Ascoli
       (`BoundedContinuousFunction.arzela_ascoli₂`), and identified its periodic lift with `u` a.e.
       through $L^1(\mathbb{T}^d)$ convergence (`TorusDensity.tendsto_ofSmooth_smoothMollify`).

## Notes & Points to Highlight for Landing

- **Non-vacuity of `partialDeriv` in `torus_lipschitz_w1_infty`:** Because
  `AnalysisBase.Domains.partialDeriv i f y := fderiv ℝ f y (EuclideanSpace.single i 1)` evaluates
  to `0` where `f` is not differentiable, `torus_lipschitz_w1_infty` includes
  `(∀ᵐ x ∂torusMeasure d, DifferentiableAt ℝ f (torusSection d x))` as its first conjunct so that
  the displayed classical partial derivative is provably genuine almost everywhere on
  $\mathbb{T}^d$.
- **Bibliography note on `Torus-Sobolev-Exponent-Inclusion`:** Neither Brezis nor Evans nor
  Evans–Gariepy states a standalone numbered Sobolev exponent-inclusion proposition; as noted in
  the proposal, it is the immediate componentwise specialization to $W^{1,p}(\mathbb{T}^d)$ of
  finite-measure $L^p \hookrightarrow L^q$ monotonicity (Brezis, §4.2, Theorem 4.6, p. 92; Evans,
  Appendix D.1, Theorem 2, p. 649).
- **Merge note (`lean/AnalysisBase/Sobolev/TorusLipschitz.lean`):** An earlier parallel packet
  (`TORUS-W1INF`) also created `lean/AnalysisBase/Sobolev/TorusLipschitz.lean` on `main` (containing
  `norm_torusTranslate_value_sub_le_top`, `torus_rellich_compact_top`, and
  `torus_rellich_subsequence_top`). All helper declarations in this branch's
  `TorusLipschitz.lean` are `private`, and the four public theorem names here are completely
  disjoint from `TORUS-W1INF`'s declarations, so the two sections can be concatenated cleanly when
  landing.
