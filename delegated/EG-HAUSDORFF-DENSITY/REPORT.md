# Report: EG-HAUSDORFF-DENSITY

## Summary

Implemented and proved Evans–Gariepy (`evansgariepy2015`), Section 2.3, Theorems 2.6 and 2.7
(Hausdorff density theorems in $\mathbb{R}^n$) in
`lean/AnalysisBase/GeometricMeasure/HausdorffDensity.lean`, with proposed vault notes and exact
signatures recorded in `docs/proposals/EG-HAUSDORFF-DENSITY.md`.

## Results Proved

1. `AnalysisBase.GeometricMeasure.hausdorffDensity_eq_zero_ae_compl` (Theorem 2.6, p. 92):
   For $s > 0$ and Borel-measurable $E \subseteq \mathbb{R}^n$ with $\mu_{\mathrm{H}}^s(E) < \infty$,
   the normalized $s$-dimensional Hausdorff density of $E$ tends to $0$ as $r \to 0^+$ at
   $\mu_{\mathrm{H}}^s$-almost every $x \in E^c$.
2. `AnalysisBase.GeometricMeasure.hausdorffUpperDensity_bounds_ae` (Theorem 2.7, p. 93):
   Under the same hypotheses, at $\mu_{\mathrm{H}}^s$-almost every $x \in E$, the upper
   $s$-dimensional Hausdorff density satisfies $2^{-s} \le \Theta^{*s}(E, x) \le 1$.

No new public definitions were introduced; both theorems write out the explicit density ratio with
$\alpha(s) = \sqrt{\pi}^s / \Gamma(s / 2 + 1)$ and use Mathlib's `Filter.Tendsto` and
`Filter.limsup` along `𝓝[>] 0`.

## Reuse and Proof Structure

- **Library reuse:** `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero` from
  `lean/AnalysisBase/Lp/HausdorffBasics.lean` (for the final step of Theorem 2.7 Claim #2).
- **Mathlib reuse:** `Vitali.exists_disjoint_subfamily_covering_enlargement` (with $\tau = 2$),
  `MeasurableSet.exists_isCompact_sdiff_lt` and `Set.exists_isOpen_le_add` on the finite Radon
  measure `μH[s].restrict E`, `Real.Gamma_pos_of_pos`, and `MeasureTheory.hausdorffMeasure_apply`.
- **Unified Vitali helper:** A single private lemma `hausdorffMeasure_le_div_of_forall_limsup_gt`
  using finite-subset tail splitting (`exists_finset_tsum_compl_le`) proves the sharp bound
  $\mu_{\mathrm{H}}^s(A) \le \mu_{\mathrm{H}}^s(U \cap E) / t$ for both Theorem 2.6 (via inner
  compact approximation of $E$) and Theorem 2.7 Claim #1 (via outer open approximation of $B_k$).
- **Theorem 2.7 Claim #2:** Uses the $\delta$-content `hContent s (ENNReal.ofReal δ)` consistently
  throughout the self-inequality $H_\delta^s(E_{\mathrm{bad}}) \le (1 - \delta) H_\delta^s(E_{\mathrm{bad}})$
  and concludes $\mu_{\mathrm{H}}^s(E_{\mathrm{bad}}) = 0$ via
  `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero`.

## Verification

- `lake build AnalysisBase.GeometricMeasure.HausdorffDensity check_axioms`: succeeded cleanly.
- `lake exe check_axioms AnalysisBase.GeometricMeasure.HausdorffDensity`: `OK (33 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11233 declarations in 470 modules)`,
  `check_axioms: OK (10394 declarations)`, `coherence: 462 notes, 0 problems`).
