# BOX-TRACE Report

## Summary of Work

We stated and proved all three smooth-function box and interval trace inequalities in `lean/AnalysisBase/Sobolev/BoxTrace.lean` (`namespace AnalysisBase.Sobolev`) and documented their exact signatures, readable statements, and sources in `docs/proposals/BOX-TRACE.md`:

1. **`Interval-C1-Endpoint-Bound` (`AnalysisBase.Sobolev.interval_c1_endpoint_bound`)**:
   - Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Chapter 8, Theorem 8.8, estimate (5), printed p. 212 (and Chapter 9, Comment 7, Lemma 9.9, printed p. 315).
   - For $a < b$, $1 \le p < \infty$, and $u : \mathbb{R} \to \mathbb{R}$ satisfying `ContDiffOn ℝ 1 u (Set.Icc a b)`, we proved
     $$|u(a)|^p \le 2^{p - 1}\left((b - a)^{-1}\int_{t \in \mathrm{Set.Icc}\,a\,b} |u(t)|^p\,dt + (b - a)^{p - 1}\int_{t \in \mathrm{Set.Icc}\,a\,b} |\mathrm{deriv}\,u\,t|^p\,dt\right).$$
   - The proof applies the fundamental theorem of calculus on $[a, t] \subseteq [a, b]$ (`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`), the two-term power inequality $(x + y)^p \le 2^{p - 1}(x^p + y^p)$, Jensen's inequality (`ConvexOn.map_set_average_le` for $x \mapsto x^p$ on $[0, \infty)$), and averaging in $t \in [a, b]$.

2. **`Box-C1-Face-Trace-Inequality` (`AnalysisBase.Sobolev.box_c1_face_trace_le`)**:
   - Source: L. C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), §5.5, Theorem 1, step 1 of the proof, printed p. 272 (and §5.5, Theorem 2, step 2, printed p. 274).
   - For a closed box `Set.Icc a b` in `Fin (n + 1) → ℝ` with $a \le b$ and $a_i < b_i$, $1 \le p < \infty$ (`hp : 1 ≤ p`, `hp_top : p ≠ ⊤`), $u : (\mathrm{Fin}\,(n + 1) \to \mathbb{R}) \to \mathbb{R}$ of class $C^1$ near the closed box (`∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x`), and any coordinate value $c \in [a_i, b_i]$ (covering both the back face $c = a_i$ and the front face $c = b_i$), we proved
     $$\|y \mapsto u(i.\mathrm{insertNth}\,c\,y)\|_{L^p(\mathrm{face}_i)} \le (b_i - a_i)^{-1/p}\|u\|_{L^p(\mathrm{Set.Icc}\,a\,b)} + (b_i - a_i)^{1 - 1/p}\|\partial_i u\|_{L^p(\mathrm{Set.Icc}\,a\,b)},$$
     where $\mathrm{face}_i = \mathrm{Set.Icc}\,(a \circ i.\mathrm{succAbove})\,(b \circ i.\mathrm{succAbove})$ and $\partial_i u(x) = \mathrm{fderiv}\,\mathbb{R}\,u\,x\,(\mathrm{Pi.single}\,i\,1)$.

3. **`Box-C1-Slice-Holder` (`AnalysisBase.Sobolev.box_c1_slice_holder`)**:
   - Source: Adapted from Evans (`evansPartialDifferentialEquations2010`), §5.5, Theorem 1, step 1 of the proof (printed p. 272), and Brezis (`brezisFunctionalAnalysisSobolev2010`), Chapter 8, Theorem 8.2 and Remark 5 (printed p. 204) and Lemmas 8.1–8.2 (printed pp. 204–205).
   - For a closed box `Set.Icc a b` in `Fin (n + 1) → ℝ` with $a \le b$, $1 \le p < \infty$, $u$ of class $C^1$ near the closed box, and any two slice coordinates $s, t \in [a_i, b_i]$, we proved
     $$\|y \mapsto u(i.\mathrm{insertNth}\,s\,y) - u(i.\mathrm{insertNth}\,t\,y)\|_{L^p(\mathrm{face}_i)} \le |s - t|^{1 - 1/p}\|\partial_i u\|_{L^p(\mathrm{Set.Icc}\,a\,b)}.$$

## Design Choices and Notes

- **Coordinate representation (`Fin (n + 1) → ℝ`):** Since no Euclidean vector norm appears in any of the three statements (only scalar values and the directional partial derivative `fderiv ℝ u x (Pi.single i 1)` enter), we used `Fin (n + 1) → ℝ` for the box and `Fin n → ℝ` for its codimension-one faces via `i.insertNth` and `i.succAbove`, matching `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean` and avoiding any new domain or boundary-measure definitions ahead of `GR-DOMAIN-PLAN`.
- **Unified slice-integral route:** Following `AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_intervalSlice_le` and `AnalysisBase.Sobolev.CylinderTraceTheorem.norm_sliceTrace_sub_le`, we proved a private box slice-integral bound `eLpNorm_box_intervalSlice_le` via Fubini (`MeasurableEquiv.piFinSuccAbove` and `volume_preserving_piFinSuccAbove`) and `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, from which both `box_c1_slice_holder` and `box_c1_face_trace_le` follow with sharp constants.
