# Report for `INTERVAL-SOBOLEV-CHARACTERIZATIONS`

## Summary of Work

We formalized and proved the three characterizations and convolution properties of one-dimensional Sobolev spaces from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Chapter 8, Section 8.2, in `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean` (namespace `AnalysisBase.Sobolev`), with matching proposal entries in `docs/proposals/INTERVAL-SOBOLEV-CHARACTERIZATIONS.md`:

1. **`Interval-Sobolev-Duality-Characterization` (`AnalysisBase.Sobolev.interval_sobolev_duality_characterization`, Proposition 8.3, printed p. 206):**
   - For a bounded open interval $(a, b)$ ($a < b$), $1 < p \le \infty$ with conjugate exponent $q$ (`[ENNReal.HolderConjugate p q]`), and $u \in L^p(a, b)$, proved that $u \in W^{1,p}(a, b)$ if and only if there exists $C \ge 0$ such that
     $$\left|\int_a^b u(x)\,\varphi'(x)\,dx\right| \le C\,\|\varphi\|_{L^q(a, b)} \quad \forall \varphi \in C_c^1(a, b),$$
     together with the quantitative forward bound with $C = \|g\|_{L^p(a, b)}$ for any weak derivative $g$ of $u$ and the quantitative converse producing $g \in L^p(a, b)$ with $\|g\|_{L^p(a, b)} \le C$.
   - Proved via a general private duality helper `exists_weakDeriv_of_duality_bound` on `volume.restrict s` for any set $s \subseteq \mathbb{R}$, combining a Hahn–Banach extension (`exists_extension_of_linear_bound` using Mathlib's `exists_extension_norm_eq`) from the submodule of $C_c^1(s)$ test functions with $\sigma$-finite $L^q$ Riesz representation (`AnalysisBase.Lp.exists_representer_of_sigmaFinite` from `AnalysisBase.Lp.DualitySigmaFinite`, which covers $1 \le q < \infty$, i.e. $1 < p \le \infty$).

2. **`Line-Convolution-Weak-Derivative` (`AnalysisBase.Sobolev.line_convolution_weak_derivative`, Lemma 8.4, printed p. 211):**
   - For $1 \le p \le \infty$, $\rho \in L^1(\mathbb{R})$ (`MemLp ρ 1 volume`), and $(v, g) \in W^{1,p}(\mathbb{R})$, proved that $\rho \star v$ and $\rho \star g$ converge almost everywhere (`ConvolutionExistsAt`), belong to $L^p(\mathbb{R})$ (via `AnalysisBase.Lp.young_convolution`), and satisfy
     $$\int_{\mathbb{R}} (\rho \star v)(x)\,\varphi'(x)\,dx = -\int_{\mathbb{R}} (\rho \star g)(x)\,\varphi(x)\,dx \quad \forall \varphi \in C_c^1(\mathbb{R}).$$
   - Proved directly by applying Fubini's theorem (`integral_integral_swap`, with product integrability verified via `integrable_prod_iff` and `AnalysisBase.Lp.young_convolution` on $\|\rho\|$ and $\|v\|, \|g\|$) and testing the weak derivative equation for $(v, g)$ against shifted test functions $x \mapsto \varphi(x + y)$.

3. **`Line-Sobolev-Translation-Characterization` (`AnalysisBase.Sobolev.line_sobolev_translation_characterization`, Proposition 8.5, printed p. 208):**
   - For $1 < p < \infty$ and $u \in L^p(\mathbb{R})$, proved that $u \in W^{1,p}(\mathbb{R})$ if and only if there exists $C \ge 0$ such that
     $$\|u(\cdot + h) - u\|_{L^p(\mathbb{R})} \le C\,|h| \quad \forall h \in \mathbb{R},$$
     together with the quantitative forward bound with $C = \|g\|_{L^p(\mathbb{R})}$ for any weak derivative $g$ of $u$ and the quantitative converse producing $g \in L^p(\mathbb{R})$ with $\|g\|_{L^p(\mathbb{R})} \le C$.
   - The forward bound is proved by smoothing $(u, g)$ with a compactly supported $C^\infty$ approximate identity (`shrinkingBump1D`), applying the one-dimensional fundamental theorem of calculus, Jensen's inequality on $(0, 1]$, and Tonelli's theorem to the smooth approximations, and passing to the $L^p(\mathbb{R})$ limit.
   - The converse bound is proved following Brezis's proof of Proposition 8.5: shifting the difference quotient onto $\varphi \in C_c^1(\mathbb{R})$, passing to the limit $h_n = (n + 1)^{-1} \to 0$ by dominated convergence (`tendsto_integral_of_dominated_convergence`) on the $1$-thickening of $\operatorname{tsupport} \varphi$, and applying `exists_weakDeriv_of_duality_bound` on $s = \mathbb{R}$.

## Cross-Batch Private Helpers and Mathlib Notes

- **Private helpers shared with `INTERVAL-EXTENSION-DENSITY`:** Because the five Brezis Chapter 8 packets run concurrently, `IntervalCharacterizations.lean` includes private copies of the 1D mollification helpers on $\mathbb{R}$ (`shrinkingBump1D`, `tendsto_eLpNorm_normedConvolution_sub`, and `deriv_convolution_eq_convolution_weakDeriv`) also used in `INTERVAL-EXTENSION-DENSITY`.
- **Mathlib search:** Searching `.lake/packages/mathlib` for `TestFunction`, `Distribution`, and `weakDeriv` confirmed that pinned Mathlib has `ContDiffBump` and `MeasureTheory.convolution` (including `HasCompactSupport.hasDerivAt_convolution_left`), which we used directly, but no distribution or weak-derivative API.

## Verification

- `lake build AnalysisBase.Sobolev.IntervalCharacterizations check_axioms` succeeded with no errors or warnings in `IntervalCharacterizations.lean` (776 lines).
- `lake exe check_axioms AnalysisBase.Sobolev.IntervalCharacterizations` verified that only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
- `python3 tools/mfg.py check` passed all gates and kernel replay.
