# Report: `LP-CONVOLUTION-SUPPORT`

## What Was Done

1. **Formalized and proved Brezis Propositions 4.16, 4.17, and 4.18 (essential-support form) in `lean/AnalysisBase/Lp/ConvolutionSupport.lean`** (namespace `AnalysisBase.Lp`):
   - **Proposition 4.16 (`Convolution-Adjoint-Identity`, printed p. 105)** — `AnalysisBase.Lp.integral_convolution_mul`:
     For $f \in L^1(\mathbb{R}^d)$, $g \in L^p(\mathbb{R}^d)$, and $h \in L^q(\mathbb{R}^d)$ with `[ENNReal.HolderConjugate p q]`, proved that $(f \star g) h$ and $g (\check{f} \star h)$ (where $\check{f}(y) = f(-y)$) are integrable and
     $$\int_{\mathbb{R}^d} (f \star g)(x) \, h(x) \, dx = \int_{\mathbb{R}^d} g(x) \, (\check{f} \star h)(x) \, dx.$$
     The proof uses `AnalysisBase.Lp.young_convolution_euclidean` (from `lean/AnalysisBase/Lp/Young.lean`) and Hölder's inequality (`MemLp.mul`) to establish $L^1$ integrability of both products and of $F(x, y) = f(x - y) g(y) h(x)$ on $\mathbb{R}^d \times \mathbb{R}^d$ via `integrable_prod_iff`, followed by Fubini's theorem (`integral_integral_swap`).
   - **Proposition 4.17 (`Essential-Support`, printed p. 105)** — `AnalysisBase.Lp.essential_support`:
     For any function $f : \mathbb{R}^d \to E$ (`[Zero E]`, without any measurability hypothesis), proved that $f = 0$ almost everywhere on the union $\omega = \bigcup \{U \subseteq \mathbb{R}^d \mid \text{IsOpen } U \wedge f =^{\text{a.e.}}_{\text{volume}|_U} 0\}$ of all open sets where $f$ vanishes a.e., and that the complement $\omega^c$ equals the closed measure support `(volume.restrict (Function.support f)).support` (on whose complement $f = 0$ a.e.).
   - **Proposition 4.18, essential-support form (`Convolution-Essential-Support-Subset`, printed p. 106)** — `AnalysisBase.Lp.essential_support_convolution_subset`:
     For $1 \le p \le \infty$, $f \in L^1(\mathbb{R}^d)$, and $g \in L^p(\mathbb{R}^d)$, proved that the essential support of $f \star g$ lies in the closure of the sum of the essential supports of $f$ and $g$:
     $$\operatorname{supp}(f \star g) \subseteq \overline{\operatorname{supp} f + \operatorname{supp} g}.$$

2. **Wrote `docs/proposals/LP-CONVOLUTION-SUPPORT.md`** with the note names, readable statements, citations to `brezisFunctionalAnalysisSobolev2010`, and exact Lean signatures matching `lean/AnalysisBase/Lp/ConvolutionSupport.lean` character for character.

## Verification

- `lake build AnalysisBase.Lp.ConvolutionSupport check_axioms`: passed with 0 errors and 0 warnings.
- `lake exe check_axioms AnalysisBase.Lp.ConvolutionSupport`: `check_axioms: OK (18 declarations)`.
- `python3 tools/mfg.py check`: all checks pass.

## Uncertainties and Surprises

- **No new definition needed for essential support:** Because `Measure.restrict_apply` only requires measurability of the test set $U$ (and not of the restricted set `Function.support f`), `(volume.restrict (Function.support f)) U = 0 ↔ f =ᵐ[volume.restrict U] 0` holds for every open set $U$ and every function $f$ (even non-measurable). Consequently, Mathlib's `Measure.support` applied to `volume.restrict (Function.support f)` is already the exact essential support of $f$, and `Measure.compl_support_eq_sUnion` and `Measure.measure_compl_support` yield Proposition 4.17 directly.
- **Pointwise vanishing of the Bochner convolution outside $\operatorname{supp} f + \operatorname{supp} g$:** For any $x \notin \operatorname{supp} f + \operatorname{supp} g$, translation/reflection invariance of Lebesgue measure (`Measure.measurePreserving_sub_left`) implies that $f(y) g(x - y) = 0$ for a.e. $y \in \mathbb{R}^d$. Thus `(f ⋆ g) x = 0` holds at every $x \notin \operatorname{supp} f + \operatorname{supp} g$, and `Measure.support_restrict_subset` then immediately gives $\operatorname{supp}(f \star g) \subseteq \overline{\operatorname{supp} f + \operatorname{supp} g}$.
