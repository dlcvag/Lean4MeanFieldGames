# Report: `INTERVAL-EXTENSION-DENSITY`

## Summary of Work

We formalized and proved all three target results from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`), Section 8.2, on a bounded open interval $(a, b)$ ($a < b$) in `lean/AnalysisBase/Sobolev/IntervalExtension.lean` within namespace `AnalysisBase.Sobolev`, and documented their statements and exact Lean signatures in `docs/proposals/INTERVAL-EXTENSION-DENSITY.md`:

1. **`Interval-Sobolev-Cutoff-Product`** (Lemma 8.3, printed p. 210):
   - `AnalysisBase.Sobolev.interval_sobolev_cutoff_product`: for $a < b$, $1 \le p \le \infty$, $(u, g) \in W^{1,p}(a, b)$, and $\eta \in C^1(\mathbb{R})$, the product $\eta u$ belongs to $L^p(a, b)$, $\eta' u + \eta g$ belongs to $L^p(a, b)$, and $\eta u$ has weak derivative $\eta' u + \eta g$ on $(a, b)$.
2. **`Interval-Sobolev-Extension`** (Theorem 8.6, printed p. 209):
   - `AnalysisBase.Sobolev.interval_sobolev_extension_reflection`: for $a < b$, $1 \le p \le \infty$, and any compactly supported $C^1$ cutoff $\eta : \mathbb{R} \to \mathbb{R}$ with $\operatorname{tsupport} \eta \subseteq (2a - b, 2b - a)$ and $\eta = 1$ on $[a, b]$, the explicit reflection-and-cutoff extension $(U, G)$ belongs to $W^{1,p}(\mathbb{R})$, agrees with $(u, g)$ on $(a, b)$, and depends linearly on $(u, g)$.
   - `AnalysisBase.Sobolev.interval_sobolev_extension`: for every interval length $L > 0$, there exists $C > 0$ depending only on $L = b - a$ such that for any $a, b \in \mathbb{R}$ with $b - a = L$, any $1 \le p \le \infty$, and any $(u, g) \in W^{1,p}(a, b)$, there exists an extension $(U, G) \in W^{1,p}(\mathbb{R})$ agreeing with $(u, g)$ on $(a, b)$ with
     $$\|U\|_{L^p(\mathbb{R})} \le C \|u\|_{L^p(a, b)}$$
     and
     $$\|U\|_{L^p(\mathbb{R})} + \|G\|_{L^p(\mathbb{R})} \le C \bigl(\|u\|_{L^p(a, b)} + \|g\|_{L^p(a, b)}\bigr).$$
3. **`Interval-Sobolev-Density`** (Theorem 8.7, printed p. 211):
   - `AnalysisBase.Sobolev.interval_sobolev_density`: for $a < b$, $1 \le p < \infty$, and $(u, g) \in W^{1,p}(a, b)$, there exists a sequence $\varphi : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ of compactly supported $C^1$ functions on $\mathbb{R}$ whose restrictions converge to $(u, g)$ in $W^{1,p}(a, b)$:
     $$\operatorname{eLpNorm}(\varphi_n - u, p, \text{volume}|_{(a, b)}) \to 0 \quad \text{and} \quad \operatorname{eLpNorm}(\varphi_n' - g, p, \text{volume}|_{(a, b)}) \to 0.$$

## Private Copies of Results from Sibling Batches

Because the five Brezis Chapter 8 batches run concurrently, we proved private copies of the two ingredients needed from sibling batches:
- **From `INTERVAL-WEAK-DERIVATIVE` / `INTERVAL-SOBOLEV-CHARACTERIZATIONS`:**
  - `ae_eq_const_of_weakDeriv_zero_Ioo` (Lemma 8.1: a function on $(a, b)$ with zero weak derivative is a.e. constant, proved via `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) and `ibp_of_endpoint_zero_Ioo` (integration by parts against any $\psi \in C^1(\mathbb{R})$ satisfying $\psi(a) = \psi(b) = 0$, proved using Mathlib's `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` on the indefinite integral $P(x) = \int_a^x g(s)\,ds$). This is used in `interval_sobolev_extension_reflection` to verify that the folded test function $\psi(y) = \chi(y) - \chi(2a - y) - \chi(2b - y)$, which satisfies $\psi(a) = \chi(2b - a) = 0$ and $\psi(b) = \chi(2a - b) = 0$, integrates by parts against $(u, g)$ on $(a, b)$ without boundary jump terms at $a$ and $b$.
- **From `INTERVAL-SOBOLEV-CHARACTERIZATIONS`:**
  - Private 1D mollification lemmas (`eLpNorm_normedConvolution_le`, `tendsto_eLpNorm_normedConvolution_sub_of_continuous`, `tendsto_eLpNorm_normedConvolution_sub`, and `deriv_convolution_eq_convolution_weakDeriv` corresponding to Lemma 8.4), adapted from the read-only sibling `DeGiorgi/SobolevSpace/Approximation.lean` using `AnalysisBase.Lp.young_convolution` and `ContDiffBump.normed`.

## Mathlib Distribution / Sobolev API Check

Per the task instructions, we searched `.lake/packages/mathlib` for `TestFunction`, `Distribution`, and `weakDeriv`:
- `Mathlib/Analysis/Distribution/Sobolev.lean` defines Bessel potential spaces `TemperedDistribution.MemSobolev` on whole finite-dimensional inner product spaces over $\mathbb{C}$ via Fourier multipliers on tempered distributions (`𝓢'(E, F)`), and `Mathlib/Analysis/Distribution/SchwartzSpace/` defines Schwartz functions on normed spaces.
- Mathlib at the pinned version (`v4.35.0`) does not have test functions $C_c^\infty(\Omega)$ on open subsets or weak derivatives on intervals $(a, b) \subset \mathbb{R}$. We kept the shared inline $W^{1,p}(a, b)$ hypothesis form as instructed.

## Verification

- `lake build AnalysisBase.Sobolev.IntervalExtension check_axioms` succeeded cleanly.
- `lake exe check_axioms AnalysisBase.Sobolev.IntervalExtension` verified that all declarations depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed all gates.
