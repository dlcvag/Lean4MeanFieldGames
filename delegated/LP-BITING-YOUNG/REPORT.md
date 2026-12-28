# Report: LP-BITING-YOUNG

## Summary of Work

We formalized and proved the two target results from Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (Revised Edition, `evansgariepy2015`, Sections 1.9.3–1.9.4) in `lean/AnalysisBase/Lp/BitingYoung.lean` (namespace `AnalysisBase.Lp`), and wrote the matching proposal in `docs/proposals/LP-BITING-YOUNG.md`:

1. **`Biting-Lemma` (`AnalysisBase.Lp.biting_lemma`, Evans and Gariepy, Theorem 1.44, printed p. 72):**
   - For a sequence $f_k \in L^1(U)$ bounded in $L^1(U)$ on a bounded open set $U \subseteq \mathbb{R}^n$, we extract a subsequence $\psi$ along which the high-level tail integrals $\int_{U \cap \{|f'_{\psi(j)}| \ge m\}} |f'_{\psi(j)}|$ converge for every $m \in \mathbb{N}$ to an antitone sequence $\beta(m) \downarrow \beta_\infty$, with $\int_{U \cap \{|f'_{\psi(j)}| \ge l_j\}} |f'_{\psi(j)}| > \beta_\infty - \frac{1}{j+1}$ for $l_j = 2^{j+1}(\lceil C \rceil_+ + 1)$.
   - Defining the bite sets $B_j = U \cap \{|f'_{\psi(j)}| \ge l_j\}$ and $D_N = \bigcup_{k \in \mathbb{N}} B_{N+k} \subseteq U$ with $\text{volume}(D_N) \le 2^{-N}$, we show that $(D_N)^c.\text{indicator}(f'_{\psi(j)})$ has uniformly small high-level tails on $\mu = \text{volume.restrict } U$.
   - Using $L^2(\mu)$-truncation and Eberlein–Šmulian weak sequential compactness of $L^2(\mu)$ from `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral` (`exists_subseq_weakly_tendsto_of_reflexive`, `reflexive_of_uniformConvexSpace`), together with a diagonal extraction in $L^1(\mu)$, we obtain weak limits $y_N \in L^1(\mu)$ satisfying $\text{projL1 } \mu (D_N)^c \_ (y_K) = y_N$ and $\|y_K\|_{L^1} = \|y_N\|_{L^1} + \|y_K - y_N\|_{L^1}$ for $N \le K$.
   - Monotone convergence of $\|y_N\|_{L^1} \le C$ implies that $\{y_N\}$ is Cauchy in $L^1(\mu)$ and converges strongly to $y_\infty \in L^1(\mu)$ satisfying $\text{projL1 } \mu (D_N)^c \_ y_\infty = y_N$, yielding the biting limit $f_0$.

2. **`Young-Measure-Existence` (`AnalysisBase.Lp.young_measure_existence`, Evans and Gariepy, Theorem 1.46, printed p. 77):**
   - For an $L^\infty(U; \mathbb{R}^m)$-bounded sequence $f_k$, we normalize $\mu = \text{volume.restrict } U$ to a probability measure $P_0$ (handling the degenerate case $\text{volume}(U) = 0$ directly with a constant Dirac kernel) and push $P_0$ forward by the graph maps $x \mapsto (x, g_k(x))$, where $g_k$ is a measurable representative of $f_k$ clamped to $\overline{B(0, R)}$.
   - Using Mathlib's Prokhorov compactness (`isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`) and sequential compactness of `ProbabilityMeasure (X × Y)` on the compact product $K = \overline{U} \times \overline{B(0, R)}$, we extract a weakly convergent subsequence $P_{\varphi(j)} \to P_\infty$ with first marginal $(P_\infty).\text{fst} = P_0$.
   - We disintegrate $P_\infty$ via `MeasureTheory.Measure.condKernel` and modify it on the $P_0$-null set where $\nu_x(\overline{B(0, R)}^c) \ne 0$ using `ProbabilityTheory.Kernel.piecewise` with a Dirac kernel at $0$, obtaining a Markov kernel $\nu$ supported in $\overline{B(0, R)}$ for every $x \in \mathbb{R}^n$.
   - For any continuous $F : \mathbb{R}^m \to \mathbb{R}$, we clamp $F$ outside $\overline{B(0, R)}$ to a bounded continuous function $F_b$, deduce weak convergence against bounded continuous test functions $g_b : \mathbb{R}^n \to_b \mathbb{R}$ from weak convergence of $P_{\varphi(j)} \to P_\infty$ and `integral_condKernel`, and pass to general $g \in L^2(U)$ by density of compactly supported continuous functions in $L^1(\mu)$ (`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`).

## Verification

- `lake build AnalysisBase.Lp.BitingYoung check_axioms` passed.
- `lake exe check_axioms AnalysisBase.Lp.BitingYoung` passed (`OK (54 declarations)`).
- `python3 tools/mfg.py check` passed.

## Uncertainties and Surprises

- None. Modifying the disintegration kernel on the null set where $\nu_x$ is not supported in $\overline{B(0, R)}$ makes `Integrable F (ν x)` and the $L^\infty$ bound on $x \mapsto \int F \, d\nu_x$ hold pointwise for every $x \in \mathbb{R}^n$, avoiding any a.e. ambiguity in the weak $L^2(U)$ limit.
