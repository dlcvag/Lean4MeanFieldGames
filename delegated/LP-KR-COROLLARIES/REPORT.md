# Report for `LP-KR-COROLLARIES`

## Summary of Work Done

1. **Surveyed `AnalysisBase` and Brezis (2011), §4.5 (pp. 111–114):**
   - Inspected `lean/AnalysisBase/Lp/KolmogorovRiesz.lean` (`totallyBounded_iff_kolmogorov_riesz`), `lean/AnalysisBase/Lp/Young.lean` (`young_convolution_euclidean`), `paper_registry/inventory/Brezis2011-classified.csv` (rows 94–96), and Brezis (2011), Theorem 4.26, Corollary 4.27, and Corollary 4.28.

2. **Formalized and Proved All 3 Results in `lean/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean`:**
   - `kolmogorov_riesz_local` (`Kolmogorov-Riesz-Local`, Brezis Theorem 4.26, printed p. 111):
     - Proved `lintegral_rpow_restrict_le_of_translation` and `uniform_eLpNorm_restrict_diff_closedBall_le`: by averaging over translations in a ball $B(0, \delta)$ using Tonelli's theorem (`lintegral_lintegral_swap`) and continuity of measure from above (`tendsto_measure_iInter_atTop`), for any measurable set $\Omega \subseteq \mathbb{R}^d$ of finite measure and any $\varepsilon > 0$, there is $R > 0$ such that $\|f_i\|_{L^p(\Omega \setminus \overline{B}(0, R))} \le \varepsilon / 2$ uniformly in $i$.
     - Proved `totallyBounded_mul_contDiffBump`: multiplying the family $(f_i)$ by a smooth cutoff $\chi : \text{ContDiffBump } 0$ equal to $1$ on $\overline{B}(0, R)$ and supported in $B(0, R+1)$ produces a family $(\chi f_i)$ that is bounded, has compact support (hence `HasUniformLpTails`), and is uniformly translation-equicontinuous in $L^p(\mathbb{R}^d)$, so it is totally bounded in $L^p(\mathbb{R}^d)$ by `totallyBounded_iff_kolmogorov_riesz`.
     - Combined the finite $(\varepsilon / 2)$-net of $(\chi f_i)|_\Omega$ with the uniform $(\varepsilon / 2)$-tail bound on $\Omega \setminus \overline{B}(0, R)$ to conclude total boundedness and hence compactness of the closure of $(f_i|_\Omega)$ in $L^p(\Omega)$.
   - `kolmogorov_riesz_tight` (`Kolmogorov-Riesz-Tight`, Brezis Corollary 4.27, printed p. 113):
     - Deduced directly from `totallyBounded_iff_kolmogorov_riesz`: any bounded measurable set $\Omega \subseteq \mathbb{R}^d$ is contained in a closed ball $\overline{B}(0, R)$ (`Bornology.IsBounded.subset_closedBall`), so Brezis's tightness condition (27) implies `HasUniformLpTails p f`.
   - `convolution_compactness` (`Convolution-Compactness`, Brezis Corollary 4.28, printed p. 114):
     - Used `young_convolution_euclidean` ($L^1 \times L^p \to L^p$ for $1 \le p < \infty$, including $p = 1$) to obtain $G \star u_i \in L^p(\mathbb{R}^d)$ and boundedness of $(G \star u_i)$ in $L^p(\mathbb{R}^d)$.
     - Used the forward direction of `totallyBounded_iff_kolmogorov_riesz` at $p = 1$ on the singleton family $\{G\}$ to obtain $\lim_{h \to 0} \|\tau_h G - G\|_{L^1(\mathbb{R}^d)} = 0$ (Brezis Lemma 4.3), then applied `young_convolution_euclidean` to $(\tau_h G - G) \star u_i$ to deduce uniform translation equicontinuity of $(G \star u_i)$ in $L^p(\mathbb{R}^d)$, and concluded by `kolmogorov_riesz_local`.

3. **Wrote `docs/proposals/LP-KR-COROLLARIES.md`:**
   - Recorded the note names (`Kolmogorov-Riesz-Local`, `Kolmogorov-Riesz-Tight`, `Convolution-Compactness`), readable statements, citations (`brezisFunctionalAnalysisSobolev2010`), and exact Lean signatures matching `lean/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean` character for character.

4. **Verification:**
   - `lake build AnalysisBase.Lp.KolmogorovRieszCorollaries check_axioms` passed with 0 errors and 0 warnings.
   - `lake exe check_axioms AnalysisBase.Lp.KolmogorovRieszCorollaries` passed (`check_axioms: OK (58 declarations)`).
   - `python3 tools/mfg.py check` passed all gates.

## Uncertainties and Surprises

- **Direct reduction of `kolmogorov_riesz_local` to `totallyBounded_iff_kolmogorov_riesz`:** By multiplying $f_i$ by a smooth bump $\chi \in C_c^\infty(\mathbb{R}^d)$ equal to $1$ on $\overline{B}(0, R)$, we were able to invoke `totallyBounded_iff_kolmogorov_riesz` directly as a black box for the interior $\Omega \cap \overline{B}(0, R)$, while handling the tail $\Omega \setminus \overline{B}(0, R)$ on an arbitrary finite-measure set $\Omega$ via Tonelli's theorem on $(\Omega \setminus \overline{B}(0, R)) \times B(0, \delta)$.
- **Clean signature for `convolution_compactness`:** Packaging `∃ hconv : ∀ i, MemLp (G ⋆[lsmul ℝ ℝ, volume] u i) p volume, IsCompact (closure ...)` in the conclusion of `convolution_compactness` allows the theorem statement to stand alone in a challenge file with only `import Mathlib` (without needing to import `AnalysisBase.Lp.Young` in the statement's type), while asserting both $L^p$ membership of the convolutions and compactness of their restricted closure.
