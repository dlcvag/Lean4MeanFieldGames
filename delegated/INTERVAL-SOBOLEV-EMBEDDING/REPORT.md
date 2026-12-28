# Report: `INTERVAL-SOBOLEV-EMBEDDING`

## Summary of Work

Implemented and proved the four 1D Sobolev embedding, compactness, Poincaré, and half-line decay theorems from Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, 2011), Sections 8.2–8.3, in `lean/AnalysisBase/Sobolev/IntervalEmbedding.lean`, matching the statement proposal in `docs/proposals/INTERVAL-SOBOLEV-EMBEDDING.md`:

1. **`Interval-Sobolev-Sup-Bound` (`AnalysisBase.Sobolev.interval_sobolev_sup_bound`)** — Theorem 8.8, estimate (5) (printed p. 212):
   For any interval length $L > 0$, there exists $C > 0$ depending only on $L$ ($C = \max(L^{-1}, 1)(L + 1)$) such that for any bounded open interval $(a, b)$ of length $b - a = L$, any $1 \le p \le \infty$, and any $(u, g) \in W^{1,p}(a, b)$:
   - $u$ admits a continuous representative $\tilde{u}$ on $[a, b]$ agreeing a.e. with $u$ on $(a, b)$;
   - every continuous representative $\tilde{u}$ on $[a, b]$ satisfies $\|\tilde{u}(x)\| \le C (\|u\|_{L^p(a, b)} + \|g\|_{L^p(a, b)})$ for all $x \in [a, b]$;
   - $\|u\|_{L^\infty(a, b)} \le C (\|u\|_{L^p(a, b)} + \|g\|_{L^p(a, b)})$ in `ℝ≥0∞`.

2. **`Interval-Sobolev-Compact-Embedding` (`AnalysisBase.Sobolev.interval_sobolev_compact_embedding`)** — Theorem 8.8, compactness (6)–(7) (printed pp. 212–213):
   On a bounded open interval $(a, b)$ ($a < b$):
   - For $1 < p \le \infty$, any family $(u_i, g_i)$ bounded in $W^{1,p}(a, b)$ has continuous representatives $\tilde{u}_i$ satisfying the $(1 - 1/p)$-Hölder bound $\|\tilde{u}_i(x) - \tilde{u}_i(y)\| \le \|g_i\|_{L^p(a, b)} |x - y|^{1 - 1/p}$ on $[a, b]$, and the family of continuous maps in $C([a, b], \mathbb{R})$ is totally bounded and has compact closure (via `BoundedContinuousFunction.arzela_ascoli` and `ContinuousMap.isometryEquivBoundedOfCompact`).
   - For $p = 1$ and $1 \le q < \infty$ (`[Fact (1 ≤ q)]`, `q ≠ ⊤`), any family $(u_i, g_i)$ bounded in $W^{1,1}(a, b)$ belongs to $L^q(a, b)$ and its image in `Lp ℝ q (volume.restrict (Set.Ioo a b))` is totally bounded and has compact closure (via extension by zero to $\mathbb{R} \simeq \text{EuclideanSpace } \mathbb{R} (\text{Fin } 1)$, Fubini translation estimates on the absolutely continuous representatives, and `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`).

3. **`Interval-Sobolev-Poincare` (`AnalysisBase.Sobolev.interval_sobolev_poincare`)** — Proposition 8.13 (printed p. 218):
   For any interval length $L > 0$, there exists $C > 0$ depending only on $L$ ($C = L + 1$) such that for any bounded open interval $(a, b)$ of length $b - a = L$, any $1 \le p < \infty$, and any $(u, g) \in W^{1,p}(a, b)$ whose continuous representative $\tilde{u}$ on $[a, b]$ satisfies $\tilde{u}(a) = 0$ and $\tilde{u}(b) = 0$, both the `ℝ≥0∞` and `.toReal` forms of $\|u\|_{L^p(a, b)} + \|g\|_{L^p(a, b)} \le C \|g\|_{L^p(a, b)}$ hold.

4. **`Half-Line-Sobolev-Decay` (`AnalysisBase.Sobolev.half_line_sobolev_decay`)** — Corollary 8.9 (printed p. 214) on $(a, \infty)$:
   For any $a \in \mathbb{R}$, $1 \le p < \infty$, and $(u, g) \in W^{1,p}(a, \infty)$, $u$ admits a continuous representative $\tilde{u}$ on $[a, \infty)$ agreeing a.e. with $u$ on $(a, \infty)$ (constructed by gluing continuous representatives on $(a, a + n + 1)$), and every such continuous representative satisfies $\lim_{x \to +\infty} \tilde{u}(x) = 0$ (`Tendsto u_tilde atTop (𝓝 0)`), proved by applying the length-$1$ Sobolev sup bound on $(x, x + 1)$ and the vanishing of $L^p$ tails at $+\infty$.

## Verification

- `lake build AnalysisBase.Sobolev.IntervalEmbedding` succeeded with 0 errors and 0 linter warnings.
- `lake exe check_axioms AnalysisBase.Sobolev.IntervalEmbedding` succeeded (`check_axioms: OK (90 declarations)`).
- `python3 tools/mfg.py check` passed.
