# Report: P-INFINITY-DISCLOSURE

## Summary

- Drafted `docs/proposals/P-INFINITY-DISCLOSURE.md` with complete, ready-to-paste `## Fidelity` sections for all 21 vault notes listed in Section 4 of `docs/proposals/P-INFINITY-SWEEP.md` (covering `Lp/AeLimits.lean`, `Lp/Clarkson.lean`, `Lp/UniformConvexity.lean`, `Lp/Reflexivity.lean`, `Sobolev/Periodic/SobolevSpace.lean`, `Sobolev/Periodic/Reflexivity.lean`, `Sobolev/Cylinder/Reflexivity.lean`, and `Sobolev/Periodic/CompactEmbedding.lean`).
- Preserved each note's existing `## Fidelity` text (fixing only two unspaced `$1<p<\infty$` occurrences in `Cylinder-Sobolev-Reflexive.md` and `Torus-Sobolev-Reflexivity.md` to satisfy the `1 < p` formatting rule) and appended one or two sentences explaining why the mathematical statement fails at $p = \infty$, providing an explicit verified counterexample or a precise citation (`[@Brezis2011]` p. 79, Table 3.1 p. 81, Remark 10 p. 100, and Remark 5 p. 166; `[@Rudin1987]` p. 69).
- For every note marked `(F)/(V)` or `(V)/(F)` in `docs/proposals/P-INFINITY-SWEEP.md`, explicitly documented what the Lean statement means at the endpoint $p = \infty$ (e.g., `ENNReal.toReal ⊤ = 0`, `(⊤ : ℝ≥0∞)⁻¹ = 0`, and `HolderConjugate ⊤ q` being uninhabited in `ℝ≥0` or forcing $q = 1$).
- Verified all formatting constraints: each inline `$...$` is on a single line, `1 < p` is used rather than `<p`, and no line starts with `|`. No vault notes were edited and `lake` was not run.

## Counterexample Verification

All 21 counterexamples and literature citations were independently checked and confirmed. No note lacked a confirmed counterexample.

## Surprises and Corrections to Sweep Text

1. **Support bug in the `Radon-Riesz-Lp.md` counterexample in `P-INFINITY-SWEEP.md`:** Row #1 of `docs/proposals/P-INFINITY-SWEEP.md` defines $f_n \in C([0,1])$ supported on $[2^{-n-1}, 2^{-n}]$ with $0 \le f_n \le 1$ and $f_n(3 \cdot 2^{-n-2}) = 1$, and sets $u_n = \mathbf{1}_{[0,1/2]} + \mathbf{1}_{(1/2,1]} f_n$ and $u_0 = \mathbf{1}_{[0,1/2]}$. However, for every $n \ge 1$, $[2^{-n-1}, 2^{-n}] \subseteq [0, 1/2]$, which is disjoint from $(1/2, 1]$. Consequently, $\mathbf{1}_{(1/2,1]} f_n = 0$ identically, giving $u_n = u_0$ and $\Vert u_n - u_0\Vert_\infty = 0$ rather than $1$. In `docs/proposals/P-INFINITY-DISCLOSURE.md`, we shifted the support of $f_n$ to $[1 - 2^{-n}, 1 - 2^{-n-1}] \subset (1/2, 1)$ with peak $f_n(1 - 3 \cdot 2^{-n-2}) = 1$, so that $u_n = u_0 + f_n$ satisfies $\Vert u_n\Vert_\infty = 1 = \Vert u_0\Vert_\infty$, $\int_{[0,1]} u_n \varphi \to \int_{[0,1]} u_0 \varphi$ for every $\varphi \in L^1([0,1])$, and $\Vert u_n - u_0\Vert_\infty = \Vert f_n\Vert_\infty = 1$.
2. **Midpoint vs. sum convention in `Lp-Uniformly-Convex-Two.md`:** Unlike `Lp-Uniformly-Convex.md` (which bounds $\Vert (f + g)/2\Vert_{L^p} \le 1 - \delta$), `Lp-Uniformly-Convex-Two.md` states the conclusion of uniform convexity as $\Vert F + G\Vert_{L^p} \le 2 - \delta$. We matched this normalization in the $p = \infty$ counterexample for `Lp-Uniformly-Convex-Two.md` ($\Vert F + G\Vert_\infty = 2$).
