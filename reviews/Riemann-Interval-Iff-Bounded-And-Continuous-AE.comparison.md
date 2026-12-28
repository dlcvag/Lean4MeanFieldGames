# Audit comparison: `Riemann-Interval-Iff-Bounded-And-Continuous-AE`

Verdict: PASS

## Source reconstruction

- **Source:** Project lemma (`sources: []`, tagged `project-lemma`), unconditional form of Lebesgue's criterion for Riemann integrability on a closed interval $[a, b]$ ($a < b$), without assuming boundedness upfront.
- **Premises:** Real numbers $a < b$ and an arbitrary function $f : \mathbb{R} \to \mathbb{R}$.
- **Conclusion:** $f$ is Riemann-integrable on $[a, b]$ (via `BoxIntegral.Integrable` on the 1D box $[a, b]$ with `IntegrationParams.Riemann` and `BoxAdditiveMap.volume`) if and only if $f([a, b])$ is bounded and $f$ is continuous within $[a, b]$ at $\mathcal{L}^1$-almost every $x \in [a, b]$.

## Binder table

Target declaration: `AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae` in `Challenges.AnalysisBase.Lp.RiemannLebesgue`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | source | Interval endpoints $a, b \in \mathbb{R}$. |
| `(hab : a < b)` | source | Strict ordering $a < b$ defining a nondegenerate 1D `BoxIntegral.Box (Fin 1)`. |
| `{f : ℝ → ℝ}` | source | Real-valued function $f : \mathbb{R} \to \mathbb{R}$. |

## Project-lemma proof sketch

- ($\Rightarrow$) If $f$ is Riemann-integrable on $[a, b]$, then by the Cauchy criterion for Riemann sums there is $\delta > 0$ such that any two tagged partitions of mesh $< \delta$ have Riemann sums within $1$. Fixing one such partition, varying a single tag inside any subinterval while keeping all other tags fixed bounds $|f|$ on that subinterval; taking the maximum over the finitely many subintervals shows `f '' Icc a b` is bounded. Moreover, for each $k \ge 1$, the oscillation set $\{x \in [a, b] : \operatorname{osc}_{[a,b]}(f, x) \ge 1/k\}$ has outer measure zero (taking a partition whose upper minus lower Darboux sums are $< \varepsilon / k$), so the set of discontinuities within $[a, b]$ is a countable union of null sets, hence null.
- ($\Leftarrow$) If $|f| \le M$ on $[a, b]$ and the set $D$ of discontinuities within $[a, b]$ has measure zero, then for any $\varepsilon > 0$ cover the compact sets $D_k = \{x \in [a, b] : \operatorname{osc}_{[a,b]}(f, x) \ge \varepsilon\}$ by finitely many open intervals of total length $< \varepsilon / (2M)$, and on the compact complement cover by intervals where oscillation is $< \varepsilon$. This yields a mesh $\delta > 0$ whose upper and lower Darboux sums differ by $< O(\varepsilon)$, proving `BoxIntegral.Integrable`.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Both sides are `Prop`s referring only to the values of `f` on `Icc a b` (via `ContinuousWithinAt f (Icc a b) x` and `volume.restrict (Icc a b)` with positive mass `b - a > 0`).
- **Note vs. Lean:** The note's Statement and Fidelity section match the Lean declaration faithfully, and Fidelity clearly states that it is a project lemma with no printed source.

## Coherence warnings

None reported by `mfg.py coherence` for `Riemann-Interval-Iff-Bounded-And-Continuous-AE`.
