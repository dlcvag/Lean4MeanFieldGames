Verdict: PASS

Note: `Periodic-Grid-Difference-Operators` (`vault/NumericsBase/Schemes/Periodic-Grid-Difference-Operators.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states this in this form and that it is a project definition).
Lean: `NumericsBase.Schemes.periodicForwardDiff`, `NumericsBase.Schemes.periodicBackwardDiff`, `NumericsBase.Schemes.periodicGridInner`, `NumericsBase.Schemes.periodicGridGap` (`lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that it is a project definition with no printed source in this form, the comparison checks the note's `## Statement` against all four Lean definitions:
- Grid $\mathbb{Z}/N$ ($N \ge 1$) with mesh $h = 1/N$ and periodic grid functions $y, z : \mathbb{Z}/N \to \mathbb{R}$.
- Forward difference: $(D_+ y)_i = N (y_{i+1} - y_i)$.
- Backward difference: $(D_- y)_i = N (y_i - y_{i-1})$.
- Discrete $L^2$ inner product: $\langle y, z \rangle_h = \frac{1}{N}\sum_{i \in \mathbb{Z}/N} y_i z_i$.
- Discrete spectral gap: $\lambda_{1,N} = 4 N^2 \sin^2(\pi / N)$.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(N : ℕ)` | ruled (plan.md, section 7, project lemma) | Grid size $N \in \mathbb{N}$ fixing mesh $h = 1/N$ in `## Statement` |
| `[NeZero N]` (in `periodicGridInner`) | ruled (plan.md, section 7, project lemma) | Matches $N \ge 1$ so `ZMod N` is finite (`Fintype`) and `1 / N` is non-junk |
| `(y : ZMod N → ℝ)` and `(z : ZMod N → ℝ)` | ruled (plan.md, section 7, project lemma) | Periodic grid functions on $\mathbb{Z}/N$ |
| `(i : ZMod N)` (in `periodicForwardDiff`, `periodicBackwardDiff`) | ruled (plan.md, section 7, project lemma) | Grid index $i \in \mathbb{Z}/N$ |

## Definition verdicts

- **Body:**
  - `periodicForwardDiff`: `(N : ℝ) * (y (i + 1) - y i)` matches $N(y_{i+1} - y_i)$.
  - `periodicBackwardDiff`: `(N : ℝ) * (y i - y (i - 1))` matches $N(y_i - y_{i-1})$.
  - `periodicGridInner`: `(1 / (N : ℝ)) * ∑ i : ZMod N, y i * z i` matches $h \sum_{i \in \mathbb{Z}/N} y_i z_i$ with $h = 1/N$.
  - `periodicGridGap`: `4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi / (N : ℝ))) ^ 2` matches $4N^2 \sin^2(\pi / N)$.
- **Carrier / type:** All four use `ZMod N` for $\mathbb{Z}/N$, returning `ℝ` for values, pointwise differences, inner products, and spectral gap. `periodicGridInner` takes `[NeZero N]` so `ZMod N` is finite and `N ≥ 1`.
- **Well-definedness independent of representatives:** `ZMod N` is canonical and the formulas depend directly on its elements without representative choices.
- **Characterization:** Exactly characterizes the discrete forward/backward differences, weighted $\ell^2$ inner product of the periodic unit-interval discretization, and (for $N \ge 2$) the first nonzero eigenvalue of $-D_- D_+$.
- **Arbitrary choice / junk values:** No `Classical.choose`. The `N = 0` fallback (`ZMod 0 = ℤ`, `1 / 0 = 0`, `periodicGridGap 0 = 0`) and the `N = 1` spectral-gap degeneracy (`periodicGridGap 1 = 0`) are explicitly disclosed in `## Statement` ("The intended regime") and `## Fidelity`.
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Periodic-Grid-Difference-Operators`.
