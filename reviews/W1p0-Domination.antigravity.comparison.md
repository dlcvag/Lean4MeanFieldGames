# Fidelity audit of `W1p0-Domination`

## Premises from the source

- This note is a `project-lemma` (used implicitly in Gilbarg & Trudinger §8.1, p. 179):
  - Let $E$ be a finite-dimensional real inner-product space with an additive Haar measure $\mu$, $\Omega \subseteq E$ open, and $1 \le p < \infty$.
  - If $u \in W^{1,p}(\Omega)$, $v \in W_0^{1,p}(\Omega)$, and $|u| \le v$ a.e. in $\Omega$, then $u \in W_0^{1,p}(\Omega)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type u_1}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}` | `source` | Open set $\Omega \subseteq E$ (no boundedness or boundary regularity needed). |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints"): fails at $p = \infty$ ($W_0^{1,\infty}(\Omega)$ contains only $C^1$ functions; taking $v \in C_c^\infty((-2,2))$ with $0 \le v \le 1$, $\max v = 1$, $v' \ne 0$ where $v = 1/2$, and $u = \min(v, 1/2) \in W^{1,\infty}(\Omega)$ gives $0 \le u \le v$ with $u \notin C^1$, hence $u \notin W_0^{1,\infty}(\Omega)$). |
| `{u v : W1p mu Omega p}` | `source` | Sobolev functions $u, v \in W^{1,p}(\Omega)$. |
| `(hv : v ∈ w1p0Submodule mu Omega p)` | `source` | $v \in W_0^{1,p}(\Omega)$. |
| `(huv : ∀ᵐ x ∂mu.restrict Omega, abs (value u x) ≤ value v x)` | `source` | Almost-everywhere domination $|u| \le v$ in $\Omega$. |

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `u ∈ w1p0Submodule mu Omega p`.

## Source vs. note vs. Lean

- Source against note: Project lemma; the note clearly states the theorem, gives the exact $p = \infty$ counterexample, and cites the 25 November 2026 owner ruling.
- Note against Lean: `mem_w1p0Submodule_of_abs_le` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.BoundaryInequality` verbatim.
- Vacuity / junk values: Non-vacuous ($u = v = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `W1p0-Domination`.

Verdict: PASS
