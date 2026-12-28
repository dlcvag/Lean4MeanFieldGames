# Fidelity audit of `Lipschitz-Domain-Trace-Maximum`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- This note is a `project-lemma` stating the monotonicity / essential-supremum bound for the trace operator on a bounded Lipschitz domain (with the $p = \infty$ endpoint stated separately in `Lipschitz-Domain-Trace-Maximum-Top` per `docs/SPEC_CHANGES.md`, 1 December 2026):
  - Let $\Omega \subseteq \mathbb{R}^{n+1}$ be a bounded open set with Lipschitz boundary, $1 \le p < \infty$, $T : W^{1,p}(\Omega) \to L^p(\partial\Omega, \sigma)$ a trace operator, $u \in W^{1,p}(\Omega)$, and $m \in \mathbb{R}$.
  - If $u \le m$ a.e. in $\Omega$, then $T u \le m$ $\sigma$-a.e. on $\partial\Omega$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `source` | Boundedness of $\Omega$. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz boundary condition. |
| `{p : ℝ≥0∞}`, `[Fact (1 ≤ p)]` | `source` | Sobolev exponent $1 \le p$. |
| `(hp : p ≠ ⊤)` | `ruled` | `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (1 December 2026): the $p = \infty$ endpoint uses a different proof (Lipschitz representative instead of vertical averages) and is proved separately in `Lipschitz-Domain-Trace-Maximum-Top`. |
| `{T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)}`, `(hT : IsBoundaryTrace Ω p T)` | `source` | Boundary trace operator $T$. |
| `(u : W1p volume Ω p)` | `source` | Sobolev function $u \in W^{1,p}(\Omega)$. |
| `{m : ℝ}` | `source` | Upper bound level $m \in \mathbb{R}$. |
| `(hu : ∀ᵐ z ∂volume.restrict Ω, value u z ≤ m)` | `source` | Almost-everywhere upper bound $u \le m$ in $\Omega$. |

## Proof sketch for the `plan.md` section 14 endpoint separation

For $1 \le p < \infty$, $L^1$ convergence of vertical-segment averages to $Tu$ in each Lipschitz chart gives $(Tu - m)^+ = 0$ $\sigma$-a.e. on $\partial\Omega$. For $p = \infty$, the continuous (Lipschitz) representative $f$ satisfies $f \le m$ on $\overline{\Omega}$ by continuity and positivity of Lebesgue measure on nonempty open sets, proved separately in `Lipschitz-Domain-Trace-Maximum-Top`.

## Theorem verdicts (constants and witnesses)

No existential constants; the conclusion is `∀ᵐ z ∂boundaryMeasure Ω, T u z ≤ m`.

## Source vs. note vs. Lean

- Source against note: Project lemma; the Fidelity section honestly notes that Kinderlehrer–Stampacchia §5 uses a different notion of boundary supremum and does not print this trace inequality.
- Note against Lean: `IsBoundaryTrace.ae_le_of_ae_le` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzTrace` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball, $u = 0, m = 0$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports three missing wikilinks (`Boundary-Trace-Definitions`, `Lipschitz-Boundary`, `Sobolev-Spaces-Open-Sets`), which is a vault-linking issue rather than a mathematical fidelity issue.

Verdict: PASS
