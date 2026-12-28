# Fidelity audit of `Ehrling-Lemma-Compact-Operator`

## Premises from the source

- This note is a `project-lemma` (`sources: []`), formalizing the abstract Ehrling–Lions lemma:
  - Let $X, Y, Z$ be real normed spaces (completeness is not required).
  - Let $T : X \to Y$ be a compact bounded linear operator and $J : Y \to Z$ an injective bounded linear operator.
  - Let $\varepsilon > 0$.
  - Conclusion: there exists $C \ge 0$ (depending only on $T, J, \varepsilon$, independent of $x$) such that $\|Tx\|_Y \le \varepsilon \|x\|_X + C \|J(Tx)\|_Z$ for all $x \in X$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{X Y Z : Type*}` with `[NormedAddCommGroup X] [NormedSpace ℝ X]`, `[NormedAddCommGroup Y] [NormedSpace ℝ Y]`, `[NormedAddCommGroup Z] [NormedSpace ℝ Z]` | `source` | Real normed spaces $X, Y, Z$, matching `plan.md` section 14 (no unnecessary completeness). |
| `{T : X →L[ℝ] Y}` | `source` | Bounded linear operator $T : X \to Y$. |
| `(hT : IsCompactOperator T)` | `source` | $T$ is compact. |
| `{J : Y →L[ℝ] Z}` | `source` | Bounded linear operator $J : Y \to Z$. |
| `(hJ : Function.Injective J)` | `source` | $J$ is injective. |
| `{ε : ℝ}`, `(hε : 0 < ε)` | `source` | Tolerance $\varepsilon > 0$. |

## Theorem verdicts (constants and witnesses)

- The existential constant `C : ℝ` (with `0 ≤ C`) is quantified outside `∀ x`, so `C` may depend only on `X, Y, Z, T, J, ε` and is independent of `x : X`, matching the classical Ehrling–Lions lemma.

## Source vs. note vs. Lean

- Source against note: Project lemma; the note accurately states the abstract Ehrling–Lions lemma and notes that completeness is not needed.
- Note against Lean: `exists_norm_le_eps_mul_add_of_isCompactOperator` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. $X = Y = Z = \mathbb{R}$, $T = J = \mathrm{id}$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Ehrling-Lemma-Compact-Operator`.

Verdict: PASS
