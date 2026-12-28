# Claude audit of Notation

## Premises (source first)
No printed source: the note has `sources: []` and `upstream: "Mathlib"`. By plan.md section 14 ("Notation and conventions", decided 10 November 2026) it lists each everyday upstream declaration with its symbol and meaning and states Lean's conventions for junk values; by the "Reviews" decision there, it gets an audit of its English against its Lean. So the standard is: each sentence must say what the pinned Mathlib declaration means, and each stated junk value must be the value Mathlib actually returns. Nothing is quantified: the note states meanings, not a theorem.

## Binder table
The note states no theorem and has no hypotheses of its own; the only binders are the implicit parameters of the listed upstream declarations.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| Type, ring, field and module parameters of the listed declarations (`α`, `R`, `𝕜`, `E`, `F`, `ι`, …) | typing | needed for each upstream declaration to typecheck |
| Instance arguments of the listed declarations (`[TopologicalSpace α]`, `[NormedSpace 𝕜 E]`, `[MeasurableSpace Ω]`, …) | typing | the structure each symbol lives on, as the note says in words |

## Definitions: body, carrier, representatives, characterization, choice
Checked against the pinned Mathlib with `mfg.py search` and the source files.

- Numbers, coercions, intervals, sets, finite sums, filters, continuity, topology, monotonicity and measures: the English matches the Lean (for instance `EReal.toReal ⊤ = 0 = EReal.toReal ⊥`, `ENNReal.ofReal x = max x 0`, `Real` `iSup`/`iInf` returning 0 off bounded nonempty families, `tsum` returning 0 off summable families with `SummationFilter.unconditional`, `Metric.infDist_empty`, `infDist_eq_iInf`, `EReal` `⊤ + ⊥ = ⊥`, `continuousOn_iff_continuous_restrict`, `Measure.real` of an infinite-measure set is 0). Carriers are right, nothing depends on representatives, and the only arbitrary choice, `Filter.limUnder` off convergence, is correctly flagged.
- **Division by zero in `[0, ∞]` is wrong.** The Behaviour section says "$1 / 0 = 0$ in $\mathbb{R}$, $[0, \infty)$, $[0, \infty]$, and $[-\infty, \infty]$", and the Conventions paragraph says without qualification "division by zero satisfies $a / 0 = 0$". In Mathlib, `ENNReal.inv_zero : (0 : ℝ≥0∞)⁻¹ = ∞` and `ENNReal.div_zero (h : a ≠ 0) : a / 0 = ∞` (`Mathlib/Basic/ENNReal/Inv.lean:54,88`), so `(1 : ℝ≥0∞) / 0 = ∞`, not 0. (For `ℝ`, `ℝ≥0` and `EReal`, `a / 0 = 0` is right; `EReal.div_zero` at `Mathlib/Data/EReal/Inv.lean:341`.) Counterexample: `(1 : ℝ≥0∞) / 0 = ⊤ ≠ 0`. This is a junk-value convention that every $L^p$ statement uses (exponents $1/p$, $p/(p-1)$ in `ℝ≥0∞`), and the note exists to fix exactly these conventions, so a reader trusting it would misread such statements, for instance taking $1/p$ at $p = 0$ to be $0$ when it is $\infty$. The note does not characterize what Mathlib means here.

## Note against Lean
Apart from the item above, the English agrees with the pinned declarations. Minor inaccuracies, not by themselves blocking:
- Fidelity calls `EuclideanSpace ℝ (Fin d)` "a type alias (`WithLp 2 (Fin d → ℝ)`)"; in the pin `WithLp` is a `structure` (`Mathlib/Analysis/Normed/Lp/WithLp.lean:49`), so it is a one-field wrapper, not an alias. The norm claim ($\ell^2$ against $\ell^\infty$ on bare `Fin d → ℝ`) is right.
- The Measures paragraph gives $\mu|_S(A) = \mu(A \cap S)$ unconditionally, while the Fidelity stresses that measures are evaluated on all sets; Mathlib proves it for (null-)measurable `A` (`restrict_apply₀`) or measurable `S` (`restrict_apply'`), not for arbitrary `A` and `S`.
- The generated block gives the Lean as `Real` only; the note's `lean:` list covers about 120 declarations, so the fingerprint follows `Real` alone and a pin move changing another listed declaration would not make the note stale.

## Mechanical warnings
`mfg.py coherence` not run (no statement with a closure; the note's "Lean" is `Real : Type`).

## Junk values and vacuity
No hypotheses, so nothing vacuous. Junk values are the substance of the note, and one of them (division by zero in `[0, ∞]`) is misstated, as above.

## Fix
Say in both places that $a/0 = 0$ in $\mathbb{R}$, $[0,\infty)$ and $[-\infty,\infty]$, while in $[0,\infty]$ $0^{-1} = \infty$ and $a/0 = \infty$ for $a \ne 0$ ($0/0 = 0$). Optionally correct "type alias" and qualify the restriction formula.

Verdict: FAIL
