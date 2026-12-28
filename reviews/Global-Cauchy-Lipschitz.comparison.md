# Fidelity comparison: Global-Cauchy-Lipschitz

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises, recorded before opening the note body or Lean

Front matter was consulted to locate the citation; that preliminary output included its summary. The note body and all Lean were still unopened. The reconstruction below was written after reading the source, before opening the note body, implementation, or challenge. No other comparison or audit fixture was read.

Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), Theorem 7.3, printed pp. 184–185 (PDF pages 199–200), bibliography key brezisFunctionalAnalysisSobolev2010. For every Banach space E, every globally Lipschitz F:E→E (a single finite Lipschitz constant for all pairs of points), and every initial value u₀∈E, there exists exactly one C¹ map [0,∞)→E satisfying u′(t)=F(u(t)) and u(0)=u₀. The derivative at zero is the right derivative. Uniqueness concerns the half-line, not values outside it. No bound on F or u₀, finite dimension, or compactness is assumed. The solution depends on E,F,u₀; the Lipschitz constant is a bound on F, not an extra datum affecting uniqueness.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Comparison |
|---|---|---|
| universe level of `E` | typing | Universe polymorphism adds no mathematical premise. |
| `E : Type*` | source | The arbitrary Banach space in Theorem 7.3. |
| `[NormedAddCommGroup E]` | source | The normed additive structure of that Banach space. |
| `[NormedSpace ℝ E]` | source | Real scalar structure; the theorem applies to real Banach spaces. |
| `[CompleteSpace E]` | source | Completeness is part of “Banach”. |
| `F : E → E` | source | Autonomous vector field, globally defined. |
| `L : ℝ≥0` | standing | A finite nonnegative Lipschitz bound; any Lipschitz map admits such a bound. |
| `hF : LipschitzWith L F` | source | The single bound is uniform over every pair of points. |
| `u₀ : E` | source | Every initial datum, after fixing the space and vector field. |
| existential `u : ℝ → E` | typing | Total extension of the source's half-line solution; all conclusions are restricted to the half-line. |
| time `t` and membership `t ∈ Ici 0` in the solution equation | source | Every nonnegative time, including zero with a right derivative. |
| competitor `v : ℝ → E` | source | Every competing solution, represented by a total extension. |
| `v 0 = u₀` | source | Same initial datum in the uniqueness assertion. |
| times `t ∈ Ici 0` in the competitor derivative assumption | source | The competitor solves the ODE on the entire half-line. |
| `HasDerivWithinAt v (F (v t)) (Ici 0) t` for those times | source | Genuine solution regularity; continuity of F implies that its derivative is continuous. |
| time and membership quantified by `EqOn v u (Ici 0)` | source | Equality at every nonnegative time, with no claim at negative times. |

There is no project-defined structure or bundle in the signature, so no hidden fields remain to classify. `ContDiffOn`, `HasDerivWithinAt`, `LipschitzWith`, and `EqOn` have their standard Mathlib meanings.

## Source against note; note against Lean

The note's Statement preserves the Banach-space setting, global Lipschitz hypothesis, all initial values, C¹ existence, and half-line uniqueness. The actual theorem at `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean:220` and the independent challenge at `Challenges/AnalysisBase/TimeSpaces/CauchyLipschitz.lean:46` agree, including quantifier order. `ContDiffOn ℝ 1` includes continuity at zero. Since `Ici 0` has a unique right tangent at zero, the certified within-derivative there has the source's endpoint meaning.

The competitor is not separately assumed C¹. This loses nothing: its certified derivatives give continuity of v; Lipschitz continuity of F makes F∘v continuous; hence v is C¹ on the half-line. The conclusion contains both existence and uniqueness, not merely a local solution or stability lemma.

## Independent checks

A proof sketch is Picard iteration on successive intervals of a common positive length smaller than `1/(L+1)`. Global Lipschitzness permits every successive initial value, and uniqueness makes the successive solutions agree at their joins. Alternatively, Brezis uses a weighted sup norm on the half-line. For any competitor, integrate the difference on a finite interval and apply Grönwall; equality then holds for every time. Completeness is essential for existence and is explicitly present.

The solution may depend on E, F and u₀. Its restriction to the half-line is uniquely determined, even if a construction also uses a chosen Lipschitz bound. No uniform constant is claimed. Arbitrary extensions at negative times do not affect the mathematical witness; they are not allowed to alter the solution on the asserted domain.

The hypotheses are inhabited: E=ℝ, F=0, L=0, and u(t)=u₀ satisfy the conclusion. The zero-dimensional Banach space is also harmless. There is no integral, division, or totalized derivative in the public statement; `HasDerivWithinAt` supplies actual differentiability. The target is a complete Banach space, not an unspecified vector space. No compact-support, duality, or weak-L¹-compactness trap applies. The hypotheses are standard mathematical ones and the Banach setting is exactly the source's.

The read-only command `python3 tools/mfg.py coherence` emitted no warning for this note and no argument-free `Prop` warning in its closure. Its two global failures concern stale generated book editions, not this statement. No build or audit record was run or changed.

Verdict: PASS

The source, note, implementation and challenge express the same global existence-and-uniqueness theorem, with a faithful treatment of the endpoint and of total functions outside the stated domain.
