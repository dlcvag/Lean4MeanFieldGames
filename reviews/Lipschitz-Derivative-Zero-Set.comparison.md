# Fidelity comparison — Lipschitz-Derivative-Zero-Set

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

EvansGariepy2015.pdf, printed p. 107, Theorem 3.3(i): for every locally Lipschitz f:R^n→R^m, set Z={f=0}; Df exists and equals zero for Lebesgue-almost every point of Z. The dimensions are finite; local Lipschitz continuity is the standing Euclidean convention. No prescribed exceptional set or constant is uniform in f. Part (ii) is a different claim.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| n : ℕ | standing | Finite Euclidean source dimension, including the trivial zero dimension |
| m : ℕ | standing | Finite Euclidean target dimension, including the zero space |
| f : ℝⁿ → ℝᵐ | source | Universally quantified map |
| hf : LocallyLipschitz f | source | Theorem 3.3(i) hypothesis |
| x under restricted a.e. quantifier | source | Lebesgue almost every point of {f=0} |

## Comparison and adversarial checks

The Statement accurately transcribes Theorem 3.3(i), not part (ii). The declaration at `lean/AnalysisBase/Lp/LipschitzLevelSets.lean:151` and the challenge agree. `HasFDerivAt f 0 x` asserts actual differentiability, rather than an equality satisfied by the fallback value of `fderiv`. The null exceptional set may depend on f and both dimensions; no constant or uniform exceptional set is claimed.

The local-Lipschitz conventions agree on Euclidean space: a finite cover by Lipschitz neighborhoods controls close pairs in any compact set, while boundedness on the compact set controls pairs separated by a fixed positive distance. Conversely, a compact closed ball around any point supplies a Lipschitz neighborhood. Thus neither convention adds a restriction.

Independent check: Rademacher gives differentiability almost everywhere; the closed zero set has density one at almost every one of its points. A nonzero derivative gives a cone of nonzero first-order values, contradicting density one of the zero set. For n=0 every map has zero derivative, and for m=0 the map is constant. The constant zero map makes the assertion non-vacuous on the whole domain. Volume is Lebesgue measure and restriction is to a closed, hence measurable, set. No project bundle, arbitrary choice, denominator, or Bochner integral enters. The finite-dimensional target avoids the invalid unrestricted vector-valued Rademacher generalization. The remaining listed traps are inapplicable.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
