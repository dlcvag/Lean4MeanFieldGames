---
type: "theorem"
title: "Translation of torus weak derivatives"
summary: "Translating a torus function and its weak derivative by the same point preserves the weak-derivative relation."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate"]
challenge: "Challenges.AnalysisBase.Sobolev.Torus"
task: "TORUS-WEAK-DERIVATIVE-TRANSLATION"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\ge 0$, $i$ a coordinate, and $f,g:\mathbb T^d\to\mathbb R$ with $D_if=g$ in the
sense of [[Torus-Weak-Derivative]]. Then for every $a\in\mathbb T^d$,
$$
D_i\bigl[f(\cdot+a)\bigr]=g(\cdot+a).
$$

## Why it matters

Translation invariance is the basic symmetry of the torus. It is used to show that
averages and convolutions commute with weak derivatives.

## Proof idea

Translation preserves Haar measure, so both translates remain integrable. Translating a
smooth periodic test by a Euclidean lift of $-a$ gives another smooth periodic test, and the
Haar form of the weak equation ([[Torus-Weak-Derivative-Haar-Converse]]) transforms
accordingly.

## Fidelity

Periodic translation consequence of weak derivatives; compare Brezis, Proposition 9.6,
pp. 270–271. The statement is about representatives and has no exponent.

The proposal also groups `AnalysisBase.Sobolev.Torus.hasWeakDeriv_torusTranslate`, the same
law for native `Lp` classes. It is not stated here, because its signature uses
`AnalysisBase.Domains.torusTranslate`, which is defined in `AnalysisBase.Domains.TorusModel`
rather than in a `Spec/` module.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Torus`

**Lean:** `AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate`, in `AnalysisBase.Sobolev.Torus`

```lean
AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate {d : ℕ} {i : Fin d}
  {f g : UnitAddTorus (Fin d) → ℝ} (h : AnalysisBase.Domains.HasWeakDeriv i f g)
  (a : UnitAddTorus (Fin d)) :
  AnalysisBase.Domains.HasWeakDeriv i (fun x => f (x + a)) fun x => g (x + a)
```

**Proof record:** [[Torus-Weak-Derivative-Translation.proof]]

## Lean dependencies

- [[Torus-Weak-Derivative]]
<!-- generated:end -->
