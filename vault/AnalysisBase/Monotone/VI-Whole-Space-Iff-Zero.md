---
type: "theorem"
title: "Variational inequality on the whole space"
summary: "⟨A u, v − u⟩ ≥ 0 for every v holds exactly when A u = 0."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.vi_univ_iff_eq_zero"]
challenge: "Challenges.AnalysisBase.Monotone.StrictUniqueness"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be a real normed space, $A : X \to X'$ any map into the continuous dual, and $u \in X$. Then $\langle Au, v - u\rangle \ge 0$ for every $v \in X$ if and only if $Au = 0$.

## Why it matters

It turns a solution of the variational inequality on $K = X$ (for instance from [[Strong-VI-Reflexive]]) into a solution of the equation $Au = 0$.

## Proof idea

Test with $v = u + z$ and $v = u - z$ to get $\langle Au, z\rangle \ge 0$ and $-\langle Au, z\rangle \ge 0$. The converse is immediate.

## Fidelity

No hypothesis on $A$ is needed. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.StrictUniqueness`

**Lean:** `AnalysisBase.Monotone.vi_univ_iff_eq_zero`, in `AnalysisBase.Monotone.StrictUniqueness`

```lean
AnalysisBase.Monotone.vi_univ_iff_eq_zero.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {A : X → StrongDual ℝ X} {u : X} : (∀ (v : X), 0 ≤ (A u) (v - u)) ↔ A u = 0
```

**Proof record:** [[VI-Whole-Space-Iff-Zero.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
