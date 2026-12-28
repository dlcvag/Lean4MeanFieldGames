---
type: "theorem"
title: "Positive part, negative part, and absolute value for weak spatial derivatives on the cylinder"
summary: "If a function on the space-time cylinder has an i-th weak spatial derivative, then its positive part, negative part, and absolute value have the expected piecewise weak spatial derivatives."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_space_positive_part"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderLattice"
sources: ["evansgariepy2015", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T \in \mathbb{R}$, and $i \in \{1, \dots, d\}$, and equip $\mathbb{R} \times \mathbb{T}^d$ with the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$. Suppose $f, g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ satisfy that $g$ is the $i$-th [[Cylinder-Weak-Derivatives|weak spatial derivative]] of $f$ on $(0, T) \times \mathbb{T}^d$. Then:
- the positive part $z \mapsto \max(f(z), 0)$ has $i$-th weak spatial derivative $z \mapsto g(z)$ if $f(z) > 0$ and $0$ otherwise;
- the negative part $z \mapsto \max(-f(z), 0)$ has $i$-th weak spatial derivative $z \mapsto -g(z)$ if $f(z) < 0$ and $0$ otherwise;
- the absolute value $z \mapsto \lvert f(z) \rvert$ has $i$-th weak spatial derivative $z \mapsto g(z)$ if $f(z) > 0$, $-g(z)$ if $f(z) < 0$, and $0$ if $f(z) = 0$.

## Why it matters

Together with [[Cylinder-Time-Positive-Part]], this establishes stability of first-order cylinder Sobolev functions under positive parts, negative parts, and absolute values, which is needed for lattice operations and energy truncation arguments on $(0, T) \times \mathbb{T}^d$.

## Proof idea

Approximate $s \mapsto \max(s, 0)$ by smooth $C^1$ functions $\Phi_\varepsilon$ vanishing on $(-\infty, 0]$ with $0 \le \Phi_\varepsilon' \le 1$ and $\Phi_\varepsilon' \to \mathbf{1}_{(0,\infty)}$ pointwise. Apply the smooth chain rule for cylinder weak spatial derivatives to $\Phi_\varepsilon \circ f$ and pass to the limit $\varepsilon \to 0^+$ in the distributional pairing via dominated convergence. Negating $f$ yields the negative part, and summing yields $\lvert f \rvert$.

## Fidelity

This formalizes Evans and Gariepy (2015), Section 4.2.2, Theorem 4.4(iii), printed p. 153, and Brezis (2011), Section 9.1, Proposition 9.5, printed p. 270, for each spatial coordinate on the periodic cylinder $(0, T) \times \mathbb{T}^d$.

Vacuity check: [[Cylinder-Weak-Derivatives]] bundles integrability of $f$ and $g$ on $\mu_{d,T}$ and the test-function pairing, avoiding vacuous integrals. For $T \le 0$ the cylinder measure vanishes and the statement holds trivially; for $T > 0$ and $d \ge 1$ the statement is non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderLattice`

**Lean:** `AnalysisBase.Sobolev.cylinder_space_positive_part`, in `AnalysisBase.Sobolev.CylinderLattice`

```lean
AnalysisBase.Sobolev.cylinder_space_positive_part {d : ℕ} {T : ℝ} (i : Fin d)
  {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
  (hfg : AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i f g) :
  (AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i (fun z => max (f z) 0) fun z =>
      if 0 < f z then g z else 0) ∧
    (AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i (fun z => max (-f z) 0) fun z =>
        if f z < 0 then -g z else 0) ∧
      AnalysisBase.Sobolev.Cylinder.HasWeakSpaceDeriv i (fun z => |f z|) fun z =>
        if 0 < f z then g z else if f z < 0 then -g z else 0
```

**Proof record:** [[Cylinder-Space-Positive-Part.proof]]

## Lean dependencies

- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->
