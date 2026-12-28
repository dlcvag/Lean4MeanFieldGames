---
type: "theorem"
title: "Positive part, negative part, and absolute value for weak time derivatives on the cylinder"
summary: "If a function on the space-time cylinder has a weak time derivative, then its positive part, negative part, and absolute value have the expected piecewise weak time derivatives."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_time_positive_part"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderLattice"
sources: ["evansgariepy2015", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T \in \mathbb{R}$, and equip $\mathbb{R} \times \mathbb{T}^d$ with the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$. Suppose $f, g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ satisfy that $g$ is a [[Cylinder-Weak-Derivatives|weak time derivative]] of $f$ on $(0, T) \times \mathbb{T}^d$. Then:
- the positive part $z \mapsto \max(f(z), 0)$ has weak time derivative $z \mapsto g(z)$ if $f(z) > 0$ and $0$ otherwise;
- the negative part $z \mapsto \max(-f(z), 0)$ has weak time derivative $z \mapsto -g(z)$ if $f(z) < 0$ and $0$ otherwise;
- the absolute value $z \mapsto \lvert f(z) \rvert$ has weak time derivative $z \mapsto g(z)$ if $f(z) > 0$, $-g(z)$ if $f(z) < 0$, and $0$ if $f(z) = 0$.

## Why it matters

Truncation stability of weak time derivatives is the basic lattice property needed for parabolic comparison principles, positivity preservation, and Stampacchia truncation arguments on the space-time cylinder $(0, T) \times \mathbb{T}^d$.

## Proof idea

Smoothly approximate the positive part $s \mapsto \max(s, 0)$ by $C^1$ functions $\Phi_\varepsilon(s)$ vanishing for $s \le 0$ with $0 \le \Phi_\varepsilon'(s) \le 1$ and $\Phi_\varepsilon'(s) \to \mathbf{1}_{(0,\infty)}(s)$. Apply the smooth chain rule for cylinder weak time derivatives to $\Phi_\varepsilon \circ f$ and pass to the limit $\varepsilon \to 0^+$ inside the weak-derivative pairing by dominated convergence. Applying the positive-part formula to $-f$ gives the negative part, and adding the two gives $\lvert f \rvert$.

## Fidelity

This formalizes Evans and Gariepy (2015), Section 4.2.2, Theorem 4.4(iii), printed p. 153, and Brezis (2011), Section 8.2, Corollary 8.11, printed p. 215, specialized to the time coordinate on the space-time cylinder $(0, T) \times \mathbb{T}^d$ with global $L^1$ integrability built into [[Cylinder-Weak-Derivatives]].

Vacuity check: [[Cylinder-Weak-Derivatives]] requires $f$ and $g$ to be integrable with respect to $\mu_{d,T}$ and satisfy integration by parts against all compactly supported smooth cylinder test functions, so no integral is vacuous. For $T \le 0$, $(0, T)$ is empty and $\mu_{d,T} = 0$, making the statement trivially true; for $T > 0$ the domain is nonempty and the conclusion is non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderLattice`

**Lean:** `AnalysisBase.Sobolev.cylinder_time_positive_part`, in `AnalysisBase.Sobolev.CylinderLattice`

```lean
AnalysisBase.Sobolev.cylinder_time_positive_part {d : ℕ} {T : ℝ}
  {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv f g) :
  (AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv (fun z => max (f z) 0) fun z =>
      if 0 < f z then g z else 0) ∧
    (AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv (fun z => max (-f z) 0) fun z =>
        if f z < 0 then -g z else 0) ∧
      AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv (fun z => |f z|) fun z =>
        if 0 < f z then g z else if f z < 0 then -g z else 0
```

**Proof record:** [[Cylinder-Time-Positive-Part.proof]]

## Lean dependencies

- [[Cylinder-Weak-Derivatives]]
<!-- generated:end -->
