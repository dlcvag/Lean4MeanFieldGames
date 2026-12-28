---
type: "theorem"
title: "Pointwise maximum in the cylinder Sobolev space"
summary: "The pointwise maximum of two functions in the first-order cylinder Sobolev graph belongs to the same space, with piecewise weak time and spatial derivatives."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_sobolev_max"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderLattice"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T \in \mathbb{R}$, and $1 \le p \le \infty$, and equip $\mathbb{R} \times \mathbb{T}^d$ with the [[Cylinder-Measure|cylinder measure]] $\mu_{d,T}$. For any $u, v$ in the [[Cylinder-Sobolev-Space|first-order cylinder Sobolev graph]] with exponent $p$, there exists $w$ in the same space such that:
- the value component of $w$ agrees $\mu_{d,T}$-almost everywhere with $z \mapsto \max(u(z), v(z))$;
- for every derivative direction (the time direction and each spatial coordinate $i \in \{1, \dots, d\}$), the corresponding weak derivative component of $w$ agrees $\mu_{d,T}$-almost everywhere with the derivative of $u$ at points where $v(z) \le u(z)$ and with the derivative of $v$ at points where $u(z) < v(z)$.

## Why it matters

Closure of the cylinder Sobolev graph under pointwise maxima (and by negation, pointwise minima) makes it a vector lattice, enabling obstacle-problem test functions and truncation arguments directly inside $W^{1,p}((0, T) \times \mathbb{T}^d)$.

## Proof idea

Set $w = u + (v - u)^+$, where the positive part $(v - u)^+$ is constructed inside the [[Cylinder-Sobolev-Space|cylinder Sobolev graph]] using [[Cylinder-Time-Positive-Part]] and [[Cylinder-Space-Positive-Part]] together with the $L^p$ stability of indicator multiplication. Expanding the value and derivative components almost everywhere yields $\max(u, v)$ and the piecewise derivative formula.

## Fidelity

The source is Evans and Gariepy (2015), Section 4.2.2, Theorem 4.4, printed pp. 153 to 154. This note does not formalize item (i) of that theorem, which is the product rule for bounded Sobolev functions ($fg\in W^{1,p}\cap L^\infty$ with $(fg)_{x_i}=f_{x_i}g+fg_{x_i}$). It is a consequence of item (iii), which says that for $f\in W^{1,p}(U)$ the positive part $f^+$ lies in $W^{1,p}(U)$ with $Df^+=Df$ almost everywhere on $\{f>0\}$ and $0$ almost everywhere on $\{f\le0\}$: with $w=u+(v-u)^+$ one gets $w=\max(u,v)$ and the piecewise derivative of the second bullet. The printed theorem assumes $1\le p<\infty$ and an open set $U\subseteq\mathbb{R}^n$; the statement here is in the [[Cylinder-Sobolev-Space|first-order cylinder Sobolev graph]] for all $1 \le p \le \infty$ (including $p = \infty$ and $d = 0$), so it extends the printed setting and is not a transcription of it.

Vacuity check: all components of $u, v, w$ are genuine $L^p(\mu_{d,T})$ classes in the weak-derivative graph, so no integral or derivative is vacuous. For $T \le 0$, $\mu_{d,T} = 0$ and the almost-everywhere equalities are trivial; for $T > 0$ the statement is non-vacuous.

No source prints this statement; it is a project lemma derived from item (iii) of the theorem cited above, which is background for it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderLattice`

**Lean:** `AnalysisBase.Sobolev.cylinder_sobolev_max`, in `AnalysisBase.Sobolev.CylinderLattice`

```lean
AnalysisBase.Sobolev.cylinder_sobolev_max {d : ℕ} {T : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
  (u v : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :
  ∃ w,
    (↑↑(↑w none) =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] fun z =>
        max (↑↑(↑u none) z) (↑↑(↑v none) z)) ∧
      ∀ (dir : Option (Fin d)),
        ↑↑(↑w (some dir)) =ᵐ[AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T] fun z =>
          if ↑↑(↑v none) z ≤ ↑↑(↑u none) z then ↑↑(↑u (some dir)) z else ↑↑(↑v (some dir)) z
```

**Proof record:** [[Cylinder-Sobolev-Max.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
