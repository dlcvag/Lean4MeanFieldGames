---
type: "theorem"
title: "Nonnegativity, Hellinger bound and linear lower bound for the pointwise relative entropy"
summary: "For r, m > 0 the function h(r|m) = r log(r/m) - r + m is nonnegative, dominates (√r - √m)², and is at least r/4 when r > 4m."
tags: ["pde", "fokker-planck", "entropy", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.relEnt_nonneg", "PDEBase.FokkerPlanck.sq_sqrt_sub_le_relEnt", "PDEBase.FokkerPlanck.quarter_le_relEnt_of_gt_four_mul"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropyPointwise"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $h(r\mid m)=r\log(r/m)-r+m$. For all $r,m>0$:

1. $h(r\mid m)\ge0$;
2. $(\sqrt r-\sqrt m)^2\le h(r\mid m)$;
3. if moreover $r>4m$, then $\tfrac14 r\le h(r\mid m)$, and in particular $h(r\mid m)\ge m/4$.

## Why it matters

These are the three elementary facts about $h$ behind every estimate that turns a bound on relative entropy into a bound on densities: positivity, control of the Hellinger distance, and linear growth far from the reference density. They feed [[Relative-Entropy-Pointwise-Bounds]].

## Proof idea

With Mathlib's `InformationTheory.klFun`, $h(r\mid m)=m\,\mathrm{klFun}(r/m)$, so (1) is `klFun_nonneg`. For (2) put $t=\sqrt{r/m}$ so that $h-(\sqrt r-\sqrt m)^2=2mt\,h(t\mid 1)\ge0$. For (3) use $r/m>4$ and $\log 4>5/4$ (from $e<2.8$).

## Fidelity

No printed source states these in this form, so this is a project lemma. The Lean statements write $h$ out explicitly and assume $r,m>0$ (and $4m<r$ in (3)); all conclusions hold for exactly these values, and $r/4\ge m$ gives the stated $m/4$ in (3).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropyPointwise`

**Lean:** `PDEBase.FokkerPlanck.relEnt_nonneg`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`

```lean
PDEBase.FokkerPlanck.relEnt_nonneg {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
  0 ≤ r * Real.log (r / m) - r + m
```

**Proof record:** [[Relative-Entropy-Pointwise-Basic-Bounds.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
