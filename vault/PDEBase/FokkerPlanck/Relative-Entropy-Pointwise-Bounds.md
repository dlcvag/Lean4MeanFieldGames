---
type: "theorem"
title: "Unilateral product bound for the pointwise relative entropy"
summary: "For positive r, m, s, μ with m, μ and s (or r) at most M, the product of increments |r - m||s - μ| is at most 4M (h(r|m) + h(s|μ)), where h(r|m) = r log(r/m) - r + m."
tags: ["pde", "fokker-planck", "entropy", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_right", "PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_left"]
challenge: "Challenges.PDEBase.FokkerPlanck.RelativeEntropyPointwise"
task: "RELATIVE-ENTROPY-POINTWISE-BOUNDS"
sources: []
authored_by: ["claude"]
---

## Statement

Write $h(r\mid m)=r\log(r/m)-r+m$ ([[Relative-Entropy-Pointwise-Basic-Bounds]] for its basic properties). Let $r,m,s,\mu,M>0$ with $m\le M$ and $\mu\le M$.

* If $s\le M$, then $|r-m|\,|s-\mu|\le 4M\,\bigl(h(r\mid m)+h(s\mid\mu)\bigr)$.
* If $r\le M$, then $|r-m|\,|s-\mu|\le 4M\,\bigl(h(r\mid m)+h(s\mid\mu)\bigr)$.

## Why it matters

Cross terms in entropy estimates for Fokker–Planck type systems have the form $(r-m)(s-\mu)$ with one density bounded. The bound absorbs such a term into the relative entropies of the two pairs, with a constant depending only on the bound $M$.

## Proof idea

If $r\le 4M$, write $r-m=(\sqrt r+\sqrt m)(\sqrt r-\sqrt m)$ and likewise for $s-\mu$; the sums of square roots are at most $3\sqrt M$ and $2\sqrt M$, so the product is at most $6M\,|\sqrt r-\sqrt m||\sqrt s-\sqrt\mu|\le 3M\bigl((\sqrt r-\sqrt m)^2+(\sqrt s-\sqrt\mu)^2\bigr)$, and the Hellinger bound finishes. If $r>4M$ then $r>4m$, so $h(r\mid m)\ge r/4$, and $|r-m||s-\mu|\le rM$. The second case follows by exchanging the two pairs.

## Fidelity

No printed source states this exact form, so this is a project lemma (the estimate is the pointwise inequality used in relative entropy arguments for mean-field game systems). The Lean statement writes $h$ out as $r\log(r/m)-r+m$ and assumes every positivity and upper bound listed above, with the same constant $4M$ in both cases. There are no integrability or division-by-zero subtleties: all quantities are positive reals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.RelativeEntropyPointwise`

**Lean:** `PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_right`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`

```lean
PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_right {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
  (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hsM : s ≤ M) :
  |r - m| * |s - μ| ≤ 4 * M * (r * Real.log (r / m) - r + m + (s * Real.log (s / μ) - s + μ))
```

**Proof record:** [[Relative-Entropy-Pointwise-Bounds.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
