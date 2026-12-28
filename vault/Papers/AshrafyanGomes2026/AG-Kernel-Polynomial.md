---
type: "definition"
title: "The polynomials of the kernel"
summary: "$\\tfrac{\\alpha}{2}(x^2+y^2)+\\beta x+\\gamma y+\\delta$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.kernelPoly"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For reals $\alpha,\beta,\gamma,\delta$, $q(x,y):=\frac{\alpha}{2}(x^2+y^2)+\beta x+\gamma y+\delta$. These are the polynomials of degree at most two with zero $TD^2$ and $\psi_{xx}=\psi_{yy}$.

## Why it matters

They are the whole distributional kernel of $TD^2$ ([[AG-Kernel-Lemma]]) and the liftings of [[AG-Zero-Energy-Minimizers]].

## Fidelity

Equation `eq:dense_distributional_kernel`. None.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.kernelPoly`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.kernelPoly (α β γ δ : ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
