---
type: "theorem"
title: "The distributional kernel of TD$^2$ (Lemma 4.1)"
summary: "On a connected open set a locally integrable function with $TD^2u=0$ in distributions is a.e. a polynomial $\\frac\\alpha2(x^2+y^2)+\\beta x+\\gamma y+\\delta$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc"]
challenge: "Challenges.Papers.AshrafyanGomes2026.MainTheorems"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open and connected and $u\in L^1_{\mathrm{loc}}(\Omega)$ (locally integrable on $\Omega$) with $TD^2u=0$ in distributions ([[AG-TD2-Vanishes]]). Then there are $\alpha,\beta,\gamma,\delta\in\mathbb{R}$ with $u=$ [[AG-Kernel-Polynomial|$\frac\alpha2(x^2+y^2)+\beta x+\gamma y+\delta$]] almost everywhere on $\Omega$.

## Why it matters

It identifies the kernel of $TD^2$, hence the set of zero-energy competitors ([[AG-Zero-Energy-Minimizers]]) and, with the boundary condition, the zero-trace kernel ([[AG-Kernel-Geometry]]).

## Proof idea

The paper differentiates to third order in distributions and applies "zero gradient implies constant" to $u_{xx}$ and $u_{yy}$. The Lean (owner's choice, 2 December 2026) mollifies: on each ball $B_r(c)$ with $\overline{B_{4r}(c)}\subseteq\Omega$, where $u$ is integrable, $u\star\rho_n$ is smooth with $TD^2=0$, hence a polynomial by the classical argument (third derivatives vanish, $u_{xx}=u_{yy}=\alpha$, $u_x=\alpha x+\beta$, $u_y=\alpha y+\gamma$); $u\star\rho_n\to u$ in $L^1$ and the polynomials form a closed (four-dimensional) subspace of $L^1(B_r(c))$. Polynomials that agree a.e. on an open set have equal coefficients, so the set where $u$ is locally a given polynomial is open, these sets are disjoint and cover $\Omega$, and connectedness makes one of them everything.

## Fidelity

Lemma 4.1, `lem:dense_distributional_kernel` (l. 773–833), formula `eq:dense_distributional_kernel`.

- **Hypothesis.** The revision of 21 December 2026 (lines 781–792) assumes $u\in L^1_{\mathrm{loc}}(\Omega)$ on an open connected $\Omega$, and `eq_kernelPoly_of_TD2VanishesOn_loc` states exactly that, with `LocallyIntegrableOn`. The version of 29 November 2026 assumed $u\in W^{1,1}(\Omega)$; that form, `eq_kernelPoly_of_TD2VanishesOn`, is now a lemma of the solution and no longer a target. $TD^2u=0$ is tested against $C_c^\infty(\Omega)$, where the integrals are finite for locally integrable $u$.
- **Route.** Different from the paper, as above (FINDINGS, Lemma 4.1).
- **Equality a.e.** The conclusion is up to a null set, as it must be for a Sobolev function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.MainTheorems`

**Lean:** `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc`, in `Papers.AshrafyanGomes2026.KernelLemma`

```lean
CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
  (hc : IsConnected Ω) {u : ℝ × ℝ → ℝ}
  (hu : MeasureTheory.LocallyIntegrableOn u Ω MeasureTheory.volume)
  (h : CrowdCollision.TD2VanishesOn Ω u) :
  ∃ α β γ δ, u =ᵐ[MeasureTheory.volume.restrict Ω] CrowdCollision.kernelPoly α β γ δ
```

**Proof record:** [[AG-Kernel-Lemma.proof]]

## Lean dependencies

- [[AG-Kernel-Polynomial]]
- [[AG-TD2-Vanishes]]
<!-- generated:end -->
