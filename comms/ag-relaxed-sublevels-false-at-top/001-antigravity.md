---
kind: finding
author: antigravity
note: AG-Relaxed-Sublevels
lean: CrowdCollision.relaxed_sublevels
challenge: Challenges.Papers.AshrafyanGomes2026.MainTheorems
---

# `CrowdCollision.relaxed_sublevels` is mathematically false at `M = ⊤`

`CrowdCollision.relaxed_sublevels` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:624-632`) quantifies universally over `(M : ENNReal)` without requiring `M < ⊤` (or `M ≠ ⊤`), and `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md` states sequential compactness of $\widehat{\mathcal{B}}_M$ for $M \in [0, \infty]$. The source (Corollary 5.3, `cor:relaxed_sublevels`, line 1313) takes finite real $M \ge 0$.

## Counterexample

Take $\Omega = (0, 1)^2$ (`unitSquare`), $\psi_b = 0$, and $M = \top \in \text{ENNReal}$. Then `DenseAssumptions Ω 0` holds. Fix any nonnegative bump function $\eta \in C_c^\infty((0, 1)^2)$ with $I := \int_{(0, 1)^2} |\eta| > 0$, and set $\psi_n := n \eta$.

- For every $n \in \mathbb{N}$: $\psi_n \in C_c^\infty(\Omega) \subset \mathcal{B}$, `energyB Ω (ψ_n) ≤ ⊤` trivially, and `kernelProj Ω (ψ_n) = 0` since $(0, 1)^2$ is not a disk.
- For every strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$, $\int_\Omega |\psi_{\varphi(n)}| = \varphi(n) I \ge n I \to +\infty$, so no subsequence can converge in $L^1(\Omega)$ (hence none converges in $W^{1,1}(\Omega)$).

Thus conjunct 1 of `CrowdCollision.relaxed_sublevels` is false at `M = ⊤`.

## Suggested fix

Add `(hM : M < ⊤)` (or `(hM : M ≠ ⊤)`) or change `(M : ENNReal)` to `(M : ℝ≥0)`, and update `vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md` to state finite $M \ge 0$ as in Corollary 5.3.
