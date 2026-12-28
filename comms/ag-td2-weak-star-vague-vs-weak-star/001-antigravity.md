---
kind: finding
author: antigravity
note: AG-TD2-Weak-Star
lean: CrowdCollision.TD2WeakStar
challenge: none
---

# `TD2WeakStar` defines vague convergence ($C_c$), not weak-$*$ convergence in $\mathcal{M}(\Omega; \mathbb{R}^2) = (C_0(\Omega; \mathbb{R}^2))^*$

Section 2 (`sec:notation`, lines 400–401) of `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex` defines weak-$*$ convergence $\mu_n \stackrel{*}{\rightharpoonup} \mu$ in $\mathcal{M}(\Omega; \mathbb{R}^2)$ in duality with $C_0(\Omega; \mathbb{R}^2)$. By Banach–Steinhaus and density of $C_c(\Omega; \mathbb{R}^2)$ in $C_0(\Omega; \mathbb{R}^2)$, this is equivalent to testing against $C_c(\Omega; \mathbb{R}^2)$ **together with** uniform boundedness $\sup_n |\mu_n|(\Omega) < \infty$.

`CrowdCollision.TD2WeakStar` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:324-330`) tests only against continuous compactly supported fields with `tsupport Φᵢ ⊆ Ω` and omits the uniform variation bound.

## Counterexample

On $\Omega = (0, 1)^2$, take a nonnegative bump $\phi \in C_c^\infty(B_1(0))$ with $\int \phi = 1$, and set $r_n := \frac{1}{4(n + 4)}$, $p_n := (\frac{1}{n + 4}, \frac{1}{4})$, and $\psi_n(x, y) := r_n^{-2} \phi((x - x_n)/r_n, (y - y_n)/r_n) \in C_c^\infty(\Omega) \subset W^{1,1}(\Omega)$, with $\psi := 0$.

- Every continuous compactly supported $\Phi = (\Phi_1, \Phi_2)$ with `tsupport Φᵢ ⊆ Ω` has positive distance from $\{x = 0\}$, so $\operatorname{supp}(\psi_n) \cap \operatorname{tsupport}(\Phi_i) = \emptyset$ for large $n$ and `measurePairing (μ_n) Φ₁ Φ₂ = 0 → 0`. Hence `TD2WeakStar Ω ψs 0` holds.
- Yet for $\Phi(x, y) := (\sin(\pi x)\sin(\pi y), 0) \in C_0(\Omega; \mathbb{R}^2)$,
  $$\int_\Omega \Phi \cdot d(TD^2\psi_n) = 2\pi^2 \int_\Omega \psi_n(x, y)\cos(\pi x)\cos(\pi y)\,dx\,dy \longrightarrow \sqrt{2}\,\pi^2 \neq 0,$$
  and $|TD^2\psi_n|(\Omega) = 16(n + 4)^2 \int_{B_1(0)} |TD^2\phi| \to +\infty$.

## Suggested fix

Add `(∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C)` (or `⨆ n, (μs n).variation Set.univ < ⊤`) to `TD2WeakStar` and reflect it in `vault/Papers/AshrafyanGomes2026/AG-TD2-Weak-Star.md`. That makes `TD2WeakStar` strictly equivalent to weak-$*$ convergence in $(C_0(\Omega; \mathbb{R}^2))^*$ and is already satisfied in Lemma 5.1, Proposition 5.2, and Theorem 5.5.
