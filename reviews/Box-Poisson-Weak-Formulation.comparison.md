# Audit comparison: `Box-Poisson-Weak-Formulation`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §6.1.2, equation (7) (unnumbered classical-to-weak motivation, printed p. 314, with operator setup in §6.1.1, pp. 311–313), specialized to $L = -\Delta$ on a closed coordinate box $Q = \prod_{i=1}^{n+1} [a_i, b_i]$.
- **Premises in source:**
  - Dimension $n + 1 \ge 1$ and closed box $Q = \prod_{i=1}^{n+1} [a_i, b_i]$ with $a_i \le b_i$ (box analogue of Evans's bounded open set $U$).
  - Classical solution $u \in C^2(\bar{Q})$ of $-\Delta u = f$ on $Q$.
  - Smooth test function $\varphi$ vanishing on $\partial Q$ (in Evans, $C_c^\infty(U)$ before passing by density to $H_0^1(U)$; here $C^1$ near $Q$ vanishing on $\partial Q$).
- **Conclusion in source:** $\int_Q \nabla u \cdot \nabla \varphi \, dx = \int_Q f \varphi \, dx$.

## Binder table

Target declaration: `AnalysisBase.Domains.box_poisson_weak_formulation` in `Challenges.AnalysisBase.Domains.BoxGreen`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{a b : Fin (n + 1) → ℝ}`, `(hle : a ≤ b)` | source | Lower and upper coordinate endpoints defining the closed box $Q = \prod_i [a_i, b_i]$ (allowing collapsed sides $a_i = b_i$). |
| `{u f φ : (Fin (n + 1) → ℝ) → ℝ}` | source | Solution $u$, right-hand side $f$, and test function $\varphi$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x)` | ruled | Ambient $C^2$ regularity on a neighborhood of `Icc a b`, restricting Evans's $C^2(\bar{U})$; satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (named in Statement, true as written, explained in Fidelity). |
| `(hf : ∀ x ∈ Set.Icc a b, -∑ i, (fderiv ℝ (fun y => (fderiv ℝ u y) (Pi.single i 1)) x) (Pi.single i 1) = f x)` | source | Classical Poisson equation $-\Delta u = f$ on $Q$. |
| `(hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 φ x)` | ruled | Generalizes Evans's $C_c^\infty(U)$ classical test functions to ambient $C^1$ test functions on a neighborhood of `Icc a b`, permitted by plan.md section 14; see proof sketch below. |
| `(hφ_bdry : ∀ x ∈ frontier (Set.Icc a b), φ x = 0)` | source | Zero boundary condition $\varphi = 0$ on $\partial Q = \operatorname{frontier}(Q)$. |

## Generalization proof sketch

Every $C_c^\infty(\operatorname{int}(Q))$ function (extended by zero outside $Q$) is ambiently $C^1$ on a neighborhood of $Q$ and vanishes on $\partial Q$, so `box_poisson_weak_formulation` directly implies the $C_c^\infty$ test case. Conversely, for any ambient $C^1$ function $\varphi$ on a neighborhood of `Icc a b` vanishing on `frontier (Set.Icc a b)`, applying `box_green_first_identity` to $(\varphi, u)$ eliminates all face integrals (since every face lies in `frontier (Set.Icc a b)`) and substituting $-\Delta u = f$ gives $\int_Q \nabla u \cdot \nabla \varphi \, dx = \int_Q f \varphi \, dx$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu`, `hφ`, and `hf` ensure genuine first/second derivatives and continuity of `f` on the compact box `Icc a b`, so both integrals are genuine Bochner integrals without fallback zeros.
- **Note vs. Lean:** The note's Statement and Fidelity section match `box_poisson_weak_formulation` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Box-Poisson-Weak-Formulation`.
