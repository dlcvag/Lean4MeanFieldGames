# Independent comparison for `GU-Subsolution-Class`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.7 (`def:Um-tilde`, `main.tex`, lines 390–399), given $m \in L^\beta(Q; \mathbb{R}_0^+)$, the class $\mathcal{S}(m)$ of admissible MFG subsolutions associated with $m$ is the set of $u \in BV(Q)$ (with $Du \in L^1(Q; \mathbb{R}^d)$) satisfying the integrability bounds \eqref{integrability.further.du}, \eqref{integrability.further.ut}, \eqref{integrability.further.mdu}, \eqref{integrability.further.H}, the inequality part of \eqref{def:hjb-strong} ($u_t^{\text{s}} \ge 0$ and $-u_t^{\text{ac}} + H(t, x, Du, m) \le 0$ a.e.), and the terminal trace inequality $u(T, x) \le u_T(x)$ a.e.

## Five definition checks

1. **Body:** `def SubsolutionClassS T H uT α β m : Set (STField d)` is the set of `u` for which there exist `Du, ν, u0, uEnd` satisfying `IsBVCylinder T u Du ν u0 uEnd`, `SolutionRegularity T α β m Du ν`, `HJUpperIntegrability T β H Du ν`, `SingularPartNonneg ν`, `∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0`, and `∀ᵐ x ∂cubeMeasure d, uEnd x ≤ uT x`. Exact match with Definition 1.7 (`def:Um-tilde`) under the recorded 26 November 2026 ruling on the distributional inequality (`docs/audits/2026-11-26-gu-definition-objections.md`).
2. **Carrier and type:** Returns `Set (STField d)` for `{d : ℕ}`, `(T : ℝ)`, `H`, `uT`, `(α β : ℝ)`, and `(m : STField d)`.
3. **Well-definedness independent of representatives:** All six conjuncts depend only on `cylMeasure T d`-a.e. equivalence classes of `u` and `m`. For $T > 0$, `IsBVCylinder` uniquely determines `Du, ν, u0, uEnd` up to null sets from `u`, so the existential quantification is canonical.
4. **Characterization vs. mere consistency:** Exact characterization of $\mathcal{S}(m)$ when `m` satisfies `IsDensity T β m`, `ProblemSetting` holds, and $\alpha, \beta > 1$.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. Outside `ProblemSetting`, `IsDensity T β m`, and $\alpha, \beta > 1$, `H` could be evaluated at negative `m` and the exponent conventions of `SolutionRegularity` apply; Statement explicitly documents this and notes that every theorem supplies `ProblemSetting`, `HypothesisPowerGrowth`, and `IsDensity`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(uT : Field d)` | source | Terminal cost $u_T$ in $u(T, x) \le u_T(x)$. |
| `(α β : ℝ)` | source | Growth exponents $\alpha, \beta$ ($\alpha, \beta > 1$ in the theorems). |
| `(m : STField d)` | source | Fixed density $m \in L^\beta(Q; \mathbb{R}_0^+)$ parameterizing $\mathcal{S}(m)$. |

## Note vs. Lean check

The note accurately describes `TimeDependentMFGChallenge.SubsolutionClassS`, all six conjuncts, the existential quantification of BV witnesses, and the behavior outside `ProblemSetting`, `IsDensity`, and $\alpha, \beta > 1$. No discrepancies found.
