# Independent comparison for `GU-BV-Function`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Section 2.1 (`sec:note`, `main.tex`, lines 510–526):
For $Q = (0, T) \times \mathbb{T}^d$ ($T > 0$), a function $u \in BV(Q)$ with $Du \in L^1(Q; \mathbb{R}^d)$ satisfies:
- $u \in L^1(Q)$ and its spatial distributional derivative is an $L^1(Q; \mathbb{R}^d)$ function $Du$, i.e. $\int_Q (Du)_i \varphi\,dz = -\int_Q u\,\partial_{x_i}\varphi\,dz$ for all $\varphi \in C^1(\bar Q)$;
- its temporal distributional derivative is a finite signed Radon measure $\nu = du_t$ carried by the open cylinder $Q$, and its interior traces $u(0, \cdot), u(T, \cdot) \in L^1(\mathbb{T}^d)$ satisfy the Gauss–Green formula for all $\varphi \in C^1(\bar Q)$:
  $$\int_Q u\,\varphi_t\,dz = -\int_Q \varphi\,du_t + \int_{\mathbb{T}^d} u(T, x)\varphi(T, x)\,dx - \int_{\mathbb{T}^d} u(0, x)\varphi(0, x)\,dx.$$

## Five definition checks

1. **Body:**
   - `structure IsBVCylinder T u Du ν u0 uEnd : Prop` has seven fields: `function_integrable`, `gradient_integrable`, `weak_gradient`, `timeDeriv_carried`, `initialTrace_integrable`, `terminalTrace_integrable`, and `green`. Every sign, boundary term, and integrability condition matches the BV Gauss–Green characterization on $(0, T) \times \mathbb{T}^d$ verbatim.
   - `def IsInitialTrace T u u0 : Prop := ∃ Du ν uEnd, IsBVCylinder T u Du ν u0 uEnd` extracts the initial trace relation.
2. **Carrier and type:** Both `IsBVCylinder` and `IsInitialTrace` are `Prop` predicates on `{d : ℕ}`, `(T : ℝ)`, and the function/derivative/trace data.
3. **Well-definedness independent of representatives:** All seven fields depend only on `cylMeasure T d`-a.e. equivalence classes of `u` and `Du` and `cubeMeasure d`-a.e. equivalence classes of `u0` and `uEnd`. For $T > 0$, testing `green` against $C^1(\bar Q)$ functions that do not vanish at $t = 0$ or $t = T$ uniquely determines `ν`, `u0`, and `uEnd` (up to null sets) from `u`, and `weak_gradient` uniquely determines `Du` up to a `cylMeasure T d`-null set.
4. **Characterization vs. mere consistency:** Exact characterization of $u \in BV(Q)$ with $Du \in L^1(Q; \mathbb{R}^d)$ and its interior traces $u(0, \cdot), u(T, \cdot)$ for $T > 0$. Every integral is guaranteed to be an honest integral of an integrable function (bounded $C^1$ periodic test functions against $L^1$ functions and a finite signed measure).
5. **Arbitrary choice and junk values:** No `Classical.choose` and no junk values. As Statement and Fidelity note, the definition does not itself require $T > 0$ (at $T = 0$ the cylinder is empty and any constant $u_0 = u_{\text{End}}$ satisfies the fields), while every theorem supplies $0 < T$ via `ProblemSetting`.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` in `IsBVCylinder` and `IsInitialTrace` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` in `IsBVCylinder` and `IsInitialTrace` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(u : STField d)` in `IsBVCylinder` and `IsInitialTrace` | source | Candidate function $u \in BV(Q)$. |
| `(Du : STGradient d)` in `IsBVCylinder` | typing | Explicit weak spatial gradient witness $Du \in L^1(Q; \mathbb{R}^d)$. |
| `(ν : SignedMeasure (SpaceTime d))` in `IsBVCylinder` | typing | Explicit finite signed measure witness for $du_t$. |
| `(u0 uEnd : Field d)` in `IsBVCylinder` (and `u0` in `IsInitialTrace`) | typing | Explicit interior trace witnesses $u(0, \cdot)$ and $u(T, \cdot)$. |
| `function_integrable : Integrable u (cylMeasure T d)` | source | $u \in L^1(Q)$ (part of $BV(Q)$). |
| `gradient_integrable : ∀ i, Integrable (fun z => Du z i) (cylMeasure T d)` | source | Standing condition $Du \in L^1(Q; \mathbb{R}^d)$ (line 513). |
| `weak_gradient : ∀ φ i, (∫ z, Du z i * φ z ∂cylMeasure T d) = -(∫ z, u z * φ.spaceGradient z i ∂cylMeasure T d)` | source | $Du$ is the spatial distributional derivative of $u$ on $Q$. |
| `timeDeriv_carried : ∀ A, MeasurableSet A → Disjoint A (cylinder T d) → ν A = 0` | source | Distributional time derivative $du_t$ is a finite Radon measure on the open cylinder $Q$. |
| `initialTrace_integrable : Integrable u0 (cubeMeasure d)` | source | Interior trace $u(0, \cdot) \in L^1(\mathbb{T}^d)$. |
| `terminalTrace_integrable : Integrable uEnd (cubeMeasure d)` | source | Interior trace $u(T, \cdot) \in L^1(\mathbb{T}^d)$. |
| `green : ∀ φ, (∫ z, u z * φ.timeDeriv z ∂cylMeasure T d) = -(integralSigned ν φ.toFun) + (∫ x, uEnd x * φ (T, x) ∂cubeMeasure d) - ∫ x, u0 x * φ (0, x) ∂cubeMeasure d` | source | Gauss–Green formula characterizing $du_t$ and the interior traces $u(0, \cdot), u(T, \cdot)$ on $Q$. |

## Note vs. Lean check

The note accurately describes `IsBVCylinder`, `IsBVCylinder.mk`, and `IsInitialTrace`, all seven fields, uniqueness of the four witnesses for $T > 0$, and the $T = 0$ degeneracy. No discrepancies found.
