# Independent comparison for `GU-VI-Solution`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.3 (`def.weak.sol`, `main.tex`, lines 328–339) and Remark 1.4 (lines 341–346):
A pair $(m, u) \in L^1(Q; \mathbb{R}_0^+) \times BV(Q)$ is a **VI-solution** to Problem 2 if $Du \in L^1(Q; \mathbb{R}^d)$ and, for every $(\mu, \upsilon) \in C(\bar Q; \mathbb{R}_0^+) \times C^1(\bar Q)$ with $\mu(0, x) = m_0(x)$ and $\upsilon(T, x) = u_T(x)$,
$$0 \le \int_Q \bigl((\mu - m)(\upsilon_t - H(t, x, D\upsilon, \mu)) + \mu D_p H(t, x, D\upsilon, \mu) \cdot (D\upsilon - Du)\bigr)\,dx\,dt + \int_Q \mu\,du_t - \int_Q \mu \upsilon_t\,dx\,dt - \int_{\mathbb{T}^d} m_0(\upsilon(0, x) - u(0, x))\,dx + \int_{\mathbb{T}^d} \mu(T, x)(u_T(x) - u(T, x))\,dx,$$
where the first integral is an extended Lebesgue integral required to be well-defined in $(-\infty, +\infty]$ (i.e., measurable with integrable negative part; if its positive part has infinite integral the inequality holds automatically, and if integrable the finite sum is $\ge 0$) and the remaining four terms are finite.

## Five definition checks

1. **Body:** `structure IsVISolution T H DpH m₀ uT m u Du ν u0 uEnd : Prop` has four fields:
   - `density_integrable : Integrable m (cylMeasure T d)`,
   - `density_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z`,
   - `value_bv : IsBVCylinder T u Du ν u0 uEnd` (which includes $Du \in L^1(Q; \mathbb{R}^d)$ and $u_0, u_{\text{End}} \in L^1(\mathbb{T}^d)$),
   - `variational`: for every `μ, υ` satisfying `IsVITestPair T m₀ uT μ υ`, requires `AEStronglyMeasurable (viIntegrand H DpH m Du μ υ) (cylMeasure T d)`, `Integrable (fun z => max (-(viIntegrand H DpH m Du μ υ z)) 0) (cylMeasure T d)`, and `Integrable (viIntegrand ...) (cylMeasure T d) → 0 ≤ (∫ z, viIntegrand ... z ∂cylMeasure T d) + integralSigned ν μ - (∫ z, μ z * υ.timeDeriv z ∂cylMeasure T d) - (∫ x, m₀ x * (υ (0, x) - u0 x) ∂cubeMeasure d) + ∫ x, μ (T, x) * (uT x - uEnd x) ∂cubeMeasure d`.
   Every sign, term, and extended-integral condition matches `weak-sol` and Remark 1.4 verbatim.
2. **Carrier and type:** A `Prop`-valued structure taking `{d : ℕ}`, `(T : ℝ)`, problem data `H DpH m₀ uT`, solution pair `m u`, and BV derivative/trace witnesses `Du ν u0 uEnd`.
3. **Well-definedness independent of representatives:** `Integrable`, `∀ᵐ`, `AEStronglyMeasurable`, `IsBVCylinder`, and all integrals depend only on `cylMeasure T d`-a.e. equivalence classes of `m, u, Du` and `cubeMeasure d`-a.e. equivalence classes of `u0, uEnd`. Given `u`, `IsBVCylinder` uniquely determines `Du`, `ν`, `u0`, `uEnd` (up to null sets).
4. **Characterization vs. mere consistency:** Exact characterization of Definition 1.3 and Remark 1.4. Guarding the real-valued inequality with `Integrable (viIntegrand ...)` after asserting `AEStronglyMeasurable` and integrability of the negative part faithfully models the $(-\infty, +\infty]$-valued extended integral without falling prey to Lean's `∫ = 0` convention for non-integrable functions.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. The remaining four terms are genuine finite integrals for any BV datum and continuous periodic `m₀, μ, υ`.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `(m₀ uT : Field d)` | source | Initial density $m_0$ and terminal cost $u_T$. |
| `(m u : STField d)` | source | Candidate VI-solution density $m$ and value function $u$. |
| `(Du : STGradient d)` | typing | Explicit weak spatial gradient witness $Du \in L^1(Q; \mathbb{R}^d)$ for `IsBVCylinder`. |
| `(ν : SignedMeasure (SpaceTime d))` | typing | Explicit distributional time-derivative measure $du_t$ for `IsBVCylinder`. |
| `(u0 uEnd : Field d)` | typing | Explicit initial and terminal BV traces $u(0, \cdot)$ and $u(T, \cdot)$ for `IsBVCylinder`. |
| `density_integrable : Integrable m (cylMeasure T d)` | source | $m \in L^1(Q)$ (line 329). |
| `density_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z` | source | $m \ge 0$ a.e. on $Q$ (line 329). |
| `value_bv : IsBVCylinder T u Du ν u0 uEnd` | source | $u \in BV(Q)$ with $Du \in L^1(Q; \mathbb{R}^d)$ and traces $u(0, \cdot), u(T, \cdot)$ (line 329). |
| `variational : ∀ μ υ, IsVITestPair T m₀ uT μ υ → AEStronglyMeasurable ... ∧ Integrable (max (-viIntegrand) 0) ∧ (Integrable viIntegrand → 0 ≤ ...)` | source | Variational inequality `weak-sol` (lines 330–338) with extended-integral convention of Remark 1.4 (lines 341–346). |

## Note vs. Lean check

The note accurately describes `IsVISolution` and `IsVISolution.mk`, all four fields, the extended-integral encoding, and the finiteness of the remaining four terms. No discrepancies found.
