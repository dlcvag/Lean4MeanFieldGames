# Independent comparison for `GU-MFG-Solution`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.1 (`def.strong.sol`, `main.tex`, lines 243–285), a pair $(m, u) \in L^1(Q; \mathbb{R}_0^+) \times BV(Q)$ is an **MFG-solution** to Problem 1 if:
1. $Du \in L^1(Q; \mathbb{R}^d)$, $m D_p H(t, x, Du, m) \in L^1(Q; \mathbb{R}^d)$, and $m(u_t^{\text{ac}} - D_p H(t, x, Du, m) \cdot Du) \in L^1(Q)$.
2. The Hamilton–Jacobi equation holds as $u_t^{\text{s}} \ge 0$, $-u_t^{\text{ac}} + H(t, x, Du, m) \le 0$ a.e. in $Q$ (the paper's equivalent pair for the distributional inequality $-u_t + H \le 0$), and $-u_t^{\text{ac}} + H(t, x, Du, m) = 0$ a.e. in $\{m > 0\}$.
3. The transport equation holds: for all $\varphi \in C^1(\bar Q)$ with $\varphi(T, \cdot) = 0$, $\int_Q m(-\varphi_t + D_p H(t, x, Du, m) \cdot D\varphi)\,dx\,dt = \int_{\mathbb{T}^d} m_0(x)\varphi(0, x)\,dx$.
4. The terminal trace inequality $u(T, x) \le u_T(x)$ holds a.e.
5. The energy inequality holds: $\int_Q m(u_t^{\text{ac}} + D_p H(t, x, Du, m) \cdot (Du_T - Du))\,dx\,dt \ge \int_{\mathbb{T}^d} m_0(x)(u_T(x) - u(0, x))\,dx$.

## Five definition checks

1. **Body:** `structure IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd : Prop` has 11 fields (`density_integrable`, `density_nonneg`, `value_bv`, `flux_integrable`, `energy_integrable`, `hj_singular_nonneg`, `hj_le`, `hj_eq`, `transport`, `terminal_le`, `energy_ineq`), matching items 1–5 of Definition 1.1 verbatim. Every sign, pairing, and boundary term matches the paper.
2. **Carrier and type:** A `Prop`-valued structure taking `{d : ℕ}`, `(T : ℝ)`, problem data `H DpH m₀ uT`, solution pair `m u`, and BV derivative/trace witnesses `Du ν u0 uEnd`.
3. **Well-definedness independent of representatives:** All 11 fields depend only on `cylMeasure T d`-a.e. equivalence classes of `m, u, Du` and `cubeMeasure d`-a.e. equivalence classes of `u0, uEnd`. Under $T > 0$, `value_bv` uniquely determines `Du, ν, u0, uEnd` up to null sets.
4. **Characterization vs. mere consistency:** Exact characterization of Definition 1.1 under the recorded owner decision of 26 November 2026 (`docs/audits/2026-11-26-gu-definition-objections.md`, Rulings) keeping the Lebesgue-decomposition pair (`hj_singular_nonneg` and `hj_le`) without adding an extra $H(\cdot, Du, m) \in L^1_{\text{loc}}(Q)$ field and documenting the implicit local integrability in Fidelity. Under `ProblemSetting`, all integrals in `transport` and `energy_ineq` are honest integrals of integrable functions (bounded $C^1$ periodic tests / $m_0$ / $u_T$ / $\nabla u_T$ against $L^1$ data).
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. `classicalGradient uT` is applied only to $u_T \in C^1(\mathbb{T}^d)$ (via `ProblemSetting`), so `fderiv` never hits its junk `0` branch; `m ≥ 0` a.e. keeps `H` and `DpH` inside $m \ge 0$ a.e.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `(m₀ uT : Field d)` | source | Initial density $m_0$ and terminal cost $u_T$. |
| `(m u : STField d)` | source | Candidate MFG-solution density $m$ and value function $u$. |
| `(Du : STGradient d)` | typing | Explicit weak spatial gradient witness $Du \in L^1(Q; \mathbb{R}^d)$ for `IsBVCylinder`. |
| `(ν : SignedMeasure (SpaceTime d))` | typing | Explicit distributional time-derivative measure $du_t$ for `IsBVCylinder`. |
| `(u0 uEnd : Field d)` | typing | Explicit interior trace witnesses $u(0, \cdot)$ and $u(T, \cdot)$ for `IsBVCylinder`. |
| `density_integrable : Integrable m (cylMeasure T d)` | source | $m \in L^1(Q)$ (line 244). |
| `density_nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z` | source | $m \ge 0$ a.e. on $Q$ (line 244). |
| `value_bv : IsBVCylinder T u Du ν u0 uEnd` | source | $u \in BV(Q)$ with $Du \in L^1(Q; \mathbb{R}^d)$ and traces $u(0, \cdot), u(T, \cdot)$ (lines 244, 249). |
| `flux_integrable : ∀ i, Integrable (fun z => m z * DpH z (Du z) (m z) i) (cylMeasure T d)` | source | $m D_p H(\cdot, Du, m) \in L^1(Q; \mathbb{R}^d)$ (line 249). |
| `energy_integrable : Integrable (fun z => m z * (timeDerivAC ν z - DpH z (Du z) (m z) ⬝ Du z)) (cylMeasure T d)` | source | $m(u_t^{\text{ac}} - D_p H(\cdot, Du, m) \cdot Du) \in L^1(Q)$ (line 250). |
| `hj_singular_nonneg : SingularPartNonneg ν` | ruled | $u_t^{\text{s}} \ge 0$ (line 263); keeping the Lebesgue-decomposition pair without adding $H(\cdot, Du, m) \in L^1_{\text{loc}}(Q)$ was decided 26 November 2026 (`docs/audits/2026-11-26-gu-definition-objections.md`). |
| `hj_le : ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0` | ruled | $-u_t^{\text{ac}} + H(\cdot, Du, m) \le 0$ a.e. (line 263); decided 26 November 2026 (`docs/audits/2026-11-26-gu-definition-objections.md`). |
| `hj_eq : ∀ᵐ z ∂cylMeasure T d, 0 < m z → -(timeDerivAC ν z) + H z (Du z) (m z) = 0` | source | $-u_t^{\text{ac}} + H(\cdot, Du, m) = 0$ a.e. on $\{m > 0\}$ (line 258). |
| `transport : ∀ φ, (∀ x, φ (T, x) = 0) → (∫ z, m z * (-(φ.timeDeriv z) + DpH z (Du z) (m z) ⬝ φ.spaceGradient z) ∂cylMeasure T d) = ∫ x, m₀ x * φ (0, x) ∂cubeMeasure d` | source | Distributional transport equation `def:transport-strong` (lines 269–271). |
| `terminal_le : ∀ᵐ x ∂cubeMeasure d, uEnd x ≤ uT x` | source | Terminal trace inequality $u(T, x) \le u_T(x)$ (line 273). |
| `energy_ineq : (∫ x, m₀ x * (uT x - u0 x) ∂cubeMeasure d) ≤ ∫ z, m z * (timeDerivAC ν z + DpH z (Du z) (m z) ⬝ (classicalGradient uT z.2 - Du z)) ∂cylMeasure T d` | source | Energy inequality `def:singular-and-terminal` (lines 275–281). |

## Note vs. Lean check

The note accurately describes `IsMFGSolution` and `IsMFGSolution.mk`, all 11 fields, the integrability of every integral, and the recorded 26 November 2026 ruling on the distributional inequality. No discrepancies found.
