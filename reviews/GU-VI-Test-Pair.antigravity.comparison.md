# Independent comparison for `GU-VI-Test-Pair`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.3 (`def.weak.sol`, `main.tex`, lines 333 and 338):
- An admissible test pair is $(\mu, \upsilon) \in C(\bar Q; \mathbb{R}_0^+) \times C^1(\bar Q)$ satisfying $\mu(0, x) = m_0(x)$ and $\upsilon(T, x) = u_T(x)$ for all $x \in \mathbb{T}^d$.
- The integrand of the first space-time integral in `weak-sol` is
  $$F(t, x) = (\mu - m)(\upsilon_t - H(t, x, D\upsilon, \mu)) + \mu D_p H(t, x, D\upsilon, \mu) \cdot (D\upsilon - Du).$$

## Five definition checks

1. **Body:**
   - `structure IsVITestPair (T : ℝ) (m₀ uT : Field d) (μ : STField d) (υ : TestFunction d) : Prop` has five fields: `density_continuous : Continuous μ`, `density_periodic : IsPeriodicInSpace μ`, `density_nonneg : ∀ t x, 0 ≤ t → t ≤ T → 0 ≤ μ (t, x)`, `density_initial : ∀ x, μ (0, x) = m₀ x`, and `value_terminal : ∀ x, υ (T, x) = uT x`.
   - `def viIntegrand H DpH m Du μ υ : STField d := fun z => (μ z - m z) * (υ.timeDeriv z - H z (υ.spaceGradient z) (μ z)) + μ z * (DpH z (υ.spaceGradient z) (μ z) ⬝ (υ.spaceGradient z - Du z))`.
   Every condition, sign, and term matches Definition 1.3 verbatim.
2. **Carrier and type:** `IsVITestPair` is a `Prop`-valued structure; `viIntegrand` returns `STField d`.
3. **Well-definedness independent of representatives:** `μ` and `υ` are continuous spatially periodic functions on $\mathbb{R} \times \mathbb{R}^d$, whose restrictions to $[0, T] \times \mathbb{R}^d$ are in exact correspondence with $C(\bar Q; \mathbb{R}_0^+) \times C^1(\bar Q)$ (every continuous function on $[0, T] \times \mathbb{T}^d$ extends continuously to $\mathbb{R} \times \mathbb{T}^d$ by clamping $t$ to $[0, T]$). Inside `IsVISolution`, `viIntegrand` is integrated against `cylMeasure T d`, so its values depend only on `cylMeasure T d`-a.e. classes of `m, Du, H, DpH`.
4. **Characterization vs. mere consistency:** Exact characterization of the test pairs and first integrand of Definition 1.3.
5. **Arbitrary choice and junk values:** No `Classical.choose` and no junk values. For `z ∈ cylinder T d`, `0 < z.1 < T`, so `density_nonneg` ensures `0 ≤ μ z` whenever `H` and `DpH` are evaluated at `μ z` inside `IsVISolution`.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` in `IsVITestPair` and `viIntegrand` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` in `IsVITestPair` | source | Terminal time $T$ of $\bar Q = [0, T] \times \mathbb{T}^d$. |
| `(m₀ uT : Field d)` in `IsVITestPair` | source | Initial density $m_0$ and terminal cost $u_T$ prescribing boundary conditions. |
| `(μ : STField d)` in `IsVITestPair` and `viIntegrand` | source | Test density $\mu \in C(\bar Q; \mathbb{R}_0^+)$. |
| `(υ : TestFunction d)` in `IsVITestPair` and `viIntegrand` | source | Test value function $\upsilon \in C^1(\bar Q)$. |
| `density_continuous : Continuous μ` | source | Continuity of $\mu \in C(\bar Q)$ (line 338). |
| `density_periodic : IsPeriodicInSpace μ` | source | Spatial periodicity of $\mu$ on $\bar Q = [0, T] \times \mathbb{T}^d$. |
| `density_nonneg : ∀ t x, 0 ≤ t → t ≤ T → 0 ≤ μ (t, x)` | source | Nonnegativity $\mu \ge 0$ on $\bar Q$ (line 338). |
| `density_initial : ∀ x, μ (0, x) = m₀ x` | source | Initial condition $\mu(0, x) = m_0(x)$ (line 338). |
| `value_terminal : ∀ x, υ (T, x) = uT x` | source | Terminal condition $\upsilon(T, x) = u_T(x)$ (line 338). |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` in `viIntegrand` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` in `viIntegrand` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `(m : STField d)` in `viIntegrand` | source | Candidate density $m$. |
| `(Du : STGradient d)` in `viIntegrand` | source | Weak spatial gradient $Du$ of $u$. |

## Note vs. Lean check

The note accurately describes `IsVITestPair`, `IsVITestPair.mk`, and `viIntegrand`, including global continuity with nonnegativity on $[0, T]$, exact boundary conditions, and the exact integrand formula. No discrepancies found.
