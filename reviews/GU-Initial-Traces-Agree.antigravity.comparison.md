# Independent comparison for `GU-Initial-Traces-Agree`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Theorem~\ref{maximal-u-exists}(I) (`main.tex`, line 412) and Corollary~\ref{strong.exists} (line 438), for $T > 0$ and two value functions $u, w \in \mathcal{S}(m) \subset BV(Q)$, the condition "$u(0, \cdot) = w(0, \cdot)$ a.e. in $\{m_0 > 0\}$" means that their initial BV traces $u_0 = u(0, \cdot)$ and $w_0 = w(0, \cdot)$ agree almost everywhere on $\{x \in \mathbb{T}^d : m_0(x) > 0\}$.

## Five definition checks

1. **Body:** `def InitialTracesAgree (T : ℝ) (m₀ : Field d) (u w : STField d) : Prop := ∀ u0 w0 : Field d, IsInitialTrace T u u0 → IsInitialTrace T w w0 → ∀ᵐ x ∂cubeMeasure d, 0 < m₀ x → u0 x = w0 x`. Exact match with "$u(0, \cdot) = w(0, \cdot)$ a.e. in $\{m_0 > 0\}$" whenever $T > 0$ and `u`, `w` have BV initial traces.
2. **Carrier and type:** A `Prop` predicate parameterized by `{d : ℕ}`, `(T : ℝ)`, `(m₀ : Field d)`, and `(u w : STField d)`.
3. **Well-definedness independent of representatives:** For $T > 0$, `IsInitialTrace` (defined via `IsBVCylinder`) determines `u0` uniquely up to `cubeMeasure d`-null sets and depends only on the `cylMeasure T d`-a.e. class of `u`. Hence `InitialTracesAgree` is invariant under changing `u`, `w` on `cylMeasure T d`-null sets and `m₀` on `cubeMeasure d`-null sets.
4. **Characterization vs. mere consistency:** Exact characterization of equality of initial traces on $\{m_0 > 0\}$ for BV functions when $T > 0$ (and every theorem using `InitialTracesAgree` supplies $T > 0$ via `ProblemSetting` and `u, w ∈ S(m)` / `U(m)` guaranteeing trace existence).
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. If `u` or `w` has no initial trace, the universal quantifier holds vacuously; and at $T = 0$, every constant is an initial trace of $u = 0$ so even $u = w = 0$ fails when $\{m_0 > 0\}$ has positive measure. Both edge cases are explicitly documented in the note's Statement and Fidelity sections.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$ ($T > 0$ in all theorem uses). |
| `(m₀ : Field d)` | source | Initial density $m_0$ defining $\{m_0 > 0\}$. |
| `(u w : STField d)` | source | Two value functions whose initial traces at $t = 0$ are compared. |

## Note vs. Lean check

The updated note accurately describes `TimeDependentMFGChallenge.InitialTracesAgree`, including the universal quantification over trace witnesses, uniqueness up to null sets for $T > 0$, and the $T = 0$ and missing-trace edge cases. No discrepancies found.
