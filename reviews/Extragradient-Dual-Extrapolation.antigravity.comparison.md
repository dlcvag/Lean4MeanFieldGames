Verdict: PASS

# Fidelity Audit: `Extragradient-Dual-Extrapolation`

- **Note:** `vault/AnalysisBase/Monotone/Extragradient-Dual-Extrapolation.md`
- **Lean declaration:** `AnalysisBase.Monotone.Extragradient.dual_extrapolation`
- **Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $K$ be a real inner product space, $X, \bar{X}, Y, V, \bar{V} : \mathbb{N} \to K$, and $\gamma : \mathbb{N} \to \mathbb{R}$ with $\gamma_i > 0$ and $\gamma_{i+1} \le \gamma_i$ for all $i$.
- Suppose $Y_0 = \gamma_0^{-1} X_0$, $\bar{X}_i = X_i - \gamma_i V_i$, $Y_{i+1} = Y_i - \bar{V}_i$, and $X_{i+1} = \gamma_{i+1} Y_{i+1}$ for all $i$.
- **Claim:** For every $x \in K$ and $n \in \mathbb{N}$,
  $$2 \sum_{i < n} \langle \bar{V}_i, \bar{X}_i - x \rangle \le \frac{\|x - X_0\|^2}{\gamma_0} + \Bigl(\frac{1}{\gamma_n} - \frac{1}{\gamma_0}\Bigr)\|x\|^2 + \sum_{i < n} \Bigl(\gamma_i \|\bar{V}_i - V_i\|^2 - \frac{1}{\gamma_i}\|\bar{X}_i - X_i\|^2\Bigr).$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{K : Type*}` | typing | Universe-polymorphic carrier type of the inner product space. |
| `[NormedAddCommGroup K]` | source | Normed additive group structure on $K$. |
| `[InnerProductSpace ℝ K]` | source | Real inner product space structure on $K$. |
| `(X Xmid Y V Vmid : ℕ → K)` | source | Sequences $X, \bar{X}, Y, V, \bar{V}$ indexed by $\mathbb{N}$. |
| `(γ : ℕ → ℝ)` | source | Step-size sequence $\gamma$. |
| `(hγ_pos : ∀ i, 0 < γ i)` | source | Positivity $\gamma_i > 0$ (also ensures no division by zero). |
| `(hγ_antitone : ∀ i, γ (i + 1) ≤ γ i)` | source | Nonincreasing step sizes $\gamma_{i+1} \le \gamma_i$. |
| `(hY₀ : Y 0 = (γ 0)⁻¹ • X 0)` | source | Initial relation $Y_0 = \gamma_0^{-1} X_0$. |
| `(hXmid : ∀ i, Xmid i = X i - γ i • V i)` | source | Midpoint relation $\bar{X}_i = X_i - \gamma_i V_i$. |
| `(hY_succ : ∀ i, Y (i + 1) = Y i - Vmid i)` | source | Dual update $Y_{i+1} = Y_i - \bar{V}_i$. |
| `(hX_succ : ∀ i, X (i + 1) = γ (i + 1) • Y (i + 1))` | source | Primal update $X_{i+1} = \gamma_{i+1} Y_{i+1}$. |
| `(x : K)` | source | Comparison point $x \in K$. |
| `(n : ℕ)` | source | Horizon index $n \in \mathbb{N}$. |

## Proof sketch (project lemma, `plan.md` §7)

From $hY_0$ and $hX_{\mathrm{succ}}$, we have $X_i = \gamma_i Y_i$ for all $i$. Using $Y_{i+1} = Y_i - \bar{V}_i$, expand
$$\gamma_{i+1}^{-1} \|x - X_{i+1}\|^2 = \gamma_{i+1}^{-1} \|x\|^2 - 2 \langle x, Y_{i+1} \rangle + \gamma_{i+1} \|Y_{i+1}\|^2.$$
Since $\gamma_{i+1} \le \gamma_i$ and $\|Y_{i+1}\|^2 \ge 0$, we bound $\gamma_{i+1} \|Y_{i+1}\|^2 \le \gamma_i \|Y_{i+1}\|^2 = \gamma_i \|Y_i - \bar{V}_i\|^2$. Expanding $\|Y_i - \bar{V}_i\|^2 = \|Y_i\|^2 - 2\langle \bar{V}_i, Y_i \rangle + \|\bar{V}_i\|^2$ and noting $-2\langle x, Y_{i+1} \rangle = -2\langle x, Y_i \rangle + 2\langle \bar{V}_i, x \rangle$ gives
$$\gamma_{i+1}^{-1} \|x - X_{i+1}\|^2 - \gamma_i^{-1} \|x - X_i\|^2 \le (\gamma_{i+1}^{-1} - \gamma_i^{-1})\|x\|^2 - 2\langle \bar{V}_i, X_i - x \rangle + \gamma_i \|\bar{V}_i\|^2.$$
Rewrite $2\langle \bar{V}_i, \bar{X}_i - x \rangle = 2\langle \bar{V}_i, X_i - x \rangle + 2\langle \bar{V}_i, \bar{X}_i - X_i \rangle$, and observe that since $\bar{X}_i - X_i = -\gamma_i V_i$,
$$\gamma_i \|\bar{V}_i\|^2 + 2\langle \bar{V}_i, \bar{X}_i - X_i \rangle = \gamma_i \|\bar{V}_i\|^2 - 2\gamma_i \langle \bar{V}_i, V_i \rangle + \gamma_i \|V_i\|^2 - \gamma_i \|V_i\|^2 = \gamma_i \|\bar{V}_i - V_i\|^2 - \gamma_i^{-1} \|\bar{X}_i - X_i\|^2.$$
Combining gives the one-step inequality. Summing over $i = 0, \dots, n - 1$ telescopes both $\gamma_i^{-1} \|x - X_i\|^2$ and $\gamma_i^{-1} \|x\|^2$, and dropping the nonpositive term $-\gamma_n^{-1} \|x - X_n\|^2 \le 0$ yields the claimed inequality.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Edge cases and junk values:** `hγ_pos` ensures `γ i > 0` for every `i`, so `γ 0`, `γ n`, and `γ i` are never `0` in any division or inverse. At `n = 0`, both sums are `0`, `(γ 0)⁻¹ - (γ 0)⁻¹ = 0`, and `0 ≤ ‖x - X 0‖² / γ 0` holds.
3. **Constants and witnesses:** No existential constants or witnesses.
4. **Vacuity and fidelity:** Non-vacuous (e.g., all sequences $0$ and $\gamma_i = 1$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
