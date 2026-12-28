Verdict: PASS

# Fidelity Audit: `Extragradient-Regret-Bound`

- **Note:** `vault/AnalysisBase/Monotone/Extragradient-Regret-Bound.md`
- **Lean declaration:** `AnalysisBase.Monotone.Extragradient.ergodic_sum_le`
- **Challenge:** `Challenges/AnalysisBase/Monotone/Extragradient.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $K$ be a real inner product space, $v : K \to K$ with $\|v(x) - v(y)\| \le L \|x - y\|$ for all $x, y \in K$, and $\gamma > 0$ with $\gamma L \le 1$.
- Let $\alpha : \mathbb{N} \to K$ satisfy $\alpha_{i+1} = \alpha_i - \gamma v(\alpha_{i+1/2})$ where $\alpha_{i+1/2} = \alpha_i - \gamma v(\alpha_i)$.
- **Claim:** For every $x \in K$ and $n \in \mathbb{N}$,
  $$\sum_{i < n} \langle v(\alpha_{i+1/2}), \alpha_{i+1/2} - x \rangle \le \frac{\|x - \alpha_0\|^2}{2 \gamma}.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{K : Type*}` | typing | Universe-polymorphic carrier type. |
| `[NormedAddCommGroup K]`, `[InnerProductSpace ℝ K]` | source | Real inner product space $K$. |
| `{v : K → K}` | source | Operator $v$. |
| `{L γ : ℝ}` | source | Lipschitz constant $L$ and step size $\gamma$. |
| `(hγ : 0 < γ)` | source | Positivity $\gamma > 0$ (also avoids division by zero). |
| `(hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)` | source | $L$-Lipschitzness of $v$. |
| `(hstep : γ * L ≤ 1)` | source | Step-size condition $\gamma L \le 1$. |
| `{α : ℕ → K}` | source | Iterate sequence. |
| `(hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i)))` | source | Extragradient recursion. |
| `(x : K)` | source | Comparison point $x \in K$. |
| `(n : ℕ)` | source | Horizon index $n \in \mathbb{N}$. |

## Proof sketch (project lemma, `plan.md` §7)

Apply `dual_extrapolation` with constant step size $\gamma_i = \gamma$ and sequences $X_i = \alpha_i$, $\bar{X}_i = \alpha_i - \gamma v(\alpha_i)$, $Y_i = \gamma^{-1} \alpha_i$, $V_i = v(\alpha_i)$, and $\bar{V}_i = v(\bar{X}_i)$. The middle term $(\gamma^{-1} - \gamma^{-1}) \|x\|^2$ vanishes. In the remainder sum, each term is bounded above by $0$:

- If $K$ is nontrivial, `hv_lip` implies $L \ge 0$, so $0 \le \gamma L \le 1$ and $\gamma^2 L^2 \le 1$, hence
  $$\gamma \|\bar{V}_i - V_i\|^2 \le \gamma L^2 \|\bar{X}_i - X_i\|^2 \le \gamma^{-1} \|\bar{X}_i - X_i\|^2.$$
- If $K$ is subsingleton (which is the only case allowing $L < 0$), both $\bar{V}_i - V_i = 0$ and $\bar{X}_i - X_i = 0$, so each remainder term is $0$.

Thus $2 \sum_{i < n} \langle \bar{V}_i, \bar{X}_i - x \rangle \le \|x - \alpha_0\|^2 / \gamma$, and dividing by $2$ finishes the proof.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Edge cases and junk values:** `hγ : 0 < γ` ensures `2 * γ > 0`, so no division by zero occurs. At `n = 0`, `0 ≤ ‖x - α 0‖² / (2 * γ)`. At `L < 0`, `K` is subsingleton and both sides are `0`.
3. **Constants and witnesses:** No existential constants or witnesses; the constant `1 / (2 * γ)` is explicit.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $K = \mathbb{R}$, $v = \mathrm{id}$, $L = \gamma = 1$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
