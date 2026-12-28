Verdict: PASS

# Fidelity Audit: `Extragradient-Linear-Convergence`

- **Note:** `vault/AnalysisBase/Monotone/Extragradient-Linear-Convergence.md`
- **Lean declaration:** `AnalysisBase.Monotone.Extragradient.linear_convergence`
- **Challenge:** `Challenges/AnalysisBase/Monotone/Extragradient.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $K$ be a real inner product space, $v : K \to K$ with $\|v(x) - v(y)\| \le L \|x - y\|$ and $L \ge 0$, $c > 0$ with $c \|x - y\|^2 \le \langle v(x) - v(y), x - y \rangle$ for all $x, y \in K$, and $\alpha^* \in K$ with $v(\alpha^*) = 0$.
- Let $\gamma > 0$ with $\gamma L < 1$.
- **Claim:** Put $\kappa = \min(\gamma c, (1 - \gamma^2 L^2) / 2)$ and $r = \sqrt{1 - \kappa}$. Then:
  1. $r \in (0, 1)$;
  2. for every $\alpha : \mathbb{N} \to K$ with $\alpha_{i+1} = \alpha_i - \gamma v(\alpha_i - \gamma v(\alpha_i))$, we have $\|\alpha_n - \alpha^*\| \le r^n \|\alpha_0 - \alpha^*\|$ for all $n \in \mathbb{N}$, and for every $C > 0$ there exists $n_0 \in \mathbb{N}$ such that $\|\alpha_{n+1/2} - \alpha^*\|^2 \le C / n$ for all $n \ge n_0$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{K : Type*}` | typing | Universe-polymorphic carrier type. |
| `[NormedAddCommGroup K]`, `[InnerProductSpace ℝ K]` | source | Real inner product space $K$. |
| `{v : K → K}` | source | Operator $v$. |
| `{L c γ : ℝ}` | source | Lipschitz constant $L$, strong monotonicity constant $c$, step size $\gamma$. |
| `(hc : 0 < c)` | source | Positivity $c > 0$. |
| `(hL : 0 ≤ L)` | source | Nonnegativity $L \ge 0$. |
| `(hγ : 0 < γ)` | source | Positivity $\gamma > 0$. |
| `(hγL : γ * L < 1)` | source | Strict step-size bound $\gamma L < 1$. |
| `(hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)` | source | $L$-Lipschitzness of $v$. |
| `(hmono : ∀ x y : K, c * ‖x - y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)` | source | $c$-strong monotonicity of $v$. |
| `{αStar : K}` | source | Zero $\alpha^*$ of $v$. |
| `(hzero : v αStar = 0)` | source | $v(\alpha^*) = 0$. |

## Proof sketch (project lemma, `plan.md` §7)

Since $\gamma, c > 0$ and $0 \le \gamma L < 1$, we have $\gamma c > 0$ and $0 < (1 - \gamma^2 L^2)/2 \le 1/2$, so $0 < \kappa \le 1/2$, hence $1/2 \le 1 - \kappa < 1$ and $r = \sqrt{1 - \kappa} \in (0, 1)$.

For any step $n$, put $\bar{\alpha}_n = \alpha_n - \gamma v(\alpha_n)$. Standard expansion of $\|\alpha_{n+1} - \alpha^*\|^2 = \|\alpha_n - \gamma v(\bar{\alpha}_n) - \alpha^*\|^2$ together with the midpoint identity $\alpha_{n+1} - \bar{\alpha}_n = \gamma (v(\alpha_n) - v(\bar{\alpha}_n))$ gives
$$\|\alpha_{n+1} - \alpha^*\|^2 = \|\alpha_n - \alpha^*\|^2 - 2\gamma \langle v(\bar{\alpha}_n), \bar{\alpha}_n - \alpha^* \rangle + \gamma^2 \|v(\bar{\alpha}_n) - v(\alpha_n)\|^2 - \|\bar{\alpha}_n - \alpha_n\|^2.$$
Using Lipschitzness $\gamma^2 \|v(\bar{\alpha}_n) - v(\alpha_n)\|^2 \le \gamma^2 L^2 \|\bar{\alpha}_n - \alpha_n\|^2$ and strong monotonicity (with $v(\alpha^*) = 0$) $2\gamma \langle v(\bar{\alpha}_n), \bar{\alpha}_n - \alpha^* \rangle \ge 2\gamma c \|\bar{\alpha}_n - \alpha^*\|^2$, we get
$$\|\alpha_{n+1} - \alpha^*\|^2 \le \|\alpha_n - \alpha^*\|^2 - 2\gamma c \|\bar{\alpha}_n - \alpha^*\|^2 - (1 - \gamma^2 L^2) \|\bar{\alpha}_n - \alpha_n\|^2.$$
By $\|\alpha_n - \alpha^*\|^2 \le 2 \|\bar{\alpha}_n - \alpha^*\|^2 + 2 \|\bar{\alpha}_n - \alpha_n\|^2$, the negative terms are at most $-\min(\gamma c, (1 - \gamma^2 L^2)/2) \|\alpha_n - \alpha^*\|^2 = -\kappa \|\alpha_n - \alpha^*\|^2$, giving $\|\alpha_{n+1} - \alpha^*\|^2 \le (1 - \kappa) \|\alpha_n - \alpha^*\|^2$. Induction gives $\|\alpha_n - \alpha^*\| \le r^n \|\alpha_0 - \alpha^*\|$. Finally, $\|\bar{\alpha}_n - \alpha^*\| \le (1 + \gamma L) \|\alpha_n - \alpha^*\| \le 2 r^n \|\alpha_0 - \alpha^*\|$, and since $n r^{2n} \to 0$ as $n \to \infty$ (with $r^2 \in (0, 1)$), for any $C > 0$ we can choose $n_0 \ge 1$ such that $4 \|\alpha_0 - \alpha^*\|^2 n r^{2n} \le C$, giving $\|\bar{\alpha}_n - \alpha^*\|^2 \le C / n$ for all $n \ge n_0$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Constants and dependencies:** The contraction factor `√(1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2))` is completely explicit and depends only on `γ, L, c` (not on `v`, `αStar`, or `α 0`).
3. **Edge cases and junk values:** Choosing $n_0 \ge 1$ avoids `n = 0` division in `C / n` (and even at `n = 0`, Lean's `C / 0 = 0` wouldn't hold for nonzero midpoint, so any valid witness automatically has `n₀ ≥ 1` unless `α₀ = α*`). At `L = 0`, `hc` and `hv_lip` force `K` to be subsingleton and the bound holds trivially.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $K = \mathbb{R}$, $v = \mathrm{id}$, $L = c = 1$, $\gamma = 1/2$, $\alpha^* = 0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
