Verdict: PASS

# Fidelity Audit: `Extragradient-Ergodic-Rate`

- **Note:** `vault/AnalysisBase/Monotone/Extragradient-Ergodic-Rate.md`
- **Lean declaration:** `AnalysisBase.Monotone.Extragradient.ergodic_rate`
- **Challenge:** `Challenges/AnalysisBase/Monotone/Extragradient.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $K, E$ be real inner product spaces, $v : K \to K$ with $\|v(x) - v(y)\| \le L \|x - y\|$, $\Phi : K \to E$, $c > 0$, and $\gamma > 0$ with $\gamma L \le 1$.
- Assume $c \|\Phi x - \Phi y\|^2 \le \langle v(x) - v(y), x - y \rangle$ for all $x, y \in K$, and let $\alpha^* \in K$ solve the variational inequality $0 \le \langle v(\alpha^*), x - \alpha^* \rangle$ for all $x \in K$.
- Let $\alpha : \mathbb{N} \to K$ satisfy $\alpha_{i+1} = \alpha_i - \gamma v(\alpha_{i+1/2})$ where $\alpha_{i+1/2} = \alpha_i - \gamma v(\alpha_i)$.
- **Claim:**
  1. For every $n > 0$, $\bigl\|\frac{1}{n} \sum_{i < n} \Phi(\alpha_{i+1/2}) - \Phi(\alpha^*)\bigr\|^2 \le \frac{\|\alpha^* - \alpha_0\|^2}{2 \gamma c n}$;
  2. $\sum_i \|\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*)\|^2$ is summable.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{K : Type*}`, `{E : Type*}` | typing | Universe-polymorphic carrier types. |
| `[NormedAddCommGroup K]`, `[InnerProductSpace ℝ K]` | source | Real inner product space $K$. |
| `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]` | source | Real inner product space $E$. |
| `{v : K → K}` | source | Operator $v$. |
| `{Φ : K → E}` | source | Observable map $\Phi : K \to E$. |
| `{L c γ : ℝ}` | source | Lipschitz constant $L$, monotonicity constant $c$, step size $\gamma$. |
| `(hc : 0 < c)` | source | Positivity $c > 0$ (also ensures no division by zero). |
| `(hγ : 0 < γ)` | source | Positivity $\gamma > 0$ (also ensures no division by zero). |
| `(hv_lip : ∀ x y : K, ‖v x - v y‖ ≤ L * ‖x - y‖)` | source | $L$-Lipschitzness of $v$. |
| `(hstep : γ * L ≤ 1)` | source | Step-size condition $\gamma L \le 1$. |
| `(hmono : ∀ x y : K, c * ‖Φ x - Φ y‖ ^ 2 ≤ ⟪v x - v y, x - y⟫_ℝ)` | source | Monotonicity along $\Phi$. |
| `{α : ℕ → K}` | source | Iterate sequence. |
| `(hα : ∀ i, α (i + 1) = α i - γ • v (α i - γ • v (α i)))` | source | Extragradient recursion. |
| `{αStar : K}` | source | Variational inequality solution $\alpha^*$. |
| `(hvi : ∀ x : K, 0 ≤ ⟪v αStar, x - αStar⟫_ℝ)` | source | Variational inequality at $\alpha^*$. |

## Proof sketch (project lemma, `plan.md` §7)

Apply `ergodic_sum_le` with $x = \alpha^*$ to get $\sum_{i < n} \langle v(\alpha_{i+1/2}), \alpha_{i+1/2} - \alpha^* \rangle \le \|\alpha^* - \alpha_0\|^2 / (2\gamma)$. For each $i$, adding `hvi (α_{i+1/2})` (nonnegative) to `hmono (α_{i+1/2}) αStar` gives
$$c \|\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*)\|^2 \le \langle v(\alpha_{i+1/2}) - v(\alpha^*), \alpha_{i+1/2} - \alpha^* \rangle \le \langle v(\alpha_{i+1/2}), \alpha_{i+1/2} - \alpha^* \rangle.$$
Summing over $i < n$ and dividing by $c > 0$ yields the uniform partial-sum bound
$$\sum_{i < n} \|\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*)\|^2 \le \frac{\|\alpha^* - \alpha_0\|^2}{2 \gamma c}$$
for every $n \in \mathbb{N}$. Since every term is nonnegative, this implies `Summable`. For $n > 0$, writing $\frac{1}{n} \sum_{i < n} \Phi(\alpha_{i+1/2}) - \Phi(\alpha^*) = \frac{1}{n} \sum_{i < n} (\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*))$, the triangle inequality and Cauchy–Schwarz give
$$\Bigl\|\frac{1}{n} \sum_{i < n} (\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*))\Bigr\|^2 \le \frac{1}{n^2} \cdot n \sum_{i < n} \|\Phi(\alpha_{i+1/2}) - \Phi(\alpha^*)\|^2 \le \frac{\|\alpha^* - \alpha_0\|^2}{2 \gamma c n}.$$

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Edge cases and junk values:** `hc`, `hγ`, and `0 < n` guarantee `2 * γ * c * n > 0` and `(n : ℝ) ≠ 0`, so no division hits zero. If `L < 0`, `K` is trivial (subsingleton) and the conclusion holds trivially.
3. **Constants and witnesses:** No existential constants or witnesses; the constant `1 / (2 * γ * c)` is explicit.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $K = E = \mathbb{R}$, $v = \Phi = \mathrm{id}$, $L = c = \gamma = 1$, $\alpha^* = 0$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
