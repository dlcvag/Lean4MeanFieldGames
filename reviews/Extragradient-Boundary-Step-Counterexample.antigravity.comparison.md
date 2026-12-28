Verdict: PASS

# Fidelity Audit: `Extragradient-Boundary-Step-Counterexample`

- **Note:** `vault/AnalysisBase/Monotone/Extragradient-Boundary-Step-Counterexample.md`
- **Lean declaration:** `AnalysisBase.Monotone.Extragradient.boundary_step_no_last_iterate`
- **Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Consider $v = \mathrm{id} : \mathbb{R} \to \mathbb{R}$ with $L = c = \gamma = 1$.
- **Claim:**
  1. $v$ is $1$-Lipschitz: $\|v(x) - v(y)\| \le 1 \cdot \|x - y\|$ for all $x, y \in \mathbb{R}$;
  2. $v$ is $1$-strongly monotone: $1 \cdot \|x - y\|^2 \le \langle v(x) - v(y), x - y \rangle$ for all $x, y \in \mathbb{R}$;
  3. $v(0) = 0$;
  4. for every $\alpha : \mathbb{N} \to \mathbb{R}$ with $\alpha_0 = 1$ and $\alpha_{i+1} = \alpha_i - 1 \cdot v(\alpha_i - 1 \cdot v(\alpha_i))$ for all $i$, we have $\alpha_n = 1$ and $\alpha_n - 1 \cdot v(\alpha_n) = 0$ for every $n \in \mathbb{N}$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `(none at top level)` | source | Closed statement specializing $K = \mathbb{R}$, $v = \mathrm{id}$, $L = c = \gamma = 1$. |
| `∀ α : ℕ → ℝ` (inside conclusion) | source | Any sequence satisfying the extragradient recursion from $\alpha_0 = 1$. |
| `α 0 = 1` (inside conclusion) | source | Starting iterate. |
| `∀ i, α (i + 1) = α i - (1 : ℝ) • id (α i - (1 : ℝ) • id (α i))` (inside conclusion) | source | Extragradient recursion at boundary step $\gamma = 1 = 1/L$. |

## Proof sketch (project lemma, `plan.md` §7)

For $v = \mathrm{id}$ on $\mathbb{R}$, $\|x - y\| = 1 \cdot \|x - y\|$, $\langle x - y, x - y \rangle = (x - y)^2 = 1 \cdot \|x - y\|^2$, and $\mathrm{id}(0) = 0$. For any $\alpha$ satisfying the recursion, $\alpha_i - \mathrm{id}(\alpha_i) = 0$ for every $i$, so $\alpha_{i+1} = \alpha_i - \mathrm{id}(0) = \alpha_i$. By induction from $\alpha_0 = 1$, $\alpha_n = 1$ and $\alpha_n - \mathrm{id}(\alpha_n) = 0$ for all $n$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean.
2. **Edge cases and junk values:** No divisions, integrals, or derivatives.
3. **Constants and witnesses:** Concrete constants $L = c = \gamma = 1$ and $\alpha_0 = 1$.
4. **Vacuity and fidelity:** Non-vacuous (the constant sequence $\alpha_n = 1$ satisfies the recursion). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
