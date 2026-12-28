Verdict: PASS

# Fidelity Audit: `Torus-Ladyzhenskaya-Inequality`

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Ladyzhenskaya-Inequality.md`
- **Lean declarations:** `AnalysisBase.Sobolev.integral_abs_pow_six_le`, `AnalysisBase.Sobolev.integral_abs_pow_four_le_euclideanCell`
- **Challenge:** `Challenges/AnalysisBase/Sobolev/TorusLadyzhenskaya.lean`
- **Spec:** `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

1. **One dimension:** For $g : \mathbb{R} \to \mathbb{R}$ of class $C^1$,
   $$\int_0^1 \lvert g \rvert^6 \le 2 \Bigl(\int_0^1 g^2\Bigr)^2 \Bigl(\int_0^1 g^2 + 4 \int_0^1 \lvert g' \rvert^2\Bigr).$$
2. **Two dimensions:** For $v : \mathbb{R}^2 \to \mathbb{R}$ of class $C^1$ and $Q = (0, 1]^2$ (`euclideanCell 2`),
   $$\int_Q \lvert v \rvert^4 \le 4 \Bigl(\int_Q v^2 \cdot \int_Q \bigl((\partial_0 v)^2 + (\partial_1 v)^2\bigr) + \Bigl(\int_Q v^2\Bigr)^2\Bigr).$$

Neither statement requires periodicity.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{g : ℝ → ℝ}` (1D) | source | Real function on $\mathbb{R}$. |
| `(hg : ContDiff ℝ 1 g)` (1D) | source | $C^1$ regularity on $\mathbb{R}$ (makes `deriv g` and all integrals genuine). |
| `{v : EuclideanSpace ℝ (Fin 2) → ℝ}` (2D) | source | Real function on $\mathbb{R}^2$. |
| `(hv : ContDiff ℝ 1 v)` (2D) | source | $C^1$ regularity on $\mathbb{R}^2$ (makes `partialDeriv 0 v`, `partialDeriv 1 v`, and all integrals genuine). |

## Proof sketch (project lemma, `plan.md` §7)

For any $h \in C^1(\mathbb{R})$ and $a, b \in [0, 1]$, the fundamental theorem of calculus applied to $h^2$ gives
$$h(a)^2 = h(b)^2 + \int_b^a 2 h(t) h'(t)\,dt \le h(b)^2 + 2 \int_0^1 \lvert h(t) \rvert \lvert h'(t) \rvert\,dt.$$
Integrating over $b \in [0, 1]$ yields the 1D pointwise bound
$$h(a)^2 \le \int_0^1 h^2 + 2 \int_0^1 \lvert h \rvert \lvert h' \rvert, \qquad a \in [0, 1].$$

1. **1D $L^6$ bound:** Apply this to $g$, square via $(A + B)^2 \le 2(A^2 + B^2)$, and use Cauchy–Schwarz $(\int_0^1 \lvert g \rvert \lvert g' \rvert)^2 \le (\int_0^1 g^2)(\int_0^1 \lvert g' \rvert^2)$ to get
   $$g(a)^4 \le 2 \Bigl(\int_0^1 g^2\Bigr)^2 + 8 \Bigl(\int_0^1 g^2\Bigr)\Bigl(\int_0^1 \lvert g' \rvert^2\Bigr) = 2 \Bigl(\int_0^1 g^2\Bigr)\Bigl(\int_0^1 g^2 + 4 \int_0^1 \lvert g' \rvert^2\Bigr)$$
   for all $a \in [0, 1]$. Multiplying by $g(a)^2$ and integrating over $[0, 1]$ yields the stated inequality.
2. **2D Ladyzhenskaya bound:** For $(x_0, x_1) \in Q = (0, 1]^2$, apply the 1D pointwise bound in each variable: $v(x_0, x_1)^2 \le A(x_1)$ where $A(x_1) = \int_0^1 v(s, x_1)^2\,ds + 2\int_0^1 \lvert v(s, x_1) \rvert \lvert \partial_0 v(s, x_1) \rvert\,ds$, and $v(x_0, x_1)^2 \le B(x_0)$ similarly with $\partial_1 v$. Multiply to get $v(x_0, x_1)^4 \le A(x_1) B(x_0)$ and integrate over $Q$ using Fubini:
   $$\int_Q \lvert v \rvert^4 \le \Bigl(\int_0^1 A\Bigr)\Bigl(\int_0^1 B\Bigr) = (N + 2 K_0)(N + 2 K_1),$$
   where $N = \int_Q v^2$ and $K_i = \int_Q \lvert v \rvert \lvert \partial_i v \rvert$. By AM–GM and Cauchy–Schwarz ($K_i^2 \le N \int_Q (\partial_i v)^2$),
   $$(N + 2 K_0)(N + 2 K_1) = N^2 + 2N(K_0 + K_1) + 4 K_0 K_1 \le N^2 + (2N^2 + 2(K_0^2 + K_1^2)) + 2(K_0^2 + K_1^2) \le 4 N^2 + 4(K_0^2 + K_1^2)$$
   $$\le 4\Bigl(N \int_Q \bigl((\partial_0 v)^2 + (\partial_1 v)^2\bigr) + N^2\Bigr).$$

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. `euclideanCell 2` is `{x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Ioc (0 : ℝ) 1}` and `partialDeriv i v x` is `fderiv ℝ v x (EuclideanSpace.single i 1)`.
2. **Edge cases and junk values:** `ContDiff ℝ 1` ensures `deriv g`, `fderiv ℝ v`, and all integrands are continuous on the bounded sets `[0, 1]` and `[0, 1]²`, so every Bochner integral and derivative is genuine (never a junk value).
3. **Constants and witnesses:** Explicit numerical constants `2, 4` (1D) and `4` (2D).
4. **Vacuity and fidelity:** Non-vacuous (e.g., constant functions `1`). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
