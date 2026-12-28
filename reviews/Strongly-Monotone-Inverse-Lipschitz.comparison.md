# Audit comparison: `Strongly-Monotone-Inverse-Lipschitz`

Verdict: PASS

## Source reconstruction

- **Source:** Nonlinear quantitative adaptation of H. Brezis (2011), §5.3, Theorem 5.6 and Remark 8(a,b) (pp. 138–140) and Problem 31 (p. 484), with related PDE monotonicity in Evans (2010), §9.1 (pp. 532–533).
- **Premises:**
  - A real Hilbert space $H$.
  - Constants $c > 0$ and $L \ge 0$, and an operator $A : H \to H$ that is $c$-strongly monotone ($\langle A u - A v, u - v \rangle \ge c \|u - v\|^2$) and $L$-Lipschitz ($\|A u - A v\| \le L \|u - v\|$).
- **Conclusion:** $A$ is bijective and has a two-sided inverse $B : H \to H$ that is $c^{-1}$-Lipschitz.

## Binder table

Target declaration: `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz` in `Challenges.AnalysisBase.Monotone.BrowderMinty`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{H : Type u_1}`, `[NormedAddCommGroup H]`, `[InnerProductSpace ℝ H]`, `[CompleteSpace H]` | source | Real Hilbert space $H$ in Brezis §5.3 Theorem 5.6. |
| `{A : H → H}` | ruled | Generalizes Brezis Theorem 5.6's bounded linear operator (representing a coercive bilinear form) to a possibly nonlinear operator $A : H \to H$, as permitted by plan.md section 14; see proof sketch below. |
| `{c : ℝ≥0}`, `(hc : 0 < c)` | source | Positive strong-monotonicity constant $c > 0$ (ensures $c^{-1}$ is a genuine reciprocal). |
| `{L : ℝ≥0}` | source | Nonnegative Lipschitz constant $L \ge 0$. |
| `(hstrong : ∀ u v : H, (c : ℝ) * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))` | source | $c$-strong monotonicity of $A$. |
| `(hlip : LipschitzWith L A)` | source | Global $L$-Lipschitz continuity of $A$. |

## Generalization proof sketch

By Cauchy–Schwarz and `hstrong`, $c\|u - v\| \le \|Au - Av\|$ for all $u, v \in H$, yielding injectivity of $A$ and the $c^{-1}$-Lipschitz estimate on any inverse. For surjectivity, fix $f \in H$ and set $\rho = c / (L^2 + c^2) > 0$ and $T(u) = u - \rho(Au - f)$. Expanding $\|T(u) - T(v)\|^2 = \|u - v\|^2 - 2\rho\langle Au - Av, u - v\rangle + \rho^2\|Au - Av\|^2 \le (1 - 2\rho c + \rho^2 L^2)\|u - v\|^2 = \frac{L^2}{L^2 + c^2}\|u - v\|^2$ shows $T$ is a strict contraction on the complete space $H$. Banach's fixed-point theorem yields $u \in H$ with $T(u) = u$, hence $Au = f$. Thus $A$ is bijective and its two-sided inverse $B$ is $c^{-1}$-Lipschitz.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The inverse map `B : H → H` is the unique two-sided inverse of `A`, with explicit Lipschitz constant `c⁻¹` depending only on `c`.
- **No junk values or vacuity:** `hc : 0 < c` ensures `c⁻¹` in `ℝ≥0` is the genuine multiplicative inverse. No linearity or differentiability of `A` is assumed.
- **Note vs. Lean:** The note's Statement and Fidelity section match `strongly_monotone_inverse_lipschitz` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Strongly-Monotone-Inverse-Lipschitz`.
