# Fidelity comparison: `Differential-Game-DPP`

- **Note:** `vault/PDEBase/Control/Differential-Game-DPP.md`
- **Lean declarations:** `PDEBase.Control.lowerGameValue_dpp` (lines 35–48) and `PDEBase.Control.upperGameValue_dpp` (lines 57–70) in `Challenges/PDEBase/Control/DifferentialGame.lean`
- **Challenge config:** `Challenges/PDEBase/Control/DifferentialGame.json`
- **Source:** `tranHamiltonJacobiEquationsTheory2021` (`literature/books/Tran2021/chapter3-HJ.tex`, Section 3.1, standing setup lines 28–102 and Theorem 3.8 "DPP for $V$ and $U$", lines 252–351)
- **Fingerprint:** `79aff544cf8fa5f212013b4f5b9890758eaa5d9bead669f801f13db592674f23`

## Premises reconstructed from the source

From Tran (2021), Chapter 3, Section 3.1 (`chapter3-HJ.tex`, lines 28–102 and 252–260):

- **Control spaces and horizon (lines 28–36):** Terminal time $T > 0$ (implied by $0 \le t < t + \sigma \le T$), compact metric spaces $A, B$ (implicitly nonempty, with their Borel $\sigma$-algebras for measurability of controls $a : [t, T] \to A$, $b : [t, T] \to B$, identifying controls that agree a.e.).
- **Game data assumptions (lines 49–77):** $f : \mathbb{R}^n \times A \times B \to \mathbb{R}^n$, $h : \mathbb{R}^n \times A \times B \to \mathbb{R}$, and $g : \mathbb{R}^n \to \mathbb{R}$ satisfy: $f, h$ are continuous on $\mathbb{R}^n \times A \times B$, uniformly bounded by $C$ and uniformly $C$-Lipschitz in $x$; $g$ is bounded by $C$ and $C$-Lipschitz (Tran writes $C > 0$; allowing $C \ge 0$ strictly includes the zero-data case).
- **Strategies and values (lines 85–102):** Non-anticipating strategies $\beta \in \Gamma_t$ ($\mathcal{A}_t \to \mathcal{B}_t$) and $\alpha \in \Sigma_t$ ($\mathcal{B}_t \to \mathcal{A}_t$); lower value $V(x, t) = \inf_{\beta \in \Gamma_t} \sup_{a \in \mathcal{A}_t} C_{x,t}(a, \beta[a])$ and upper value $U(x, t) = \sup_{\alpha \in \Sigma_t} \inf_{b \in \mathcal{B}_t} C_{x,t}(\alpha[b], b)$.
- **Theorem 3.8 (lines 252–260):** For all $0 \le t < t + \sigma \le T$ and $x \in \mathbb{R}^n$,
  $$V(x, t) = \inf_{\beta \in \Gamma_t} \sup_{a \in \mathcal{A}_t} \left\{\int_t^{t+\sigma} h(y_x(s), a(s), \beta[a](s))\,ds + V(y_x(t+\sigma), t+\sigma)\right\},$$
  $$U(x, t) = \sup_{\alpha \in \Sigma_t} \inf_{b \in \mathcal{B}_t} \left\{\int_t^{t+\sigma} h(y_x(s), \alpha[b](s), b(s))\,ds + U(y_x(t+\sigma), t+\sigma)\right\}.$$

## Lean statements

```lean
theorem lowerGameValue_dpp {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t σ : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    lowerGameValue f h g T t x =
      sInf {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
        r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
          c = (∫ s in t..t + σ, h (gameTrajectory f t T x a (β a) s) (a s) (β a s)) +
            lowerGameValue f h g T (t + σ) (gameTrajectory f t T x a (β a) (t + σ))}} := by
  sorry
```

`upperGameValue_dpp` has identical binders and swaps `(β, a, sInf, sSup, lowerGameValue)` with `(α, b, sSup, sInf, upperGameValue)`.

## Binder and hypothesis table

*(All binders and hypotheses are identical for `lowerGameValue_dpp` and `upperGameValue_dpp`.)*

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{n : ℕ}` | typing | State-space dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `{A B : Type*}` | typing | Control sets $A, B$ of players I and II (line 29). |
| `[MetricSpace A]`, `[MetricSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[CompactSpace A]`, `[CompactSpace B]` | source | "$A, B$ be two compact metric spaces" (line 29). |
| `[Nonempty A]`, `[Nonempty B]` | standing | Implicit in Tran (lines 31–35, 97–102) so that control and strategy spaces are nonempty and $\inf, \sup$ are genuine. |
| `[MeasurableSpace A]`, `[BorelSpace A]`, `[MeasurableSpace B]`, `[BorelSpace B]` | standing | Measurable controls into metric spaces $A, B$ use their Borel $\sigma$-algebras (lines 32–33). |
| `{f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}` | typing | Dynamics vector field $f$ (line 49). |
| `{h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}` | typing | Running payoff $h$ (line 63). |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | typing | Terminal payoff $g$ (line 63). |
| `{C T : ℝ}` | typing | Bound/Lipschitz constant $C$ and terminal horizon $T$ ($T > 0$ follows from `ht0`, `hσ`, `htσ`). |
| `(hdata : IsGameData f h g C)` | source | Bundles the Section 3.1 game data assumptions (lines 49–77); all 9 fields checked individually below. |
| `hdata.C_nonneg : 0 ≤ C` | source | Tran writes $C > 0$ (lines 49, 63); allowing $C \ge 0$ strictly includes $C = 0$ (zero data) and holds trivially there (`plan.md` section 14). |
| `hdata.f_cont : Continuous (fun p => f p.1 p.2.1 p.2.2)` | source | $f \in C(\mathbb{R}^n \times A \times B)$ (line 52). |
| `hdata.f_bound : ∀ x a b, ‖f x a b‖ ≤ C` | source | $|f(x, a, b)| \le C$ (line 53). |
| `hdata.f_lip : ∀ x₁ x₂ a b, ‖f x₁ a b - f x₂ a b‖ ≤ C * ‖x₁ - x₂‖` | source | $|f(x_1, a, b) - f(x_2, a, b)| \le C|x_1 - x_2|$ (line 54). |
| `hdata.h_cont : Continuous (fun p => h p.1 p.2.1 p.2.2)` | source | $h \in C(\mathbb{R}^n \times A \times B)$ (line 66). |
| `hdata.h_bound` (uniform bound on $h$) | source | $\lvert h(x, a, b)\rvert \le C$ (line 67). |
| `hdata.h_lip` (Lipschitz bound on $h$ in $x$) | source | $\lvert h(x_1, a, b) - h(x_2, a, b)\rvert \le C\lvert x_1 - x_2\rvert$ (line 68). |
| `hdata.g_bound` (uniform bound on $g$) | source | $\lvert g(x)\rvert \le C$ (line 74). |
| `hdata.g_lip` (Lipschitz bound on $g$) | source | $\lvert g(x_1) - g(x_2)\rvert \le C\lvert x_1 - x_2\rvert$ (line 75). |
| `{t σ : ℝ}` | typing | Start time $t$ and step size $\sigma$ (line 254). |
| `(ht0 : 0 ≤ t)` | source | $0 \le t$ (line 254). |
| `(hσ : 0 < σ)` | source | $t < t + \sigma$ (line 254). |
| `(htσ : t + σ ≤ T)` | source | $t + \sigma \le T$ (line 254). |
| `(x : EuclideanSpace ℝ (Fin n))` | typing | Initial state $x \in \mathbb{R}^n$ (line 254). |

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to Theorem 3.8.** Both `lowerGameValue_dpp` and `upperGameValue_dpp` match Tran's DPP identities (lines 255–258) verbatim, with time written before space (`V(t, x)` vs $V(x, t)$), using `gameTrajectory f t T x ...` (which by Carathéodory uniqueness agrees on $[t, t + \sigma]$ with the $[t, t + \sigma]$ trajectory). Note `C ≥ 0` slightly generalizes Tran's `C > 0`: when `C = 0`, `f = 0`, `h = 0`, `g = 0`, so both sides of both DPP equations are identically `0`.
2. **No junk values (`sInf`, `sSup`, `∫`, `gameTrajectory`).**
   - *`gameTrajectory`:* Under `IsGameData` and `Measurable a`, `Measurable (β a)` (with compact metric spaces `A, B` carrying Borel $\sigma$-algebras, hence second-countable), a unique Carathéodory trajectory exists on `[t, T]`, so `gameTrajectory` evaluates on its non-junk branch.
   - *Interval integral:* Since `y` is continuous on `[t, T]`, `a` and `β a` are measurable, and `h` is continuous and bounded by `C` on `ℝ^n × (A × B)`, `s ↦ h (y s) (a s) (β a s)` is measurable and bounded on `[t, t + σ]`, hence `IntervalIntegrable` on `t..t+σ`.
   - *`sSup` and `sInf`:* By `[Nonempty A]` and `[Nonempty B]`, constant measurable controls and constant non-anticipating strategies exist, so both inner and outer sets are nonempty. Since `|∫_t^{t+σ} h| ≤ C * σ` and `|V(t + σ, z)|, |U(t + σ, z)| ≤ C * (T + 1)`, every inner and outer set is bounded above and below, so every `sInf` and `sSup` is genuine (no empty/unbounded `0` default).
3. **Witness dependencies.** Neither theorem has existential witnesses or constants in its conclusion; both are universal equalities in `ℝ`.
4. **Non-vacuity.** Satisfied for every $n \in \mathbb{N}$ by $A = B = \text{PUnit}$, $f = 0$, $h = 0$, $g = 0$, $C = 0$, $T = 1$, $t = 0$, $\sigma = 1$, $x = 0$.
5. **Challenge configuration and mechanical checks.** `PDEBase.Control.lowerGameValue_dpp` (line 5) and `PDEBase.Control.upperGameValue_dpp` (line 6) are listed in `Challenges/PDEBase/Control/DifferentialGame.json` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
