# Fidelity Audit: `GPSM15-Lemma-Parameters`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: D. Gomes, E. Pimentel, and H. Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Subquadratic Case* (`literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, SHA-256 `1d3a05fe183f...`), Lemma 2.1 (`techlemma`, lines 516–522), with standing assumptions A1 ($d > 2$, integer dimension), A4 ($\alpha > 0$), and A7 ($1 + \frac{1}{d + 1} < \gamma < 2$; remark line 527 uses $1 < \gamma < 2$).

- Hypotheses: $d > 2$, $1 + \frac{1}{d + 1} < \gamma < 2$ (standing A7; $1 < \gamma < 2$ in line 527), $\alpha > 0$ (standing A4).
- Conclusion in the paper: there exists $\alpha_{\gamma, d}$ strictly greater than the rational threshold $T(\gamma, d)$ printed at line 519 such that for every $\alpha < \alpha_{\gamma, d}$ (with $\alpha > 0$), there exist exponents $\lambda, \zeta, \upsilon, a_\upsilon, b_\upsilon, r, \tilde{r}, p, \tilde{p}, \theta, F, G$ (and $\beta_0 \in [1, d/(d - 2))$ from Section 10) satisfying conditions (35)–(43), (45)–(46), and (49)–(50).

## Binder and hypothesis table

Declaration audited: `SubquadraticMFGParameters.Theorems.admissible_of_lt_threshold` (challenge `Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`, lines 79–81).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℝ}` | ruled | Generalization allowed by `plan.md` section 14: real $d > 2$ generalizes integer $d > 2$ (proof sketch below; also already proof-checked in Lean). |
| `{γ : ℝ}` | standing | Subquadratic growth exponent $\gamma$ from A7 / line 527. |
| `{α : ℝ}` | source | Coupling exponent $\alpha$ from Lemma 2.1 / A4. |
| `(hd : 2 < d)` | source | Dimension lower bound $d > 2$ stated in Lemma 2.1 (line 517). |
| `(hγ₁ : 1 < γ)` | ruled | Generalization allowed by `plan.md` section 14: weakens A7's $1 + \frac{1}{d+1} < \gamma$ to $1 < \gamma$ (matching line 527; proof sketch below). |
| `(hγ₂ : γ < 2)` | standing | Subquadratic upper bound $\gamma < 2$ from A7 / line 527. |
| `(hα : 0 < α)` | standing | Standing positivity $\alpha > 0$ from A4 and A10 (line 537). |
| `(h : α < threshold d γ)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Lemma 2.1 asserts $\exists \alpha_{\gamma, d} > T(\gamma, d)$ working for all $\alpha < \alpha_{\gamma, d}$, whereas this note covers $0 < \alpha < T(\gamma, d)$ only. All three conditions of the ruling hold: the Statement explicitly states $0 < \alpha < T(\gamma, d)$, the Statement is true as written (and proof-checked in Lean), and the Fidelity section states that the paper's stronger claim is not formalized here. |

## Proof sketch for the `d : ℝ` and `1 < γ < 2` generalizations (`plan.md` section 14)

The system `Admissible d γ α` consists purely of rational algebraic equations and strict inequalities in real variables, with no integrality of `d` used anywhere. Setting `lam = 0` reduces the system to two parameters (a ratio `ρ` and `σ = 1 / a`). For `α * (d - 2) < 2`, taking `υ = 0` satisfies (49)–(50) trivially; for larger `α`, choosing `ρ` strictly below `ρ_b = 2 (2 - γ) / (γ (4 - γ))` via a small perturbation makes the quadratic discriminant condition strictly positive precisely when `α < threshold d γ`, valid for all real `d > 2` and `1 < γ < 2`.

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Witness dependence:** All 13 existential real witnesses inside `Admissible d γ α` (`β₀, lam, ζ, υ, θ, a, b, r, r', p, p', F, G`) may depend on `d, γ, α`, matching Lemma 2.1.
- **Vacuity and junk values:** Non-vacuous: for $d = 3, \gamma = 3/2$, `threshold 3 (3/2) > 2 / (3 - 2) = 2`, so $\alpha = 1$ satisfies all hypotheses. For `2 < d` and `1 < γ < 2`, every factor in the denominator of `threshold d γ` is strictly nonzero (`-2 + d > 0`, `-4 + γ < 0`, `-1 + γ > 0`, `γ > 0`, and `-2(-4 + γ)γ + d(-4 + (-2 + γ)γ) < 0`), so `threshold d γ` has no division by zero. The `threshold` expression matches `cpde_final.tex` line 519 character for character.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are met for `h : α < threshold d γ`.

## Note vs. Lean comparison

The vault note `vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Lemma-Parameters.md` matches the Lean signature in `Challenges/Papers/GomesPimentelSanchezMorgado2015/ParameterLemma.lean` accurately and discloses both the restricted range $\alpha < T(\gamma, d)$ and the generalized real `d > 2` / `1 < γ < 2`.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` printed one administrative warning:
- `warning: GPSM15-Lemma-Parameters is proved, but task GPSM15-PARAMETER-LEMMA is open`

This is a task-tracking warning only (not a `Prop`-closure or mathematical-fidelity warning).
