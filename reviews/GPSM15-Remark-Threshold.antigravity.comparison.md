# Fidelity Audit: `GPSM15-Remark-Threshold`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: D. Gomes, E. Pimentel, and H. Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Subquadratic Case* (`literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex`, SHA-256 `1d3a05fe183f...`), displayed remark after Lemma 2.1 (lines 527–532).

- Hypotheses: $d > 2$ (integer dimension in the paper) and $1 < \gamma < 2$.
- Conclusion: $\frac{2}{d - 2} < T(\gamma, d)$, where $T(\gamma, d)$ is the rational threshold expression of Lemma 2.1 (lines 519, 530).

## Binder and hypothesis table

Declaration audited: `SubquadraticMFGParameters.Theorems.two_div_lt_threshold` (challenge `Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`, lines 84–86).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℝ}` | ruled | Generalization allowed by `plan.md` section 14: real $d > 2$ generalizes integer $d > 2$ (proof sketch below; also already proof-checked in Lean). |
| `{γ : ℝ}` | source | Growth exponent $\gamma$ stated at line 527. |
| `(hd : 2 < d)` | source | Stated at line 527 ($d > 2$). |
| `(hγ₁ : 1 < γ)` | source | Stated at line 527 ($1 < \gamma$). |
| `(hγ₂ : γ < 2)` | source | Stated at line 527 ($\gamma < 2$). |

## Proof sketch for the `d : ℝ` generalization (`plan.md` section 14)

Let $s = 4 + 2\gamma - \gamma^2$. For $1 < \gamma < 2$ and real $d > 2$, $s = 4 + \gamma(2 - \gamma) > 4$ and $2\gamma(4 - \gamma) = 8 - 2(\gamma - 2)^2 < 8$, so $d s - 2\gamma(4 - \gamma) > 4d - 8 > 0$. By elementary polynomial algebra (which uses only real field arithmetic and no integrality of $d$),
$$T(\gamma, d) - \frac{2}{d - 2} = \frac{2d(2 - \gamma)^2 s}{\gamma(d - 2)(4 - \gamma)(\gamma - 1)(d s - 2\gamma(4 - \gamma))} > 0.$$

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (pure strict inequality).
- **Vacuity and junk values:** Non-vacuous: e.g. $d = 3, \gamma = 3/2$. Under $d > 2$ and $1 < \gamma < 2$, both denominators (`d - 2 > 0` and the denominator of `threshold d γ`) are strictly nonzero, so no division by zero occurs.

## Note vs. Lean comparison

The vault note `vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Remark-Threshold.md` matches the Lean signature in `Challenges/Papers/GomesPimentelSanchezMorgado2015/ParameterLemma.lean` verbatim and notes the real-dimension generalization.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` printed one administrative warning:
- `warning: GPSM15-Remark-Threshold is proved, but task GPSM15-THRESHOLD-REMARK is open`

This is a task-tracking warning only (not a `Prop`-closure or mathematical-fidelity warning).
