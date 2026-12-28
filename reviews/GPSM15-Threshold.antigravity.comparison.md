# Audit comparison: `GPSM15-Threshold`

Rechecked on 5 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Diogo A. Gomes, Edgard A. Pimentel, and Héctor Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Subquadratic Case*, Comm. PDE 40 (2015) (`cpde_final.tex`, Lemma 2.1, line 519, and remark at line 530):

For $d > 2$ and $1 < \gamma < 2$, the explicit lower bound for $\alpha_{\gamma, d}$ is the rational expression
$$
\frac{-4(-4+\gamma)^2(-1+\gamma)\gamma^2 + 2d(-4+(-2+\gamma)\gamma)(-4+(-4+\gamma)(-2+\gamma)\gamma)}{(-2+d)(-4+\gamma)(-1+\gamma)\gamma(-2(-4+\gamma)\gamma + d(-4+(-2+\gamma)\gamma))}.
$$

## Definition verdicts

1. **Body:** PASS. `SubquadraticMFGParameters.threshold d γ` matches the numerator and denominator of `cpde_final.tex` line 519 term-by-term and in the exact same order.
2. **Carrier or type:** PASS. `(d γ : ℝ) : ℝ`, generalizing integer dimension $d > 2$ to real $d$ harmlessly.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Exact rational formula printed in Lemma 2.1 of the paper.
5. **Arbitrary choice / junk values:** PASS. For $d > 2$ and $1 < \gamma < 2$, each factor of the denominator is strictly nonzero: $-2 + d > 0$, $-4 + \gamma < -2 < 0$, $-1 + \gamma > 0$, $\gamma > 1 > 0$, and $-2(-4+\gamma)\gamma + d(-4+(-2+\gamma)\gamma) < 4\gamma - 8 < 0$. Thus the division is genuine throughout the intended regime. Outside that regime, division by zero returns Lean's standard `0`, which the note explicitly documents. No `Classical.choose`, derivative, integral, supremum, or infimum appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note matches `SubquadraticMFGParameters.threshold` in `Papers.GomesPimentelSanchezMorgado2015.Spec.Definitions` verbatim.
- **Mechanical warnings:** None reported for `GPSM15-Threshold`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℝ)` | source | Spatial dimension $d$ in Lemma 2.1 (`cpde_final.tex`, line 519; real-valued in Lean). |
| `(γ : ℝ)` | source | Subquadratic Hamiltonian growth exponent $\gamma$ in Lemma 2.1 (`cpde_final.tex`, line 519). |
