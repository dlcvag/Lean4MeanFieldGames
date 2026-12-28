# Audit comparison: `GPSM15-Admissible-Exponents`

Verdict: PASS

## Source reconstruction

From Diogo A. Gomes, Edgard A. Pimentel, and Héctor Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Subquadratic Case*, Comm. PDE 40 (2015) (`cpde_final.tex`, Lemma 2.1, line 521, and Section 10, equations `eq:1sec10`–`eq:eqG`, `eq:5sec10`–`eq:6sec10`, `eq:7sec10`–`eq:8sec10`, lines 1664–1893):

For dimension $d > 2$, subquadratic Hamiltonian exponent $1 < \gamma < 2$, and coupling exponent $\alpha > 0$, $\alpha$ is admissible if there exist $\beta_0 \in [1, \frac{2^*}{2}) = [1, \frac{d}{d-2})$ and $\lambda, \zeta, \upsilon, \theta, a_\upsilon, b_\upsilon, r, \tilde r, p, \tilde p, F, G \in \mathbb{R}$ satisfying:
- (35) $0 \le \upsilon \le 1 < \theta$ (strict $\upsilon < 1$ needed for $a_\upsilon$ to be defined);
- (36) $b_\upsilon = \frac{d(\alpha+1)\beta_0\theta}{(\alpha+1)d\upsilon + \theta\beta_0(d-2)(1-\upsilon)}$ and $a_\upsilon = \frac{\alpha+1}{1-\upsilon}$;
- (37) $p > \frac{d}{2}$ and $r = \frac{p(d(\theta-1)+2)}{2p-d}$;
- (38) $\frac{b_\upsilon}{a_\upsilon}\frac{a_\upsilon - \alpha}{\alpha} > \frac{d}{2}$;
- (39) $0 \le \zeta \le 1$ and $\tilde p \frac{\tilde r - 1}{\tilde r} > \frac{d}{2}$;
- (40) $\frac{1}{\tilde p} = \frac{1-\zeta}{(1 + 1/\alpha)\frac{d}{d-2}} + \frac{\zeta}{b_\upsilon/\alpha}$;
- (41) $\frac{1}{\tilde r} = \frac{1-\zeta}{1 + 1/\alpha} + \frac{\zeta}{a_\upsilon/\alpha}$;
- (42) $0 \le \lambda \le 1$ and $\frac{1}{2(\gamma-1)r} = \frac{\lambda}{\gamma} + \frac{1-\lambda}{F}$;
- (43) $\frac{1}{2(\gamma-1)p} = \frac{\lambda}{\gamma} + \frac{1-\lambda}{G}$;
- (45) $\frac{F}{\gamma} = \frac{a_\upsilon}{\alpha}$ and (46) $\frac{G}{\gamma} = \frac{b_\upsilon}{\alpha}$;
- (49) $\frac{(1-\lambda)(\gamma-1)(4\zeta-\gamma\zeta)}{2-\gamma} \cdot \frac{r\upsilon\alpha(1 - 1/\theta)}{\beta_0(\theta-1)} < 1$;
- (50) $\frac{(1-\lambda)(\gamma-1)(2+\gamma\zeta)}{\gamma} \cdot \frac{r\upsilon\alpha(1 - 1/\theta)}{\beta_0(\theta-1)} < 1$.

## Definition verdicts

1. **Body:** PASS. `SubquadraticMFGParameters.Admissible d γ α` reproduces every equation (35)–(43), (45)–(46), and (49)–(50) of Section 10 verbatim, with $\beta_0 \in [1, d/(d-2))$ existentially quantified alongside the other 12 parameters (as required by Section 10, line 1664) and $\upsilon < 1$ replacing $\upsilon \le 1$ so $a_\upsilon$ is well defined.
2. **Carrier or type:** PASS. `(d γ α : ℝ) : Prop`. Allowing real $d$ generalizes integer $d > 2$ harmlessly.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Gives an exact if-and-only-if characterization of the Section 10 exponent system in Gomes–Pimentel–Sánchez-Morgado (2015).
5. **Arbitrary choice / junk values:** PASS. In the intended regime $d > 2$, $1 < \gamma < 2$, $\alpha > 0$, every denominator in the existential body is strictly positive ($d - 2, 1 - \upsilon, \theta, \theta - 1, \beta_0, 2p - d, a, b, p, r, p', r', F, G, \alpha, \gamma, \gamma - 1, 2 - \gamma > 0$), so no division-by-zero junk value can satisfy the predicate in that regime. No `Classical.choose`, derivative, integral, supremum, or infimum appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note matches `SubquadraticMFGParameters.Admissible` in `Papers.GomesPimentelSanchezMorgado2015.Spec.Definitions` accurately and transparently documents the four minor differences ($\beta_0$ quantified, $\upsilon < 1$, real $d$, and exponents $\ge 1$ not forced in the predicate as in the paper).
- **Mechanical warnings:** None reported for `GPSM15-Admissible-Exponents`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(d : ℝ)` | source | Spatial dimension $d$ of $\mathbb{T}^d$ in Gomes–Pimentel–Sánchez-Morgado (2015) Section 10 (real-valued in Lean). |
| `(γ : ℝ)` | source | Subquadratic Hamiltonian growth exponent $\gamma$ in Section 10. |
| `(α : ℝ)` | source | Coupling growth exponent $\alpha$ tested for admissibility in Lemma 2.1 / Section 10. |
