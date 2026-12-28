# Claude audit: Lp-Norm-Distribution-Function

Auditor: claude (anthropic), 4 December 2026. Fingerprint 8f7e823d93427cd73e71879c17c7f54a40b62335d7ecaa492f45eed997e32d73.

## Premises first (written before reading the Lean or the challenge)

Source: Folland, *Real Analysis*, 2nd ed. (1999), §6.4, printed pp. 197–198
(`literature/books/foundations/Folland1999.pdf`, PDF pages 210–211).

- Setting: an arbitrary measure space $(X,\mathcal M,\mu)$ (no $\sigma$-finiteness); $f$ a measurable
  (complex-valued) function; distribution function $\lambda_f : (0,\infty) \to [0,\infty]$,
  $\lambda_f(\alpha) = \mu(\{x : |f(x)| > \alpha\})$.
- Proposition 6.24 (one statement, no parts): if $0 < p < \infty$ then
  $\int|f|^p\,d\mu = p\int_0^\infty \alpha^{p-1}\lambda_f(\alpha)\,d\alpha$, as an identity in $[0,\infty]$
  (both sides may be infinite; the proof treats $\lambda_f(\alpha)=\infty$ first).
- Quantifiers: every measurable $f$, every $p \in (0,\infty)$; no integrability assumed.

## Source against note

The note states Proposition 6.24 for every $0<p<\infty$ on an arbitrary measure space, as an identity in
$[0,\infty]$ with no integrability assumed, exactly as Folland does. Two disclosed generalizations:
values in any normed group $F$ (Folland: complex) and a.e. strong measurability (Folland:
measurability). The Fidelity section names the first and the second is visible in the Statement.

**Proof sketch of the generalization.** Only $g = \|f\|$ enters both sides. If $f$ is a.e. strongly
measurable, $g$ agrees a.e. with a measurable $\tilde g \ge 0$; then
$\int g^p = \int \tilde g^p$, and for every $t$ the sets $\{t < g\}$ and $\{t < \tilde g\}$ differ by a
subset of one fixed null set, so $\lambda_g = \lambda_{\tilde g}$. Folland's Proposition 6.24 applied to
the real measurable function $\tilde g$ gives the identity. So the general statement is true.

**Citation (not a failure, should be corrected).** The Fidelity section cites "Proposition 6.24(b)";
Folland's Proposition 6.24 (printed p. 198) has no parts, and the statement is the whole proposition.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.Marcinkiewicz` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | typing | the measurable space |
| `μ : Measure α` | source | an arbitrary measure, as in Folland |
| `F : Type*`, `[NormedAddCommGroup F]` | ruled (plan.md section 14, "Several sources": weakest hypotheses, stated readably) | any normed group in place of $\mathbb C$; only $\lVert f\rVert$ enters; sketch above |
| `p : ℝ`, `hp : 0 < p` | source | $0 < p < \infty$ (a real $p$ is finite) |
| `f : α → F` | source | the function |
| `hf : AEStronglyMeasurable f μ` | ruled (plan.md section 14, "Several sources": weakest hypotheses, stated readably) | a.e. strong measurability in place of measurability; sketch above |
| conclusion: `eLpNorm f (ofReal p) μ ^ p` equals `ofReal p` times the lower integral over `Ioi 0` of `μ {t < ‖f‖}` times `ofReal (t ^ (p - 1))` | source | $\int\lvert f\rvert^p = p\int_0^\infty \alpha^{p-1}\lambda_f(\alpha)\,d\alpha$ in $[0,\infty]$ |

**Junk values.** None. `eLpNorm f (ofReal p) μ` for $0<p<\infty$ is $(\int^- \|f\|_e^p)^{1/p}$, also for
$p<1$, and raising to the real power $p>0$ in `ℝ≥0∞` recovers $\int^-\|f\|_e^p$ including the value
$\infty$. The right side is a lower integral in `ℝ≥0∞`; `ofReal (t ^ (p - 1))` is evaluated only for
$t>0$, where $t^{p-1}$ is the genuine positive power (no `rpow` junk at $t \le 0$). Both sides may be
$\infty$, as in Folland.

**Constants.** None beyond $p$, as in the source.

**Vacuity.** Satisfiable: $f = 0$ gives $0 = 0$; $f$ the indicator of a set of finite measure gives a
nontrivial instance.

**Definitions.** Mathlib only.

**Mechanical warnings.** `mfg.py coherence` prints none.

**Readability and weak targets.** Standard; it is the full Proposition 6.24.

Verdict: PASS
