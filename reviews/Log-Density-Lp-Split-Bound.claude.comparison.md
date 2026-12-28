# Claude audit: Log-Density-Lp-Split-Bound

Auditor: claude (anthropic). Rechecked on 6 December 2026 in the clone `delegated/P-ENDPOINT-REGULARITY-DENSITY`, branch `work/P-ENDPOINT-REGULARITY-DENSITY` at `1b678e89`. The statement has changed since my audit of 5 December 2026 (made at `af3ba29a`): the hypothesis is now `1 ≤ p`, the log-integrability premise and the integrability conjunct are gone, and the conclusion is an inequality of lower integrals in `ℝ≥0∞`. This comparison is rewritten for the new statement.

Verdict: PASS

## Premises first (written from the source before reading the Lean or the challenge)

Gomes, Pimentel and Voskanyan (2016), Lemma 9.2, printed p. 84, reread as a page image from `literature/books/GomesPimentelVoskanyan2016.pdf` in the main checkout (the clone has no `literature/` folder).

- Setting: the flat torus $\mathbb{T}^d$ with Lebesgue measure, total mass 1.
- $m : \mathbb{T}^d \to \mathbb{R}^+$ integrable with $\int_{\mathbb{T}^d} m = 1$. Since $\ln m$ appears, $\mathbb{R}^+$ is read as $(0,\infty)$; almost everywhere suffices for integrals.
- $p > 1$.
- Conclusion: there exists $C > 0$ with $\int_{\mathbb T^d} |\ln m|^p \le C + C \int_{\{m \le 1\}} (\ln (1/m))^p$.
- No integrability of $\ln m$ or of $(\ln(1/m))^p$ is assumed. Both integrands are nonnegative, so both integrals are defined in $[0,\infty]$, and the inequality is meant there: if the right side is infinite it is trivial, and if it is finite the left side is finite.
- Quantifiers: printed as "Assume $m$ ... Then, for $p>1$, there exists $C$". Read literally $C$ could depend on $m$, which would make the lemma empty whenever the left side is finite. The proof takes $C$ from $\ln z \le C_\delta z^\delta$ for $z>1$, so the intended reading is that $C$ depends only on $p$ (and the fixed domain), uniformly in $m$.
- The proof splits $\mathbb T^d$ into $\{m\le1\}$ and $\{m>1\}$ and uses nothing about $p>1$ beyond positivity of $p$.

## Source against note

The note states: for $p\ge1$ there is $C>0$, depending only on $p$, such that for every measure space and every integrable, a.e. positive $m$ with $\int m\,d\mu=1$, the lower integral of $|\ln m|^p$ is at most $C + C$ times the lower integral of $(\ln(1/m))^p$ over $\{m\le1\}$, both in $[0,\infty]$.

- The uniform reading of $C$ is the intended one.
- Lower integrals of nonnegative functions in $[0,\infty]$ are exactly the source's integrals. The previous version's extra premise (integrability of the sublevel logarithmic moment) is gone, so the statement now covers every density the source covers, including those with a divergent moment, for which it reads $\infty\le\infty$ or (never) finite $\le\infty$. This is the faithful form, and it avoids the Bochner integral's zero for nonintegrable functions.
- $p=1$ is beyond the printed range $p>1$. It is the closed endpoint, added under the Endpoints rule of plan.md section 14 and logged in `docs/SPEC_CHANGES.md` (5 December 2026). The note says it is our extension. Classed `ruled` below, with my proof sketch.
- The measure space generalizes $\mathbb T^d$; classed `ruled` below, same sketch.
- The Statement also says that when the right side is finite, $|\ln m|^p$ is integrable and the real-valued bound follows, and that $C=p^p$ works. Neither is in the Lean target (the constant is existential, and the finite form is not a target). Both are true (sketch below) and are presented as consequences, so they do not misstate the target, but a reader should know the formal target is only the displayed inequality with an existential constant.

**My proof sketch, for every measure space and every $p\ge1$.** $m$ is a.e. measurable, so $\{m\le1\}$ is null-measurable, and the lower integral of a nonnegative a.e. measurable function splits over it and its complement. On $\{m\le1\}$, a.e. $0<m\le1$, so $|\ln m|=\ln(1/m)$ and the integrands agree a.e. On $\{m>1\}$: for $z\ge1$ and $p>0$, $(\ln z)^p\le (p/e)^p z\le p^p z$ (maximize $(\ln z)^p/z$ at $z=e^p$); at $p=1$ this is $\ln z\le z$. So $\int^-_{\{m>1\}}|\ln m|^p\le p^p\int^- m^+ = p^p\int m\,d\mu=p^p$, using $m\ge0$ a.e., integrability and unit mass, and nothing about finiteness of $\mu$. With $C=p^p\ge1$: left side $\le \int^-_{\{m\le1\}}(\ln(1/m))^p + C\le C + C\int^-_{\{m\le1\}}(\ln(1/m))^p$. True, including when the sublevel integral is infinite.

Finite form: if the right side is finite, the left lower integral is finite and $|\ln m|^p$ is a.e. strongly measurable, hence integrable; the real integrals of nonnegative integrable functions are the `toReal` of their lower integrals, so the real inequality follows.

Remark, not a defect: the inequality is in fact also true for $0\le p<1$ (use $(\ln z)^p\le\max(1,\ln z)\le z$). The source's range is $p>1$ and the project's rule concerns its endpoint $p=1$, which is now included; $p<1$ is outside the source.

## Note against Lean

Lean `AnalysisBase.Lp.exists_integral_abs_log_rpow_le` and the challenge `Challenges.AnalysisBase.Lp.RegularityInequalities` have the same signature (compared by reading both files; the report says `check_challenge` passed, which I did not rerun):

```lean
theorem exists_integral_abs_log_rpow_le {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (μ : Measure α) (m : α → ℝ),
      Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      ∫⁻ x, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ ≤
        ENNReal.ofReal C + ENNReal.ofReal C *
          ∫⁻ x in {x | m x ≤ 1}, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ
```

The note's generated block still prints the old signature (`1 < p`, `IntegrableOn` premise, Bochner integrals). It is regenerated by the export; until then it disagrees with the note's Statement and with the Lean.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | ruled (plan.md section 14) | general measure space for an $L^p$ estimate; proof sketch above |
| `p : ℝ` | source | the exponent |
| `hp : 1 ≤ p` | ruled (plan.md section 14, Endpoints; docs/SPEC_CHANGES.md, 5 December 2026) | source has $p>1$; the endpoint $p=1$ is added and is true by the sketch above |
| `∃ C > 0` (before `μ`, `m`) | source | uniform constant, the intended reading |
| `μ : Measure α` | ruled (plan.md section 14) | replaces Lebesgue measure on $\mathbb{T}^d$; no finiteness needed |
| `m : α → ℝ` | source | the density |
| `Integrable m μ` | source | "$m$ is integrable" |
| `∀ᵐ x ∂μ, 0 < m x` | source | $m$ takes values in $\mathbb{R}^+$ |
| `∫ x, m x ∂μ = 1` | source | unit mass |
| conclusion: inequality of lower integrals | source | the printed inequality, read in $[0,\infty]$ |

**Hypotheses used.** All three are needed. Without unit mass (or a mass bound) no uniform $C$ exists: on a probability space take $m\equiv M$ large, then the left side is $(\ln M)^p$ and the right side is $C$. Without positivity, $\ln m$ is not the source's function. Integrability is needed for the integral of $m$ to mean its mass.

**Constants and witnesses.** $C$ depends on $p$ only (formally `∃ C` comes after the type `α`, so it could depend on the type; the witness $p^p$ does not). It does not depend on $\mu$ or $m$. Matches the intended reading of the source.

**Vacuity.** Satisfiable: a probability measure and $m\equiv1$ (then $0\le C$). Non-trivial: for $m$ with finite sublevel moment it bounds the full moment. When the sublevel integral is infinite the statement is $\cdot\le\infty$, which is the source's own trivial case, not a new vacuity.

**Junk values.**
- `ENNReal.ofReal C` is $C$ since $C>0$.
- `ENNReal.ofReal (|log m| ^ p)`: the base is nonnegative, so no clipping.
- `ENNReal.ofReal ((log (1 / m x)) ^ p)` on $\{m\le1\}$: a.e. there $0<m\le1$, so $\ln(1/m)\ge0$ and nothing is clipped; a negative base or `log 0 = 0` can occur only on the null set where $m\le0$.
- No Bochner integral of a possibly nonintegrable function remains, apart from `∫ x, m x ∂μ = 1` with `Integrable m μ` assumed. No `toReal`, no division other than `1 / m x` with $m>0$ a.e.
- The set `{x | m x ≤ 1}` need not be measurable for a nonmeasurable representative, but it is null-measurable, so the restricted lower integral is the intended one.

**Definitions.** Mathlib only (`Integrable`, `lintegral`, `Measure.restrict`, `Real.log`, `Real.rpow`, `ENNReal.ofReal`).

**Mechanical warnings.** I did not rerun `mfg.py coherence` in this clone: it waits for the machine's build slot and I was told to compile nothing. My audit of 5 December found none; the statement still has no project definition in its closure and is a theorem with arguments.

**Readability and weak targets.** Standard language. The target is not weak: it is the source's inequality for every density, with a uniform constant. Compared with the previous version it no longer concludes integrability, but that conclusion was only available under the removed premise and follows from the new statement when the right side is finite.

**Known traps.** Bochner junk zero: avoided by lower integrals. Quantifier order of $C$: checked. Endpoint: $p=1$ included and true.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit c6a46214 on 2026-12-06T13:07Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 1 problems
