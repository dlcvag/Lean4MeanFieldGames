# Claude audit: Weighted-Ratio-Density-Lp-Bound

Auditor: claude (anthropic). Rechecked on 6 December 2026 in the clone `delegated/P-ENDPOINT-REGULARITY-DENSITY`, branch `work/P-ENDPOINT-REGULARITY-DENSITY` at `1b678e89`. The statement has changed since my audit of 5 December 2026 (made at `10452226`): `hp` and `hr` are now `1 ≤ p` and `1 ≤ r` in both theorems; everything else is the same. This comparison is revised for the new statement.

Verdict: PASS

## Premises first (written from the source before reading the Lean or the challenge)

Gomes, Pimentel and Voskanyan (2016), Lemma 4.24, printed p. 47, in Section 4.5 "Relative entropy", reread with pp. 46–48 as page images from `literature/books/GomesPimentelVoskanyan2016.pdf` in the main checkout (the clone has no `literature/` folder).

- Standing setting of Section 4.5: $b$ a smooth vector field on $\mathbb{T}^d \times [0,T]$; $m$ solves $m_t + \operatorname{div}(bm) = \Delta m$ (4.31); $\rho$ solves (4.32); $\rho = \theta m$ (4.33) with $\theta : \mathbb{T}^d \times [0,T] \to \mathbb{R}$. The section studies $\int \theta\ln\theta\, m$ and $\int \theta^p m$ with $p > 1$ (Lemma 4.22), so $\theta \ge 0$ is the standing reading; real powers $\theta^q$, $\theta^p$ need it.
- Lemma 4.24 hypotheses: $m > 0$; $r > 1$ (4.39); $q = pr/(r+p-1) > 1$ (4.38).
- Conclusion: $\int \rho^q = \int \theta^q m^q \le C\int \theta^p m + C\int m^r$, at each time.
- The proof is pointwise: with $0<a<1$, $p = q/a$, $r = (q-a)/(1-a)$, Young gives $\theta^q m^q \le \theta^p m + m^r$ (4.40), then integrate. So $C = 1$ works and the PDEs are not used.
- Given $r>1$, $q > 1$ is equivalent to $(p-1)(r-1) > 0$, that is to $p > 1$. So the source's range is $p>1$, $r>1$, open at both ends. The source does not state $p=1$ or $r=1$.
- Implicit: if either right-side integral is infinite the bound is trivial.

## Source against note

The note drops the PDE hypotheses (the proof never uses them), generalizes $\mathbb{T}^d$ at a fixed time to any measure space, gives $C = 1$, adds the Hölder product form (stronger; it implies the sum form by Young), makes $\theta\ge0$ explicit, and now takes $p\ge1$, $r\ge1$. It says plainly that the endpoints $p=1$ and $r=1$, where $q=1$, are ours and not the source's. Nothing in the source's range is restricted or lost. The endpoints are added under the Endpoints rule of plan.md section 14 and logged in `docs/SPEC_CHANGES.md` (5 December 2026); they are classed `ruled` below and checked by my own sketch.

**My proof sketch, for every measure space.** Throughout, $m>0$ and $\theta\ge0$ a.e., $A=\int\theta^pm<\infty$, $B=\int m^r<\infty$, both integrands nonnegative a.e.

Measurability: $m^r$ is a.e. measurable and $m>0$ a.e., so $m=(m^r)^{1/r}$ a.e. is a.e. measurable; then $\theta^p=(\theta^pm)/m$ a.e. and $\theta=(\theta^p)^{1/p}$ a.e. are a.e. measurable. So $(\theta m)^q$ is a.e. measurable for every $p,r\ge1$, without assuming $\theta$ measurable.

- Interior, $p>1$, $r>1$: let $s=q/p$. $q<p\iff r<r+p-1\iff p>1$ and $q>0$, so $0<s<1$. Pointwise $(\theta m)^q=(\theta^pm)^s(m^r)^{1-s}$, because $q-s=r(1-s)\iff q(p-1)=r(p-q)\iff q=pr/(p+r-1)$. Hölder with exponents $1/s$, $1/(1-s)$ gives integrability and $\int(\theta m)^q\le A^sB^{1-s}$; then $A^sB^{1-s}\le sA+(1-s)B\le A+B$.
- $p=1$, any $r\ge1$: $q=r/r=1$, $q/p=1$, $1-q/p=0$. $(\theta m)^1=\theta^1m$ is integrable by hypothesis, and the product bound reads $\int\theta m\le A^1B^0=A$, an equality ($B^0=1$; if $B=0$ then $m=0$ a.e., which with $m>0$ a.e. forces $\mu=0$, and then both sides are 0 under either convention for $0^0$). The sum bound is $A\le A+B$, true since $B\ge0$.
- $r=1$, $p>1$: $q=p/p=1$, $q/p=1/p$, $1-q/p=1-1/p$, both in $(0,1)$. Hölder for the finite measure $m\,d\mu$ (finite since $B=\int m<\infty$): $\int\theta\,m\le(\int\theta^pm)^{1/p}(\int m)^{1-1/p}=A^{1/p}B^{1-1/p}$, with integrability of $\theta m$ from $0\le\theta m\le\theta^pm+m$ (as $\theta\le\theta^p+1$ for $\theta\ge0$, $p\ge1$). The same pointwise bound gives the sum form.
- $p=r=1$ is covered by the case $p=1$.

So both theorems are true for all $p\ge1$, $r\ge1$.

## Note against Lean

Lean `AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow` and `AnalysisBase.Lp.integral_mul_rpow_le_add_integral`, and their copies in the challenge `Challenges.AnalysisBase.Lp.RegularityInequalities`, have the same signatures (compared by reading both files; the report says `check_challenge` passed, which I did not rerun). Both share:

```lean
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧ ∫ x, (θ x * m x) ^ q ∂μ ≤ ...
```

with right sides `(∫ x, θ x ^ p * m x ∂μ) ^ (q / p) * (∫ x, m x ^ r ∂μ) ^ (1 - q / p)` and `∫ x, θ x ^ p * m x ∂μ + ∫ x, m x ^ r ∂μ`. These are the note's two displayed bounds. The note's generated block still prints `1 < p`, `1 < r`; the export regenerates it.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | ruled (plan.md section 14) | general measure space for an $L^p$ estimate; proof sketch above |
| `μ : Measure α` | ruled (plan.md section 14) | replaces Lebesgue measure on $\mathbb{T}^d$ at a fixed time |
| `p r : ℝ` | source | the exponents |
| `hp : 1 ≤ p` | ruled (plan.md section 14, Endpoints; docs/SPEC_CHANGES.md, 5 December 2026) | source: $p>1$ (equivalent to the printed $q > 1$ given $r > 1$); the endpoint $p=1$ is added and true by the sketch above |
| `hr : 1 ≤ r` | ruled (plan.md section 14, Endpoints; docs/SPEC_CHANGES.md, 5 December 2026) | source: $r>1$ (4.39); the endpoint $r=1$ is added and true by the sketch above |
| `m θ : α → ℝ` | source | density and ratio |
| `hm_pos : ∀ᵐ x ∂μ, 0 < m x` | source | "with $m > 0$" |
| `hθ_nonneg : 0 ≤ᵐ[μ] θ` | standing | Section 4.5 entropies of $\theta$; needed for real powers of $\theta$ |
| `hθm : Integrable (fun x => θ x ^ p * m x) μ` | typing | keeps $\int\theta^p m$ from being a junk zero; if infinite the source bound is trivial |
| `hmr : Integrable (fun x => m x ^ r) μ` | typing | same for $\int m^r$ |
| `let q := p * r / (r + p - 1)` | source | (4.38) |
| conclusion `Integrable (fun x => (θ x * m x) ^ q) μ` | source | the left side is finite, as the bound asserts |
| conclusion, Hölder product form | source | stronger than the printed bound (implies it with $C=1$) |
| conclusion, sum form with $C = 1$ | source | the printed bound with $C = 1$ |

**Hypotheses used at the endpoints.** At $p=1$ the product form does not use `hmr` except through the factor $B^0=1$, and the sum form uses it only for $B\ge0$; `hr` enters only through $r\ne0$ so that $q=1$. That is what an endpoint identity looks like, and the hypotheses are the same ones the interior needs, so none is excess. `hθ_nonneg` and `hm_pos` are needed throughout (the note gives counterexamples for signed $\theta$).

**Constants and witnesses.** $C = 1$ explicitly, for all $p,r\ge1$; better than the source's unspecified $C$.

**Vacuity.** Satisfiable at every $p,r\ge1$: a probability measure, $m \equiv 1$, $\theta \equiv 1$ (then $1\le1$ and $1\le2$). The hypotheses are not contradictory at the endpoints.

**Junk values.** Real powers have nonnegative bases a.e. All integrals are of integrable functions (two assumed, one concluded). The denominator $r+p-1\ge1$, and $p\ge1$, so `q` and `q / p` involve no division by zero. The outer exponents $q/p$ and $1-q/p$ lie in $(0,1]$ and $[0,1)$; the exponent $0$ occurs exactly at $p=1$, where `x ^ 0 = 1` is the intended value (and the only case with base 0 is $\mu=0$, where the inequality is $0\le0$). No `toReal`, no `ENNReal.ofReal`.

**Definitions.** Mathlib only.

**Mechanical warnings.** I did not rerun `mfg.py coherence` in this clone: it waits for the machine's build slot and I was told to compile nothing. My audit of 5 December found none; the statements still have no project definition in their closure and are theorems with arguments.

**Readability and weak targets.** Standard language; the `let q` is readable. Not weak.

**Known traps.** Missing $\theta \ge 0$ (the printed lemma read literally) is handled; Bochner junk zeros avoided; endpoints checked case by case, including the corner $p=r=1$ and the zero exponent.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 2ce78546 on 2026-12-06T13:08Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 0 problems
