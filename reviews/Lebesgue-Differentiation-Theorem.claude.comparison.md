# Claude audit: Lebesgue-Differentiation-Theorem

Auditor: claude (anthropic), 4 December 2026. Fingerprint 2369a53f21d16902f38b29a6b968a33214615b884267f9c0ef0151e84a1c2a03.

## Premises first (written before reading the Lean or the challenge)

Source: Folland, *Real Analysis*, 2nd ed. (1999), §3.4, printed pp. 97–98
(`literature/books/foundations/Folland1999.pdf`, PDF pages 110–111).

- Setting: Lebesgue measure $m$ on $\mathbb R^n$, $f \in L^1_{loc}$ (complex valued), $B(r,x)$ open balls.
- Theorem 3.18: $\lim_{r\to0} A_rf(x) = f(x)$ for a.e. $x$, where $A_rf(x)$ is the average of $f$ on
  $B(r,x)$.
- Lebesgue set $L_f$: the $x$ with $\lim_{r\to0} m(B(r,x))^{-1}\int_{B(r,x)}|f(y)-f(x)|\,dy = 0$;
  Theorem 3.20: $m(L_f^c) = 0$.
- Theorem 3.21: for every $x \in L_f$ (so a.e. $x$) and every family $\{E_r\}$ shrinking nicely to $x$
  ($E_r \subset B(r,x)$ Borel, $m(E_r) > \alpha\, m(B(r,x))$ with $\alpha>0$ independent of $r$),
  $\lim_{r\to0} m(E_r)^{-1}\int_{E_r}|f(y)-f(x)|\,dy = 0$ and $\lim_{r\to0} m(E_r)^{-1}\int_{E_r}f = f(x)$.
- Quantifiers: the null exceptional set depends only on $f$, not on the family $\{E_r\}$.

The note also cites Evans–Gariepy (2015), §1.7.1 (`literature/books/foundations/EvansGariepy2015.pdf`),
which I read before the Lean: Theorem 1.32 (printed p. 53–54), for a Radon measure $\mu$ on $\mathbb R^n$
and $f \in L^1_{loc}(\mu)$, $\lim_{r\to0}$ of the average of $f$ over $B(x,r)$ is $f(x)$ for $\mu$-a.e. $x$;
Theorem 1.33 (p. 54), for $f \in L^p_{loc}(\mu)$, $1\le p<\infty$, the average of $|f-f(x)|^p$ over
$B(x,r)$ tends to 0 for $\mu$-a.e. $x$. In Evans–Gariepy $B(x,r)$ is the closed ball.

## Source against note

The note's Statement is Theorem 1.32 together with Theorem 1.33 for $p = 1$, specialized to Lebesgue
measure, on closed balls; equivalently Folland's Theorem 3.18 together with Theorems 3.20–3.21 for the
family of balls. Closed and open balls give the same averages for Lebesgue measure (spheres are null),
so Folland's open-ball statement and the note's closed-ball statement coincide.

**Restriction, disclosed.** The note's "Scope" paragraph says plainly that it is a restricted case of the
sources (Lebesgue measure in place of a Radon measure, $p = 1$ only), with an example of what is lost,
and that it does not count as the sources' full result: the stepping-stone ruling of plan.md section 7.
Its Statement is true as written.

**Remarks (not failures; the Fidelity section should be corrected).**
- The Folland citation sentence says the theorem numbers "have not been checked against the book, which
  is not in `literature/`". The book is now in `literature/`, and I checked them: Theorem 3.18 (p. 97)
  is item 1 exactly; item 2 is the statement that a.e. point is in the Lebesgue set, Theorem 3.20
  (p. 98), which should be cited alongside 3.21.
- Folland's Theorem 3.21 is for every family shrinking nicely to $x$, of which balls are one. The Scope
  paragraph describes the restriction relative to Evans–Gariepy but not this one; since it declares the
  note a restricted case of "the sources", nothing is presented as more than it is, but a sentence on
  nicely shrinking families would make the disclosure complete.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.MaximalFunction` and note agree.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | standing | the dimension |
| `[NeZero d]` | standing | $n \ge 1$ |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, "Target spaces": real scalars first) | real in place of complex (Folland) or extended real (Evans–Gariepy) values |
| `hf : LocallyIntegrable f volume` | source | $f \in L^1_{loc}$ for Lebesgue measure |
| Lebesgue measure `volume` in place of a Radon measure | ruled (plan.md section 7, "Restricted statements and project lemmas": a stepping stone) | disclosed in the note's Scope paragraph |
| conclusion item 1: `Tendsto (fun r => ⨍ y in closedBall x r, f y) (𝓝[>] 0) (𝓝 (f x))` | source | Folland 3.18 / Evans–Gariepy 1.32 |
| conclusion item 2: `Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0)` | source | Folland 3.20–3.21 / Evans–Gariepy 1.33 with $p=1$ |
| `∀ᵐ x` | source | for a.e. $x$; the null set depends only on $f$ |

**Junk values.** `⨍` over `closedBall x r` is $\mu(\overline B)^{-1}\int$, and the integral would be 0 if
not integrable; but `LocallyIntegrable` makes $f$ and $\lvert f - f(x)\rvert$ integrable on every
compact ball, and $0 < \mu(\overline B(x,r)) < \infty$ for $r > 0$, $d\ge1$. The filter `𝓝[>] 0` only
uses $r>0$. So both limits are the genuine ones.

**Witnesses.** The exceptional null set depends on $f$ only.

**Vacuity.** Satisfiable: any continuous $f$, e.g. $f = 0$.

**Definitions.** Mathlib only (`LocallyIntegrable`, `setAverage`, `nhdsWithin`).

**Mechanical warnings.** `mfg.py coherence` prints none.

**Readability and weak targets.** Standard; it is the Lebesgue differentiation theorem for balls, the
form used throughout the library, and is disclosed as such.

Verdict: PASS
