# Claude audit: Hardy-Littlewood-Weak-Type

Auditor: claude (anthropic), 4 December 2026. Fingerprint 716f40efd791e93326dbd9707a07c579b696bbced366cb0e5d25b1f946a3d90d.

## Premises first (written before reading the Lean or the challenge)

Source: Folland, *Real Analysis*, 2nd ed. (1999), §3.4, printed p. 96
(`literature/books/foundations/Folland1999.pdf`, PDF page 109).

- Setting: Lebesgue measure $m$ on $\mathbb R^n$; complex-valued functions; $B(r,x)$ the open ball.
- Definition: for $f \in L^1_{loc}$, $Hf(x) = \sup_{r>0} m(B(r,x))^{-1}\int_{B(r,x)}|f(y)|\,dy$; Folland
  notes $Hf$ is measurable (its superlevel sets are open, by Lemma 3.16).
- Theorem 3.17 (The Maximal Theorem; one statement, no parts): there is $C>0$ such that for all
  $f \in L^1$ and all $\alpha > 0$, $m(\{Hf > \alpha\}) \le \frac{C}{\alpha}\int|f|$. $C$ depends only on $n$:
  the proof gives $C = 3^n$.

## Source against note

The note states Theorem 3.17 with: closed balls in place of open balls, the supremum over positive
rational radii, real-valued $f$, the explicit constant $5^d$, the inequality in the form
$t\,\mu\{t < Mf\} \le 5^d\|f\|_1$ for every $t \in [0,\infty]$, and in addition a.e. strong
measurability of $Mf$.

- **Same maximal function.** For fixed $x$, $r \mapsto \int_{\overline B(x,r)}|f|$ and
  $r \mapsto \mu(\overline B(x,r))$ are right continuous (continuity from above), so the supremum of
  closed-ball averages over rational $r$ equals that over all real $r>0$; and closed and open balls
  differ by a sphere, which is Lebesgue-null, so the averages agree. Hence $Mf = Hf$ everywhere.
- **Constant.** $5^d$ is a valid choice of Folland's $C$ (depending only on the dimension), weaker than
  the $3^n$ of his proof but exactly what the Vitali $5r$ lemma gives; it is explicit, and the
  dependence matches the source.
- **$t$ range.** $t \in (0,\infty)$ is the source's; $t = 0$ and $t = \infty$ are trivial
  ($0\cdot\mu(\cdot)=0$, and $\{\infty < Mf\} = \emptyset$), not junk-dependent.
- **Real scalars.** A restriction from complex $f$; only $|f|$ enters, so nothing is lost, and plan.md
  section 14 puts real scalars first.
- **Measurability** is Folland's remark before the theorem.

**Citation (not a failure, should be corrected).** The Fidelity section cites "Theorem 3.17(a)"; Folland's
Theorem 3.17 has no parts, and the statement is the whole theorem. It also says the citation "has not
been checked against the book, which is not in `literature/`"; the book is now in `literature/`, and
I checked it: Theorem 3.17, printed p. 96, is this statement. Both sentences should be updated, but
neither changes what is stated.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.MaximalFunction` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | standing | the dimension $n$ |
| `[NeZero d]` | standing | $n \ge 1$, Folland's $\mathbb R^n$ |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, "Target spaces": real scalars first) | real in place of complex values; only $\lvert f\rvert$ enters |
| `hf : MemLp f 1 volume` | source | $f \in L^1$ |
| the maximal function `⨆ r : {r : ℚ // 0 < r}, (volume (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, ‖f y‖ₑ` | source | equals Folland's $Hf$ (argument above) |
| conclusion `AEStronglyMeasurable …` | source | Folland's measurability remark |
| conclusion: for every `t`, `t` times the volume of the set where `M f` exceeds `t` is at most `ofReal (5 ^ d) * eLpNorm f 1 volume` | source | Theorem 3.17 with $C = 5^d$ |

**Constants.** $5^d$ depends only on $d$, as Folland's $C$ depends only on $n$.

**Vacuity.** Satisfiable: $f = 0$, or $f$ the indicator of the unit cube.

**Junk values.** All in `ℝ≥0∞`: `(volume (closedBall x r))⁻¹` is the reciprocal of a positive finite
number for $r>0$, $d\ge1$, so no division-by-zero default; the lower integral never defaults.

**Definitions.** Written inline from Mathlib primitives; no project definition.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Standard; it is the full Maximal Theorem.

Verdict: PASS
