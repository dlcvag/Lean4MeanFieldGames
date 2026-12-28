# Claude audit: IsClosed-NonnegCone

Auditor: claude (anthropic), 4 December 2026. Fingerprint c07dbf674d9c21cd9589ff43b8a4419dfb99fb0057ee754c69f7d1fa85f65bc0.

## Premises first (written before reading the Lean or the challenge)

No printed source; the note is tagged `project-lemma`. The standard facts about the cone
$P = \{f \in L^p(\mu) : f \ge 0 \ \mu\text{-a.e.}\}$ of a measure space $(\Omega,\mu)$, real scalars,
$1 \le p \le \infty$ (no $\sigma$-finiteness needed):
- $P$ is convex (pointwise a.e. convex combinations of nonnegative functions are nonnegative);
- $P$ is norm closed (an $L^p$-convergent sequence has an a.e. convergent subsequence; for
  $p=\infty$, uniform a.e. convergence);
- hence, by Mazur, $P$ is weakly closed: if $f_n \in P$ and $\ell(f_n) \to \ell(f)$ for all
  $\ell \in (L^p)^*$, then $f \in P$, i.e. $f \ge 0$ a.e. This holds for every $p \in [1,\infty]$, with the
  full dual $(L^p)^*$ (for $p=\infty$ the dual is larger than $L^1$, which only makes weak convergence
  stronger; it would also hold with $L^1$ test functions when $\mu$ is $\sigma$-finite).

## Source against note

No source; project lemma, as the Fidelity section and the `project-lemma` tag say. The note's range
$p \in [1,\infty]$, any measure, matches the premises, including the endpoint $p = \infty$.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.NonnegCone` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | typing | the measurable space |
| `μ : Measure α` | source | any measure |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p$; also what gives `Lp ℝ p μ` its normed topology, so the claim is about the norm topology the note names |
| conclusion: `IsClosed` of the a.e.-nonnegative classes in `Lp ℝ p μ` | source | norm closedness of the cone |

**Proof sketch.** If $f_n \to f$ in $L^p$, $1 \le p < \infty$, a subsequence converges a.e., so
$f \ge 0$ a.e.; for $p = \infty$, $|f_n - f| \le \|f_n - f\|_\infty$ a.e., so again $f \ge 0$ a.e. True.

**Vacuity.** No hypotheses beyond $1 \le p$; e.g. $p = 2$.

**Junk values.** None.

**Definitions.** Mathlib only.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Standard; the full intended fact.

Verdict: PASS
