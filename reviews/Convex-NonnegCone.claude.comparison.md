# Claude audit: Convex-NonnegCone

Auditor: claude (anthropic), 4 December 2026. Fingerprint bb0a06d3857279211c94d22e397a6333cbb03f3c3b1e14b3a20c0c1414227ebf.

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

No source; the Fidelity section says plainly that this is a project lemma, and the front matter has the
`project-lemma` tag. The note states convexity for every $p \in [0,\infty]$, not only $[1,\infty]$. That
drops a restriction rather than adding a hypothesis, and the statement stays true: for $p \in (0,1)$,
$L^p(\mu)$ is still a real vector space of a.e.-classes, and for $p = 0$ the note states (Fidelity) that
`Lp ℝ 0 μ` is the space of all a.e.-strongly-measurable classes, which is the usual meaning of
$L^0(\mu)$, so the Statement is true as mathematics and not merely by a Lean convention. Convexity is a
purely algebraic property of the cone inside the vector space, so the extra exponents cost nothing in
readability.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.NonnegCone` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | typing | the measurable space |
| `μ : Measure α` | source | any measure, as in the premises |
| `p : ℝ≥0∞` | source | any exponent; no hypothesis is imposed, and the claim holds for each (sketch below) |
| the set of a.e.-nonnegative classes in `Lp ℝ p μ` | source | the a.e.-nonnegative cone |
| conclusion `Convex ℝ …` | source | convexity in the real vector space `Lp ℝ p μ` |

**Proof sketch.** If $f, g \ge 0$ a.e. and $a, b \ge 0$, then the class $af + bg$ has a representative
equal a.e. to $a f(x) + b g(x) \ge 0$ (coercion of a sum in `Lp` agrees a.e. with the pointwise sum),
on the intersection of two full-measure sets. True for every $p$.

**Vacuity.** No hypotheses; the cone is nonempty (contains 0) and nontrivial, e.g. the constant 1 for a
finite $\mu$.

**Junk values.** None: the membership predicate uses the a.e. class, so the choice of representative
does not matter, and no integral or derivative appears.

**Definitions.** Mathlib's `Lp`, `Convex`, `Filter.EventuallyLE`.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Standard language; the full intended fact.

Verdict: PASS
