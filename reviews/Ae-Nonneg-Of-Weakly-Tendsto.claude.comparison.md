# Claude audit: Ae-Nonneg-Of-Weakly-Tendsto

Auditor: claude (anthropic), 4 December 2026. Fingerprint 27257903fdddbc36a02fb7e5b8437d7ad04a3529eb62d3226b37fa44f67ab5c0.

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

No source; project lemma, as the Fidelity section and the `project-lemma` tag say. The note's setting,
any measure and $p \in [1,\infty]$ with weak convergence tested against the full continuous dual of
$L^p(\mu)$, is exactly the premises, including the endpoint $p = \infty$. Testing against the full dual
$(L^\infty)^*$ rather than $L^1$ is the honest notion of weak convergence in $L^\infty$, and the known
trap "scalar duality must not imply $(L^\infty)^* = L^1$" does not arise: the statement never identifies
the dual.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.NonnegCone` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α : Type*`, `[MeasurableSpace α]` | typing | the measurable space |
| `μ : Measure α` | source | any measure |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p$, the normed-space setting needed for the dual |
| `f : ℕ → Lp ℝ p μ` | source | the sequence |
| `hf : ∀ n, 0 ≤ᵐ[μ] f n` | source | each $f_n \ge 0$ a.e. |
| `f₀ : Lp ℝ p μ` | source | the weak limit |
| `hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (φ ∘ f) atTop (𝓝 (φ f₀))` | source | weak convergence $f_n \rightharpoonup f_0$ |
| conclusion `0 ≤ᵐ[μ] f₀` | source | $f_0 \ge 0$ a.e. |

**Proof sketch.** The cone is convex and norm closed (the two companion notes), hence weakly closed by
Hahn–Banach separation (Mazur): if $f_0 \notin P$ there is $\varphi$ and $c$ with
$\varphi(f_0) < c \le \varphi(g)$ for all $g \in P$, contradicting $\varphi(f_n) \to \varphi(f_0)$. True
for all $p \in [1,\infty]$ and every measure.

**Witnesses.** No constants.

**Vacuity.** Satisfiable: $f_n = f_0 = 0$.

**Junk values.** None: no integral; weak convergence is spelled out through `Tendsto`.

**Definitions.** Mathlib's `Lp`, `StrongDual`, `Tendsto`.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Standard language; the full intended fact.

**Known traps.** The $(L^\infty)^*$ trap is avoided, as noted above.

Verdict: PASS
