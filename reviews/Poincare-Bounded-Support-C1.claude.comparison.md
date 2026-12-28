# Claude audit: Poincare-Bounded-Support-C1

Auditor: claude (anthropic), 15 December 2026. Fingerprint 4172d714f6305859912dc537948ff83c136bbb5b56fc96774b1becdaceb8a732.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new. Any earlier Claude comparison of this note was not read; this one replaces it.

## Premises first (from the source)

Brezis (2011), §9.4, Corollary 9.19 (Poincaré's inequality), printed p. 290: suppose $1 \le p < \infty$
and $\Omega$ is a bounded open set (of $\mathbb R^N$; Chapter 9's standing $N \ge 1$). Then there is a
constant $C$, depending on $\Omega$ and $p$, with $\|u\|_{L^p(\Omega)} \le C\|\nabla u\|_{L^p(\Omega)}$ for
all $u \in W^{1,p}_0(\Omega)$, the closure of $C^1_c(\Omega)$ in $W^{1,p}(\Omega)$. Remark 21: also for
$\Omega$ of finite measure or with bounded projection on an axis. No regularity or connectedness of
$\Omega$. Quantifier order: $\exists C$ after fixing $\Omega, p$; then $\forall u$.

## Source against note

The note restricts the function class to $C^1$ functions with compact topological support in $U$, a
dense subclass of $W^{1,p}_0(U)$ (the defining one), and says so in its title, Statement and Fidelity
section ("it does not assert the result for arbitrary weakly differentiable functions with zero
boundary values"): a stepping stone under plan.md section 7 (Restricted statements and project
lemmas). It adds $p = \infty$, saying why (the source states $p < \infty$; the endpoint is the project's;
plan.md section 14, Exponents asks for it). Quantifier order and the constant's dependence match.

**Proof sketch (my own) for the added endpoint and the whole range.** If $U = \emptyset$ both sides are
$0$. Otherwise $U \subset \{|x_1 - x^0_1| < D\}$ with $D = \operatorname{diam} U$, $x^0 \in U$. For
$u \in C^1$ with $\operatorname{tsupport} u \subseteq U$, and $x$ in the slab, $u$ vanishes at the point
$x + te_1$ just outside the slab, with $|t| \le 2D + 1$, so
$|u(x)| \le \int |\partial_1 u|$ over a segment of length $\le 2D+1$ on the line through $x$. For $p < \infty$,
Hölder and integration over the transverse coordinates give $\|u\|_p \le (2D+1)\|\partial_1 u\|_p \le
(2D+1)\|Du\|_p$. For $p = \infty$, $|u(x)| \le (2D+1)\sup|Du|$, and $\sup|Du| = \|Du\|_{L^\infty(U)}$
because $Du$ is continuous, vanishes off $\operatorname{tsupport} u \subseteq U$, and $U$ is open, so
Lebesgue measure charges every nonempty relatively open subset of $U$. Hence the statement is true for
every $1 \le p \le \infty$ with $C = 2D + 1 > 0$.

## Note against Lean

Lean `AnalysisBase.Sobolev.poincare_bounded_support_c1`, challenge
`Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`
(`Challenges/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean:60`), the same signature as the note's
generated block. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `n : ℕ` | source | dimension $N$ |
| `hn : 0 < n` | standing | Brezis's $\mathbb R^N$ has $N \ge 1$; the note shows the statement fails for $n = 0$ ($u = 1$) |
| `U : Set (EuclideanSpace ℝ (Fin n))` | source | $\Omega$ |
| `hU_open : IsOpen U` | source | $\Omega$ open |
| `hU_bdd : Bornology.IsBounded U` | source | $\Omega$ bounded |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | ruled (plan.md section 14, Exponents) | source has $1 \le p < \infty$; $p = \infty$ added with reason in the note, proved in the sketch |
| conclusion `∃ C : ℝ, 0 < C ∧ …` | source | a constant depending on $\Omega, p$ (positivity is harmless) |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` | source | real-valued $u$ |
| `ContDiff ℝ 1 u` | ruled (plan.md section 7, Restricted statements and project lemmas) | $C^1$ in place of $W^{1,p}_0$, named in the title |
| `HasCompactSupport u` | source | compact support, as in $C^1_c(\Omega)$; implied by the next hypothesis and boundedness |
| `tsupport u ⊆ U` | source | support inside $\Omega$, the $C^1_c(\Omega)$ condition (not the `restrict` trap) |

**Note against Lean, in detail.** Both norms are `eLpNorm` on `volume.restrict U`; the right side is
`eLpNorm (fderiv ℝ u) p`, the operator norm of $Du(x)$ on Euclidean space, which is the Euclidean norm
of $\nabla u(x)$ as the Statement says. `ENNReal.ofReal C` with $C > 0$ is $C$. Quantifier order
($\exists C$ then $\forall u$, with $n, U, p$ fixed) is the Statement's and the source's.

**Constants and witnesses.** $C$ may depend on $n, U, p$ only, matching "depending on $\Omega$ and $p$".
It does not depend on $u$.

## Vacuity, junk values, definitions

- Vacuity: satisfiable; e.g. $U$ the unit ball and $u$ a $C^1$ bump supported in the half ball.
- Junk values: `fderiv` of a $C^1$ function is genuine; no Bochner integral or division occurs.
- Definitions: only Mathlib's.
- Readability: standard.
- Weak target: a stepping stone, named as such; not presented as Corollary 9.19 itself.
- Known traps: support is stated with `tsupport u ⊆ U`, not `HasCompactSupport` on the restricted
  measure, so the $C_c(U)$ trap is avoided.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
