# Claude audit: Hardy-Littlewood-Strong-Type

Auditor: claude (anthropic), 4 December 2026 (objection); rechecked on 5 December 2026 by claude-audit-a, fingerprint 702cdd61f86643f93db9312c7e9ec904608ec6e0e52cbf4daa6ac874c82d8b4a.

Rechecked on 5 December 2026: the Lean statement and challenge are unchanged; the note's prose was revised (commit f7687982) to address both findings of the 4 December objection, and the verdict is revised below.

## Premises first (written before reading the Lean or the challenge)

Source checked: Folland, *Real Analysis*, 2nd ed. (1999) (`literature/books/foundations/Folland1999.pdf`).

- §3.4, printed p. 96: $Hf(x) = \sup_{r>0} m(B(r,x))^{-1}\int_{B(r,x)}|f|$ for $f \in L^1_{loc}(\mathbb R^n)$,
  Lebesgue measure, open balls. Theorem 3.17 (The Maximal Theorem) is a single statement, the weak
  type $(1,1)$ bound. It has no part (b) and says nothing about $L^p$, $p>1$.
- The strong-type bound is §6.4, printed p. 206, **Corollary 6.35**, derived from the Marcinkiewicz
  interpolation theorem: there is a constant $C > 0$ such that if $1 < p < \infty$ and
  $f \in L^p(\mathbb R^n)$, then $\|Hf\|_p \le C\,\frac{p}{p-1}\,\|f\|_p$. Just before it, Folland notes
  $\|Hf\|_\infty \le \|f\|_\infty$.
- Quantifiers: $C$ depends only on $n$ (one constant for all $p$); the $p$-dependence is the explicit
  factor $p/(p-1)$, which blows up as $p \downarrow 1$ and tends to 1 as $p \to \infty$.

## Source against note

The two findings of the 4 December objection are resolved by the revised note:

1. **Citation.** The Fidelity section now cites Folland, Corollary 6.35, printed p. 206 (checked:
   "There is a constant C > 0 such that if 1 < p < ∞ and f ∈ Lᵖ(ℝⁿ), then ‖Hf‖_p ≤ C p/(p−1) ‖f‖_p"),
   with the $p=\infty$ case from the remark $\|Hf\|_\infty \le \|f\|_\infty$ on the same page, and says
   explicitly that Theorem 3.17 is only the weak type $(1,1)$ bound.
2. **Constant dependence.** The Statement now says plainly "there exists a real constant $C>0$
   (depending only on $p$ and $d$)", and the Fidelity section has a "Disclosed restriction (constant)"
   item saying that Folland's constant is $C_n\,p/(p-1)$ with $C_n$ depending only on the dimension,
   that the Lean statement is weaker, and that this is a restricted case in the sense of section 7 of
   `plan.md`. That meets the three conditions of the stepping-stone ruling (plan.md section 7,
   "Restricted statements and project lemmas", 22 November 2026): the Statement names the restriction
   (a $p$- and $d$-dependent constant, the classical meaning of "strong type $(p,p)$", which is also
   the title), the Statement is true as written (it follows from Corollary 6.35 with
   $C = C_n p/(p-1)$, and with $C=1$ at $p=\infty$), and the Fidelity section says what the source
   states and that this note proves less.

The rest is faithful, as before: the closed-ball, rational-radius supremum equals Folland's $Hf$ (right
continuity of $r \mapsto \int_{\overline B(x,r)}|f|$ and of $r\mapsto\mu(\overline B(x,r))$, spheres
are null, and the supremum over rational radii equals that over all radii by monotone limits from
above); real scalars are a restriction plan.md section 14 allows; the endpoint $p = \infty$ is
included, as section 14 asks; `MemLp` of $Mf$ in `ℝ≥0∞` also certifies a.e. finiteness.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.MaximalFunction` and note agree verbatim
(unchanged since the objection).

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | standing | the dimension |
| `[NeZero d]` | standing | $n \ge 1$ |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 < p` | source | Corollary 6.35's $1<p<\infty$, together with the $p=\infty$ remark |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, "Target spaces": real scalars first) | real in place of complex values; only $\lvert f\rvert$ enters |
| `MemLp f p volume` | source | $f \in L^p(\mathbb R^n)$ |
| the maximal function (rational radii, closed balls, in `ℝ≥0∞`) | source | equals Folland's $Hf$ |
| conclusion `∃ C : ℝ, 0 < C ∧ ∀ f, … MemLp (M f) p ∧ eLpNorm (M f) p ≤ ofReal C * eLpNorm f p` | ruled (plan.md section 7, "Restricted statements and project lemmas") | a disclosed stepping stone: $C$ depends on $p$ and $d$, weaker than $C_n\,p/(p-1)$, and the note says so |

No binder is in excess.

**Constants.** $C$ may depend on $d$ and $p$ only (it is chosen after both and before $f$), as the
Statement says. **Vacuity.** Satisfiable and non-trivial ($f = 0$ satisfies it; nonzero $f$ gives
$Mf>0$ everywhere, so the bound has content). **Junk values.** None: all quantities in `ℝ≥0∞`, ball
measures positive and finite for $r>0$. **Mechanical warnings.** `mfg.py coherence` prints none.

Verdict: PASS
