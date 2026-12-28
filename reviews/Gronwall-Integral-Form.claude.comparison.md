# Claude audit: Gronwall-Integral-Form

Auditor: claude (anthropic), worker claude-audit-a, 5 December 2026. Fingerprint
b601226253b1c6696972a993181378e7cb218500fd4453a34263df0833b50d6a.

## Premises first (written from the source before reading the Lean or the challenge)

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011),
`literature/books/foundations/Brezis2011.pdf`, §7.2, Theorem 7.3 (Cauchy–Lipschitz–Picard) and its
proof, printed p. 185.

- Theorem 7.3: $E$ Banach, $F : E \to E$ Lipschitz with constant $L$; for every $u_0$ there is a unique
  $u \in C^1([0,\infty); E)$ with $u' = Fu$, $u(0) = u_0$.
- Uniqueness step: for two solutions, $\varphi(t) = \|u(t) - \bar u(t)\|$ is continuous, non-negative and
  satisfies $\varphi(t) \le L\int_0^t\varphi(s)\,ds$ for all $t \ge 0$, "and consequently $\varphi\equiv0$".
  This is the case $C = 0$, $a = 0$ of Grönwall's inequality; no general statement is printed.
- So the note's statement is not printed in the source; the note declares itself a project lemma
  (tag `project-lemma`, and "No source prints this statement; it is a project lemma, and the Brezis
  passage cited above is background only"), with the Brezis citation checked at the stated place. The
  statement must be checked by my own proof sketch.

## Proof sketch (independent)

Let $a \le t \le b$ (if $a > b$ the statement is vacuous). $\varphi$ is continuous on $[a,b]$, so
$I(s) = \int_a^s\varphi$ is $C^1$ on $[a,b]$ with $I' = \varphi \le C + LI$. Then
$(e^{-L(s-a)}I(s))' = e^{-L(s-a)}(\varphi - LI) \le Ce^{-L(s-a)}$; integrating from $a$ to $t$ gives
$e^{-L(t-a)}I(t) \le C\int_a^t e^{-L(s-a)}ds$, i.e. $I(t) \le C(e^{L(t-a)}-1)/L$ for $L > 0$ (and
$I(t) \le C(t-a)$ for $L = 0$, irrelevant since then the hypothesis reads $\varphi \le C$ directly).
Multiplying by $L \ge 0$, $\varphi(t) \le C + LI(t) \le C + C(e^{L(t-a)} - 1) = Ce^{L(t-a)}$. No sign
condition on $C$ or $\varphi$ is used; $L \ge 0$ is used when multiplying. The statement is true for all
real $C$, and it contains Brezis's uniqueness step ($C = 0$).

## Source against note

The note is an honest project lemma: it says what Brezis prints (the special case $C = 0$, $\varphi\ge0$)
and that the general statement is not printed. Its vacuity remarks are correct: $\varphi(t) = Ce^{L(t-a)}$
satisfies the hypothesis with equality, and the constant counterexample ($a=0$, $b=1$, $L=1$, $C=-1$,
$\varphi\equiv-1$: $-1 \le -2$ fails) is right.

## Note against Lean

Lean statement and challenge `Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz` agree verbatim (the
Lean binds `t` before `t ∈ Icc a b`, the challenge writes `∀ t ∈ Icc a b`, which is the same
proposition); the note's Statement matches.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `φ : ℝ → ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; Brezis's $\varphi$, defined on $\mathbb R$ for typing, only $[a,b]$ matters |
| `a b C L : ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; interval, constant and rate |
| `hL : 0 ≤ L` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; needed (Lipschitz constant) |
| `hφ : ContinuousOn φ (Icc a b)` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; Brezis's $\varphi$ is continuous |
| `hbound : ∀ t ∈ Icc a b, φ t ≤ C + L * ∫ s in a..t, φ s` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; generalizes Brezis's inequality ($C = 0$) |
| conclusion `∀ t ∈ Icc a b, φ t ≤ C * exp (L * (t - a))` | ruled (plan.md section 7, "Restricted statements and project lemmas") | project lemma; proved in the sketch above |

No binder is in excess.

**Constants.** None existential. **Vacuity.** Hypotheses satisfiable for every $C$ and $L \ge 0$ by
$\varphi = Ce^{L(\cdot-a)}$; the conclusion is sharp there. **Junk values.** The interval integral is
of a function continuous on $[a,t] \subseteq [a,b]$, hence genuine; no division. **Mechanical
warnings.** `mfg.py coherence` prints none for this statement.

Verdict: PASS
