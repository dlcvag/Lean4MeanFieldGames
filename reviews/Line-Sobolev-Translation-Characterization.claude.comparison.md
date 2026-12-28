# Fidelity audit (claude) of Line-Sobolev-Translation-Characterization

Auditor: claude (anthropic), 7 December 2026. Note authored by antigravity and codex; this
version, which drops `hp_top : p ≠ ⊤`, was written by codex. This comparison was written before
reading any other system's comparison of this note. It replaces the earlier Claude objection,
which was to the previous version for leaving out $p=\infty$ without a reason.

## Premises from the source

Brezis (2011), checked in `literature/books/foundations/Brezis2011.pdf` as rendered page images
(PDF pp. 217, 221-224), not OCR.

- Standing setting, §8.2, printed p. 202: $I=(a,b)$ open, possibly unbounded, $1\le p\le\infty$.
  Definition: $W^{1,p}(I)=\{u\in L^p(I):\exists g\in L^p(I),\ \int_I u\varphi'=-\int_I g\varphi\
  \forall\varphi\in C_c^1(I)\}$, and $u'=g$ (well defined a.e.). Test class $C_c^1(I)$.
- Proposition 8.3, printed p. 206: $u\in L^p$, $1<p\le\infty$; $u\in W^{1,p}$ iff
  $|\int u\varphi'|\le C\|\varphi\|_{L^{p'}}$ for all $\varphi\in C_c^1(I)$; "Furthermore, we
  can take $C=\|u'\|_{L^p}$". The proof extends $\varphi\mapsto\int u\varphi'$ to a functional
  of norm $\le C$ on $L^{p'}$ ($p'<\infty$) and applies Riesz representation, which is
  isometric, so it also gives $\|u'\|_{L^p}\le C$ (not printed as a separate claim).
- Proposition 8.4, printed p. 207: $u\in L^\infty(I)$ belongs to $W^{1,\infty}(I)$ iff there is
  $C$ with $|u(x)-u(y)|\le C|x-y|$ for a.e. $x,y\in I$. The proof gives the forward bound with
  $C=\|u'\|_{L^\infty}$ via Theorem 8.2, and the converse via
  $|\int u\varphi'|\le C\|\varphi\|_{L^1}$ and Proposition 8.3 (top of p. 208).
- Proposition 8.5, printed p. 208: $u\in L^p(\mathbb R)$, $1<p<\infty$. Equivalent: (i)
  $u\in W^{1,p}(\mathbb R)$; (ii) there is $C$ with $\|\tau_hu-u\|_{L^p(\mathbb R)}\le C|h|$
  for all $h\in\mathbb R$, where $(\tau_hu)(x)=u(x+h)$. "Moreover, one can choose
  $C=\|u'\|_{L^p(\mathbb R)}$ in (ii)." The proof remarks that (i)⇒(ii) also holds for $p=1$;
  (ii)⇒(i) goes through Proposition 8.3 (p. 209).
- Quantifiers: $u$ fixed; $C$ existential, independent of $h$; $h$ ranges over all of
  $\mathbb R$. The constant depends on $u'$ only.

## Source against note

The note states, for $1<p\le\infty$ and $u\in L^p(\mathbb R)$: (1) a weak derivative in $L^p$
exists iff a translation estimate holds for every $h$; (2) any weak derivative $g$ gives the
estimate with $C=\|g\|_p$; (3) any admissible $C$ yields a weak derivative with $\|g\|_p\le C$.

- Finite $p$: (1) and (2) are exactly Proposition 8.5 with its "moreover". (3) is what the
  proof gives through Proposition 8.3; the Fidelity section says the theorem states it
  explicitly.
- $p=\infty$: the note does not present this as Proposition 8.5. Its Fidelity section says it is
  the project's formulation on $\mathbb R$ of Proposition 8.4, explains how the a.e. pairwise
  bound corresponds to the every-$h$ translation bound (Fubini, change of variables, continuity
  of translation in $L^1_{\mathrm{loc}}$), and says the weak-* proof replaces Brezis's duality
  step. That is an accurate account. The duality it cites, $(L^1)^*=L^\infty$, is the correct
  direction, not the trap $(L^\infty)^*=L^1$.
- Endpoint $p=1$ is excluded with a counterexample: $\mathbf 1_{(0,1)}$ has
  $\|\tau_hu-u\|_1=2\min(|h|,1)\le2|h|$ for every $h$, while its distributional derivative
  $\delta_0-\delta_1$ is not in $L^1$. So the equivalence fails at $p=1$, and plan.md sections 7
  and 14 (Endpoints) are met. The endpoint $p=\infty$, where the result holds, is now included,
  which is what the earlier objections asked for.
- Nothing is restricted relative to the source: the domain is $\mathbb R$ as in 8.5, and the
  test class is $C_c^1(\mathbb R)$ as in the definition.

## Note against Lean

Lean `AnalysisBase.Sobolev.line_sobolev_translation_characterization`
(`lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:894`) is identical to the challenge
(`Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.lean:76`). Its `p = ⊤` branch is
`line_sobolev_translation_characterization_top`
(`lean/AnalysisBase/Sobolev/LineTranslationTop.lean:202`). The only signature change from the
previous version is the removal of `hp_top : p ≠ ⊤`, logged in `docs/SPEC_CHANGES.md` (entry of
7 December 2026), and it strengthens the statement.

- Weak derivative: `MemLp g p volume ∧ ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ →
  ∫ u * deriv φ = -∫ g * φ`. On all of $\mathbb R$ with unrestricted `volume`,
  `HasCompactSupport` is compact support, so the test class is $C_c^1(\mathbb R)$, and the trap of
  `HasCompactSupport` on a restricted measure does not arise. `deriv φ` is the true derivative
  because `ContDiff ℝ 1 φ`.
- Translation estimate: `eLpNorm (fun x => u (x + h) - u x) p volume ≤ ENNReal.ofReal (C * |h|)`
  for every `h : ℝ`, that is $\|\tau_hu-u\|_{L^p}\le C|h|$, with `0 ≤ C`.
- Part 2's constant `(eLpNorm g p volume).toReal` is finite since `MemLp g p`, so `toReal` gives
  the true norm $\|g\|_p$ and not a junk 0. Part 3's bound is `eLpNorm g p volume ≤ ofReal C`.
- The note's Statement matches parts (1)-(3) and their quantifiers exactly.

### The endpoint $p=\infty$

- `eLpNorm f ⊤ volume` is `eLpNormEssSup`, the essential supremum in `ℝ≥0∞` (it is `⊤` if $f$
  is not essentially bounded). So the estimate reads
  $\operatorname{ess\,sup}_x|u(x+h)-u(x)|\le C|h|$. It is an essential, not a pointwise,
  supremum, and it does not depend on the representative because translation preserves null
  sets.
- The statement does not claim that $h\mapsto\tau_hu$ is continuous in $L^\infty$ for every
  $u\in L^\infty$, which is false. It claims a Lipschitz bound only for $u$ with a weak
  derivative in $L^\infty$. That is true, because such $u$ has a Lipschitz representative with
  constant $\|u'\|_\infty$ (Theorem 8.2, Proposition 8.4 forward direction), and the essential
  supremum of the difference is at most the pointwise bound for that representative.
- Converse at $\infty$: the bound for every $h$ gives $\|(\tau_hu-u)/h\|_\infty\le C$. A weak-*
  limit point $g$ along $h_n\to0$ satisfies $\|g\|_\infty\le C$, and
  $\int\frac{u(x+h)-u(x)}h\varphi=\int u\frac{\varphi(x-h)-\varphi(x)}h\to-\int u\varphi'$ by
  dominated convergence ($u\in L^\infty$, $\varphi'$ continuous with compact support), which
  identifies $\int u\varphi'=-\int g\varphi$. So all three parts are true at $\infty$ with the
  sharp constant.
- Pairings at $\infty$: $u,g\in L^\infty$, and $\varphi,\varphi'$ are continuous with compact
  support, so both integrals are of integrable functions. No junk zero integral makes the
  identity vacuous.

| Binder or hypothesis | Classification |
|---|---|
| `p : ℝ≥0∞` | source (the exponent: $1<p<\infty$ in Prop. 8.5, $p=\infty$ in Prop. 8.4) |
| `hp : 1 < p` | source (Prop. 8.5's $1<p$; the note gives the counterexample at $p=1$) |
| no `p ≠ ⊤` hypothesis | ruled (docs/SPEC_CHANGES.md, entry of 7 December 2026, rulings R12 and R15; the endpoint is Prop. 8.4) |
| `u : ℝ → ℝ` | source (a real function on $\mathbb R$) |
| `hu : MemLp u p volume` | source ($u\in L^p(\mathbb R)$) |
| part 1 left side, `∃ g, MemLp g p volume ∧ ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → ...` | source ($u\in W^{1,p}(\mathbb R)$ by the definition on p. 202, tests in $C_c^1$) |
| part 1 right side, `∃ C, 0 ≤ C ∧ ∀ h, eLpNorm (u (· + h) - u) p volume ≤ ofReal (C * abs h)` | source (Prop. 8.5 (ii); at $\infty$ the translation form of Prop. 8.4, as the Fidelity section says) |
| part 2, the bound with `(eLpNorm g p volume).toReal` for any weak derivative `g` | source ("one can choose $C=\|u'\|_{L^p}$"; any weak derivative equals $u'$ a.e.) |
| part 3, `∃ g, MemLp g p ∧ eLpNorm g p ≤ ofReal C ∧ weak derivative` | source (the proof of Prop. 8.3, used in 8.4 and 8.5, gives $\|u'\|_p\le C$; proof sketch below) |
| `0 ≤ C` in parts 1 and 3 | typing (the source's $C$ is a nonnegative constant, and `ofReal` would clip a negative one) |

## Constants and witnesses

Part 1: $C$ and $g$ are existential and depend on $u$ only. Part 2: the constant is $\|g\|_p$,
depending only on the given weak derivative, as in the source's "moreover". Part 3: $g$ depends
on $u$ (it is unique a.e.), and $\|g\|_p\le C$. Nothing depends on $h$. This matches the source.

## Proof sketch of part 3 (my own)

Let $q$ be the conjugate exponent. For $\varphi\in C_c^1$,
$|\int u\frac{\varphi(x-h)-\varphi(x)}h|=|\int\frac{u(x+h)-u(x)}h\varphi|\le C\|\varphi\|_q$;
letting $h\to0$ by dominated convergence gives $|\int u\varphi'|\le C\|\varphi\|_q$. The
functional $\varphi\mapsto-\int u\varphi'$ extends from the dense subspace $C_c^1$ of $L^q$
($1\le q<\infty$) to $L^q$ with norm at most $C$, and $(L^q)^*=L^p$ isometrically gives
$g\in L^p$ with $\|g\|_p\le C$ and $\int u\varphi'=-\int g\varphi$. At $p=\infty$, $q=1$, and
$(L^1)^*=L^\infty$ gives $\|g\|_\infty\le C$. So part 3 holds for all $1<p\le\infty$.

## Vacuity and junk values

Satisfiable at every $p$, including $\infty$: $u=0$, $g=0$, $C=0$. A nontrivial example at
$\infty$: $u=\sin$, $g=\cos$, and $\|\tau_hu-u\|_\infty=2|\sin(h/2)|\le|h|$. Neither side of the
equivalence is trivial: for finite $p$ the indicator of $(0,1)$ fails the translation estimate,
and at $\infty$ it does too, since $\|\tau_hu-u\|_\infty=1$ for $0<|h|<1$. Junk values: `toReal`
is applied to a finite `eLpNorm`; the integrals are of integrable functions (an $L^p$ function
times a continuous compactly supported one); `deriv` is of a $C^1$ function; there is no
division. `eLpNorm` needs no measurability hypothesis, and `u (· + h)` is a.e. strongly
measurable as a composition with a measure-preserving map, so the estimate is the true norm.

## Mechanical warnings

The statement uses only Mathlib definitions (`MemLp`, `eLpNorm`, `ContDiff`, `HasCompactSupport`,
`deriv`, the Bochner integral). No project definition, structure or argument-free `Prop` is in
its closure.

## Readability and weak target

Each hypothesis reads in standard language: $1<p\le\infty$ and $u\in L^p(\mathbb R)$. It is the
full Proposition 8.5, now extended to $\infty$ as section 14 asks, and not a lemma standing in
for it.

## Observations (not blocking)

- The note's generated "Formal status" block still prints the old signature with
  `hp_top : p ≠ ⊤`. It lies between the `generated:start` and `generated:end` markers, and the
  tools rewrite it. The Statement, summary and Fidelity sections already say $1<p\le\infty$.
- At $\infty$, the sharp two-sided constants and the every-$h$ form are the project's
  formulation, not printed by Brezis. The note says so, and coverage should count it as the
  $\mathbb R$ case of Proposition 8.4 in translation form, not as a verbatim restatement.

Verdict: PASS
