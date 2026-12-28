# Claude audit: Box-C1-Poincare-Face

Auditor: claude (anthropic), 15 December 2026. Fingerprint ae1a79395b0cffef0ae5bbc8b5b4efb53ed014c606169e336fd2bf6f32395c40.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new.

## Premises first (from the source)

Brezis (2011), §8.3, Proposition 8.13 (Poincaré's inequality), printed p. 218. Setting of §8.3:
$1 \le p < \infty$, $I$ an interval, $W^{1,p}_0(I)$ the closure of $C^1_c(I)$ in $W^{1,p}(I)$.
Statement: if $I$ is bounded, there is $C$ (depending on $|I|$) with
$\|u\|_{W^{1,p}(I)} \le C\|u'\|_{L^p(I)}$ for all $u \in W^{1,p}_0(I)$. Proof, with $I = (a,b)$:
since $u(a) = 0$, $|u(x)| = |\int_a^x u'| \le \|u'\|_{L^1}$, so $\|u\|_{L^\infty} \le \|u'\|_{L^1}$, and
Hölder finishes. Only the left endpoint value $u(a) = 0$ is used in the estimate. Quantifiers: every
$u$; one constant depending on $|I|$ (and $p$).

The source prints no box estimate.

## Source against note

The note is tagged `project-lemma`; its Fidelity section says the box estimate is a consequence of the
one-endpoint argument in the proof of Proposition 8.13, applied on coordinate lines and integrated,
"not itself a theorem stated there", and that only an $L^p$ norm is controlled. So plan.md section 7
(Restricted statements and project lemmas) applies, with my own proof sketch below. The restriction
to $C^1$ functions on a box is named in the title. The endpoint $p = \infty$ is the project's extension,
with reason given (R12; plan.md section 14, Exponents).

**Proof sketch (my own).** Let $\ell = b_i - a_i$. If any side of $Q$ has length $0$, $Q$ is Lebesgue
null and both sides are $0$. Otherwise, for $x \in Q$ write $x = \iota_i(x_i, y)$; the line
$r \mapsto u(\iota_i(r,y))$ is $C^1$ on $[a_i,b_i]$ and vanishes at $r = a_i$ by the face hypothesis
(as $y \in Q_i$). So $|u(x)| \le \int_{a_i}^{b_i}|\partial_i u(\iota_i(r,y))|dr
\le \ell^{1-1/p}(\int_{a_i}^{b_i}|\partial_i u(\iota_i(r,y))|^p dr)^{1/p}$. Raise to the $p$th power and
integrate over $x_i \in [a_i,b_i]$ (factor $\ell$) and $y \in Q_i$ (Tonelli): $\|u\|_p^p \le
\ell\cdot\ell^{p-1}\|\partial_i u\|_p^p$, i.e. $\|u\|_{L^p(Q)} \le \ell\|\partial_i u\|_{L^p(Q)}$. For
$p = \infty$: $|u(x)| \le (x_i - a_i)\sup_Q|\partial_i u| \le \ell\|\partial_i u\|_{L^\infty(Q)}$, since
$\partial_i u$ is continuous on $Q$ and relatively open subsets of a nondegenerate box have positive
measure. So the statement is true for every $1 \le p \le \infty$.

## Note against Lean

Lean `AnalysisBase.Sobolev.box_c1_poincare_face`, challenge
`Challenges.AnalysisBase.Sobolev.BoxPoincare` (`Challenges/AnalysisBase/Sobolev/BoxPoincare.lean`):
the challenge signature matches the note's generated block. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `n : ℕ` | ruled (plan.md section 7, Restricted statements and project lemmas) | dimension $n+1$ of the box; the source is one-dimensional |
| `a b : Fin (n + 1) → ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | box corners, generalizing the interval $(a,b)$ |
| `hle : a ≤ b` | source | bounded interval in each coordinate; zero sides allowed and give $0 \le 0$ |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | ruled (pending_decisions.md, R12; plan.md section 14, Exponents) | source has $1 \le p < \infty$; $p = \infty$ added with reason, proved in the sketch |
| `u : (Fin (n + 1) → ℝ) → ℝ` | source | real-valued function |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (plan.md section 7, Restricted statements and project lemmas) | $C^1$ near the closed box in place of $W^{1,p}_0$, a stepping stone named in the title |
| `i : Fin (n + 1)` | ruled (plan.md section 7, Restricted statements and project lemmas) | the coordinate along which the one-dimensional argument runs |
| `hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0` | source | $u(a) = 0$, the only boundary condition the source's proof uses, on every coordinate line |

**Note against Lean, in detail.** The face hypothesis says exactly $u = 0$ on $\{x \in Q : x_i = a_i\}$,
pointwise, as the Statement says. `ENNReal.ofReal (b i - a i)` is $\ell$, the same for every $p$, and
`fderiv ℝ u x (Pi.single i 1)` is $\partial_i u(x)$. Both norms are `eLpNorm` over
`volume.restrict (Icc a b)`. The Statement's "C¹ on an open neighbourhood of $Q$" is equivalent to
`ContDiffAt ℝ 1 u x` at each point of $Q$ (the union of the neighbourhoods is open). Quantifiers,
exponent range, endpoints and degenerate sides agree.

**Constants and witnesses.** The constant is explicit, $b_i - a_i$, independent of $p$, $u$, $n$ and
the other sides; the source's constant depends on $|I|$, which this matches.

## Vacuity, junk values, definitions

- Vacuity: satisfiable, e.g. $u = 0$; also nontrivial instances such as $u(x) = x_i - a_i$.
- Junk values: `fderiv` is used only on the box, where it is the true derivative. No Bochner integral
  or division occurs. Both sides are finite by continuity on a compact box.
- Definitions: only Mathlib's.
- Readability: every hypothesis is standard.
- Weak target: not a stand-in; a stated project lemma, the source's theorem is not claimed.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
