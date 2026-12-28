# Claude audit: Box-C1-Slice-Holder

Auditor: claude (anthropic), 15 December 2026. Fingerprint 9068932bba883e6bc77254190758dd03e83b05ae58a024cf166ee06ca03cd398.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the sources first, as if
the statement were new.

## Premises first (from the sources)

Brezis (2011), §8.2. Theorem 8.2 (printed p. 204): for $u \in W^{1,p}(I)$, $1 \le p \le \infty$, $I$
bounded or not, there is $\tilde u \in C(\bar I)$ with $u = \tilde u$ a.e. and
$\tilde u(x) - \tilde u(y) = \int_y^x u'(t)\,dt$ for all $x, y \in \bar I$. Theorem 8.8, proof of (6)
(printed p. 213): for $1 < p \le \infty$ and $u$ in the unit ball of $W^{1,p}(I)$,
$|u(x) - u(y)| = |\int_y^x u'| \le \|u'\|_p|x - y|^{1/p'}$ for all $x, y \in I$ (Hölder; the printed
exponent $1/p'$ is $1 - 1/p$). Quantifiers: every $u$, every pair $x, y$; constant one.

Evans (2010), §5.5 (standing $1 \le p < \infty$), Theorem 1 step 1 (printed p. 272) and Theorem 2
step 2 (printed p. 274): FTC along the normal direction for traces, with unspecified constants and the
full gradient.

Neither source prints a slice-difference estimate on a box.

## Source against note

The note is tagged `project-lemma` and its Fidelity section says the box estimate "is not a verbatim
theorem from either source", only adapted from Brezis's fibrewise argument; so plan.md section 7
(Restricted statements and project lemmas) applies, with my own sketch below. $C^1$ on a box (rather
than Sobolev classes) is named in the title. The endpoint $p = \infty$ is covered by Brezis 8.8 (6) in
one dimension and is extended here with reason (R12). The case $p = 1$ is included and the note says
plainly that it gives no Hölder modulus there.

**Proof sketch (my own).** For $y \in Q_i$ and $s, t \in [a_i, b_i]$, the line
$r \mapsto u(\iota_i(r,y))$ is $C^1$, so $|u(\iota_i(s,y)) - u(\iota_i(t,y))| \le
\int_{[s\wedge t, s\vee t]}|\partial_i u(\iota_i(r,y))|dr \le |s-t|^{1-1/p}(\int_{a_i}^{b_i}
|\partial_i u(\iota_i(r,y))|^p dr)^{1/p}$ by Hölder and enlarging the interval. Raising to the $p$th
power and integrating over $Q_i$ (Tonelli, $Q \cong [a_i,b_i] \times Q_i$) gives the claim for
$p < \infty$. For $p = \infty$: the mean value theorem gives $|s - t|\sup_Q|\partial_i u|$; if a
transverse side is $0$ the left side is $0$ ($Q_i$ null); otherwise $Q$ has positive measure in every
relatively open subset, so the sup is the essential sup. Degenerate cases: if $a_i = b_i$ then $s = t$
and the left side is $0$; at $p = 1$ the factor is $|s-t|^0 = 1$, also when $s = t$. True for every
$1 \le p \le \infty$.

## Note against Lean

Lean `AnalysisBase.Sobolev.box_c1_slice_holder`, challenge
`Challenges.AnalysisBase.Sobolev.BoxTrace` (`Challenges/AnalysisBase/Sobolev/BoxTrace.lean`): the
challenge signature is the note's generated signature. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `n : ℕ` | ruled (plan.md section 7, Restricted statements and project lemmas) | box dimension $n+1$; Brezis's result is one-dimensional |
| `a b : Fin (n + 1) → ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | box corners |
| `hab : a ≤ b` | source | bounded interval in each coordinate; degenerate sides allowed |
| `i : Fin (n + 1)` | ruled (plan.md section 7, Restricted statements and project lemmas) | the direction of the one-dimensional argument |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | source | Brezis 8.2 has $1 \le p \le \infty$; 8.8 (6) has $1 < p \le \infty$, and $p = 1$ is the trivial factor-one case, proved in the sketch |
| `u : (Fin (n + 1) → ℝ) → ℝ` | source | real-valued function |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | ruled (plan.md section 7, Restricted statements and project lemmas) | $C^1$ near the closed box in place of $W^{1,p}$, a stepping stone named in the title |
| `s t : ℝ` | source | the two points $x, y$ of Brezis's increment |
| `hs : s ∈ Icc (a i) (b i)` | source | $x \in \bar I$ |
| `ht : t ∈ Icc (a i) (b i)` | source | $y \in \bar I$ |

**Note against Lean, in detail.** The left side is the `eLpNorm` over $Q_i$ (`Icc (a ∘ i.succAbove)
(b ∘ i.succAbove)`, product Lebesgue, mass one when $n = 0$) of $y \mapsto u(\iota_i(s,y)) -
u(\iota_i(t,y))$. `ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)` is $|s-t|^{1-1/p}$, equal to $1$ at $p = 1$
(`rpow_zero`, also for base $0$) and to $|s - t|$ at $p = \top$ (`toReal ⊤ = 0`). `fderiv ℝ u x
(Pi.single i 1)` is $\partial_i u(x)$; the right norm is over $Q$. Quantifiers (every unordered pair
$s, t$), the exponent range and the degenerate cases match the Statement.

**Constants and witnesses.** Constant one and the explicit factor $|s - t|^{1 - 1/p}$, matching
Brezis's $|x - y|^{1/p'}$.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (any $C^1$ $u$, e.g. $u(x) = x_i$).
- Junk values: `fderiv` only on the box, where it is genuine; no Bochner integral or division; the
  `rpow` conventions at exponent $0$ are stated in the note ($0^0 = 1$) and give a true bound.
- Definitions: only Mathlib's.
- Readability: standard.
- Weak target: not a stand-in; a stated project lemma.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
