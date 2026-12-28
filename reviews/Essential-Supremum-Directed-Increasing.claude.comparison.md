# Claude audit: Essential-Supremum-Directed-Increasing

Auditor: claude (anthropic), 4 December 2026. Fingerprint dda1d9fda554574921f174779ee7bd243bf1c3dbe6d636cafc8019860c35fdb8.

## Premises first (written before reading the Lean or the challenge)

Source: Bogachev, *Measure Theory*, Vol. I (2007), §4.7(i), Theorem 4.7.1, printed pp. 277–278
(`literature/books/foundations/Bog07-Vol1.pdf`).

- Setting: a measure space $(X, \mathcal A, \mu)$ with $\mu$ $\sigma$-finite. $\mathcal L^0(\mu)$ is the set of real
  $\mu$-measurable functions, ordered by $f \le g$ iff $f(x) \le g(x)$ $\mu$-a.e.
- Statement: $\mathcal L^0(\mu)$ and $L^0(\mu)$ are complete lattices in that order (every subset with an upper
  bound has a supremum). Moreover, for every $F \subset \mathcal L^0(\mu)$ with an upper bound $h$ (itself in
  $\mathcal L^0$), there is an at most countable $\{f_n\} \subset F$ with $f \le \sup_n f_n \le h$ a.e. for all
  $f \in F$.
- Quantifiers: $F$ arbitrary (any cardinality), $h$ an arbitrary measurable upper bound; the countable
  subfamily is independent of $h$ in the proof (it depends only on $F$), and $\sup_n f_n$ is therefore the
  a.e. least upper bound.
- Proof's construction (not the printed statement): close $F$ under finite maxima, choose $g_n$ whose
  integrals approach the supremum, and pass to the increasing sequence $\max(g_1,\dots,g_n)$; the
  supremum is the pointwise limit of this increasing sequence.

## Source against note

The note's Fidelity section cites Bogachev's Theorem 4.7.1 (and the Gomes–Üçer lemma as the identified
use) and discloses each difference from the printed statement:

- **Extended-real values, no upper bound assumed.** Bogachev's functions are real and the family has an
  upper bound $h$. The note takes values in $[-\infty,\infty]$, where every family has an upper bound
  ($+\infty$), so the bound hypothesis disappears. This is a generalization; plan.md section 14
  ("Several sources": the weakest hypotheses and the strongest conclusion, stated readably; measure
  theory in general measures) allows it, and I check its truth below.
- **The least-upper-bound property against every $h$, measurable or not.** Stronger than Bogachev's
  "$\sup_n f_n \le h$" for measurable upper bounds, and true (sketch below).
- **Measurability.** Bogachev uses $\mu$-measurable functions (measurable for the completed
  $\sigma$-algebra); the note asks for measurability for the given $\sigma$-algebra. This is a
  restriction that loses nothing: replacing each $f_i$ by a measurable a.e.-modification changes none
  of the a.e. conclusions, and $g$ is measurable in either reading.

**Proof sketch of the generalization.** Let $\theta = \arctan$ extended to an order isomorphism of
$[-\infty,\infty]$ onto $[-\pi/2,\pi/2]$. The family $\theta \circ f_i$ is real valued, measurable and
bounded by the constant $\pi/2$, so Theorem 4.7.1 gives a countable $\{i_n\}$ with
$\theta \circ f_i \le \sup_n \theta \circ f_{i_n}$ a.e. for all $i$; applying $\theta^{-1}$, which
commutes with suprema, gives $f_i \le g := \sup_n f_{i_n}$ a.e. (For an empty index set take
$g \equiv -\infty$.) $g$ is a countable supremum of measurable functions, hence measurable. If
$f_i \le h$ a.e. for every $i$, with $h$ arbitrary, then in particular $f_{i_n} \le h$ off a null set
$N_n$, so $g \le h$ off $\bigcup_n N_n$, a null set: no measurability of $h$ is used. So the generalized
statement is true.

The note is a consequence of Theorem 4.7.1 that Bogachev does not print, and its Fidelity section says
so ("a consequence of the theorem, not a printed statement"), naming the step of the proof it comes
from (passing to $\max(g_n, g_{n-1})$). Its proof:

**Proof sketch of the increasing sequence.** Take $u$ from the countable realization, $g = \sup_n
f_{u(n)}$. Set $v(0) = u(0)$ and, by upward directedness, choose $v(n+1)$ with
$f_{v(n)} \le f_{v(n+1)}$ and $f_{u(n+1)} \le f_{v(n+1)}$ a.e. Off a countable union of null sets,
$f_{v(n)}(x)$ is nondecreasing, $f_{v(n)}(x) \ge f_{u(n)}(x)$, and $f_{v(n)}(x) \le g(x)$ (since every
$f_i \le g$ a.e.). Hence $\sup_n f_{v(n)}(x) = g(x)$ there, and a nondecreasing sequence in
$[-\infty,\infty]$ converges to its supremum. True.

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.EssentialEnvelope` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α ι : Type*` | typing | carrier and index type |
| `[MeasurableSpace α]` | typing | the $\sigma$-algebra |
| `μ : Measure α` | source | the measure |
| `[SigmaFinite μ]` | source | Bogachev's σ-finite measure |
| `[Nonempty ι]` | typing | needed for `v : ℕ → ι` |
| `f : ι → α → EReal` | ruled (plan.md section 14, "Several sources") | extended-real values; proof sketch above |
| `hf : ∀ i, Measurable (f i)` | source | measurability |
| `hdir : ∀ i j, ∃ k, f i ≤ᵐ[μ] f k ∧ f j ≤ᵐ[μ] f k` | source | upward directedness in the a.e. order; printed in the source's proof (p. 277), where the family $G$ is closed under finite maxima and so is upward directed, and the proof passes to an increasing sequence in it |
| conclusion `∃ v g, Measurable g ∧ … ∧ (∀ n, f (v n) ≤ᵐ[μ] f (v (n+1))) ∧ ∀ᵐ x, Tendsto (f (v ·) x) atTop (𝓝 (g x))` | source | supremum in the a.e. order, realized by an a.e.-increasing sequence from the family converging a.e. |

**Witnesses.** $v$ and $g$ depend on $f$ and the null sets of $\mu$ only.

**Vacuity.** Satisfiable: $\iota = \mathbb N$, $f_n(x) = -1/(n+1)$ constants (directed), $g \equiv 0$.

**Junk values.** None.

**Definitions.** Mathlib only.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Remark (not a failure).** Since Bogachev prints this case only inside his proof, the note is close to a project lemma; its Fidelity section says plainly that it is not a printed statement, which is what the rule protects. Adding the `project-lemma` tag would help a person find it.

**Readability and weak targets.** Standard language. The note is a disclosed consequence, not a stand-in
for Theorem 4.7.1, which the two companion notes state.

Verdict: PASS
