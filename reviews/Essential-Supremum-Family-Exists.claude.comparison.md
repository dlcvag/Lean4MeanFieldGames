# Claude audit: Essential-Supremum-Family-Exists

Auditor: claude (anthropic), 4 December 2026. Fingerprint e058a40deee821caf5bc740986e959d40b832bcc806b5aada5b881a72c6c43e3.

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

## Note against Lean

Lean statement, challenge `Challenges.AnalysisBase.Lp.EssentialEnvelope` and note agree verbatim.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `α ι : Type*` | typing | carrier and index type (any cardinality, possibly empty) |
| `[MeasurableSpace α]` | typing | the $\sigma$-algebra |
| `μ : Measure α` | source | the measure |
| `[SigmaFinite μ]` | source | Bogachev: "a measure space with a σ-finite measure" |
| `f : ι → α → EReal` | ruled (plan.md section 14, "Several sources") | extended-real values in place of real values with an upper bound; proof sketch above |
| `hf : ∀ i, Measurable (f i)` | source | Bogachev's $\mu$-measurability, in its measurable form (see above) |
| conclusion `∃ g, Measurable g ∧ (∀ i, f i ≤ᵐ[μ] g) ∧ ∀ h, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h` | source | the supremum in the a.e. order (completeness of the lattice) |

**Witnesses.** $g$ depends on $f$ and on $\mu$ only through its null sets; unique up to a.e. equality
by the least-upper-bound property, as in the source.

**Vacuity.** Satisfiable: any $\sigma$-finite $\mu$ and $f_i \equiv 0$; the empty index set also works
($g \equiv -\infty$).

**Junk values.** None: `EReal` suprema are genuine (a complete lattice), no integrals or divisions.

**Definitions.** Mathlib only (`EReal`, `Measurable`, `EventuallyLE`).

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Standard language; this is the essential-supremum (completeness)
half of Theorem 4.7.1 in a more general form; the countable realization is the companion note
Essential-Supremum-Countable-Subfamily, so the theorem is fully covered between them.

Verdict: PASS
