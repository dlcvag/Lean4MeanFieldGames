# Fidelity audit: Filtered-Brownian-Motion

## Source premises reconstructed before reading the note or Lean

Source: Øksendal, *Stochastic Differential Equations*, sixth edition,
`literature/books/foundations/Oksendal2003.pdf`, bibliography key `MR2001996`
(checked in `bibliography/mfgv10_nn.bib`). The source works on a probability
space (Ω, F, P), with nonnegative real time and real or finite-dimensional
Euclidean random variables. Section 2.2, Definition 2.2.1, pp. 12–15, specifies
Brownian finite-dimensional laws; a continuous version can be chosen.
Definition 3.1.3, p. 25, defines adaptedness relative to an increasing family
of sub-σ-algebras. The natural Brownian filtration includes null sets.
Section 3.3, pp. 34–35, permits a larger filtration H provided B remains
an H-martingale; integrands must be adapted to this same H.

Section 3.3, p. 34, (ii)′, and Section 5.3, p. 74: H_t is an increasing family of σ-algebras, B is scalar Brownian motion and an H-martingale, hence H-adapted. In the usual continuous Brownian setting the equivalent increment formulation requires, for every 0 ≤ s ≤ t, B_t−B_s to be independent of the entire H_s, with centered Gaussian law of variance t−s. It is not enough to require independence only of past B-values when H contains more information. Section 2.2 gives finite-dimensional Brownian laws before selection of a continuous version; any deliberate pre-Brownian variant must identify that distinction.

This source reconstruction was written before opening the note body or any
of the seven target Lean declarations.

## Source against note; note against Lean

The three clauses in the note coincide with
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:35` and its
constructor. The inherited Mathlib field is not merely a mean/variance claim:
`Mathlib/Probability/BrownianMotion/Basic.lean:75` defines
`IsPreBrownianReal.hasLaw` for every finite set of times, against the Brownian
projective Gaussian law. The local `adapted` field makes each time section
actually measurable for H_t. `indep_sub` uses the comap σ-algebra of the
increment and the entire H_s, correctly encoding random-variable/σ-algebra
independence. It is not only independence from B_s.

The source uses the completed natural filtration and permits admissible
larger histories. The note plainly says that this is a pre-Brownian interface
without path continuity, with an explicit filtration and no completion
assumption. It does not claim that the source's martingale-only extension has
already been formally derived. The cited p. 14 independence statement,
Definition 3.1.2 on p. 25, and Section 3.3 on p. 34 are present in the PDF.


## Binder and hypothesis inventory

The table covers the definition, `.mk`, and every requested projection.
Implicit parameters are the same in each declaration. Project-defined parent
structures are expanded rather than treated as opaque assumptions.

| Binder or hypothesis | Classification | Meaning or justification |
|---|---|---|
| `Ω : Type*` | source | The sample space; the universe level is only typing. |
| `mΩ : MeasurableSpace Ω` | source | Ambient σ-algebra F. |
| `P : Measure Ω` | standing | Probability follows from the fields, rather than a separate instance argument. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md, section 14) | An explicit filtration, not necessarily completed or natural; proof sketch below. |
| `ℱ.seq` | source | A σ-algebra H_t for each t. |
| `ℱ.mono'` | source | H_s ⊆ H_t whenever s≤t. |
| `ℱ.le'` | source | Each H_t is a sub-σ-algebra of F. |
| `B : ℝ≥0 → Ω → ℝ` | source | A real process indexed by nonnegative time. |
| `toIsPreBrownianReal` in `.mk` and the inherited field | source | All finite-dimensional centered Brownian laws, starting at zero. |
| Inherited `IsPreBrownianReal.hasLaw` | source | For every finite time set I, the evaluation vector has the Brownian projective law. |
| `I : Finset ℝ≥0` in `hasLaw` | source | Every finite set of times; repetitions in a list are recovered by coordinate duplication. |
| `HasLaw` a.e. measurability and pushforward equality | source | The evaluation vector is a random vector with exactly the specified probability law. |
| `adapted : Adapted ℱ B` | source | For each t, B_t is H_t-measurable. |
| Time binder t in `Adapted` | source | Every nonnegative time, with exact section measurability. |
| `indep_sub` field | ruled (plan.md, section 14) | For arbitrary supplied histories, uses the increment formulation; proof sketch below. |
| `s : ℝ≥0` in `indep_sub` | source | Past time. |
| `t : ℝ≥0` in `indep_sub` | source | Future time. |
| `s ≤ t` in `indep_sub` | source | Nonnegative increment length; equality is harmless. |
| Sample variable ω in the increment comap | typing | The function ω ↦ B_t(ω)−B_s(ω). |
| Measurable-space instance for ℝ in the comap | typing | The usual Borel σ-algebra. |
| `self` in the three requested projections | typing | A supplied proof of this same bundle, with all its fields. |

## Definition and projection checks

- **Body: PASS.** Correct starting point, full Gaussian laws, actual
  adaptedness, and independence from the full past.
- **Carrier/type: PASS.** A real pre-Brownian predicate on arbitrary measurable
  sample spaces. It does not impose a fictitious path topology on Ω.
- **Representative independence: PASS.** This is a predicate on a specified
  process. Laws and independence survive fixed-time a.e. changes, while
  exact adaptedness is checked anew on an uncompleted filtration. The note
  does not claim all arbitrary modifications remain adapted.
- **Characterization: PASS for the stated pre-Brownian class.** No continuity
  has been hidden in the name: the Statement and Behaviour explicitly say
  that paths need not be continuous. The source's continuous choice is
  recovered by separately asking for continuous paths.
- **Arbitrary choice/junk: PASS.** No choice, conditional expectation fallback,
  integral or division occurs in the definition. `HasLaw` and `Indep` are
  genuine law and measure identities.

The missing explicit `IsProbabilityMeasure P` is not a loophole:
`hasLaw` pushes P onto a probability measure and includes a.e. measurability,
so comparison of the total masses forces P(Ω)=1 (already the empty finite
set of times suffices). Consequently P=0 does not make the structure true.
At s=t the zero increment is independent of every σ-algebra on this
probability space; at s=0 the same formula has the correct endpoint meaning.

For the section-14 generalization, the source's Gaussian finite-dimensional
laws give independent disjoint increments. The cylinder events generated by
{B_r:r≤s} form a π-system; independence with each cylinder extends to their
σ-algebra by the π–λ argument. Adding null sets does not change any of the
probability identities. Thus both the natural and completed natural
filtrations satisfy the definition. For any supplied H satisfying the fields,
B_t−B_s is integrable with conditional mean zero, so E[B_t|H_s]=B_s:
it is exactly an H-martingale with the Brownian increment information needed
by the integral construction. There is no need to assume H is complete to
state or use these identities. This generality serves enlarged filtrations
containing independent initial data and the component integrals in Section 3.3.

Conversely, for the source's continuous Brownian H-martingale, the quadratic
variation is t. The exponential-martingale/conditional characteristic-function
argument gives E[exp(iθ(B_t−B_s))|H_s]=exp(−θ²(t−s)/2), hence independence.
This explains the mathematical relationship to the source's (ii)′; it is not
a claim that Lévy's characterization has been proved in this repository.

A canonical real Wiener process with its natural filtration is a nonvacuity
witness; completing the filtration gives the book's setting. In contrast,
revealing B_1 at time zero fails `indep_sub`: its nondegenerate Gaussian law
cannot be independent of itself. Thus the filtration condition is substantive.

The constructor only packages the three fields. `toIsPreBrownianReal` and
`adapted` return those same fields; `indep_sub self s t hst` returns exactly
the stated increment independence. None introduces an existential witness,
constant, uniformity claim or assertion of Brownian existence. The known
compact-support, L∞ duality, L¹ compactness and vector-space traps are absent;
the actual stochastic traps (finite-dimensional laws, completion and
independence from an enlarged history) were checked above.

## Mechanical checks and audit scope

I compared the exported signatures of all five requested declarations with
the structure source. The exact `coherence.disguised_theorems` routine used by
`mfg.py coherence`, applied to their existing exported closures, returned no
zero-argument Prop warnings. `coherence.unclosed_tasks`, applied to the
existing ledger, likewise returned none. I used these read-only warning
routines rather than triggering `coherence`'s automatic export rebuild and
record reads. I did not read other comparison files, record an audit or run a
new build. This audit checks statements, not implementation status of the
existence or natural-filtration results mentioned in the note. The form check
is `mfg.py audit-form`.

Verdict: PASS
The definition and all requested constructor/projection statements express
the disclosed filtered pre-Brownian notion without weakening the law or
independence requirements.
