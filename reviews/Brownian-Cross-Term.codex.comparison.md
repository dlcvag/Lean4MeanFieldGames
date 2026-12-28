# Fidelity comparison: Brownian-Cross-Term

## Source premises reconstructed before reading the note or Lean

Source inspected: `literature/books/foundations/Oksendal2003.pdf`, printed
pp. 23–26, 29–35 and 44–48. The book works on a probability space
(Ω,F,P), with a real standard Brownian motion B starting at zero. Time is
nonnegative. Integrands are jointly measurable and adapted to the Brownian
filtration, or to an enlarged filtration H with respect to which B remains
Brownian (Section 3.3 discusses the martingale condition). V(S,T) requires
E∫_S^T f² ds < ∞; W_H(S,T) instead requires ∫_S^T f² ds < ∞ almost surely.
The latter integral is defined by elementary approximation in probability.
The convention following Theorem 3.2.5, p. 33, and its extension on p. 35
select continuous versions. Identities of stochastic integrals are almost
sure identities, not identities at every sample point.

In the proof of Theorem 4.1.2, printed p. 47 after (4.1.12), the mixed
term is a sum ∑ a_j Δt_j ΔB_j, where a_j=g_xx(t_j,X_j)u_jv_j is measurable
with respect to the past at t_j. Brownian independence and zero mean give
E[(∑ a_j Δt_j ΔB_j)²]=∑ E[a_j²](Δt_j)³. With bounded coefficients after
localization, these terms tend to zero as the mesh tends to zero on a fixed
finite interval. The displayed equality itself only needs each a_j in L²
and adapted. For the convergence assertion, one common L² bound over the
approximating partitions suffices: the variance is at most
C² · (interval length) · mesh². These are proof-level identities, not the
full Itô formula. Partitions are deterministic, ordered and finite.

## Citation and scope check

The citation key `MR2001996` resolves to Øksendal, *Stochastic Differential
Equations*, sixth edition, in `bibliography/mfgv10_nn.bib:11622`.
The local PDF is the sixth corrected printing, with the same numbered results;
printed pages, not PDF page numbers, are used here. On rechecking pp. 9–11,
the source assumes a complete probability space and defines a stochastic
process as a family of random variables; joint measurability is not automatic
from that definition. The source also completes the Brownian filtration on
p. 25. These facts were checked in addition to the source-first record above.

Verdict: PASS

Both target statements correctly formalize the bounded-coefficient mixed
term estimate used in the proof of Theorem 4.1.2. The second explicitly
restricts the convergence to uniform partitions; that restriction is
visible in both Statement and Fidelity and is admissible under section 7.

## Binder and bundle-field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω : Type*` | typing | Sample-space carrier; no topology or finiteness imposed. |
| `mΩ : MeasurableSpace Ω` | standing | The source sigma-algebra F. |
| `B : ℝ≥0 → Ω → ℝ` | source | Real Brownian motion, started at zero. |
| `ℱ : Filtration ℝ≥0 mΩ` | standing | Increasing sub-sigma-algebras of F; the history in Sections 3.1 and 3.3. |
| `P : Measure Ω` | standing | The source probability law; normalization follows from hB, not an omitted hypothesis. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | standing | Brownian laws and compatibility with the filtration; expanded below. |
| `hB.toIsPreBrownianReal` | standing | Inherited Brownian finite-dimensional laws. |
| `hB.hasLaw`, for every finite time set `I` | standing | The law of the restricted process is the centered Gaussian projective family with covariance min(s,t). |
| `hB.adapted` | standing | For every time s, B_s is measurable for ℱ_s. |
| `hB.indep_sub`, every `s,t` and `s ≤ t` | standing | Every future increment is independent of the past sigma-algebra. |
| First target: `τ : ℕ → ℝ≥0` | source | Deterministic partition times, not stopping times. |
| First target: `hτ : Monotone τ` | source | Nondecreasing times; repeated times give zero increments. |
| First target: `a : ℕ → Ω → ℝ` | source | Coefficients standing for g_xx u v. |
| First target: `ham : ∀ j, Measurable[ℱ (τ j)] (a j)` | source | Past measurability required by the source independence argument. |
| First target: `M : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | The Statement explicitly uses uniformly bounded coefficients, the bounded stage of the source reduction. |
| First target: `hab : ∀ j ω, abs(a j ω) ≤ M` | ruled (plan.md section 7, Restricted statements and project lemmas) | The note discloses the bounded coefficient scope; it is not claiming the identity for every unbounded weight. |
| First target: `N : ℕ` | source | Arbitrary finite number of cells; N=0 is included. |
| Second target: `t : ℝ≥0` | source | Fixed horizon for the mesh limit. |
| Second target: `a : ℕ → ℕ → Ω → ℝ` | source | Weights may change with the partition as in the source proof. |
| Second target: `ham : ∀ N j, Measurable[ℱ (j*t/N)] (a N j)` | source | Each coefficient is measurable at its own left endpoint. |
| Second target: `M : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | A single bound independent of the partition, as disclosed in Statement and Fidelity. |
| Second target: `hab : ∀ N j ω, abs(a N j ω) ≤ M` | ruled (plan.md section 7, Restricted statements and project lemmas) | Uniform bounded-coefficient specialization of the localized estimate. |
| Second target: uniform times `j*t/N` | ruled (plan.md section 7, Restricted statements and project lemmas) | Uniform-partition restriction is explicit in Statement item 2 and Fidelity; arbitrary-mesh convergence is not this target. |
| Internal `j : ℕ`, and `N : ℕ` for the limit | typing | Indices of finite sums and the refining sequence; unused coefficients can be extended by zero. |
| Sample `ω : Ω` in `ham`, `hab` and integrals | source | Random weights and expectation under P. |

## Source against note; note against Lean

The two targets are at
`Challenges/AnalysisBase/Stochastic/BrownianCrossTerm.lean:31` and `:44`.
The source identity on printed p. 47 has the cube of the time increment on
the right. Lean has exactly that power and the square of the whole sum on
the left. The limit is of the extended L² norm, not of expectations or an
a.s. pathwise limit. Both statements require left-filtration measurability.
The generated pretty-printed signature in the note suppresses the implicit
measurable-space parameter of `Measurable`; the actual challenge writes
`Measurable[ℱ (τ j)]` and `Measurable[ℱ (j*t/N)]`. Thus the apparent plain
`Measurable` in the generated block is not a loss of adaptedness.

The note uses arbitrary bounded weights where the source writes g_xx u v.
The proof below justifies this useful generalization of the estimate under
`plan.md` section 14. It requires no smoothness of a_j: only measurability
at the left endpoint, boundedness and the Gaussian increment laws.
Boundedness is the disclosed stage of the elementary approximation, not an
assumption on the general Itô formula. The second target is weaker than a
free-mesh convergence statement, but the first gives that bound as well:
∑ E[a_j²]Δt_j³ ≤ M²t·mesh² on [0,t]. The note expressly distinguishes the
uniform version and names the separate mesh result. Neither target is
presented as a proof of the whole Itô formula.

### Independent proof and constants

Let Z_j=a_j Δt_j ΔB_j. Each Z_j is in L²(P) because a_j is bounded and
ΔB_j is Gaussian in L². Therefore the finite sum is in L² and every
product in the expansion of its square is integrable. If i<j, then
Z_i a_j is ℱ_(τ_j)-measurable: monotonicity puts τ_(i+1)≤τ_j. Independence
and centeredness of ΔB_j make E[Z_i Z_j]=0. For a diagonal term,
E[Z_j²]=Δt_j² E[a_j²]E[ΔB_j²]=E[a_j²]Δt_j³. Summing proves the exact
identity. No conditioning on future coefficients is used.

For N>0 on the uniform partition, the variance is at most
M² N(t/N)³=M²t³/N². Hence the L² norm is at most M·t^(3/2)/N, since a
nonempty probability space and `hab` force M≥0. This tends to zero and
proves the extended-norm convergence as well. The bound depends only on
M and t, not on the coefficient family, sample, partition index, or B.
No existential constant in the conclusion could hide a dependence on N.

### Brownian bundle, measure, and completeness

`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` extends
Mathlib's `IsPreBrownianReal`, whose `hasLaw` field is at
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`.
A pushforward with the specified Gaussian probability law has total mass one.
Thus hB forces P(Ω)=1, and B₀=0 almost surely; neither a zero measure nor an
empty probability space makes these statements vacuous. Independence is of
the entire past sigma-algebra, not just of individual past values.

The general measurable space and possibly uncompleted filtration are allowed
by `plan.md` section 14's measure-theory setting. Proof sketch for this
extension: bounded adapted elementary sums use only measurability, Gaussian
second moments and independence from the past. Their isometry and limits are
statements about equivalence classes or almost-sure equalities. Completion
adds representatives of null sets without changing these sums or limits.
No chosen representative is required to be measurable for every uncompleted
ℱ_t. For a continuous Brownian motion that is a martingale for the enlarged
history in Section 3.3, its quadratic variation is t; the continuous
martingale characterization gives Brownian independent increments for that
history. Thus the filtered formulation does not require the natural
filtration or discard the continuous enlarged-filtration case.

### Definitions, junk values, and stress checks

There is no new integral definition in these targets: ordinary expectation,
finite sums, Brownian increments and Mathlib's `eLpNorm` are used.
The squared sum and each a_j² are integrable by the preceding bounds;
expectations are not Bochner zero fallbacks. Each norm is finite. The
extended nonnegative-real norm tending to zero therefore means genuine
L² convergence. The real and NNReal divisions at N=0 are Lean's zero
values, but `range 0` is empty and atTop ignores that initial term. At t=0
all increments vanish. Repeated partition times likewise contribute zero.
No positive-horizon case is accidentally excluded.

Adaptedness is indispensable: with one interval [0,1] and the bounded
anticipative weight a=1_{abs(B₁)>1}, the proposed equality without `ham`
would assert E[B₁² 1_{abs(B₁)>1}]=P(abs(B₁)>1), which is false (the
left side is strictly larger). That weight is not measurable at time zero,
so it does not refute either audited theorem. Conversely a_j=1 on canonical
Wiener space, M=1 and τ_j=j supplies a nontrivial satisfiable instance;
a=0 also works. Universal conditions on unused indices can be met by
extending a finite family by zero and a finite time partition constantly
at its final point. The case M<0 has no model, but the theorem does not
require existence for every incompatible bound; there are abundant M≥0
instances.

No derivatives occur in these formal statements. Everything is scalar and
finite-dimensional, and none of the compact-support, duality or L¹ weak
compactness traps applies. The two formulas are readable once the uniform
partition notation is expanded.

## Mechanical checks and audit boundary

The current export was verified current with the read-only export-current
check. I ran `tools/coherence.py`'s `disguised_theorems` evaluator, used by
`mfg.py coherence`, on these notes and their current exported declaration
closures: **no warnings for this note**. All project-defined fields in the
closure were inspected; there is no argument-free Prop serving as an assumed
theorem. The evaluator was called directly to avoid regenerating records or
building. No other system's comparison was read.

The additional upstream-note advisory of `mfg.py coherence --upstream`
applies here to `Finset.range`, `MeasureTheory.Filtration`.
These upstream declarations have no dedicated vault note in this checkout.
This is a documentation-coverage advisory, not a missing mathematical
hypothesis: their meanings are examined in the binder, derivative, integral
or partition checks above. No unclosed-proved-task warning applies, since
the audited targets are only stated.

These declarations are currently challenge statements with `sorry` proofs,
and the ledger records them as **stated**. A fidelity PASS does not certify
an implemented proof or a successful challenge comparison. No audit record,
approval, Git write, source change or build was made. The completed comparison
was checked with `mfg.py audit-form`.
