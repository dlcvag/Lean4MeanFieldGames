# Fidelity comparison: Ito-Integration-By-Parts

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

Theorem 4.1.5, p. 46: for every finite t≥0 and stochastic integrand f
whose paths on [0,t] are continuous and of bounded variation almost surely,
∫₀ᵗ f(s)dB_s = f(t)B_t − ∫₀ᵗ B_s df_s. The last integral is the ordinary
pathwise Riemann–Stieltjes integral. The left side retains the chapter's
joint measurability and adaptedness convention; continuity on the compact
interval supplies local pathwise square integrability. No deterministic
uniform bound on f or its variation is required. B₀=0 eliminates the lower
endpoint product, even when f(0) is nonzero.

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

The target states both existence of the genuine pathwise Riemann–Stieltjes
integral and the source's integration-by-parts identity. The quantifiers
prevent an approximation-dependent or vacuous choice of that integral.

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
| `f : ℝ≥0 → Ω → ℝ` | source | The stochastic bounded-variation integrand. |
| `hBc` | standing | The source Brownian continuous-version convention. |
| `hfm` | standing | Joint measurability required for the source W integral. |
| `hfa` | standing | Adaptedness required for that integral. |
| `t : ℝ≥0` | source | Fixed nonnegative terminal time. |
| `hfc` | source | Almost surely f is continuous on [0,t]. |
| `hfv` | source | Almost surely f has bounded variation on [0,t]. |
| `ω`, outside one null set at fixed t | source | All pathwise assertions are made on the same conull set. |
| `L : ℝ`, existential after ω | source | The pathwise Riemann–Stieltjes integral; dependence only on the two paths and t. |
| `K : ℕ → ℕ` | typing | Cell counts representing a sequence of finite partitions. |
| `τ : ℕ → ℕ → ℝ≥0` | typing | Partition points extended beyond each finite cell count. |
| `σ : ℕ → ℕ → ℝ≥0` | typing | Tags of the finite cells, extended by arbitrary unused values. |
| `∀ N, Monotone (τ N)` | standing | Ordered partitions in the definition of the Riemann–Stieltjes integral. |
| `∀ N, τ N 0 = 0` | source | The lower integration endpoint. |
| `∀ N, τ N (K N) = t` | source | The upper integration endpoint. |
| `∀ N, ∀ j < K N, σ N j ∈ Icc (τ N j) (τ N (j+1))` | standing | Each tag lies in its own closed cell. |
| Mesh `Tendsto ... atTop (𝓝 0)` | standing | Limit over increasingly fine tagged partitions. |
| Partition index `N : ℕ` | typing | Sequence indexing; atTop discards any initial finite segment. |
| Cell index `j : ℕ` and `j < K N` | typing | Finite-sum indexing; no extra cell is used. |
| `ElementaryGen.a` | source | Left endpoint of an elementary interval. |
| `ElementaryGen.b` | source | Right endpoint of an elementary interval. |
| `ElementaryGen.e` | source | Real random elementary coefficient. |
| `ElementaryGen.le_a : S ≤ a` | source | Support lies inside the interval of integration. |
| `ElementaryGen.a_le_b : a ≤ b` | source | Ordered endpoints; a=b is a harmless zero summand. |
| `ElementaryGen.b_le : b ≤ T` | source | Upper endpoint lies inside the interval. |
| `ElementaryGen.measurable_e` | source | Coefficient is measurable at the left endpoint, not at the right endpoint. |
| `ElementaryGen.bounded_e : ∃ C, ∀ ω, abs(e ω) ≤ C` | source | Bounded elementary approximation used in pp. 26–28; C may depend on the generator. |
| Internal endpoints `S,T`; approximation index `n`; coefficients `c` | typing | Representations of the elementary approximants, not extra hypotheses on the theorem integrand. |

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/ItoIntegrationByParts.lean:41` is
Theorem 4.1.5 with the integrability conventions spelled out. The source's
W integral requires joint measurability and adaptedness; these are not
unmotivated extra assumptions on an arbitrary anticipative f. Continuous
paths on [0,t] are bounded separately for each sample, so f belongs to
W(0,t) without an L²(P) or deterministic-bound assumption. This distinction
is correctly preserved. B need not be explicitly jointly measurable here:
its fixed-time variables are measurable by hB, its paths are a.s. continuous,
and all deterministic partition approximations use measurable fixed times.
A continuous measurable modification may be used for probability-limit
arguments. No invalid Fubini assertion for a raw unmeasurable B is needed.

### Quantifiers and Riemann–Stieltjes characterization

The order is a.s. ω, then ∃L, then every sequence K,τ,σ. Hence L cannot
vary with the choice of partitions or tags, and the null set cannot vary
with them. Ordered τ, τ₀=0 and τ_K=t place all used points in [0,t].
Monotonicity is asked beyond K only for convenience: extend any finite
partition constantly at t. Unused tags can be arbitrary. The NNReal
truncated subtraction equals ordinary cell length because of ordering.
An empty supremum is zero. At t=0 every used cell is degenerate, so all
sums are zero. At t>0 the sequence of uniform partitions with K_N=N+1
is admissible and has mesh t/(N+1)→0. Thus the universal implication is
not vacuous, and it forces uniqueness of L even though uniqueness is not
written separately.

**Definition body: PASS:** these are the usual tagged Stieltjes sums.
**Carrier/type: PASS:** finite real L for each good path.
**Well-definedness: PASS:** the common-limit quantifier and existence of
refining partitions force uniqueness. **Characterization: PASS:** the
sequential criterion is equivalent to the mesh-limit definition here: if
the latter failed, select a bad tagged partition at each mesh threshold
1/(N+1) to contradict the sequential criterion. **Choice dependence: PASS:**
L is fixed by the paths, not by arbitrary tags or a chosen limit operation.
Continuity of B and finite variation of f give the error bound
oscillation(B,mesh)·Var(f), tending to zero, and existence via the signed
Stieltjes measure. These facts also establish the assertion independently.

### Proof sketch and witness dependence

The pathwise summation-by-parts identity has a lower term f(0)B₀, which
vanishes a.s. by hB. Its right-tag Stieltjes sums converge along every fine
partition on the same good set. For the stochastic sum use deterministic
uniform partitions. Truncate f at ±m; each truncated continuous adapted
process is bounded, so its left-point approximations converge in square
energy and its integrals converge in probability. Let m increase. For each
good path truncation eventually changes nothing on [0,t], so the W
continuity estimate gives the original stochastic limit. Probability-limit
uniqueness identifies it with f(t)B_t−L. The witness L may depend on f,B,t,ω,
exactly as the source pathwise integral does; it cannot depend on K,τ,σ.
Variation and continuity bounds are path dependent and introduce no extra
hypothesis or universal constant.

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

### Integral definitions: separate semantic verdicts

Inspected `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, `:85`,
`:108`, `:121`, `:135`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and `:62`.

- **Bodies: PASS on the stated domain.** `timeVolume` is restricted Lebesgue
  measure on nonnegative time. `ElementaryGen.process` is e·1_[a,b), and
  its integral is e(B_b−B_a). `itoClassW` asks for joint measurability,
  adaptedness and pathwise finite square energy. `itoIntegralW` chooses a
  probability limit of elementary integrals with square-energy error tending
  to zero in probability, exactly the construction (3.3.1).
- **Carriers/types: PASS.** Processes are real valued on ℝ≥0×Ω. The W integral
  is a representative Ω→ℝ; unlike the V integral it need not belong to L²(P).
  The probability/filtration hypotheses needed by the construction are hB.
- **Independence of representatives: PASS almost surely.** Bounded elementary
  coefficients and Gaussian increments are in L²(P), so the elementary
  `MemLp` branches are active. Zero product-L² distance gives zero integral
  distance by the isometry. On W, interleave two approximating sequences;
  the elementary probability estimate bounds the difference by
  δ/ε² + P{square energy exceeds δ}. First let the approximation index tend
  to infinity, then δ decrease to zero. Limits therefore agree almost surely.
- **Characterization: PASS on W.** Jointly measurable adapted processes with
  finite pathwise square energy admit bounded elementary approximations
  (truncate, smooth from the past in time, then discretize). The probability
  estimate makes their integrals Cauchy in probability and identifies the
  unique almost-sure limit. This gives existence, not merely consistency of
  an arbitrarily selected value. Every integrand used here satisfies these
  measurability conditions, so the lower integral cannot conceal a
  nonmeasurable square-error pathology.
- **Arbitrary choices and junk values: PASS for these statements.** The
  `Classical.choose` in `itoIntegralW` selects a representative, not a
  canonically continuous process. All claims involving it are almost sure
  at the stated interval, and so are choice independent. The `else 0` branch
  is excluded by the preceding existence argument on W. Outside W no
  characterization is claimed. Null-set changes to representatives do not
  affect any asserted equality.

These are mathematical checks of the definitions and their domain, not claims
that the supporting challenge theorems have already been proved in Lean.

### Vacuity, endpoints, readability, and known traps

On canonical Wiener space f(s,ω)=s satisfies every hypothesis and gives
Example 4.1.4. Constant f=1 gives ItoW(1;0,t)=B_t with L=0. The case t=0
also yields L=0 and the stated identity. An anticipative constant such as
f(s)=B_t for s<t would fail adaptedness; this is correctly excluded by the
source definition of the left-hand integral. Likewise f=B generally has
infinite variation and would require an Itô correction, so it is not an
allowed test case. The expanded tagged-partition quantifiers are lengthy
but express ordinary mathematics and are explained in the note. There is
no compact-support, duality, vector-target or weak-L¹-compactness assertion.

## Mechanical checks and audit boundary

The current export was verified current with the read-only export-current
check. I ran `tools/coherence.py`'s `disguised_theorems` evaluator, used by
`mfg.py coherence`, on these notes and their current exported declaration
closures: **no warnings for this note**. All project-defined fields in the
closure were inspected; there is no argument-free Prop serving as an assumed
theorem. The evaluator was called directly to avoid regenerating records or
building. No other system's comparison was read.

The additional upstream-note advisory of `mfg.py coherence --upstream`
applies here to `BoundedVariationOn`, `Finset.range`, `Finset.sup`, `MeasureTheory.Adapted`, `MeasureTheory.Filtration`.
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
