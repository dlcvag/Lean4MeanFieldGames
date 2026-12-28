# Discounted value viscosity solution — Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter2-HJ.tex:44–71`, `:109–154`,
`:322–333`, and `:348–374`, with continuous-viscosity conventions in
`literature/books/Tran2021/chapter1-HJ.tex:467–485`.
For a fixed finite dimension n, V is a compact metric control space (implicitly
nonempty, so controls exist). The drift b and running cost f are jointly
continuous, globally bounded, and globally Lipschitz in the state variable,
uniformly over controls. Lambda is strictly positive. Controls range over all
measurable V-valued maps on nonnegative time. For every state x and every
control, the trajectory is the unique integral solution of y'=b(y,v), y(0)=x.
The discounted value is the infimum over these controls of the absolutely
convergent discounted running cost. The Hamiltonian is the supremum over V of
-minus drift paired with momentum minus cost. The source concludes that this
specific value is bounded uniformly continuous and is a continuous viscosity
solution of lambda u+H(x,Du)=0 on all of Euclidean space. Each C1 test function
and every touching point are universally quantified, with the subsolution
inequality at maxima and the supersolution inequality at minima. The cited
static theorem asserts existence as a solution, not uniqueness; the earlier
chapter overview separately states uniqueness. No DPP, regularity, solution
property, or trajectory estimate is an additional mathematical hypothesis.

## Verdict and correspondence

Verdict: PASS

The note and its two targets jointly express the cited static theorem. This is
not just a formal PDE predicate: `uniformContinuous_discountedValue` supplies
the continuity that Tran includes in the meaning of solution. The earlier
boundedness result supplies boundedness, and trajectory existence is proved
from the stated data, not assumed. The claim of uniqueness in Why it matters
is explicitly a consequence of a separate comparison theorem, not a claim
that the targets here prove uniqueness. The stronger quantitative Hölder and
Lipschitz conclusions of Theorem 2.9 are not attributed to these two targets.

The citation key resolves to the Tran book in
`bibliography/mfgv10_nn.bib:16356`. The quoted source locations resolve in the
author's source recorded by `paper_registry/Tran2021.toml`. I read the source
and wrote the preceding premises before opening the note, production Lean, or
challenge. I did not consult any other comparison of this note.

## Binder and hypothesis table

The two target signatures have identical binders. Rows concerning definitions
expand the project predicates in their conclusions; there is no project
structure hiding further assumptions.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | standing | Dimension of real Euclidean state space; dimension zero is harmless and all formulas reduce to scalar costs on one state. |
| `V : Type*` | source | The source control space, not a finite subset of its controls. |
| `[Nonempty V]` | standing | Implicit nonemptiness of the source control set. |
| `[MetricSpace V]` | source | Source compact metric control space. |
| `[CompactSpace V]` | source | Source compactness. |
| `[MeasurableSpace V]` | typing | The sigma algebra needed to express measurable controls. |
| `[BorelSpace V]` | standing | Identifies that sigma algebra with the Borel sigma algebra of the source metric space. |
| `b : ℝⁿ → V → ℝⁿ` | source | Curried source drift. |
| `f : ℝⁿ → V → ℝ` | source | Curried running cost. |
| `lam : ℝ` | source | Fixed discount parameter. |
| `C : ℝ` | source | Common global bound and spatial Lipschitz constant. |
| `hlam : 0 < lam` | source | Strict positivity, as required for the infinite-horizon integral. |
| `hb_cont` | source | Joint continuity of the drift. |
| `hb_bound` | source | For every state and control, the drift norm is at most C. |
| `hb_lip` | source | Uniform C-Lipschitz bound in the state. |
| `hf_cont` | source | Joint continuity of the cost. |
| `hf_bound` | source | For every state and control, the absolute cost is at most C. |
| `hf_lip` | source | Uniform C-Lipschitz bound of the cost in the state. |
| `z` in `hb_bound`, `hf_bound` | source | Arbitrary state. |
| `a` in all four bound/Lipschitz hypotheses | source | Arbitrary control, after the common constant is fixed. |
| `z₁` in `hb_lip`, `hf_lip` | source | Arbitrary first state. |
| `z₂` in `hb_lip`, `hf_lip` | source | Arbitrary second state. |
| `x` in `discountedValue` and its solution tests | source | Arbitrary starting state and PDE point. |
| `v : ℝ → V` in the value's admissible set | source | A measurable control; extension to negative times has no effect. |
| `Measurable v` | source | Source measurable controls. |
| `y : ℝ → ℝⁿ` in the admissible set | source | Trajectory of the chosen control starting at x. |
| `IsControlledTrajectory`: `ContinuousOn y (Ici 0)` | standing | Integral solutions with integrable drift are absolutely continuous on compact intervals, hence continuous. |
| `IsControlledTrajectory`: interval integrability of the drift | source | The source integral ODE uses a genuine Lebesgue integral. |
| `IsControlledTrajectory`: `y t = x + ∫₀ᵗ b(y,v)` | source | Exactly the source integral ODE, including y(0)=x. |
| `t : ℝ` in the trajectory conditions | source | Every nonnegative time. |
| `0 ≤ t` in the trajectory conditions | source | The source half-line domain. |
| `r : ℝ` in the infimum | typing | Variable of the comprehension of attainable real costs. |
| `r = discountedCost lam f y v` in the infimum | typing | Membership identifies r with the source cost for this pair. |
| `p : ℝⁿ` in the control Hamiltonian and differentials | source | Arbitrary momentum/covector, identified by the Euclidean inner product. |
| control `a : V` in `controlHamiltonian` | source | Supremum over every control. |
| `x ∈ Set.univ` in viscosity tests | typing | The PDE is on all of Euclidean space. |
| `p ∈ frechetSuperdiffWithin Set.univ u x` | source | Tran's superdifferential test, with the subsolution sign. |
| `p ∈ frechetSubdiffWithin Set.univ u x` | source | Tran's subdifferential test, with the supersolution sign. |
| `ε : ℝ` in each differential | source | Every error tolerance in the first-order touching inequality. |
| `0 < ε` in each differential | source | The tolerance is strictly positive. |
| nearby `y` in each differential | source | All sufficiently close points; on `univ` the relative filter is the ambient one. |
| Subsolution conjunct of `IsStaticViscositySolution` | source | Requires every upper differential test. |
| Supersolution conjunct of `IsStaticViscositySolution` | source | Requires every lower differential test. |
| `r` in the substituted PDE `F x r p = lam * r + H x p` | source | Scalar value argument of the source static equation. |
| Continuity outside `IsStaticViscositySolution` | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) | A representation convention only: the companion target proves uniform continuity, so no part of the source conclusion is lost. |

There are no `excess` hypotheses. Though Tran writes C>0, a common nonnegative
C suffices; the displayed bounds imply C>=0 since the state space and V are
nonempty. C=0 gives the legitimate zero drift/cost case and can always be
replaced by C+1 in the source. A measurable control on the half-line extends
constantly to negative times. If source measurability is read as completed
Lebesgue measurability, a Borel version exists for maps into a compact metric
space, and changing it on a null set preserves all integral trajectories and
costs. Thus the Borel presentation does not shrink the value.

## Note against Lean and challenge

The signatures at `lean/PDEBase/Control/DiscountedViscosity.lean:202` and
`:389` reproduce every hypothesis of the note. The corresponding signatures
at `Challenges/PDEBase/Control/DiscountedViscosity.lean:30` and `:49` are
textually identical after whitespace normalization. The challenge imports only
Mathlib and the relevant Spec modules. This audit checked statements and
source definitions; it did not rebuild or claim a fresh kernel replay.

The PDE has the source sign: H(x,p)=sup_a(-b(x,a)·p-f(x,a)) and the zero-order
term is +lambda u. No momentum or control is fixed before taking the extrema.
The conclusion is on the full state space, so the relative differentials in
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:56` and `:68` agree with
ordinary Fréchet differentials. The body of the solution predicate is the
conjunction of the required two inequalities. The production proof obtains
continuity and uses the open-domain test-function equivalence, not a claim
about empty differentials at all points.

## Definitions, nonvacuity, and junk-value checks

For the definitions occurring here, the body is PASS: the cost has the exact
exponential weight and sign, the value infimizes all admissible control and
trajectory pairs, and the Hamiltonian takes the exact source supremum.
The carrier is PASS on the theorem's hypotheses: costs and the value are real
and finite. Independence of representatives is PASS: only nonnegative time
is used; trajectories agree there for a fixed control by uniqueness, and
null-set changes in controls do not change the integral ODE or cost.
Characterization is PASS: existence and uniqueness make the infimum over pairs
the source infimum over controls, rather than over a smaller selected family.
Arbitrary-choice dependence is PASS: no `Classical.choose` selects a trajectory
in the definition, and the infimum/supremum cannot take their fallback values
under the following bounds.

Indeed C>=0, lambda>0, and |f|<=C imply integrability of the discounted cost
and |J|<=C/lambda. These are the results `integrableOn_discountedCost` and
`abs_discountedCost_le` at `lean/PDEBase/Control/DiscountedValue.lean:230` and
`:258`. A constant control exists, and `controlledODE_exists` constructs its
trajectory; the admissible set is therefore nonempty and bounded below.
For fixed p every Hamiltonian term has absolute value at most
C*norm(p)+C, and V is nonempty. Neither conditional real extremum is junk.
`hlam` prevents division by zero. Test-function derivatives used in the proof
are derivatives of C1 functions. No derivative of a nonsmooth value function
is silently evaluated as zero.

A concrete witness is n=1, V a singleton, b=0, f=0, lambda=1, C=0. The
trajectory is constant, the action and value are zero, and H=0. These satisfy
the hypotheses and make both PDE tests substantive. Dimension zero also
causes no exception: the state set remains nonempty.

The uniform-continuity modulus may depend on b, f, C, lambda and dimension,
but never on the two states being compared. The proof's uniform estimate is
|u(x)-u(z)| <= T*C*exp(C*T)*norm(x-z) + (2*C/lambda)*exp(-lambda*T), with
T>=0. First choose T using the tolerance and then a state-independent delta.
The viscosity conclusion has no existential numerical constant or optimizer
whose dependence could be misplaced; near-optimal controls in the proof may
depend on the point and tolerance, as in the source.

## Readability, traps, and mechanical warnings

All inputs are standard compact-control and Euclidean hypotheses. There is
no unsupported L1 weak compactness argument, no identification of the dual of
L-infinity with L1, and no compact-support/density boundary claim. The
vector-valued state is explicitly finite-dimensional Euclidean, so the
vector-space trap does not apply. The full static existence-as-solution claim
is present, with its required continuity, rather than a weak target standing
in for it.

`mfg.py coherence` was run for this audit. It reported an out-of-date
`docs/ledger.csv` as its one problem and an informational count of 436
upstream declarations without notes. It printed no statement-specific
mechanical warnings for these targets. Inspection of the used project
predicates found no argument-free Prop assumed as a theorem in disguise.
The ledger was not edited; this result is not a claim that the global
coherence check passed.

Validation: `mfg.py audit-form` was run on this comparison; only the two assigned
comparison files were written; no source, note, Lean file, challenge, or record
was edited for this audit.
