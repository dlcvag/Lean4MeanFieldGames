# TRAN-STATIC-ADJOINT report

Date: 2026-12-15. Branch: `work/TRAN-STATIC-ADJOINT`.

## Outcome

The packet is partly proved: **1/2 challenge targets pass**. `tran_lemma_1_48` is implemented
and challenge checked with the exact signature. `tran_theorem_1_47` is left out, without
a placeholder or weakened replacement.
Its two existence conclusions and several parts of its estimate are proved separately.
No challenge, specification, note, registry, ledger, or review record was changed.

The seven permitted Lean modules build. Final axiom and challenge results are recorded below.
No independent audit or approval is claimed.

## (a) Regularity: complete

`StaticViscousSmooth.lean` proves:

- `static_viscous_solution_bounds`: uniqueness transfers the common gradient bound and
  a bounded Hessian to every bounded classical solution with bounded gradient.
- `static_viscous_contDiff_three`: the stationary solution is C³ and the second derivative
  of every first partial is bounded.
- `static_viscous_contDiff_four`: the solution is C⁴; the second derivatives of its first
  and second partials are bounded.
- `static_viscous_higher_bounds`: operator-norm bounds for `iteratedFDeriv` of orders 2, 3, 4.

The route is the stationary parabolic route specified in the task. First apply
`hj_regularity_positive_time` to the time-independent solution. Differentiate the heat
representation of its first partials and apply `lin_regularity_positive_time` to its
second partials. The derivative of the new forcing involves D³H, and the proof obtains
its bound from `IsBoundedHamiltonian 3`. No bound on D⁴H is assumed or needed.
The higher-derivative bounds can depend on viscosity; the gradient bound does not.

## (b) Adjoint existence: probability measure proved; classical density open

`StaticViscousAdjointExistence.lean` proves `static_adjoint_weak_existence`. For a bounded
continuous drift, positive viscosity, and a nonnegative integrable source of mass one,
it constructs a probability measure μ with

`∫ (φ + Dφ(b) - εΔφ) dμ = ∫ φ q dx`.

The identity is proved for compactly supported C² tests and for bounded C² tests with
bounded first and second derivatives; the latter operator is also integrable against μ.

This follows the proposed duality route: the whole-space maximum principle makes the
functional on the range of the linearized operator well-defined and positive; positive
extension and the Riesz representation theorem give a finite measure. Cutoffs give
the full bounded-test identity and mass one. A solution of the linearized resolvent is
not assumed in this construction.

The unresolved step is proving that μ is absolutely continuous with respect to Lebesgue
measure, with a nonnegative C² density satisfying the adjoint equation pointwise.
Neither the measure theorem nor its positivity and mass is presented as a classical
solution. That missing elliptic regularity step prevents completion of (b).

## Decay and pairing: complete

`StaticViscousAdjointDecay.lean` proves:

- `static_adjoint_pairing_compact`: two integrations by parts for a compact C² test.
- `static_adjoint_pairing_of_compact`: extension to bounded C² tests with bounded
  first and second derivatives, using integrable weights for a general base measure.
- `static_adjoint_pairing`: whole-space pairing for the given integrable C² density.
- `static_adjoint_mass`: the source mass is also the density's mass.

The cutoff construction uses expanding compactly supported smooth cutoffs with uniform
derivative bounds and eventual equality to one near each fixed point. Products with
the test have uniformly bounded derivatives through order two. Dominated convergence
then passes the compact pairing to the limit. No bound or integrability assumption on
Dσ or D²σ is added. This supplies the decay justification omitted by the book.

## (c) Lemma 1.48: complete

`StaticViscousAdjointHessian.lean` follows the book's steps:

1. `staticAdjoint_hessian_identity` differentiates the equation twice, using C⁴ regularity.
2. `staticAdjoint_hessian_pointwise` uses uniform convexity and Young's inequality to
   bound the linearized operator on a diagonal Hessian entry plus half the convexity
   constant times the squared norm of its Hessian row.
3. `staticAdjoint_hessian_source` integrates against the translated compact kernel and
   bounds the resulting first-derivative pairing.
4. `staticAdjoint_hessian_estimate` integrates and sums the row inequalities.

The file also proves weighted Hessian integrability, the identity between the row norms
and the challenge's Frobenius sum, drift regularity and bounds, and all bounds needed
to use a diagonal Hessian entry as a test function.

`StaticViscousAdjoint.lean` assembles these results as `tran_lemma_1_48`. The constant is
chosen before the kernel, viscosity, solution, translation, and adjoint density. In
terms of a nonnegative slab bound K for D²H and the common gradient bound R, it is

`n * ((K + 2 * K^2 / θ + R) / (θ / 2))`.

The viscosity-dependent higher-derivative bounds enter only the integrability and
cutoff justifications. The mass normalization is derived from the adjoint equation.
Every integral used in the estimate is justified; the integrability conclusion of the
challenge is proved explicitly. The proof actually uses only the stated order-three
Hamiltonian regularity, so the exact signature retains an unused `hH_smooth` binder.

## (d) Theorem 1.47: partial

`StaticViscousAdjointRate.lean` proves `isCoercivePhi_of_uniform_superlinear` from the
spatial derivative bound and uniform superlinearity. Applying the existing static
existence results gives `static_viscous_adjoint_existence`, the first two conclusions
with one gradient bound for all admissible viscosities.

The parameter route pursued is difference quotients. `StaticViscousParameter.lean`
proves `static_viscous_parameter_lipschitz`: two bounded classical solutions satisfy

`|uε(x) - uδ(x)| ≤ |ε - δ| * K` when `|Δuδ| ≤ K`.

It compares uε with constant translates of uδ. It does not assert differentiability
or convergence of the difference quotients. The next missing analytic result is
bounded C² solvability, with bounded first and second derivatives, of

`z + Dz(D_pH(x, Dwε)) - εΔz = Δwε`.

With such a z, comparison against `wε + h*z` and its quadratic-error translates would
identify the derivative by uniform convergence of the difference quotients. The
existing parabolic regularity lemma requires a mild solution already; the available
compactness results require derivative bounds and convergence that the Lipschitz
estimate alone does not supply. Differentiating the translated-kernel average also
remains to be justified. No parameter derivative is assumed for a target theorem.

Two further steps are available separately:

- `staticAdjoint_laplacian_bound` proves the weighted Cauchy–Schwarz estimate from
  the Hessian estimate and a nonnegative density of mass one, including integrability.
- `static_adjoint_average_rate_of_derivative` proves the final fundamental-theorem
  step on `[δ, ε]` followed by δ → 0, conditional on the scalar average's derivative,
  its bound and continuity, and the limiting value. It is not a proof that the actual
  solution family meets those hypotheses. At the upper admissible endpoint, a future
  interior derivative construction needs a one-sided limit or an extension of the family.

Thus the average-rate conclusion, and consequently `tran_theorem_1_47`, remain open.
The existing `tran_corollary_1_28` already supplies uniform vanishing viscosity and
uniqueness, once the preceding missing parameter and classical-adjoint steps are proved.

## Reused results and new definitions

The proof reuses `viscous_hj_static_existence_coercive`, the static uniqueness and
comparison principles, `tran_corollary_1_28` through `tran_theorem_1_42`, the positive-time
Hamilton–Jacobi and linear regularity theorems, heat Duhamel representation and
differentiation, and the existing `sbPd`/`sbLap` calculus. Mathlib supplies derivative
chain rules, finite-dimensional coordinate reconstruction, dominated convergence,
integration inequalities, the fundamental theorem of calculus, positive linear
extension and Riesz representation. Existing project cutoff and compact integration
by parts results are reused. No Mathlib or TauCeti proof was copied and no new direct
TauCeti import or interface was introduced.

The only new definition is the private `adjointPreimage` in
`StaticViscousAdjointExistence.lean`: it records that a bounded function is the
linearized operator applied to a bounded C² test and records that test's source
integral. It is internal to constructing the positive functional. Per the packet,
this definition is listed as needing the owner's approval. No new specification
predicate, public data structure, axiom, or metaprogram was added.

## Fidelity, source locations, and uncertainty

Lemma 1.48 follows the prescribed book argument without substitution. The arguments
supplied where the book is silent are the stationary parabolic bootstrap, cutoff
pairing, partial duality construction, and preliminary parameter comparison.
The weak measure was not substituted for the required classical adjoint to claim
Theorem 1.47. No mathematical counterexample or missing fourth-order Hamiltonian
hypothesis was found; the remaining gaps are unproved analytic results.

The source was read from the main checkout's `literature/books/Tran2021/chapter1-HJ.tex`.
In that file the final row integration and sum occupy lines 2463–2468, parameter
smoothness is asserted at 2477, the parameter equation is at 2480–2485, and the
fundamental-theorem step is at 2493–2499. These extend slightly past some ranges in
TASK.md. This is a locator discrepancy, not a new book misprint. The existing
misprint reading `εn ≤ 1` is unchanged. No further misprint was found.

## Verification and delivery

- Targeted `lake build` through `mfg.py with-slot`: passed for all seven new modules,
  the unchanged challenge module, `check_axioms`, and `check_challenge`.
- `lake exe check_axioms` through `mfg.py with-slot`, naming all seven new modules:
  `check_axioms: OK (2724 declarations)`.
- The original `StaticViscousAdjoint.json` comparison reports:

  ```text
  FAIL PDEBase.HamiltonJacobi.tran_theorem_1_47: must be a theorem in both the challenge and the solution
  PASS PDEBase.HamiltonJacobi.tran_lemma_1_48
  ```

  Its exit status is 1 because the first target is absent. This is a partial packet,
  not a completed phase; no substitute configuration or target was used.
- `python3 tools/mfg.py fix`: nothing to fix.
- `python3 tools/mfg.py preflight`: no problems found; it includes the untracked files.
- All seven Lean files are below 1,000 lines, with no lines over 100 columns.
- The working tree contains exactly the eight permitted new files.
- The ordinary Mathlib/module-system build warnings remain, along with the unused
  exact-contract `hH_smooth` binder. No proof escapes were introduced.

The build tools could not open the shared build locks in the sandbox and explicitly
used their documented fallback for targeted builds. The Lake invocations were serialized.
No full `mfg.py check`, full replay, audit record, landing, or push was run.

**Delivery is uncommitted.** The attempted `git add` failed with:

```text
fatal: Unable to create '.git/index.lock': Operation not permitted
```

The sandbox makes `.git` read-only, so no commit was possible. All work remains in this
clone on `work/TRAN-STATIC-ADJOINT`. Suggested commit message:

```text
feat(hamilton-jacobi): prove static adjoint Hessian estimate

Agent: codex
```
