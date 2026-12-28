# Fidelity audit by codex

## Source premises reconstructed before opening Lean

Audit scope: this definition only, with no challenge. No other system's comparison was read.
Citation discovery exposed excerpts of the notes before this source reconstruction; the full
notes and all Lean definitions were opened only after the reconstruction below was written.
Sources were checked in `literature/`
(the auditing worktree has no `literature/` directory). Bibliography keys were checked against
`bibliography/mfgv10_nn.bib`.

Gomes–Pimentel–Voskanyan (2016), `books/GomesPimentelVoskanyan2016.pdf`,
Chapter 1 introduction, equations (1.1), (1.3), printed p. 9, and Chapter 3
introduction, equations (3.1), (3.2), printed p. 19: spatial variables are in R^d
or T^d=R^d/Z^d; time, when present, is a separate parameter. The diffusion
operator is the classical spatial Laplacian Delta u=sum_i partial_i partial_i u,
the trace of the Hessian wherever the needed derivatives exist (in particular
for C^2 functions). On the torus this is computed on a periodic Euclidean lift.
It is not a time derivative and has the positive trace sign; the PDE places
-epsilon Delta u on the left when moving diffusion from the right. Spatial points
and coordinates are universally variable. No arbitrary extension to irregular
functions is asserted as a classical Laplacian by these passages. No choice of
representative should change the value for a fixed periodic function.

## Verdict and scope

Verdict: PASS

The Statement explicitly defines the totalized Fréchet-derivative expression on
arbitrary functions and asserts classical agreement on C² functions only. Both
claims match Lean. It also correctly warns that a nondifferentiable u can have a
nonzero totalized Laplacian; it does not claim that any failure of regularity forces
the entire result to zero.

## Binder and hypothesis table

There is no `SmoothPeriodic` argument or other project-defined bundle in the actual
dependency chain. Importing the torus specification does not insert its structures
or their fields into this statement: the chain used here is just `partialDeriv`
followed by Mathlib `fderiv`. In particular no regularity field is hidden.

| Binder or hypothesis | Classification |
| --- | --- |
| `{d : ℕ}`, concrete Euclidean dimension, with zero allowed | ruled (plan.md section 14, explicit Euclidean setting and empty-coordinate extension) |
| `u : EuclideanSpace ℝ (Fin d) → ℝ`, arbitrary total function | ruled (plan.md section 14, explicitly disclosed totalized extension; classical agreement checked below) |
| `x : EuclideanSpace ℝ (Fin d)` | source |
| Summation binder `i : Fin d` in `spatialLaplacian` | source |
| Helper `partialDeriv` dimension binder `{d : ℕ}` | typing |
| Helper `partialDeriv` coordinate binder `i : Fin d` | source |
| Helper `partialDeriv` function binder `f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, explicitly totalized derivative convention) |
| Helper `partialDeriv` point binder `x : EuclideanSpace ℝ (Fin d)` | source |
| Basis direction `EuclideanSpace.single i 1` | standing |
| Real scalar and finite-dimensional Euclidean normed-space instances used by `fderiv` | typing |

There are no hypotheses in the Lean definition. In particular `ContDiff ℝ 2 u`
is NOT a formal premise of this operator; it is the sufficient condition in the
note's separate classical-agreement assertion. That distinction is essential.

## Source against note; note against Lean

GPV printed p. 9 was checked visually; (1.1) and (1.3) use the positive trace
Laplacian on the right. Chapter 3 p. 19 puts -epsilon*Delta on the left in (3.2).
The note's sign and identification of a spatial, not time, operator are correct.
The book's source object is the classical operator on sufficiently regular
functions. The note explicitly extends its carrier, and explains exactly where
that extension can cease to be classical. It is not citing the book as a source
for a zero-fallback convention.

`lean/MFG/Spec/Uniqueness/Basic.lean:48` defines the sum over Fin d of
`partialDeriv i (partialDeriv i u) x`. The helper in
`lean/AnalysisBase/Spec/Domains/Torus.lean:31` is
`fderiv ℝ f x (EuclideanSpace.single i 1)`. The pinned Mathlib theorem
`fderiv_zero_of_not_differentiableAt` in
`Mathlib/Analysis/Calculus/FDeriv/Basic.lean` verifies the stated fallback. It is
Fréchet differentiability of the whole function, not merely existence of a
one-dimensional partial derivative. The note expressly draws this distinction.
The outer fderiv is applied to the complete first-derivative function, including
its fallback values. No hidden `ContDiff`, periodicity or integrability condition
occurs in the operator itself.

Independent classical-agreement proof sketch, as required for the disclosed
extension under plan.md section 14: if u is C², its Fréchet derivative varies C¹ in x.
Evaluation at a fixed e_i is a continuous linear operation, so
x ↦ Du(x)[e_i] is C¹. Differentiating and evaluating at e_i gives
D²u(x)[e_i,e_i]. Summing over the orthonormal coordinate basis is the Hessian
trace. Thus all inner and outer derivatives exist and no fallback branch is
used. At d=0 the empty trace and the Lean sum are both zero. For a C² periodic
u, differentiating u(x+k)=u(x) twice yields equality of the Hessians at x+k and
x for integer k, so the Laplacian descends to the torus independently of the
lifted point. This proves the claimed relationship to the source's Euclidean
and torus operators. The use is concrete: classical uniqueness and integration
by parts, not a new differential structure on arbitrary abstract spaces.

The two public uses singled out by the note were checked:
`periodic_cell_laplacian_ibp_c2` in `lean/MFG/Uniqueness/LasryLionsMonotone.lean`
requires `ContDiff ℝ 2 u`, and `periodic_max_grad_zero_laplacian_nonpos` in
`lean/MFG/Uniqueness/StationaryValue.lean` requires `ContDiff ℝ 2 w`.
Their hypotheses prevent this operator's junk values from supplying a spurious
classical integration-by-parts or maximum-principle conclusion. This is a check
of the note's indicated uses, not a new audit of all downstream theorems.

## Definition checks, separately

- **Body: PASS.** Correct diagonal second-derivative sum with positive trace sign.
- **Carrier/type: PASS for the expressly totalized operator.** All real functions
  are allowed and C² is needed only for the classical identification, as stated.
- **Representatives: PASS on the declared carrier.** It is an operator on actual
  functions; it is not asserted to descend to Lp equivalence classes. For a smooth
  periodic function the lift-point independence follows by differentiation as above.
- **Characterization: PASS with the stated qualification.** On C² functions it is
  exactly the source Laplacian, not just consistent with one example. Outside that
  class the note calls it a convention and supplies a warning example.
- **Arbitrary choice: PASS with an explicit fallback.** The totalization does depend
  on the library's specified zero convention off differentiability, but that choice
  is disclosed. Where differentiable, uniqueness of the Fréchet derivative makes
  any underlying noncomputable selection immaterial. The project adds no arbitrary
  representative or `Classical.choose` witness.

## Vacuity, junk values and diagnostic examples

Constants give zero and u(x)=sum_i x_i² gives 2d. These are genuine smooth values,
not vacuity. The note's nonsmooth diagnostic is correct: in dimension one let
u(t)=t² for t≠0 and u(0)=1. The function is discontinuous at zero, so its first
Fréchet derivative there is totalized to zero; at nonzero t it is 2t. The totalized
first derivative is consequently the globally smooth function 2t, whose derivative
at zero is 2. Thus `spatialLaplacian u 0=2` although u has no classical derivative
there. It would be a serious error to say “u is not differentiable, therefore its
Laplacian is zero”; the current note specifically avoids that error.

Nor is this an a.e.-representative-invariant weak Laplacian: take v(t)=t+t²,
and let w equal v except w(0)=1. v and w agree a.e. The totalized derivative of
w is 1+2t off zero and 0 at zero, hence discontinuous at zero; its outer derivative
there is totalized to zero. Thus Delta w(0)=0 while Delta v(0)=2. This causes no
well-definedness failure on the declared pointwise-function carrier, but explains
why it cannot silently be used on an Lp quotient.

No integral or division occurs, and the only junk convention is the explicit
nested fderiv convention. Ordinary Euclidean scalar calculus avoids the abstract
vector-target trap. The compact-support, L-infinity-duality and weak-L1-compactness
traps are inapplicable to this definition. It is a differential operator, not a
weak theorem masquerading as the source's PDE result. No theorem constants or
existential witnesses have hidden dependencies.

## Mechanical warnings and verification limits

Ran `python3 tools/mfg.py coherence` in this worktree, without `--write`.
It reported **no statement-specific warning for this target**, including no
argument-free Prop definition in its closure. Manual unfolding found no such
fixed claim either. The run exited 1 because `docs/ledger.csv` is out of date;
that is a repository-record failure, not a detected defect of this definition.
The five warnings were unrelated proved-but-open tasks for
FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reported 423 upstream declarations without notes. None of those messages
adds a hidden hypothesis to this target. The ledger and all other files were left
unchanged. No compilation, audit recording, approval or git write was performed;
the mathematical checks and examples above are source/code inspection and written
proof sketches, not claimed Lean-compiled witnesses.

## Comparison form check

Checked all six completed comparisons with the required absolute-path command:
`python3 'tools/mfg.py' audit-form`
followed by their six paths, from the auditing worktree. The checker requires the
words “section 7” or “section 14” rather than the section symbol in ruled rows;
the references were spelled out accordingly and the check was rerun.
