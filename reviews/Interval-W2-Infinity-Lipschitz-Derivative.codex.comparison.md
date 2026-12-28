# Fidelity comparison: Interval-W2-Infinity-Lipschitz-Derivative

## Premises recorded before project Lean

No printed source is cited (`sources: []`). The project target in
`tasks/SOBOLEV-INTERVAL-W2INF-LIPSCHITZ-DERIV.toml` is: for each a<b and each
real function f that is C^1 on [a,b] and belongs to W^(2,infinity)(a,b), the
classical derivative, with one-sided derivatives at the endpoints, is Lipschitz
on [a,b], with constant the essential supremum of its second weak derivative.
Before opening the note body or Lean, the weak formulation requires measurable
essentially bounded first and second weak derivatives g,h, with integration by
parts against every smooth compactly supported test function inside (a,b).
All the data are universally quantified. The Lipschitz constant is exactly
norm h in L-infinity, not an unspecified constant depending on f or the
interval. Choosing a continuous representative of f' must be justified, not
postulated as the sought conclusion. No boundary condition or extension
regularity outside [a,b] is required.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

All substantive premises are the openly declared project lemma's premises,
justified below. No imported project structure bundles additional assumptions.

| Binder or hypothesis | Classification |
| --- | --- |
| `a : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `b : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hab : a < b` | ruled (plan.md section 7, project-lemma ruling) |
| `f : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `g : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `h : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hf1 : ContDiffOn ℝ 1 f (Icc a b)` | ruled (plan.md section 7, project-lemma ruling) |
| `hf : MemLp f ⊤ (volume.restrict (Ioo a b))` | ruled (plan.md section 7, project-lemma ruling) |
| `hg : MemLp g ⊤ (volume.restrict (Ioo a b))` | ruled (plan.md section 7, project-lemma ruling) |
| `hh : MemLp h ⊤ (volume.restrict (Ioo a b))` | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`, the first weak integration-by-parts identity | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`: universally quantified `φ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`: `ContDiff ℝ 1 φ` | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`: `HasCompactSupport φ` | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`: `tsupport φ ⊆ Ioo a b` | ruled (plan.md section 7, project-lemma ruling) |
| `hfg`: integration variable x in the f times deriv φ integral | typing |
| `hfg`: integration variable x in the g times φ integral | typing |
| `hgh`, the second weak integration-by-parts identity | ruled (plan.md section 7, project-lemma ruling) |
| `hgh`: universally quantified `φ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hgh`: `ContDiff ℝ 1 φ` | ruled (plan.md section 7, project-lemma ruling) |
| `hgh`: `HasCompactSupport φ` | ruled (plan.md section 7, project-lemma ruling) |
| `hgh`: `tsupport φ ⊆ Ioo a b` | ruled (plan.md section 7, project-lemma ruling) |
| `hgh`: integration variable x in the g times deriv φ integral | typing |
| `hgh`: integration variable x in the h times φ integral | typing |
| Real scalar norm, Lebesgue measure and usual real derivative | standing |

`MemLp` is Mathlib's conjunction of a.e. strong measurability and finite eLpNorm,
not a project-specific Sobolev bundle. In particular no representative theorem,
Lipschitz property or conclusion is smuggled into a field. The derivative
identities are hypotheses, but they are precisely the definition of the two
weak derivatives, not a disguised version of the Lipschitz conclusion.

## Independent proof and comparison

Let F be the derivative of f within [a,b]. C^1 regularity and a<b give a unique
one-sided derivative at both endpoints and continuity of F on [a,b]. Integration
by parts against a compactly supported C^1 test shows F is a weak derivative
of f on (a,b). Uniqueness of locally integrable weak derivatives implies F=g
a.e. Thus F has weak derivative h. Set H(x)=integral_a^x h; boundedness of h
on this finite interval gives absolute continuity of H. The distributional
derivative of F-H vanishes on the connected interval, so F-H is a.e. constant.
Both F and H are continuous, hence they differ by that constant at every point
of (a,b), and by continuity at the endpoints. Therefore
F(x)-F(y)=integral_y^x h for all x,y in [a,b]. The essential supremum L of
norm h gives abs(F(x)-F(y))<=L abs(x-y). This proves the claimed result without
assuming the desired representative or Lipschitz estimate.

Using C^1 compactly supported tests instead of only smooth tests gives the
same weak-derivative condition: smooth tests are included, and conversely
mollification approximates a C^1 compactly supported test and its derivative
uniformly inside a fixed compact subset of (a,b). Local integrability permits
the limit in both pairings. No extra regularity of g or h is required.

The Statement agrees term for term with
`lean/AnalysisBase/Sobolev/IntervalLipschitzDeriv.lean:61` and
`Challenges/AnalysisBase/Sobolev/IntervalLipschitzDeriv.lean:25`, including
open-interval L-infinity membership, closed-interval C^1 regularity and the
derivative within the closed interval. The challenge imports Mathlib only.
This is the full announced W^(2,infinity) bridge, not an assumption that f is
C^2 or already has a Lipschitz derivative. The three MemLp hypotheses do
state f in W^(2,infinity) once the displayed weak identities are included.
The redundant hf follows from C^1 on a compact interval, but is a stated part
of that Sobolev formulation, not an unexplained additional restriction.

The Lipschitz constant is precisely the NNReal conversion of the essential
supremum of h. It depends only on the a.e. class of h on (a,b), with the
interval entering through that norm, and not on a freely chosen constant,
f's additive/affine terms, the point pair or test function. There are no
existential witnesses in the conclusion.

## Definitions and traps

Body: PASS, actual interval weak derivatives and actual within derivative.
Carrier/type: PASS, real functions on a nondegenerate bounded real interval,
with the Lipschitz constant in the nonnegative reals. Representative
independence: PASS, changing g,h on null sets leaves all hypotheses and the
constant unchanged; f itself is fixed C^1, so a pointwise conclusion is
legitimate. Characterization: PASS, distributional first and second
derivatives, not merely consistency with a chosen smooth model. Choice
dependence: PASS, uniqueness of the derivative within [a,b] prevents the
arbitrary derivative/zero fallback; values outside the interval are irrelevant.
These are checks of used definitions, not separate audits of the upstream
Mathlib library.

The conversion `ENNReal.toNNReal` would send infinity to zero, but hh explicitly
implies eLpNorm h is finite. Thus it is the real essential bound, including
the legitimate zero case. C^1 and a<b give differentiability within the
interval and `UniqueDiffOn`; endpoints are not isolated, so `derivWithin`
cannot be an arbitrary zero caused by absence/nonuniqueness of derivatives.
Each weak pairing is genuinely integrable: L-infinity on a finite interval
implies L1, and φ and deriv φ are bounded there. Including b in an interval
integral changes nothing because its Lebesgue mass is zero. No reliance on a
junk integral is present.

Both `HasCompactSupport φ` and `tsupport φ ⊆ Ioo a b` are present. This is
actual compact support inside the open domain, not compact support merely for
a restricted measure. For any a<b there are nonzero smooth bump tests.
Nonvacuity: f(x)=x^2, g(x)=2x, h(x)=2 satisfies all assumptions; F(x)=2x has
Lipschitz constant 2 on [a,b]. Affine f and h=0 check the sharp zero-constant
case. The result is scalar; no inappropriate Banach-space generalization,
L-infinity duality or weak-L1 subsequence argument occurs.

## Mechanical checks and verdict

`mfg.py coherence` warns that this proved note's task
`SOBOLEV-INTERVAL-W2INF-LIPSCHITZ-DERIV` is still `claimed`. This is a task
status issue, not a hidden analytic premise. There are no disguised-theorem
warnings. The command also finds the global ledger stale. No other file was
changed to resolve these records, and no new kernel replay is claimed.

Verdict: PASS — the weak derivative hypotheses, nondegenerate interval, endpoint derivative and finite essential-supremum constant faithfully give the stated Lipschitz estimate.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
