# AG-Disk-Saddle — independent fidelity comparison

## Source premises and quantifiers recorded before opening the note or Lean

I used the registered text of Ashrafyan and Gomes, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(SHA-256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`).
The following reconstruction is from the source alone.

* In the dense regime the density is one, the velocity is
  \((\psi_y,-\psi_x)\), and the planar domain is bounded, simply connected
  and Lipschitz. The signed flux is integrable with arclength mean zero.
  Its oriented arclength primitive is fixed up to the chosen constant and
  has a fixed finite-energy lifting. Class A requires \(W^{1,1}\), an
  integrable distributional \(TD^2\), and difference from the lifting in
  \(W^{1,1}_0\). The operator is \((2\psi_{xy},\psi_{xx}-\psi_{yy})\).
  Intensity is its Euclidean length divided by \(\pi\) and energy its
  integral with planar Lebesgue measure (lines 596–757, 1112–1122).
* For **every** real \(R>0,\ \kappa>0\), take the open disk about zero of
  radius \(R\), trace and lifting \(\kappa xy\). At every angle \(\theta\)
  the tangential flux is \(\kappa R\cos(2\theta)\). The saddle certificate
  requires \(Z=(1,0)\), whose natural boundary expression
  \(\sin(2\theta)\) fails to vanish identically (2507–2542).
* For **each** \(t\ge0\), the smooth polynomial
  \(\psi_t=\kappa xy+txy(R^2-x^2-y^2)\) has this same trace and flux,
  lies in A and has pointwise operator
  \((2\kappa+2t(R^2-3x^2-3y^2),0)\). Its first component stays nonnegative
  up to and including \(t=\kappa/(2R^2)\), then changes sign. For every
  such family member retain the absolute value in
  \(J_t=4\int_0^R|\kappa+tR^2-3tr^2|r\,dr\) (2544–2565).
* With no optimization or free witness, \(J_0=2\kappa R^2\) and
  \(t_c=3\kappa/(4R^2)\) gives intensity
  \(\kappa|7-9r^2/R^2|/(2\pi)\) at each radius, zero at
  \(r=\sqrt7 R/3\). Its energy is \(53\kappa R^2/36=(53/72)J_0\),
  so the saddle is not minimizing. The peak rises from \(2\kappa/\pi\)
  to \(7\kappa/(2\pi)\). Relaxation gives the same upper bound on
  the relaxed minimum and original infimum, without identifying either
  exactly (2567–2606). Every member pairs to zero against
  \(q_0=(x^2+y^2-R^2)/2\) and thus has zero kernel projection
  (2608–2620, 948–960). Setting \(R=\kappa=1\) only illustrates the result.

## Scope and binder inventory

I compared `vault/Papers/AshrafyanGomes2026/AG-Disk-Saddle.md` with the
registered `sec:disk_saddle` result and all nine declarations in namespace
`CrowdCollision`. In `examples/AshrafyanGomes2026/`, the signatures in
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (908–967) agree
token for token, ignoring whitespace, with those in
`lean/Papers/AshrafyanGomes2026/Disk.lean` and
`lean/Papers/AshrafyanGomes2026/DiskSaddle.lean`. I also compared the
definitions from `dx` through `diskKernel` with `Spec/Definitions.lean`
in that Lean directory. The corresponding blocks are identical.

The numbers below identify the signatures in challenge order. An
unrestricted coefficient or point has a row for its wider range. The
mathematical justification for those rows follows the table. In particular
the source's positivity conditions on the actual comparison remain intact.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| 1. `hasDerivAt_saddle_trace`, κ | ruled (plan.md section 14, The setting) | Real coefficient in the trace identity |
| 1. R | ruled (plan.md section 14, The setting) | Real scale in the angular parametrization |
| 1. θ | source | Every angle, line 2530 |
| 1. Bound angle in the differentiated function | source | Parameter on the circle |
| 2. `TD2_diskFamily`, κ | ruled (plan.md section 14, The setting) | Polynomial coefficient |
| 2. R | ruled (plan.md section 14, The setting) | Polynomial parameter |
| 2. t | ruled (plan.md section 14, The setting) | Both signs |
| 2. p | ruled (plan.md section 14, The setting) | Polynomial identity on the entire plane |
| 3. `denseEnergy_diskFamily`, κ | ruled (plan.md section 14, The setting) | Absolute value handles either sign |
| 3. t | ruled (plan.md section 14, The setting) | No sign restriction inside the absolute value |
| 3. R | source | Disk radius |
| 3. hR, 0 < R | source | Line 2524 |
| 3. Integration variable r | source | Radius from 0 to R, line 2563 |
| 4. `denseEnergy_diskFamily_zero`, κ | source | Saddle strength |
| 4. R | source | Radius |
| 4. hκ, 0 < κ | source | Line 2527 |
| 4. hR, 0 < R | source | Line 2524 |
| 5. `denseEnergy_diskFamily_tc`, κ | source | Saddle strength |
| 5. R | source | Radius |
| 5. hκ, 0 < κ | source | Line 2527 |
| 5. hR, 0 < R | source | Line 2524 |
| 6. `intensity_diskFamily_tc`, κ | source | Saddle strength |
| 6. R | source | Radius |
| 6. hκ, 0 < κ | source | Line 2527 |
| 6. hR, 0 < R | source | Line 2524 |
| 6. First universal point p | source | Pointwise intensity at the competitor |
| 6. p ∈ disk R | source | Open disk, line 2523 |
| 6. Last universal point p | ruled (plan.md section 14, The setting) | Constant saddle intensity on the entire plane |
| 7. `integral_diskFamily_mul_diskKernel`, κ | ruled (plan.md section 14, The setting) | Reflection works for either sign |
| 7. R | ruled (plan.md section 14, The setting) | Region defined by the square of R |
| 7. t | ruled (plan.md section 14, The setting) | Reflection works for every real t |
| 7. Integration point p | source | Planar pairing at line 2616 |
| 8. `diskFamily_mem_classA`, κ | ruled (plan.md section 14, The setting) | Polynomial lifting for every coefficient |
| 8. t | ruled (plan.md section 14, The setting) | Trace factorization independent of sign |
| 8. R | source | Radius |
| 8. hR, 0 < R | source | Line 2524 |
| 8. Lifting argument p | source | Evaluate κxy at this point |
| 9. `diskSaddle_not_minimizer`, κ | source | Saddle strength |
| 9. R | source | Radius |
| 9. hκ, 0 < κ | source | Line 2527 |
| 9. hR, 0 < R | source | Line 2524 |
| 9. First χ | source | Arbitrary unrelaxed competitor inside the negation |
| 9. χ ∈ classA | source | Same trace, lines 746–755 |
| 9. Lifting argument p for A | source | Fixed κxy |
| 9. Second χ | source | Arbitrary relaxed competitor inside the negation |
| 9. χ ∈ classB | source | Same trace, lines 1126–1133 |
| 9. Lifting argument p for B | source | Fixed κxy |
| 9. Infimum index ψ | source | All relaxed competitors, lines 2598–2605 |
| 9. ψ ∈ classB | source | Restriction of the infimum to the relaxed class |
| 9. Lifting argument p for this infimum | source | Fixed κxy |

No project structure is a parameter or hidden premise of these nine
statements. For clarity the table below expands the predicates in their
class quantifiers, listing each mathematical requirement once across all
uses. The last six fields only enter the separate attainment theorem used
to interpret the minimum.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| Common domain Ω | source | The disk centered at zero |
| Common lifting ψb | source | The fixed polynomial κxy |
| Stream function u | standing | Real function on the plane restricted to Ω |
| `MemW11`, u integrable | source | Sobolev membership |
| First gradient witness g₁ | standing | Weak x derivative |
| Second gradient witness g₂ | standing | Weak y derivative |
| Integrability of g₁ | source | First component in L¹ |
| Integrability of g₂ | source | Second component in L¹ |
| `HasWeakGrad`, scalar test φ | standing | Distributional formulation |
| φ satisfies `IsTestFn` | standing | Test inside Ω |
| Weak x derivative identity | standing | Integration by parts in x |
| Weak y derivative identity | standing | Integration by parts in y |
| `IsTestFn`, smoothness | standing | Smooth tests |
| Compact support | standing | Compact in the plane |
| Topological support contained in Ω | standing | Interior tests |
| A, density component g₁ | source | Weak mixed term |
| A, density component g₂ | source | Difference of weak pure derivatives |
| Density g₁ integrable | source | First L¹ coordinate |
| Density g₂ integrable | source | Second L¹ coordinate |
| Pairing test Φ₁ | source | First coordinate, lines 1112–1122 |
| Pairing test Φ₂ | source | Second coordinate |
| Φ₁ satisfies `IsTestFn` | source | First test condition |
| Φ₂ satisfies `IsTestFn` | source | Second test condition |
| Density pairing equals the distribution on all such tests | source | Distributional equality |
| A and B, `MemW110` of u − ψb | source | Common trace |
| Integrability of the difference | standing | Closure in the Sobolev norm |
| First limit gradient component | standing | x component |
| Second limit gradient component | standing | y component |
| Integrable first limit component | standing | L¹ convergence |
| Integrable second limit component | standing | L¹ convergence |
| Approximating sequence φ | ruled (owner decision, examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026, first bullet) | Sobolev closure |
| Index n | typing | Natural sequence index |
| Each φ n satisfies `IsTestFn` | ruled (owner decision, examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026, first bullet) | Interior approximation |
| Sum of the three L¹ errors tends to zero | ruled (owner decision, examples/AshrafyanGomes2026/CONVENTIONS.md, 29 November 2026, first bullet) | Full Sobolev convergence |
| `energyA`, existence of a density pair g | source | Guaranteed on A |
| B, finite `TD2Variation` | source | Finite measure requirement |
| Variation test Φ₁ | standing | First coordinate |
| Variation test Φ₂ | standing | Second coordinate |
| Φ₁ satisfies `IsTestFn` | standing | Smooth interior test |
| Φ₂ satisfies `IsTestFn` | standing | Smooth interior test |
| Point p in the variation bound | standing | Every point, tests vanish off Ω |
| Φ₁² + Φ₂² ≤ 1 | standing | Euclidean unit bound |
| `DenseAssumptions.isOpen` | standing | Open disk |
| `DenseAssumptions.bounded` | standing | Finite radius |
| `DenseAssumptions.connected` | standing | Convex nonempty disk |
| `DenseAssumptions.simplyConnected` | standing | Contraction to the origin |
| `DenseAssumptions.lipschitz` | standing | Smooth circle |
| `DenseAssumptions.lifting` | source | The t = 0 case of admissibility |

## Source, note and Lean

**Flux and differentiation.** The derivative of
\(\kappa R^2\sin(2\theta)/2\) is \(\kappa R^2\cos(2\theta)\)
for arbitrary real scales. This is precisely the angular derivative in
target 1. On the paper's circle \(ds=R\,d\theta\), so division by the
positive radius gives the claimed tangential derivative with the positive
orientation of lines 365–379. Its integral over the circle vanishes.
There is no arclength interpretation at radius zero. In target 2,
differentiating the polynomial twice gives equal pure derivatives
\(-6txy\) and mixed derivative \(\kappa+t(R^2-3x^2-3y^2)\) on the
whole plane for every choice of coefficients. In particular the saddle
intensity is constant everywhere when \(t=0\) and \(\kappa>0\).

**Polar energy and peak.** These identities explain the wider parameter
ranges in targets 2, 3 and 6. The Euclidean length of the operator is twice
the absolute mixed derivative, including beyond the threshold where it
changes sign. Integrating the angle contributes \(2\pi\) and the
Jacobian contributes \(r\), giving exactly target 3 for every real
\(t,\kappa\) and every positive radius. The interval endpoints do not
affect this integral. At \(t=0\) the paper's positive coefficient gives
target 4. At \(t_c\), put \(u=r^2/R^2\). The unsigned integral of
\(7-9u\) on the unit interval is the sum of triangle areas
\(49/18+2/9=53/18\), giving both equalities of target 5. On
\(0\le u<1\), the maximum of \(|7-9u|\) is seven at the center.
Every neighborhood of the center in the disk has positive area, so
continuity makes the `IsLUB` in target 6 equal to the paper's essential
supremum. The zero circle, the 75% increase and the reduction by
\(19/72\) follow directly. The intensity bullet inherits the positive
parameters of the preceding \(t_c\) bullet, as in the source and Lean.

The note's **Proof idea** has a local wording error. Only the factor
inside the absolute value changes sign. For example at \(R=\kappa=1\)
the displayed radial integrand is positive at both \(r=1/2\) and
\(r=19/20\), on opposite sides of \(\sqrt7/3\). The split point, the
Statement and the formal calculation all retain the correct absolute value.

**Orthogonality and trace.** For target 7 the integration region and
generator depend on \(R^2\), and reflection in the y-axis preserves
the measure and reverses the product's sign for all real parameters.
The integral is finite. At zero radius the set is empty. At negative
R the literal note notation \(\{|p|<R\}\) is empty while `disk R`
is the disk of radius \(|R|\). Both integrals are zero, the first
trivially and the second by reflection. This distinction only affects
the extra extension beyond the source. For a genuine disk the pairing
gives the stated projection by lines 948–960, since \(q_0^2\) is
strictly positive near the center. The projection formula is a
consequence of target 7, not another conjunct.

For target 8, \(\psi_t-\kappa xy=-2txyq_0\) is smooth with zero
boundary restriction. Smooth cutoff approximations in a shrinking inner
collar converge in \(W^{1,1}\) because the vanishing factor cancels
the inverse collar width in the gradient and the collar area tends to
zero. Classical derivatives supply the integrable weak derivatives.
This verifies admissibility and equality with the pointwise energy
for all real coefficients and \(R>0\). These extensions keep the concrete
calculus in plan.md section 14 and allow the same computation for the
whole family, including the unperturbed lifting and the competitor.

**Comparison and strength.** Target 9 compares actual A energies, then
negates each universal minimizing inequality over the full classes.
The same explicit competitor refutes both by inclusion and
`energyB_eq_energyA`. The bound on the B infimum is the fourth conjunct.
The word “minimum” in the note and the equality with the A infimum
in the docstring use two separate results, just as lines 2598–2605
use relaxation. In the challenge, `iInf_energyB_eq_iInf_energyA`
(line 692) gives equality on open domains, and `relaxed_existence`
(line 666) gives attainment under the six conditions above. These hold
here. In particular a rotated circle is locally a graph with bounded
slope away from its vertical tangencies, and target 8 with \(t=0\)
supplies the lifting. The disk theorem alone does not quantify an
attaining minimizer. The paper does not claim that \(t_c\) is optimal.
The natural boundary calculation explains the example in the source.
It is outside the note's stated comparison and is not a premise or a
separate conclusion of the nine targets. The sign threshold follows
from the displayed first component by letting \(r\) approach R from
below. No condition on a dual certificate or radial symmetry of competing
streams has replaced the variational claim.

## Definitions and safeguards

* **Bodies — faithful.** The strict sum-of-squares inequality, perturbation
  and half-scaled kernel agree with lines 2523, 2547 and 2612. Coordinate
  derivatives evaluate the Fréchet derivative on basis vectors. The
  pairing has the correct second-order sign and factor two. Both energies
  use the same inverse-π normalization.
* **Carriers — faithful.** The product plane uses ordinary planar volume.
  Explicit sums of squares implement Euclidean disks, lengths and test
  bounds despite the product type's default norm. Real A energies and
  extended nonnegative B energies compare via `ENNReal.ofReal`, which
  preserves all finite nonnegative values here.
* **Representatives — well defined.** Pointwise derivatives and the
  peak concern specified smooth polynomials. Arbitrary changes on null
  sets would be inappropriate there. The weak classes and energies
  depend only on almost-everywhere values in Ω, since every pairing and
  approximation error does. The smooth representative is unique on
  the open disk among continuous functions agreeing almost everywhere.
* **Characterization — faithful.** The two independent test components
  recover exactly the two distributional coordinates. Limits of compactly
  supported smooth functions and their gradients satisfy the weak identities
  by passing to the limit against each test. This is zero trace on the disk.
  The test supremum gives total variation by the measure representation
  equivalence `representsTD2_iff` (challenge line 616). Symmetry under
  negating the test and the zero test make truncating negative pairings
  harmless. Thus B includes the full finite-measure class.
* **Choices — harmless.** `energyA` chooses a density. Testing the
  difference of two densities one coordinate at a time forces equality
  almost everywhere, hence identical integrated lengths. All A arguments
  have densities. Neither arbitrary values outside Ω nor the choice
  of approximating sequence affect any comparison.

**Dependence and nonvacuity.** Radius and strength alone determine the
competitor, the two compared energy values and both peaks. The general
family also depends on t. Only pointwise claims depend on the point
or angle. Gradient, density and cutoff witnesses may depend on this
family member. The competitor is fixed before considering any putative
minimizing inequality. With \(R=\kappa=1\), target 8 at zero and
\(3/4\) gives two admissible functions, of energies 2 and \(53/36\),
also in B. Strictness genuinely needs positive strength, as zero strength
would make the two functions coincide.

**Junk values and known traps.** Polynomial and trigonometric derivatives
exist everywhere they are used. All radial integrals have continuous
integrands on compact intervals. All disk integrands for the family are
bounded on its compact closure, and the weak pairings use integrable
functions times bounded smooth tests or derivatives. In particular the
orthogonality computation cannot exploit a nonintegrable integral returning
zero. The density fallback in `energyA` is unreachable. No denominator
vanishes on the paper's range. `IsTestFn` explicitly requires
`tsupport φ ⊆ Ω` as well as compact support. The argument uses a fixed
two-dimensional real target, no identification of the dual of
\(L^\infty\), and no extraction of weak subsequences from mere
\(L^1\) bounds. All hypotheses have a direct calculus or variational
reading.

**Mechanical diagnostics.** The coordinated `mfg.py coherence` run on
the current export reported no warning about an argument-free proposition
or any other statement warning. No such premise appears in this closure.
The command did exit unsuccessfully with 1,211 generated book mismatches
and a stale `docs/ledger.csv`. The item for this note was
`book/Papers/AshrafyanGomes2026/AG-Disk-Saddle.tex` differing from the
note. These are generated-record issues, separate from the agreement
of the source, note and target signatures checked here.

The explicit trace-preserving competitor, strict improvement and
non-minimization in both classes give the full registered comparison.
The wording and range qualifications above leave every source case intact.

Verdict: PASS
